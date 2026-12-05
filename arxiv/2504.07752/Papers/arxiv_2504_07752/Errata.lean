module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2504_07752.MutationTypes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization-Note Counterexamples and Sharp Repairs for `arXiv:2504.07752v1`

Counterexamples and sharp repairs for two statement discrepancies noted during formalization of
Streltsova–Wagner (`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `lem_Farkas_counterexample`, `lem_Farkas_second_equiv_sharp_of_lt`,
  `lem_Farkas_second_equiv_sharp_of_ne_zero`: counterexample at $n = r = 1, F = 0$ to the
  unrestricted second equivalence of `lem:Farkas`, and the sharp repairs for $r < n$ and $F \neq 0$.
- `counterexV`, `counterexW`, `inGeneralPosition_counterexV`, `inGeneralPosition_counterexW`,
  `isPointed_counterexV`, `isSingleMutation_counterexW_counterexV`,
  `isMutationCell_counterexW_counterexV`, `isMutationOfType_counterexW_counterexV`,
  `fPoly_counterexV_sub_counterexW`: minimal 3-vector rank-2 single mutation
  `counterexW → counterexV` of type $(0, 0)$ on $R = \{0, 2\}$.
- `lem_g_f_counterexample`: disproof of the unamended $t = 0$ polynomial identity of `lem:g-f` on
  $f_{\mathrm{counterexV}} - f_{\mathrm{counterexW}}$ ($X^2 - 1 \neq 2X - 1$).
- `lem_g_f_repair`, `lem_g_f_repair_of_range_r`, `lem_g_f_repair_of_sum_eq_zero`,
  `eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero`, `gCoeffs_eq_of_eq_fCoeffs`: sharp algebraic
  recovery identity in `Polynomial ℝ` restoring the omitted $(X - 1)^{j - (t - k)}$ factor,
  linear independence of `{(X - 1)^j * X^(r - j)}`, and inductive uniqueness of $g_{j, t}$.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 2 (`lem:Farkas`, L435–438): `lem_Farkas_counterexample`,
  `lem_Farkas_second_equiv_sharp_of_lt`, `lem_Farkas_second_equiv_sharp_of_ne_zero`.
- Section 3.1 (`lem:g-f`, `eq:f-g-to-be-inverted`, L632–654): `counterexV`, `counterexW`,
  `lem_g_f_counterexample`, `lem_g_f_repair`, `lem_g_f_repair_of_range_r`,
  `lem_g_f_repair_of_sum_eq_zero`, `eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero`,
  `gCoeffs_eq_of_eq_fCoeffs`.

## Formalization notes

1. In `lem:Farkas` (`F ∉ ℱ(V) ↔ ∃ G ∈ ℱ^*(V), F ≤ G`), when $n = r$ we have `ℱ^*(V) = ∅` by
   general position while `0 ∉ ℱ(V)`, so the equivalence fails for $F = 0$. It holds unconditionally
   when $r < n$, and for all $r \le n$ when $F \neq 0$.
2. In `lem:g-f` and its proof, extracting the $y^t$-coefficient of $(x + y)^j (1 + x)^{r - j} y^k$
   omits the factor $x^{j - (t - k)}$, turning $(X - 1)^j X^{r - j}$ (for $k = t$) and
   $(X - 1)^{j - (t - k)} X^{r - j}$ (for $k < t$) falsely into $X^{r - j}$. The resulting
   unamended equation fails already at $t = 0$ for `counterexW → counterexV`, while the restored
   identity preserves unique inductive recovery of $g_{j, t}$.
-/

public section

namespace Papers.arxiv_2504_07752

open scoped BigOperators Matrix

/-! ### 1. Erratum 1: Farkas Duality Boundary Case `n = r`, `F = 0` (`lem:Farkas`) -/

section FarkasErratum

/-- Counterexample to the unrestricted second equivalence of `lem:Farkas`: for `n = r = 1`,
`V = ![![1]]` satisfies `1 ≤ r ≤ n`, general position, and pointedness, yet `F = 0` satisfies
`F ∉ dissectionPatterns V` while no `G ∈ dependencyPatterns V` satisfies `SignLe F G`. -/
theorem lem_Farkas_counterexample :
    let V : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let F : Fin 1 → SignType := 0
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ TauCeti.InGeneralPosition V ∧ IsPointed V ∧
      F ∉ dissectionPatterns V ∧ ¬ ∃ G ∈ dependencyPatterns V, SignLe F G := by
  intro V F
  have hV : TauCeti.InGeneralPosition V := by
    rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
    intro e _
    rw [Matrix.det_fin_one]
    simp [V]
  have hVp : IsPointed V := by
    refine (isPointed_def V).mpr ⟨fun _ ↦ 1, fun _ ↦ ?_⟩
    simp [V, dotProduct]
  have hF : F ∉ dissectionPatterns V := by
    intro hmem
    exact ((mem_dissectionPatterns_iff_linearCovectors (le_refl 1) hV F).mp hmem).2 rfl
  have hnoG : ¬ ∃ G ∈ dependencyPatterns V, SignLe F G := by
    rintro ⟨G, hG, _⟩
    obtain ⟨c, hc0, hsum, _⟩ := (mem_dependencyPatterns_iff V G).mp hG
    apply hc0
    ext i
    fin_cases i
    have h0 := congrFun hsum 0
    simp only [V, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
    exact h0
  exact ⟨le_rfl, le_rfl, hV, hVp, hF, hnoG⟩

/-- Sharp repair of the second equivalence of `lem:Farkas` for `r < n`: for every sign vector
`F : Fin n → SignType` (including `F = 0`), `F ∉ dissectionPatterns V` iff `SignLe F G` for some
`G ∈ dependencyPatterns V`. -/
theorem lem_Farkas_second_equiv_sharp_of_lt {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r < n) (hV : TauCeti.InGeneralPosition V) (F : Fin n → SignType) :
    F ∉ dissectionPatterns V ↔ ∃ G ∈ dependencyPatterns V, SignLe F G :=
  not_mem_dissectionPatterns_iff_exists_dependency hrn hV F

/-- Sharp repair of the second equivalence of `lem:Farkas` for `F ≠ 0`: for every `r ≤ n`
(including `r = n`), `F ∉ dissectionPatterns V` iff `SignLe F G` for some
`G ∈ dependencyPatterns V`. -/
theorem lem_Farkas_second_equiv_sharp_of_ne_zero {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {F : Fin n → SignType} (hF0 : F ≠ 0) :
    F ∉ dissectionPatterns V ↔ ∃ G ∈ dependencyPatterns V, SignLe F G :=
  not_mem_dissectionPatterns_of_ne_zero_iff hrn hV hF0

end FarkasErratum

/-! ### 2. Erratum 2: Counterexample Pair `counterexW → counterexV` (`lem:g-f`) -/

section CounterexampleConfig

/-- Pointed 3-vector configuration `![![1, 0], ![0, 1], ![-1, 1]]` in `ℝ^2` witnessing the
inversion failure of `lem:g-f`. -/
def counterexV : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 1]]

lemma counterexV_def :
    counterexV = ![![1, 0], ![0, 1], ![-1, 1]] := by rfl

/-- Non-pointed 3-vector configuration `![![1, 0], ![0, 1], ![-1, -1]]` in `ℝ^2` differing from
`counterexV` by a single mutation on `{0, 2}`. -/
def counterexW : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, -1]]

lemma counterexW_def :
    counterexW = ![![1, 0], ![0, 1], ![-1, -1]] := by rfl

/-- `counterexV` is in general position in `ℝ^2`. -/
theorem inGeneralPosition_counterexV : TauCeti.InGeneralPosition counterexV := by
  rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
  intro e he
  have hne : e 0 ≠ e 1 := he.ne (by decide)
  rw [Matrix.det_fin_two]
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 (e 0) with h0 | h0 | h0 <;> rcases h3 (e 1) with h1 | h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · simp [counterexV, h0, h1]
  · simp [counterexV, h0, h1]
  · simp [counterexV, h0, h1]
  · exact (hne (h0.trans h1.symm)).elim
  · simp [counterexV, h0, h1]
  · simp [counterexV, h0, h1]
  · simp [counterexV, h0, h1]
  · exact (hne (h0.trans h1.symm)).elim

/-- `counterexW` is in general position in `ℝ^2`. -/
theorem inGeneralPosition_counterexW : TauCeti.InGeneralPosition counterexW := by
  rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
  intro e he
  have hne : e 0 ≠ e 1 := he.ne (by decide)
  rw [Matrix.det_fin_two]
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 (e 0) with h0 | h0 | h0 <;> rcases h3 (e 1) with h1 | h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · simp [counterexW, h0, h1]
  · simp [counterexW, h0, h1]
  · simp [counterexW, h0, h1]
  · exact (hne (h0.trans h1.symm)).elim
  · simp [counterexW, h0, h1]
  · simp [counterexW, h0, h1]
  · simp [counterexW, h0, h1]
  · exact (hne (h0.trans h1.symm)).elim

/-- `counterexV` is pointed, witnessed by `u = ![1, 2]`. -/
theorem isPointed_counterexV : IsPointed counterexV := by
  refine (isPointed_def counterexV).mpr ⟨![1, 2], fun i ↦ ?_⟩
  fin_cases i <;> simp [counterexV, dotProduct]

private lemma finset_card_two_fin_three_eq {R : Finset (Fin 3)} (hR : R.card = 2) :
    R.orderEmbOfFin hR 0 < R.orderEmbOfFin hR 1 ∧
      R = {R.orderEmbOfFin hR 0, R.orderEmbOfFin hR 1} := by
  have hlt : R.orderEmbOfFin hR 0 < R.orderEmbOfFin hR 1 :=
    (R.orderEmbOfFin hR).strictMono (by decide)
  have hsub : {R.orderEmbOfFin hR 0, R.orderEmbOfFin hR 1} ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem R hR _
  have hcard : R.card ≤ ({R.orderEmbOfFin hR 0, R.orderEmbOfFin hR 1} : Finset (Fin 3)).card := by
    rw [Finset.card_pair (ne_of_lt hlt), hR]
  exact ⟨hlt, (Finset.eq_of_subset_of_card_le hsub hcard).symm⟩

private lemma pair_zero_two_orderEmb {hR : ({0, 2} : Finset (Fin 3)).card = 2} :
    ({0, 2} : Finset (Fin 3)).orderEmbOfFin hR 0 = 0 ∧
      ({0, 2} : Finset (Fin 3)).orderEmbOfFin hR 1 = 2 := by
  have hm0 : ({0, 2} : Finset (Fin 3)).orderEmbOfFin hR 0 ∈ ({0, 2} : Finset (Fin 3)) :=
    Finset.orderEmbOfFin_mem {0, 2} hR 0
  have hm1 : ({0, 2} : Finset (Fin 3)).orderEmbOfFin hR 1 ∈ ({0, 2} : Finset (Fin 3)) :=
    Finset.orderEmbOfFin_mem {0, 2} hR 1
  have hlt : ({0, 2} : Finset (Fin 3)).orderEmbOfFin hR 0 <
      ({0, 2} : Finset (Fin 3)).orderEmbOfFin hR 1 :=
    (({0, 2} : Finset (Fin 3)).orderEmbOfFin hR).strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1] at hlt
  · exact (lt_irrefl 0 hlt).elim
  · exact ⟨h0, h1⟩
  · exact False.elim (by revert hlt; decide)
  · exact (lt_irrefl 2 hlt).elim

/-- `counterexW → counterexV` is a single mutation across `R = {0, 2}`. -/
theorem isSingleMutation_counterexW_counterexV
    (hR : ({0, 2} : Finset (Fin 3)).card = 2 := by decide) :
    IsSingleMutation counterexW counterexV {0, 2} hR := by
  refine (isSingleMutation_def _ _ _ _).mpr ⟨inGeneralPosition_counterexW,
    inGeneralPosition_counterexV, ?_, ?_⟩
  · obtain ⟨h0, h2⟩ := pair_zero_two_orderEmb (hR := hR)
    have hdetV : minorDet counterexV {0, 2} hR = 1 := by
      rw [minorDet_def, Matrix.det_fin_two]
      simp only [Matrix.of_apply, h0, h2]
      simp [counterexV]
    have hdetW : minorDet counterexW {0, 2} hR = -1 := by
      rw [minorDet_def, Matrix.det_fin_two]
      simp only [Matrix.of_apply, h0, h2]
      simp [counterexW]
    rw [hdetV, hdetW]
    simp
  · intro R' hR' hne
    obtain ⟨hlt, hReq⟩ := finset_card_two_fin_three_eq hR'
    have h01 : R'.orderEmbOfFin hR' 0 = 0 ∧ R'.orderEmbOfFin hR' 1 = 1 ∨
        R'.orderEmbOfFin hR' 0 = 0 ∧ R'.orderEmbOfFin hR' 1 = 2 ∨
        R'.orderEmbOfFin hR' 0 = 1 ∧ R'.orderEmbOfFin hR' 1 = 2 := by
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases h3 (R'.orderEmbOfFin hR' 0) with ha | ha | ha <;>
        rcases h3 (R'.orderEmbOfFin hR' 1) with hb | hb | hb <;>
        rw [ha, hb] at hlt
      · exact (lt_irrefl _ hlt).elim
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact False.elim (by revert hlt; decide)
      · exact (lt_irrefl _ hlt).elim
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
      · exact False.elim (by revert hlt; decide)
      · exact False.elim (by revert hlt; decide)
      · exact (lt_irrefl _ hlt).elim
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hV : minorDet counterexV R' hR' = 1 := by
        rw [minorDet_def, Matrix.det_fin_two]
        simp only [Matrix.of_apply, ha, hb]
        simp [counterexV]
      have hW : minorDet counterexW R' hR' = 1 := by
        rw [minorDet_def, Matrix.det_fin_two]
        simp only [Matrix.of_apply, ha, hb]
        simp [counterexW]
      rw [hV, hW]
    · exfalso
      apply hne
      rw [hReq, ha, hb]
    · have hV : minorDet counterexV R' hR' = 1 := by
        rw [minorDet_def, Matrix.det_fin_two]
        simp only [Matrix.of_apply, ha, hb]
        simp [counterexV]
      have hW : minorDet counterexW R' hR' = 1 := by
        rw [minorDet_def, Matrix.det_fin_two]
        simp only [Matrix.of_apply, ha, hb]
        simp [counterexW]
      rw [hV, hW]

private lemma mem_dissectionPatterns_counterexV_of (u : Fin 2 → ℝ) (hu : u ≠ 0)
    {F0 F1 F2 : SignType}
    (h0 : SignType.sign (u ⬝ᵥ counterexV 0) = F0)
    (h1 : SignType.sign (u ⬝ᵥ counterexV 1) = F1)
    (h2 : SignType.sign (u ⬝ᵥ counterexV 2) = F2)
    (F : Fin 3 → SignType) (hF0 : F 0 = F0) (hF1 : F 1 = F1) (hF2 : F 2 = F2) :
    F ∈ dissectionPatterns counterexV := by
  refine (mem_dissectionPatterns_iff counterexV F).mpr ⟨u, hu, fun i ↦ ?_⟩
  fin_cases i <;> [exact hF0.trans h0.symm; exact hF1.trans h1.symm; exact hF2.trans h2.symm]

private lemma mem_dissectionPatterns_counterexW_of (u : Fin 2 → ℝ) (hu : u ≠ 0)
    {F0 F1 F2 : SignType}
    (h0 : SignType.sign (u ⬝ᵥ counterexW 0) = F0)
    (h1 : SignType.sign (u ⬝ᵥ counterexW 1) = F1)
    (h2 : SignType.sign (u ⬝ᵥ counterexW 2) = F2)
    (F : Fin 3 → SignType) (hF0 : F 0 = F0) (hF1 : F 1 = F1) (hF2 : F 2 = F2) :
    F ∈ dissectionPatterns counterexW := by
  refine (mem_dissectionPatterns_iff counterexW F).mpr ⟨u, hu, fun i ↦ ?_⟩
  fin_cases i <;> [exact hF0.trans h0.symm; exact hF1.trans h1.symm; exact hF2.trans h2.symm]

/-- `Y = ![1, 1, 1]` is a mutation cell for `counterexW → counterexV` on `R = {0, 2}`. -/
theorem isMutationCell_counterexW_counterexV :
    IsMutationCell counterexW counterexV {0, 2} ![1, 1, 1] := by
  refine (isMutationCell_def _ _ _ _).mpr ⟨fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
  · intro F hR hne hout
    have hF1 : F 1 = 1 := hout 1 (by decide)
    have h0 := hR 0 (by decide)
    have h2 := hR 2 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h2
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
    · refine mem_dissectionPatterns_counterexV_of ![1, 2] (fun h ↦ by
        have := congrFun h 0; norm_num at this) ?_ ?_ ?_ F h0 hF1 h2 <;>
        simp [counterexV, dotProduct]
    · refine mem_dissectionPatterns_counterexV_of ![1, 1] (fun h ↦ by
        have := congrFun h 0; norm_num at this) ?_ ?_ ?_ F h0 hF1 h2 <;>
        simp [counterexV, dotProduct]
    · refine mem_dissectionPatterns_counterexV_of ![0, 1] (fun h ↦ by
        have := congrFun h 1; norm_num at this) ?_ ?_ ?_ F h0 hF1 h2 <;>
        simp [counterexV, dotProduct]
    · exfalso
      obtain ⟨i, hiR, hi_ne⟩ := hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiR
      rcases hiR with rfl | rfl <;> exact hi_ne (by assumption)
  · intro F hR hne hout
    have hF1 : F 1 = 1 := hout 1 (by decide)
    have h0 := hR 0 (by decide)
    have h2 := hR 2 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h2
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
    · refine mem_dissectionPatterns_counterexW_of ![-1, 2] (fun h ↦ by
        have := congrFun h 0; norm_num at this) ?_ ?_ ?_ F h0 hF1 h2 <;>
        simp [counterexW, dotProduct]
    · refine mem_dissectionPatterns_counterexW_of ![-1, 1] (fun h ↦ by
        have := congrFun h 0; norm_num at this) ?_ ?_ ?_ F h0 hF1 h2 <;>
        simp [counterexW, dotProduct]
    · refine mem_dissectionPatterns_counterexW_of ![0, 1] (fun h ↦ by
        have := congrFun h 1; norm_num at this) ?_ ?_ ?_ F h0 hF1 h2 <;>
        simp [counterexW, dotProduct]
    · exfalso
      obtain ⟨i, hiR, hi_ne⟩ := hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiR
      rcases hiR with rfl | rfl <;> exact hi_ne (by assumption)

/-- The single mutation `counterexW → counterexV` has type `(0, 0)`. -/
theorem isMutationOfType_counterexW_counterexV :
    IsMutationOfType counterexW counterexV 0 0 :=
  (isMutationOfType_def _ _ _ _).mpr ⟨{0, 2}, by decide, ![1, 1, 1],
    isSingleMutation_counterexW_counterexV, isMutationCell_counterexW_counterexV,
    by decide, by decide⟩

/-- Mutation $f$-polynomial difference for `counterexW → counterexV`:
`fPoly counterexV - fPoly counterexW = (1 - y) * ((x + 1)^2 - (x + y)^2)`. -/
theorem fPoly_counterexV_sub_counterexW :
    fPoly counterexV - fPoly counterexW =
      (1 - MvPolynomial.X 1) *
        ((MvPolynomial.X 0 + 1) ^ 2 - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) := by
  have h := fPoly_sub_of_isMutationOfType (hr := by decide) (hrn := by decide)
    isMutationOfType_counterexW_counterexV
  simpa using h

end CounterexampleConfig

/-! ### 3. Counterexample and Sharp Repair for `lem:g-f` -/

section LemGF

/-- Counterexample to the unamended polynomial identity of `lem:g-f`: using the genuine mutation
`counterexW → counterexV` (`n = 3, r = 2, d = 1`), the difference
`f = fPoly counterexV - fPoly counterexW` and `g`-matrix (`g_{0,0} = 1, g_{2,0} = -1,
g_{0,1} = -1, g_{2,1} = 1`, all other entries `0`) satisfy all support hypotheses and
`eq:f-g-to-be-inverted`, yet at `t = 0` the unamended identity gives `X^2 - 1 = 2 * X - 1`,
which fails at `X = 1` (`0 ≠ 1`). -/
theorem lem_g_f_counterexample :
    let f : ℕ → ℕ → ℝ := fun s t ↦
      (fCount counterexV s t : ℝ) - (fCount counterexW s t : ℝ)
    let g : ℕ → ℕ → ℝ := fun j k ↦
      if j = 0 ∧ k = 0 then 1
      else if j = 2 ∧ k = 0 then -1
      else if j = 0 ∧ k = 1 then -1
      else if j = 2 ∧ k = 1 then 1
      else 0
    (∀ s t, (1 < s ∨ 3 < t) → f s t = 0) ∧
    (∀ j k, (2 < j ∨ 1 < k) → g j k = 0) ∧
    (∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range 4,
        MvPolynomial.C (f s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      MvPolynomial.map (Int.castRingHom ℝ) (fPoly counterexV - fPoly counterexW)) ∧
    (∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range 4,
        MvPolynomial.C (f s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range 2,
        MvPolynomial.C (g j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (2 - j) * (MvPolynomial.X (1 : Fin 2)) ^ k) ∧
    (∑ j ∈ Finset.range 3, Polynomial.C (g j 0) * Polynomial.X ^ (2 - j) ≠
      ∑ s ∈ Finset.range 2, Polynomial.C (f s 0) * (Polynomial.X - 1) ^ s) := by
  intro f g
  have hf_supp : ∀ s t, (1 < s ∨ 3 < t) → f s t = 0 := by
    intro s t hnot
    have hnb : ¬ (s < 2 ∧ t ≤ 3 - s) := by omega
    have hv := fCount_eq_zero_of_not_bounds inGeneralPosition_counterexV hnb
    have hw := fCount_eq_zero_of_not_bounds inGeneralPosition_counterexW hnb
    simp [f, hv, hw]
  have hg_supp : ∀ j k, (2 < j ∨ 1 < k) → g j k = 0 := by
    intro j k hnot
    dsimp only [g]
    rcases hnot with hj | hk <;>
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hf_map :
      ∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range 4,
          MvPolynomial.C (f s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
            (MvPolynomial.X (1 : Fin 2)) ^ t =
        MvPolynomial.map (Int.castRingHom ℝ) (fPoly counterexV - fPoly counterexW) := by
    rw [fPoly_eq_sum inGeneralPosition_counterexV, fPoly_eq_sum inGeneralPosition_counterexW,
      map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [f, map_mul, map_pow, MvPolynomial.map_X, map_natCast]
    have hc_sub : MvPolynomial.C ((fCount counterexV s t : ℝ) - (fCount counterexW s t : ℝ)) =
        (fCount counterexV s t : MvPolynomial (Fin 2) ℝ) -
          (fCount counterexW s t : MvPolynomial (Fin 2) ℝ) := by
      rw [map_sub, MvPolynomial.C_eq_natCast, MvPolynomial.C_eq_natCast]
    rw [hc_sub]
    ring
  have hfg :
      ∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range 4,
          MvPolynomial.C (f s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
            (MvPolynomial.X (1 : Fin 2)) ^ t =
        ∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range 2,
          MvPolynomial.C (g j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (2 - j) * (MvPolynomial.X (1 : Fin 2)) ^ k := by
    rw [hf_map, fPoly_counterexV_sub_counterexW]
    have hlhs :
        MvPolynomial.map (Int.castRingHom ℝ) ((1 - MvPolynomial.X 1) *
          ((MvPolynomial.X 0 + 1) ^ 2 - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2)) =
        (1 - MvPolynomial.X (1 : Fin 2)) *
          ((MvPolynomial.X (0 : Fin 2) + 1) ^ 2 -
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ 2) := by
      simp
    rw [hlhs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hg00 : g 0 0 = 1 := by simp [g]
    have hg01 : g 0 1 = -1 := by simp [g]
    have hg10 : g 1 0 = 0 := by simp [g]
    have hg11 : g 1 1 = 0 := by simp [g]
    have hg20 : g 2 0 = -1 := by simp [g]
    have hg21 : g 2 1 = 1 := by simp [g]
    rw [hg00, hg01, hg10, hg11, hg20, hg21]
    simp only [map_one, map_neg, map_zero, pow_zero, pow_one, zero_mul, add_zero]
    ring
  have hlhs_poly :
      ∑ j ∈ Finset.range 3, Polynomial.C (g j 0) * Polynomial.X ^ (2 - j) =
        Polynomial.X ^ 2 - 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hg00 : g 0 0 = 1 := by simp [g]
    have hg10 : g 1 0 = 0 := by simp [g]
    have hg20 : g 2 0 = -1 := by simp [g]
    rw [hg00, hg10, hg20]
    simp only [map_one, map_neg, map_zero, zero_mul, add_zero]
    ring
  have hrhs_poly :
      ∑ s ∈ Finset.range 2, Polynomial.C (f s 0) * (Polynomial.X - 1) ^ s =
        2 * Polynomial.X - 1 := by
    let ev : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X - 1, (0 : Polynomial ℝ)]
    have hev := congrArg ev hfg
    have hev_lhs :
        ev (∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range 4,
            MvPolynomial.C (f s t) * MvPolynomial.X 0 ^ s * MvPolynomial.X 1 ^ t) =
          ∑ s ∈ Finset.range 2, Polynomial.C (f s 0) * (Polynomial.X - 1) ^ s := by
      simp only [ev, map_sum, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [Finset.sum_range_succ]
    have hev_rhs :
        ev (∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range 2,
            MvPolynomial.C (g j k) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
              (1 + MvPolynomial.X 0) ^ (2 - j) * MvPolynomial.X 1 ^ k) =
          2 * Polynomial.X - 1 := by
      simp only [ev, map_add, map_mul, map_pow, map_one, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hg00 : g 0 0 = 1 := by simp [g]
      have hg10 : g 1 0 = 0 := by simp [g]
      have hg20 : g 2 0 = -1 := by simp [g]
      rw [hg00, hg10, hg20]
      simp only [pow_zero, pow_one, mul_one, mul_zero, add_zero, map_one, map_neg, map_zero,
        zero_mul]
      ring
    rw [hev_lhs, hev_rhs] at hev
    exact hev
  refine ⟨hf_supp, hg_supp, hf_map, hfg, fun heq ↦ ?_⟩
  rw [hlhs_poly, hrhs_poly] at heq
  have heval := congrArg (Polynomial.eval 1) heq
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat] at heval
  norm_num at heval

private lemma coeff_X_add_C_X_pow_mul_X_pow (j k t : ℕ) :
    ((Polynomial.C Polynomial.X + Polynomial.X : Polynomial (Polynomial ℝ)) ^ j *
        Polynomial.X ^ k).coeff t =
      if k ≤ t then Polynomial.C (Nat.choose j (t - k) : ℝ) * Polynomial.X ^ (j - (t - k))
      else 0 := by
  rw [add_comm (Polynomial.C Polynomial.X) Polynomial.X, add_pow, Finset.sum_mul,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (j + 1),
      (Polynomial.X ^ m * (Polynomial.C Polynomial.X) ^ (j - m) *
          ((Nat.choose j m : ℕ) : Polynomial (Polynomial ℝ)) * Polynomial.X ^ k).coeff t =
        if t = m + k then
          Polynomial.C (Nat.choose j m : ℝ) * Polynomial.X ^ (j - m)
        else 0 := fun m _ ↦ by
    have hre : Polynomial.X ^ m * (Polynomial.C Polynomial.X) ^ (j - m) *
          ((Nat.choose j m : ℕ) : Polynomial (Polynomial ℝ)) * Polynomial.X ^ k =
        Polynomial.C (Polynomial.C (Nat.choose j m : ℝ) * Polynomial.X ^ (j - m)) *
          Polynomial.X ^ (m + k) := by
      have hcast : ((Nat.choose j m : ℕ) : Polynomial (Polynomial ℝ)) =
          Polynomial.C (Polynomial.C (Nat.choose j m : ℝ)) := by simp
      rw [hcast, ← Polynomial.C_pow, Polynomial.C_mul, pow_add]
      ring
    rw [hre, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hkt
  · by_cases hle : t - k ≤ j
    · have hmem : t - k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (t - k)]
      · simp [Nat.sub_add_cancel hkt]
      · intro m _ hm
        simp only [ite_eq_right_iff]
        intro heq
        exact (hm (by omega)).elim
      · intro hnot; exact (hnot hmem).elim
    · have hz : ∑ m ∈ Finset.range (j + 1),
          (if t = m + k then Polynomial.C (Nat.choose j m : ℝ) * Polynomial.X ^ (j - m) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_le : m < j + 1 := Finset.mem_range.mp hm
        simp only [ite_eq_right_iff]
        intro heq; omega
      rw [hz, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero, zero_mul]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [ite_eq_right_iff]
    intro heq; omega

private lemma lem_g_f_repair_aux {D n r : ℕ} (fCoeffs gCoeffs : ℕ → ℕ → ℝ)
    (hg_supp : ∀ j k, n - r < k → gCoeffs j k = 0)
    (hfg : ∑ s ∈ Finset.range D, ∑ t ∈ Finset.range (n + 1),
        MvPolynomial.C (fCoeffs s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (gCoeffs j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k)
    {t : ℕ} (ht : t ≤ n) :
    ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
      ∑ s ∈ Finset.range D, Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s -
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
          Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
            (Polynomial.X - 1) ^ (j - (t - k)) * Polynomial.X ^ (r - j) := by
  let φ : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C Polynomial.X, Polynomial.X]
  have hcoeff := congrArg (fun P ↦ (φ P).coeff t) hfg
  have hlhs : (φ (∑ s ∈ Finset.range D, ∑ t' ∈ Finset.range (n + 1),
      MvPolynomial.C (fCoeffs s t') * MvPolynomial.X 0 ^ s * MvPolynomial.X 1 ^ t')).coeff t =
      ∑ s ∈ Finset.range D, Polynomial.C (fCoeffs s t) * Polynomial.X ^ s := by
    simp only [φ, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hterm : ∀ t' ∈ Finset.range (n + 1),
        (φ (MvPolynomial.C (fCoeffs s t') * MvPolynomial.X 0 ^ s *
          MvPolynomial.X 1 ^ t')).coeff t =
          if t = t' then Polynomial.C (fCoeffs s t') * Polynomial.X ^ s else 0 := fun t' _ ↦ by
      have heq : φ (MvPolynomial.C (fCoeffs s t') * MvPolynomial.X 0 ^ s *
          MvPolynomial.X 1 ^ t') =
          Polynomial.C (Polynomial.C (fCoeffs s t') * Polynomial.X ^ s) * Polynomial.X ^ t' := by
        simp [φ]
      rw [heq, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single t]
    · simp
    · intro t' _ hne; simp [hne.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).elim
  have hrhs : (φ (∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
      MvPolynomial.C (gCoeffs j k) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
        (1 + MvPolynomial.X 0) ^ (r - j) * MvPolynomial.X 1 ^ k)).coeff t =
      (∑ j ∈ Finset.range (r + 1),
        Polynomial.C (gCoeffs j t) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (r - j)) +
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
        Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
          Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) := by
    rw [← Finset.sum_add_distrib]
    simp only [φ, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∑ k ∈ Finset.range (n - r + 1),
        (φ (MvPolynomial.C (gCoeffs j k) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
          (1 + MvPolynomial.X 0) ^ (r - j) * MvPolynomial.X 1 ^ k)).coeff t =
        ∑ k ∈ Finset.range (t + 1),
          Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
            Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) := by
      have hterm : ∀ k : ℕ,
          (φ (MvPolynomial.C (gCoeffs j k) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
            (1 + MvPolynomial.X 0) ^ (r - j) * MvPolynomial.X 1 ^ k)).coeff t =
            if k ≤ t then
              Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
                Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j)
            else 0 := fun k ↦ by
        have heq : φ (MvPolynomial.C (gCoeffs j k) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
              (1 + MvPolynomial.X 0) ^ (r - j) * MvPolynomial.X 1 ^ k) =
            Polynomial.C (Polynomial.C (gCoeffs j k) * (1 + Polynomial.X) ^ (r - j)) *
              ((Polynomial.C Polynomial.X + Polynomial.X) ^ j * Polynomial.X ^ k) := by
          simp only [φ, map_mul, map_pow, map_add, map_one, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [heq, Polynomial.coeff_C_mul, coeff_X_add_C_X_pow_mul_X_pow]
        split_ifs
        · simp only [map_mul]; ring
        · simp
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
      let M := max (n - r + 1) (t + 1)
      have h1 : ∑ k ∈ Finset.range (n - r + 1), (if k ≤ t then
            Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
              Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) else 0) =
          ∑ k ∈ Finset.range M, (if k ≤ t then
            Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
              Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) else 0) := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk ↦ ?_
        have hgt : n - r < k := by simp only [Finset.mem_range] at hk; omega
        simp [hg_supp j k hgt]
      have h2 : ∑ k ∈ Finset.range (t + 1),
            Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
              Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) =
          ∑ k ∈ Finset.range M, (if k ≤ t then
            Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
              Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) else 0) := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ t := by simp only [Finset.mem_range] at hk; omega
          simp [hle]
        · intro k _ hk
          have hgt : ¬ k ≤ t := by simp only [Finset.mem_range] at hk; omega
          simp [hgt]
      exact h1.trans h2.symm
    rw [hinner, Finset.sum_range_succ, add_comm]
    simp
  rw [hlhs, hrhs] at hcoeff
  have hsub_x :
      ∑ j ∈ Finset.range (r + 1),
          Polynomial.C (gCoeffs j t) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (r - j) =
        ∑ s ∈ Finset.range D, Polynomial.C (fCoeffs s t) * Polynomial.X ^ s -
          ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
            Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
              Polynomial.X ^ (j - (t - k)) * (1 + Polynomial.X) ^ (r - j) :=
    eq_sub_of_add_eq hcoeff.symm
  have haeval := congrArg (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℝ)) hsub_x
  have hone : (1 : Polynomial ℝ) + (Polynomial.X - 1) = Polynomial.X := by ring
  simpa [map_sum, map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, hone] using haeval

/-- Sharp algebraic repair of `lem:g-f`: under `eq:f-g-to-be-inverted` and bounded support
`gCoeffs j k = 0` for `k > n - r`, substituting `x ↦ X - 1` yields the inductive recovery
identity with the restored factor `(X - 1) ^ (j - (t - k))`. -/
theorem lem_g_f_repair {n r : ℕ} (fCoeffs gCoeffs : ℕ → ℕ → ℝ)
    (hg_supp : ∀ j k, n - r < k → gCoeffs j k = 0)
    (hfg : ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (n + 1),
        MvPolynomial.C (fCoeffs s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (gCoeffs j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k)
    {t : ℕ} (ht : t ≤ n) :
    ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
      ∑ s ∈ Finset.range (r + 1), Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s -
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
          Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
            (Polynomial.X - 1) ^ (j - (t - k)) * Polynomial.X ^ (r - j) :=
  lem_g_f_repair_aux fCoeffs gCoeffs hg_supp hfg ht

/-- Specialization of `lem_g_f_repair` when `fCoeffs` is supported on `0 ≤ s < r` (`d = r - 1`,
as for `fPoly V - fPoly W`). -/
theorem lem_g_f_repair_of_range_r {n r : ℕ} (fCoeffs gCoeffs : ℕ → ℕ → ℝ)
    (hg_supp : ∀ j k, n - r < k → gCoeffs j k = 0)
    (hfg : ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (n + 1),
        MvPolynomial.C (fCoeffs s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (gCoeffs j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k)
    {t : ℕ} (ht : t ≤ n) :
    ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
      ∑ s ∈ Finset.range r, Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s -
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
          Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
            (Polynomial.X - 1) ^ (j - (t - k)) * Polynomial.X ^ (r - j) :=
  lem_g_f_repair_aux fCoeffs gCoeffs hg_supp hfg ht

/-- Skew-symmetry corollary of `lem_g_f_repair`: if `∑ j ∈ range (r + 1), gCoeffs j k = 0` for
every `k`, then `fCoeffs r t = 0` automatically, reducing the `f`-sum to `0 ≤ s < r`. -/
theorem lem_g_f_repair_of_sum_eq_zero {n r : ℕ} (fCoeffs gCoeffs : ℕ → ℕ → ℝ)
    (hg_supp : ∀ j k, n - r < k → gCoeffs j k = 0)
    (hg_sum : ∀ k, ∑ j ∈ Finset.range (r + 1), gCoeffs j k = 0)
    (hfg : ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (n + 1),
        MvPolynomial.C (fCoeffs s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (gCoeffs j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k)
    {t : ℕ} (ht : t ≤ n) :
    ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
      ∑ s ∈ Finset.range r, Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s -
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
          Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
            (Polynomial.X - 1) ^ (j - (t - k)) * Polynomial.X ^ (r - j) := by
  have hrep := lem_g_f_repair fCoeffs gCoeffs hg_supp hfg ht
  have hdeg : ∀ (a : ℝ) (m d : ℕ) (hm : m + d < r),
      (Polynomial.C a * (Polynomial.X - 1) ^ m * Polynomial.X ^ d).coeff r = 0 := by
    intro a m d hm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hnat : (Polynomial.C a * (Polynomial.X - 1) ^ m * Polynomial.X ^ d).natDegree ≤ m + d := by
      have h1 : (Polynomial.C a * (Polynomial.X - 1) ^ m).natDegree ≤ m := by
        calc (Polynomial.C a * (Polynomial.X - 1) ^ m).natDegree
            ≤ (Polynomial.C a).natDegree + ((Polynomial.X - 1 : Polynomial ℝ) ^ m).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + m * (Polynomial.X - 1 : Polynomial ℝ).natDegree := by
              gcongr
              · simp
              · exact Polynomial.natDegree_pow_le
          _ ≤ m := by
              have hdx : (Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 := by
                simpa using Polynomial.natDegree_X_sub_C_le (1 : ℝ)
              nlinarith
      calc (Polynomial.C a * (Polynomial.X - 1) ^ m * Polynomial.X ^ d).natDegree
          ≤ (Polynomial.C a * (Polynomial.X - 1) ^ m).natDegree +
              (Polynomial.X ^ d : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ m + d := by simp; omega
    omega
  have hcoeff_r := congrArg (fun p : Polynomial ℝ ↦ p.coeff r) hrep
  have hlhs_r :
      (∑ j ∈ Finset.range (r + 1),
          Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j)).coeff r =
        ∑ j ∈ Finset.range (r + 1), gCoeffs j t := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hterm : Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
        Polynomial.C (gCoeffs j t) * Polynomial.X ^ r +
          (Polynomial.C (gCoeffs j t) * ((Polynomial.X - 1) ^ j - Polynomial.X ^ j) *
            Polynomial.X ^ (r - j)) := by
      have hsub : j + (r - j) = r := by omega
      calc Polynomial.C (gCoeffs j t) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j)
          = Polynomial.C (gCoeffs j t) * (Polynomial.X ^ j * Polynomial.X ^ (r - j)) +
              Polynomial.C (gCoeffs j t) * ((Polynomial.X - 1) ^ j - Polynomial.X ^ j) *
                Polynomial.X ^ (r - j) := by ring
        _ = Polynomial.C (gCoeffs j t) * Polynomial.X ^ r +
              Polynomial.C (gCoeffs j t) * ((Polynomial.X - 1) ^ j - Polynomial.X ^ j) *
                Polynomial.X ^ (r - j) := by rw [← pow_add, hsub]
    rw [hterm, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hmonic : ((Polynomial.X - 1 : Polynomial ℝ) ^ j).Monic :=
      (Polynomial.monic_X_sub_C (1 : ℝ)).pow j
    have hdeg_j : ((Polynomial.X - 1 : Polynomial ℝ) ^ j).natDegree = j := by
      have h1 : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ j).natDegree = j := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      simpa using h1
    have hcoeff_j : ((Polynomial.X - 1 : Polynomial ℝ) ^ j).coeff j = 1 := by
      have hlc : ((Polynomial.X - 1 : Polynomial ℝ) ^ j).leadingCoeff = 1 := hmonic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg_j] at hlc
    have hdiff_j : (((Polynomial.X - 1 : Polynomial ℝ) ^ j - Polynomial.X ^ j)).coeff j = 0 := by
      rw [Polynomial.coeff_sub, hcoeff_j, Polynomial.coeff_X_pow,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), sub_self]
    have hrj : r - (r - j) = j := by omega
    have hrem0 : (Polynomial.C (gCoeffs j t) *
        ((Polynomial.X - 1) ^ j - Polynomial.X ^ j) * Polynomial.X ^ (r - j)).coeff r = 0 := by
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr (fun h ↦ (h (Nat.sub_le r j)).elim),
        hrj, Polynomial.coeff_C_mul, hdiff_j, mul_zero]
    rw [hrem0, add_zero]
  have hrhs_r :
      (∑ s ∈ Finset.range (r + 1), Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s -
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
          Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
            (Polynomial.X - 1) ^ (j - (t - k)) * Polynomial.X ^ (r - j)).coeff r =
        fCoeffs r t := by
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
    have hf_lt : ∑ s ∈ Finset.range r,
        (Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s).coeff r = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsr : s < r := Finset.mem_range.mp hs
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (Polynomial.C (fCoeffs s t) * (Polynomial.X - 1) ^ s).natDegree
          ≤ (Polynomial.C (fCoeffs s t)).natDegree +
              ((Polynomial.X - 1 : Polynomial ℝ) ^ s).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + s * (Polynomial.X - 1 : Polynomial ℝ).natDegree := by
            gcongr
            · simp
            · exact Polynomial.natDegree_pow_le
        _ ≤ s := by
            have hdx : (Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 := by
              simpa using Polynomial.natDegree_X_sub_C_le (1 : ℝ)
            nlinarith
        _ < r := hsr
    have hf_r : (Polynomial.C (fCoeffs r t) * (Polynomial.X - 1) ^ r).coeff r = fCoeffs r t := by
      rw [Polynomial.coeff_C_mul]
      have hmonic : ((Polynomial.X - 1 : Polynomial ℝ) ^ r).Monic :=
        (Polynomial.monic_X_sub_C (1 : ℝ)).pow r
      have hdeg_r : ((Polynomial.X - 1 : Polynomial ℝ) ^ r).natDegree = r := by
        have h1 : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ r).natDegree = r := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simpa using h1
      have hlc : ((Polynomial.X - 1 : Polynomial ℝ) ^ r).coeff r = 1 := by
        have hlc' : ((Polynomial.X - 1 : Polynomial ℝ) ^ r).leadingCoeff = 1 := hmonic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg_r] at hlc'
      rw [hlc, mul_one]
    have hrem_sum : (∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range t,
        Polynomial.C (gCoeffs j k * (Nat.choose j (t - k) : ℝ)) *
          (Polynomial.X - 1) ^ (j - (t - k)) * Polynomial.X ^ (r - j)).coeff r = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkt : k < t := Finset.mem_range.mp hk
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have hch : Nat.choose 0 (t - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      · exact hdeg _ _ _ (by omega)
    rw [hf_lt, zero_add, hf_r, hrem_sum, sub_zero]
  rw [hlhs_r, hrhs_r, hg_sum t] at hcoeff_r
  have hf_r_zero : fCoeffs r t = 0 := hcoeff_r.symm
  rw [hrep, Finset.sum_range_succ, hf_r_zero, map_zero, zero_mul, add_zero]

/-- Linear independence of `{(X - 1)^j * X^(r - j) : 0 ≤ j ≤ r}` in `Polynomial ℝ`. -/
theorem eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero {r : ℕ} (c : ℕ → ℝ)
    (hsum : ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) = 0) :
    ∀ j ≤ r, c j = 0 := by
  have hind : ∀ k ≤ r, c (r - k) = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have htrunc : ∑ j ∈ Finset.range (r - k + 1),
          Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) = 0 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le r k) 1))
          fun j hj hnot ↦ ?_
        have hj1 : r - k + 1 ≤ j := by simp only [Finset.mem_range] at hnot; omega
        have hj2 : j ≤ r := by simp only [Finset.mem_range] at hj; omega
        have hlt : r - j < k := by omega
        have hcj : c j = 0 := by
          have := ih (r - j) hlt (Nat.sub_le r j)
          rwa [Nat.sub_sub_self hj2] at this
        simp [hcj]
      have hfac : ∑ j ∈ Finset.range (r - k + 1),
            Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
          Polynomial.X ^ k * ∑ j ∈ Finset.range (r - k + 1),
            Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjrk : j ≤ r - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : k + (r - k - j) = r - j := by omega
        calc Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j)
            = Polynomial.C (c j) * (Polynomial.X - 1) ^ j *
                (Polynomial.X ^ k * Polynomial.X ^ (r - k - j)) := by rw [← pow_add, hexp]
          _ = Polynomial.X ^ k *
                (Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j)) := by
              ring
      rw [hfac] at htrunc
      have hinner : ∑ j ∈ Finset.range (r - k + 1),
          Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j) = 0 :=
        (mul_eq_zero.mp htrunc).resolve_left (pow_ne_zero k Polynomial.X_ne_zero)
      have heval := congrArg (Polynomial.evalRingHom (0 : ℝ)) hinner
      simp only [map_sum, map_zero, Polynomial.coe_evalRingHom] at heval
      rw [Finset.sum_range_succ] at heval
      have hlt_zero : ∑ j ∈ Finset.range (r - k),
          (Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j)).eval 0 =
          0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : j < r - k := Finset.mem_range.mp hj
        have hnz : r - k - j ≠ 0 := by omega
        simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hnz]
      rw [hlt_zero, zero_add, Nat.sub_self, pow_zero, mul_one] at heval
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, zero_sub] at heval
      exact (mul_eq_zero.mp heval).resolve_right (pow_ne_zero _ (by norm_num))
  intro j hj
  have := hind (r - j) (Nat.sub_le r j)
  rwa [Nat.sub_sub_self hj] at this

/-- Uniqueness of inductive `g`-matrix recovery from `eq:f-g-to-be-inverted` (valid for all `n, r`
under the repaired recovery equation `lem_g_f_repair`): any two `g`-coefficient arrays matching the
same `f`-polynomial coincide on `0 ≤ j ≤ r`, `0 ≤ k ≤ n - r`. -/
theorem gCoeffs_eq_of_eq_fCoeffs {n r : ℕ} (fCoeffs g₁ g₂ : ℕ → ℕ → ℝ)
    (hg₁_supp : ∀ j k, n - r < k → g₁ j k = 0)
    (hg₂_supp : ∀ j k, n - r < k → g₂ j k = 0)
    (hfg₁ : ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (n + 1),
        MvPolynomial.C (fCoeffs s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (g₁ j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k)
    (hfg₂ : ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (n + 1),
        MvPolynomial.C (fCoeffs s t) * (MvPolynomial.X (0 : Fin 2)) ^ s *
          (MvPolynomial.X (1 : Fin 2)) ^ t =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (g₂ j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k) :
    ∀ j ≤ r, ∀ k ≤ n - r, g₁ j k = g₂ j k := by
  intro j hj k hk
  have hind : ∀ t ≤ n - r, ∀ i ≤ r, g₁ i t = g₂ i t := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have ht_le_n : t ≤ n := ht.trans (Nat.sub_le n r)
      have h1 := lem_g_f_repair fCoeffs g₁ hg₁_supp hfg₁ ht_le_n
      have h2 := lem_g_f_repair fCoeffs g₂ hg₂_supp hfg₂ ht_le_n
      have hrem_eq :
          (∑ i ∈ Finset.range (r + 1), ∑ m ∈ Finset.range t,
            Polynomial.C (g₁ i m * (Nat.choose i (t - m) : ℝ)) *
              (Polynomial.X - 1) ^ (i - (t - m)) * Polynomial.X ^ (r - i)) =
          (∑ i ∈ Finset.range (r + 1), ∑ m ∈ Finset.range t,
            Polynomial.C (g₂ i m * (Nat.choose i (t - m) : ℝ)) *
              (Polynomial.X - 1) ^ (i - (t - m)) * Polynomial.X ^ (r - i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hmt : m < t := Finset.mem_range.mp hm
        rw [ih m hmt (hmt.le.trans ht) i hir]
      have hpoly_eq :
          ∑ i ∈ Finset.range (r + 1),
            Polynomial.C (g₁ i t) * (Polynomial.X - 1) ^ i * Polynomial.X ^ (r - i) =
          ∑ i ∈ Finset.range (r + 1),
            Polynomial.C (g₂ i t) * (Polynomial.X - 1) ^ i * Polynomial.X ^ (r - i) := by
        rw [h1, h2, hrem_eq]
      have hdiff : ∑ i ∈ Finset.range (r + 1),
          Polynomial.C (g₁ i t - g₂ i t) * (Polynomial.X - 1) ^ i * Polynomial.X ^ (r - i) = 0 := by
        have hsub :
            (∑ i ∈ Finset.range (r + 1),
              Polynomial.C (g₁ i t) * (Polynomial.X - 1) ^ i * Polynomial.X ^ (r - i)) -
            (∑ i ∈ Finset.range (r + 1),
              Polynomial.C (g₂ i t) * (Polynomial.X - 1) ^ i * Polynomial.X ^ (r - i)) = 0 :=
          sub_eq_zero.mpr hpoly_eq
        rw [← Finset.sum_sub_distrib] at hsub
        convert hsub using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sub]
        ring
      intro i hi
      exact sub_eq_zero.mp (eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero _ hdiff i hi)
  exact hind k hk j hj

/-- Direct `MvPolynomial` uniqueness corollary of `gCoeffs_eq_of_eq_fCoeffs`: if two
`g`-coefficient arrays yield the same bivariate polynomial under `eq:f-g-to-be-inverted`, then they
agree on `0 ≤ j ≤ r`, `0 ≤ k ≤ n - r`. -/
theorem gCoeffs_eq_of_eq_mvPoly {n r : ℕ} (g₁ g₂ : ℕ → ℕ → ℝ)
    (heq :
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (g₁ j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (g₂ j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k) :
    ∀ j ≤ r, ∀ k ≤ n - r, g₁ j k = g₂ j k := by
  let g₁' : ℕ → ℕ → ℝ := fun j k ↦ if k ≤ n - r then g₁ j k - g₂ j k else 0
  have h1 :
      ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (n + 1),
          MvPolynomial.C (0 : ℝ) * (MvPolynomial.X (0 : Fin 2)) ^ s *
            (MvPolynomial.X (1 : Fin 2)) ^ t =
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
          MvPolynomial.C (g₁' j k) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k := by
    have hsub := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at hsub
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
    symm
    convert hsub using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [g₁', hk_le, ↓reduceIte, map_sub]
    ring
  have h2 :
      ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (n + 1),
          MvPolynomial.C (0 : ℝ) * (MvPolynomial.X (0 : Fin 2)) ^ s *
            (MvPolynomial.X (1 : Fin 2)) ^ t =
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
          MvPolynomial.C (0 : ℝ) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k := by
    simp
  intro j hj k hk
  have hres := gCoeffs_eq_of_eq_fCoeffs (fun _ _ ↦ 0) g₁' (fun _ _ ↦ 0)
    (fun j k hgt ↦ by simp [g₁', show ¬ k ≤ n - r by omega])
    (fun _ _ _ ↦ rfl) h1 h2 j hj k hk
  simp only [g₁', hk, ↓reduceIte] at hres
  exact sub_eq_zero.mp hres

end LemGF

end Papers.arxiv_2504_07752
