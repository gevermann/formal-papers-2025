module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.Collapse
public import Papers.arxiv_2504_17020.QuasiPolyPMC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 1 (`fig:just_mono`, `fig:NWR_using_mono`) and Non-Vacuity Witnesses

This module formalizes Example 1 (`main.tex:304–351`, Figures `fig:just_mono` and
`fig:NWR_using_mono`) of Engelen, Pérez, and Rao, *Analyzing Value Functions of States in Parametric
Markov Chains* (`arXiv:2504.17020`), together with concrete non-degenerate joint non-vacuity
witnesses exercising the main predicates and theorems (`IsSimple`, `IsWellFormed`, `IsContracted`,
`IsTriviallyParametric`, `thm_nwr2mon_pmc`, `thm_quasi_acyclic`, and
`algoEq_complete_triviallyParametric`), unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix

/-! ### Example 1, Part (a): `fig:just_mono` (`main.tex:304–324, 350`) -/

/-- The 6-state simple pMC of Example 1 / Figure `fig:just_mono` (`main.tex:304–324`) over
parameters `(p, r) = (X 0, X 1)`, with states `0 = s`, `1 = t`, `2 = u`, `3 = v`, `4 = 0 (sink)`,
`5 = 1 (target)`. -/
noncomputable def figJustMonoPMC : ParametricMC 2 6 where
  P i j :=
    match i.val, j.val with
    | 0, 2 => X 0
    | 0, 3 => 1 - X 0
    | 1, 2 => X 1
    | 1, 3 => 1 - X 1
    | 2, 5 => X 0
    | 2, 4 => 1 - X 0
    | 3, 5 => X 1
    | 3, 4 => 1 - X 1
    | 4, 4 => 1
    | 5, 5 => 1
    | _, _ => 0
  hn := by decide

private theorem one_sub_X_ne_zero {m : ℕ} (k : Fin m) :
    (1 : MvPolynomial (Fin m) ℚ) - X k ≠ 0 := fun h => by
  have h0 := congrArg (MvPolynomial.eval (0 : Fin m → ℚ)) h; simp at h0

theorem figJustMonoPMC_isSimple : figJustMonoPMC.IsSimple := by
  intro v
  have hX0 := MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)
  have hX1 := MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 2)
  have h1X0 := one_sub_X_ne_zero (0 : Fin 2)
  have h1X1 := one_sub_X_ne_zero (1 : Fin 2)
  constructor
  · intro ⟨hpos, _⟩ k
    fin_cases k
    · change 0 < v 0 ∧ v 0 < 1
      have hp := hpos 0 2 hX0
      have h1p := hpos 0 3 h1X0
      rw [show figJustMonoPMC.P 0 2 = X 0 from rfl, evalReal_X] at hp
      rw [show figJustMonoPMC.P 0 3 = 1 - X 0 from rfl, evalReal_sub, evalReal_one,
        evalReal_X] at h1p
      exact ⟨hp.1, by linarith⟩
    · change 0 < v 1 ∧ v 1 < 1
      have hr := hpos 1 2 hX1
      have h1r := hpos 1 3 h1X1
      rw [show figJustMonoPMC.P 1 2 = X 1 from rfl, evalReal_X] at hr
      rw [show figJustMonoPMC.P 1 3 = 1 - X 1 from rfl, evalReal_sub, evalReal_one,
        evalReal_X] at h1r
      exact ⟨hr.1, by linarith⟩
  · intro hv
    have hp0 := (hv 0).1; have hp1 := (hv 0).2
    have hr0 := (hv 1).1; have hr1 := (hv 1).2
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp only [figJustMonoPMC, evalReal_X, evalReal_sub, evalReal_one, evalReal_zero] at hij ⊢
      all_goals try exact absurd rfl hij
      all_goals constructor <;> linarith
    · fin_cases i <;>
        simp [Fin.sum_univ_six, figJustMonoPMC, evalReal_X, evalReal_sub, evalReal_one]

theorem figJustMonoPMC_isWellFormed : figJustMonoPMC.IsWellFormed := by
  have hX0 := MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)
  have hX1 := MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 2)
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · fin_cases j <;> simp [figJustMonoPMC, ParametricMC.target_eq]
  · fin_cases j <;> simp [figJustMonoPMC, ParametricMC.sink_eq]
  · fin_cases i
    · exact Relation.ReflTransGen.head (show figJustMonoPMC.HasEdge 0 2 from hX0)
        (Relation.ReflTransGen.single (show figJustMonoPMC.HasEdge 2 5 from hX0))
    · exact Relation.ReflTransGen.head (show figJustMonoPMC.HasEdge 1 2 from hX1)
        (Relation.ReflTransGen.single (show figJustMonoPMC.HasEdge 2 5 from hX0))
    · exact Relation.ReflTransGen.single (show figJustMonoPMC.HasEdge 2 5 from hX0)
    · exact Relation.ReflTransGen.single (show figJustMonoPMC.HasEdge 3 5 from hX1)
    · exact absurd rfl hi
    · exact .refl

/-- Exact value functions of `fig:just_mono` (`main.tex:350`):
`g_s = p² + r - r p` and `g_t = r p + r - r²` for all graph-preserving `(p, r) ∈ (0, 1)²`. -/
theorem figJustMonoPMC_values {v : Fin 2 → ℝ} (hv : figJustMonoPMC.IsGraphPreserving v) :
    figJustMonoPMC.valueFunction 0 v = (v 0) ^ 2 + v 1 - v 1 * v 0 ∧
    figJustMonoPMC.valueFunction 1 v = v 1 * v 0 + v 1 - (v 1) ^ 2 := by
  have hdet := figJustMonoPMC_isWellFormed.det_evalReachMatrix_ne_zero hv
  let p := v 0; let r := v 1
  let y : Fin 6 → ℝ := ![p ^ 2 + r - r * p, r * p + r - r ^ 2, p, r, 0, 1]
  have hy : figJustMonoPMC.evalReachMatrix v *ᵥ y = figJustMonoPMC.reachRhs := by
    rw [figJustMonoPMC.evalReachMatrix_mulVec_iff]
    refine ⟨rfl, rfl, fun i his hit => ?_⟩
    fin_cases i
    · simp [y, p, r, Fin.sum_univ_six, figJustMonoPMC]; ring
    · simp [y, p, r, Fin.sum_univ_six, figJustMonoPMC]; ring
    · simp [y, p, r, Fin.sum_univ_six, figJustMonoPMC]
    · simp [y, p, r, Fin.sum_univ_six, figJustMonoPMC]
    · exact absurd rfl his
    · exact absurd rfl hit
  have hsol := figJustMonoPMC.eq_valueFunction_of_mulVec v hdet hy
  exact ⟨(congrFun hsol 0).symm, (congrFun hsol 1).symm⟩

/-- **Example 1, Part (a) (`main.tex:350`)**: In `fig:just_mono`, `g_s` is monotonically increasing
in `r` but NOT in `p`, whereas `g_t` is monotonically increasing in `p` but NOT in `r`. -/
theorem example1_just_mono :
    figJustMonoPMC.IsMonotoneInc 0 1 ∧ ¬ figJustMonoPMC.IsMonotoneInc 0 0 ∧
    figJustMonoPMC.IsMonotoneInc 1 0 ∧ ¬ figJustMonoPMC.IsMonotoneInc 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `g_s = p² + r(1 - p)` is increasing in `r` since `1 - p > 0`.
    intro u v hu hv ⟨ε, hε, hupd⟩
    rw [(figJustMonoPMC_values hu).1, (figJustMonoPMC_values hv).1]
    have hu0 := ((figJustMonoPMC_isSimple u).mp hu 0).2
    have hvp : v 0 = u 0 := by simp [hupd]
    have hvr : v 1 = u 1 + ε := by simp [hupd]
    rw [hvp, hvr]; nlinarith
  · -- `g_s` is NOT increasing in `p`: `g_s(1/4, 3/4) = 40/64 > 39/64 = g_s(3/8, 3/4)`.
    intro hmon
    let u : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let v : Fin 2 → ℝ := ![3 / 8, 3 / 4]
    have hu : figJustMonoPMC.IsGraphPreserving u := (figJustMonoPMC_isSimple u).mpr fun k => by
      fin_cases k <;> simp [u] <;> norm_num
    have hv : figJustMonoPMC.IsGraphPreserving v := (figJustMonoPMC_isSimple v).mpr fun k => by
      fin_cases k <;> simp [v] <;> norm_num
    have hinc : ∃ ε : ℝ, 0 ≤ ε ∧ v = Function.update u 0 (u 0 + ε) :=
      ⟨1 / 8, by norm_num, funext fun k => by fin_cases k <;> simp [u, v]; norm_num⟩
    have hle := hmon u v hu hv hinc
    rw [(figJustMonoPMC_values hu).1, (figJustMonoPMC_values hv).1] at hle
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  · -- `g_t = r p + r - r²` is increasing in `p` since `r > 0`.
    intro u v hu hv ⟨ε, hε, hupd⟩
    rw [(figJustMonoPMC_values hu).2, (figJustMonoPMC_values hv).2]
    have hu1 := ((figJustMonoPMC_isSimple u).mp hu 1).1
    have hvp : v 0 = u 0 + ε := by simp [hupd]
    have hvr : v 1 = u 1 := by simp [hupd]
    rw [hvp, hvr]; nlinarith
  · -- `g_t` is NOT increasing in `r`: `g_t(1/4, 3/4) = 24/64 > 21/64 = g_t(1/4, 7/8)`.
    intro hmon
    let u : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let v : Fin 2 → ℝ := ![1 / 4, 7 / 8]
    have hu : figJustMonoPMC.IsGraphPreserving u := (figJustMonoPMC_isSimple u).mpr fun k => by
      fin_cases k <;> simp [u] <;> norm_num
    have hv : figJustMonoPMC.IsGraphPreserving v := (figJustMonoPMC_isSimple v).mpr fun k => by
      fin_cases k <;> simp [v] <;> norm_num
    have hinc : ∃ ε : ℝ, 0 ≤ ε ∧ v = Function.update u 1 (u 1 + ε) :=
      ⟨1 / 8, by norm_num, funext fun k => by fin_cases k <;> simp [u, v]; norm_num⟩
    have hle := hmon u v hu hv hinc
    rw [(figJustMonoPMC_values hu).2, (figJustMonoPMC_values hv).2] at hle
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle

/-! ### Example 1, Part (b): `fig:NWR_using_mono` (`main.tex:326–343, 350`) -/

/-- The 5-state simple pMC of Example 1 / Figure `fig:NWR_using_mono` (`main.tex:326–343`) over
parameters `(p, r) = (X 0, X 1)`, with states `0 = s`, `1 = u`, `2 = v`, `3 = 0 (sink)`,
`4 = 1 (target)`. -/
noncomputable def figNWRUsingMonoPMC : ParametricMC 2 5 where
  P i j :=
    match i.val, j.val with
    | 0, 1 => X 1
    | 0, 2 => 1 - X 1
    | 1, 4 => 1 - X 0
    | 1, 3 => X 0
    | 2, 1 => X 0
    | 2, 3 => 1 - X 0
    | 3, 3 => 1
    | 4, 4 => 1
    | _, _ => 0
  hn := by decide

theorem figNWRUsingMonoPMC_isSimple : figNWRUsingMonoPMC.IsSimple := by
  intro v
  have hX0 := MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)
  have hX1 := MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 2)
  have h1X0 := one_sub_X_ne_zero (0 : Fin 2)
  have h1X1 := one_sub_X_ne_zero (1 : Fin 2)
  constructor
  · intro ⟨hpos, _⟩ k
    fin_cases k
    · change 0 < v 0 ∧ v 0 < 1
      have hp := hpos 1 3 hX0
      have h1p := hpos 1 4 h1X0
      rw [show figNWRUsingMonoPMC.P 1 3 = X 0 from rfl, evalReal_X] at hp
      rw [show figNWRUsingMonoPMC.P 1 4 = 1 - X 0 from rfl, evalReal_sub, evalReal_one,
        evalReal_X] at h1p
      exact ⟨hp.1, by linarith⟩
    · change 0 < v 1 ∧ v 1 < 1
      have hr := hpos 0 1 hX1
      have h1r := hpos 0 2 h1X1
      rw [show figNWRUsingMonoPMC.P 0 1 = X 1 from rfl, evalReal_X] at hr
      rw [show figNWRUsingMonoPMC.P 0 2 = 1 - X 1 from rfl, evalReal_sub, evalReal_one,
        evalReal_X] at h1r
      exact ⟨hr.1, by linarith⟩
  · intro hv
    have hp0 := (hv 0).1; have hp1 := (hv 0).2
    have hr0 := (hv 1).1; have hr1 := (hv 1).2
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp only [figNWRUsingMonoPMC, evalReal_X, evalReal_sub, evalReal_one, evalReal_zero]
          at hij ⊢
      all_goals try exact absurd rfl hij
      all_goals constructor <;> linarith
    · fin_cases i <;>
        simp [Fin.sum_univ_five, figNWRUsingMonoPMC, evalReal_X, evalReal_sub, evalReal_one]

theorem figNWRUsingMonoPMC_isWellFormed : figNWRUsingMonoPMC.IsWellFormed := by
  have hX0 := MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)
  have hX1 := MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 2)
  have h1X0 := one_sub_X_ne_zero (0 : Fin 2)
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · fin_cases j <;> simp [figNWRUsingMonoPMC, ParametricMC.target_eq]
  · fin_cases j <;> simp [figNWRUsingMonoPMC, ParametricMC.sink_eq]
  · fin_cases i
    · exact Relation.ReflTransGen.head (show figNWRUsingMonoPMC.HasEdge 0 1 from hX1)
        (Relation.ReflTransGen.single (show figNWRUsingMonoPMC.HasEdge 1 4 from h1X0))
    · exact Relation.ReflTransGen.single (show figNWRUsingMonoPMC.HasEdge 1 4 from h1X0)
    · exact Relation.ReflTransGen.head (show figNWRUsingMonoPMC.HasEdge 2 1 from hX0)
        (Relation.ReflTransGen.single (show figNWRUsingMonoPMC.HasEdge 1 4 from h1X0))
    · exact absurd rfl hi
    · exact .refl

/-- Exact value functions of `fig:NWR_using_mono` (`main.tex:350`):
`g_u = 1 - p`, `g_v = p - p²`, and `g_s = r(1 - p)² + p(1 - p)`. -/
theorem figNWRUsingMonoPMC_values {v : Fin 2 → ℝ} (hv : figNWRUsingMonoPMC.IsGraphPreserving v) :
    figNWRUsingMonoPMC.valueFunction 0 v = v 1 * (1 - v 0) ^ 2 + v 0 * (1 - v 0) ∧
    figNWRUsingMonoPMC.valueFunction 1 v = 1 - v 0 ∧
    figNWRUsingMonoPMC.valueFunction 2 v = v 0 - (v 0) ^ 2 := by
  have hdet := figNWRUsingMonoPMC_isWellFormed.det_evalReachMatrix_ne_zero hv
  let p := v 0; let r := v 1
  let y : Fin 5 → ℝ := ![r * (1 - p) ^ 2 + p * (1 - p), 1 - p, p - p ^ 2, 0, 1]
  have hy : figNWRUsingMonoPMC.evalReachMatrix v *ᵥ y = figNWRUsingMonoPMC.reachRhs := by
    rw [figNWRUsingMonoPMC.evalReachMatrix_mulVec_iff]
    refine ⟨rfl, rfl, fun i his hit => ?_⟩
    fin_cases i
    · simp [y, p, r, Fin.sum_univ_five, figNWRUsingMonoPMC]; ring
    · simp [y, p, r, Fin.sum_univ_five, figNWRUsingMonoPMC]
    · simp [y, p, r, Fin.sum_univ_five, figNWRUsingMonoPMC]; ring
    · exact absurd rfl his
    · exact absurd rfl hit
  have hsol := figNWRUsingMonoPMC.eq_valueFunction_of_mulVec v hdet hy
  exact ⟨(congrFun hsol 0).symm, (congrFun hsol 1).symm, (congrFun hsol 2).symm⟩

/-- **Example 1, Part (b) (`main.tex:350`)**: In `fig:NWR_using_mono`, `g_v = p - p² < 1 - p = g_u`
strictly on all graph-preserving valuations, so `v ⊴ u`, and `g_s` is monotonically increasing in
`r`. -/
theorem example1_nwr_using_mono :
    (∀ v : Fin 2 → ℝ, figNWRUsingMonoPMC.IsGraphPreserving v →
      figNWRUsingMonoPMC.valueFunction 2 v < figNWRUsingMonoPMC.valueFunction 1 v) ∧
    figNWRUsingMonoPMC.NeverWorse 2 1 ∧
    figNWRUsingMonoPMC.IsMonotoneInc 0 1 := by
  have hlt : ∀ v : Fin 2 → ℝ, figNWRUsingMonoPMC.IsGraphPreserving v →
      figNWRUsingMonoPMC.valueFunction 2 v < figNWRUsingMonoPMC.valueFunction 1 v := fun v hv => by
    obtain ⟨_, hu, hv'⟩ := figNWRUsingMonoPMC_values hv
    rw [hu, hv']
    have hp := (figNWRUsingMonoPMC_isSimple v).mp hv 0
    have hsq : 0 < (1 - v 0) ^ 2 := sq_pos_of_pos (by linarith [hp.2])
    nlinarith
  refine ⟨hlt, fun v hv => (hlt v hv).le, fun u v hu hv ⟨ε, hε, hupd⟩ => ?_⟩
  rw [(figNWRUsingMonoPMC_values hu).1, (figNWRUsingMonoPMC_values hv).1]
  have hvp : v 0 = u 0 := by simp [hupd]
  have hvr : v 1 = u 1 + ε := by simp [hupd]
  rw [hvp, hvr]
  have hsq : 0 ≤ (1 - u 0) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `IsContracted` and `IsTriviallyParametric` on a non-trivial
4-state chain with an NWR-equivalent pair `{0, 1}` (`0 --x₀--> 1`, `1 --x₁--> 3 (target)`,
`1 --x₂--> 2 (sink)`, `2 --1--> 2`, `3 --1--> 3`). -/
noncomputable def trivChainWitnessPMC : ParametricMC 3 4 where
  P i j :=
    match i.val, j.val with
    | 0, 1 => X 0
    | 1, 3 => X 1
    | 1, 2 => X 2
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0
  hn := by decide

theorem trivChainWitnessPMC_nonvacuity :
    IsContracted trivChainWitnessPMC ∧ IsTriviallyParametric trivChainWitnessPMC ∧
    trivChainWitnessPMC.NWREquiv 0 1 ∧ ¬ trivChainWitnessPMC.NWREquiv 1 2 := by
  have hX0 := MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 3)
  have hX1 := MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 3)
  have hX2 := MvPolynomial.X_ne_zero (R := ℚ) (2 : Fin 3)
  have hc : IsContracted trivChainWitnessPMC := by
    refine ⟨⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · fin_cases j <;> simp [trivChainWitnessPMC, ParametricMC.target_eq]
    · fin_cases j <;> simp [trivChainWitnessPMC, ParametricMC.sink_eq]
    · fin_cases i
      · exact Relation.ReflTransGen.head (show trivChainWitnessPMC.HasEdge 0 1 from hX0)
          (Relation.ReflTransGen.single (show trivChainWitnessPMC.HasEdge 1 3 from hX1))
      · exact Relation.ReflTransGen.single (show trivChainWitnessPMC.HasEdge 1 3 from hX1)
      · exact absurd rfl hi
      · exact .refl
    · fin_cases i
      · exact Relation.ReflTransGen.head (show trivChainWitnessPMC.HasEdge 0 1 from hX0)
          (Relation.ReflTransGen.single (show trivChainWitnessPMC.HasEdge 1 2 from hX2))
      · exact Relation.ReflTransGen.single (show trivChainWitnessPMC.HasEdge 1 2 from hX2)
      · exact .refl
      · exact absurd rfl hi
  have htriv : IsTriviallyParametric trivChainWitnessPMC := by
    let var : Fin 4 → Fin 4 → Fin 3 := fun i j =>
      match i.val, j.val with | 0, 1 => 0 | 1, 3 => 1 | _, _ => 2
    have hedge : ∀ i j : Fin 4, i ≠ trivChainWitnessPMC.sink → i ≠ trivChainWitnessPMC.target →
        trivChainWitnessPMC.HasEdge i j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 2) := by
      intro i j his hit he
      fin_cases i <;> fin_cases j <;>
        simp [trivChainWitnessPMC, ParametricMC.hasEdge_iff, ParametricMC.sink_eq,
          ParametricMC.target_eq] at his hit he ⊢
    refine ⟨var, fun i j his hit he => ?_, fun i₁ j₁ i₂ j₂ h1s h1t h1e h2s h2t h2e hveq => ?_⟩
    · rcases hedge i j his hit he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rcases hedge i₁ j₁ h1s h1t h1e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hedge i₂ j₂ h2s h2t h2e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [var] at hveq ⊢
  have heq01 : trivChainWitnessPMC.NWREquiv 0 1 := by
    rw [trivChainWitnessPMC.nwrEquiv_iff]
    intro v hv
    have hdet := hc.1.det_evalReachMatrix_ne_zero hv
    have h0 := trivChainWitnessPMC.valueFunction_eq_sum hdet (by decide) (by decide) (i := 0)
    have hsum0 := hv.2 0
    simp only [Fin.sum_univ_four] at h0 hsum0
    rw [show trivChainWitnessPMC.P 0 0 = 0 from rfl,
      show trivChainWitnessPMC.P 0 2 = 0 from rfl,
      show trivChainWitnessPMC.P 0 3 = 0 from rfl] at h0 hsum0
    simp only [evalReal_zero, zero_mul, zero_add, add_zero] at h0 hsum0
    rw [h0, hsum0, one_mul]
  have hne12 : ¬ trivChainWitnessPMC.NWREquiv 1 2 := by
    intro h
    obtain ⟨v₀, hv₀⟩ := triv_exists_isGraphPreserving hc.1 htriv
    have hpos := valueFunction_pos_of_canReach_target hc.1 hv₀ (hc.1.2.2 1 (by decide))
    have hdet := hc.1.det_evalReachMatrix_ne_zero hv₀
    have hv12 := (trivChainWitnessPMC.nwrEquiv_iff 1 2).mp h v₀ hv₀
    rw [show (2 : Fin 4) = trivChainWitnessPMC.sink from rfl,
      trivChainWitnessPMC.valueFunction_sink hdet] at hv12
    linarith
  exact ⟨hc, htriv, heq01, hne12⟩

/-- Non-degenerate joint non-vacuity witness showing `figJustMonoPMC` satisfies all hypotheses of
`thm_quasi_acyclic` (simple, well-formed, acyclic `det = 1`, `n = 6 ≥ 2`, `m = 2 ≥ 1`). -/
theorem figJustMonoPMC_quasi_witness :
    figJustMonoPMC.IsSimple ∧ figJustMonoPMC.IsWellFormed ∧ figJustMonoPMC.valueDen = 1 := by
  refine ⟨figJustMonoPMC_isSimple, figJustMonoPMC_isWellFormed, ?_⟩
  rw [figJustMonoPMC.valueDen_eq_det]
  have hupper : (figJustMonoPMC.reachMatrix).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [ParametricMC.reachMatrix_apply, figJustMonoPMC, ParametricMC.sink_eq,
        ParametricMC.target_eq]
  rw [Matrix.det_of_isUpperTriangular hupper]
  simp [Fin.prod_univ_six, ParametricMC.reachMatrix_apply, figJustMonoPMC, ParametricMC.sink_eq,
    ParametricMC.target_eq]

end Papers.arxiv_2504_17020
