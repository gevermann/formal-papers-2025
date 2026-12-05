module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Czégel, Boglárka G. -Tóth, "A
   Quantum Constraint Generation Framework for Binary Linear Programs", arXiv:2503.21222,
   https://arxiv.org/abs/2503.21222, DOI: https://doi.org/10.1140/epjqt/s40507-025-00364-z.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21222.QuboIsing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Big-`M` Penalty Separation Bounds (Appendix B)

This module formalizes Appendix B (`\label{app:M}`, `main.tex:519-567`) of Czégel and G.-Tóth
(`arXiv:2503.21222`):

* the strict separation condition `cᵀ x < cᵀ x' + M (A x' - b)ᵀ (A x' - b)` (`main.tex:525-540`)
  and exact equivalence of `(BLP)` optimal solutions with global minimizers of `toQUBO M` and
  ground states of `toRPH M Finset.univ`;
* the binary numerator bound `cᵀ (x - x') ≤ ∑_i |c_i|` (`main.tex:559`);
* the denominator lower bound `κ = δ²` for `δℤ`-valued entries, specializing to `κ = 1` for
  integer-valued `A, b` (`main.tex:551-554`);
* the combined bound `M = (1 / κ) ∑_i |c_i| ≥ max_{x, x'} cᵀ(x - x') / (A x' - b)ᵀ(A x' - b)`
  (`main.tex:565`) and strict separation for any `M > (1 / κ) ∑_i |c_i|`;
* concrete counterexamples and sharp repairs for the two boundary discrepancies in Appendix B:
  (1) `\eqref{eq:app_M}` (`main.tex:546`) fails when `max_{x, x'} cᵀ (x - x') < 0` and holds
  whenever `max_{x, x'} cᵀ (x - x') ≥ 0`; (2) equality `M = (1 / κ) ∑_i |c_i|` (`main.tex:565`)
  can tie an infeasible solution with a feasible optimum, whereas strict `>` guarantees
  strict separation (`main.tex:525`).
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

namespace BLP

variable {m n : ℕ}

/-- Big-`M` strict separation condition: every feasible solution strictly beats every infeasible
assignment in the penalized QUBO (`main.tex:525`). -/
def Separates (P : BLP m n) (M : ℝ) : Prop :=
  ∀ x : Fin n → Bool, P.IsFeasible x →
    ∀ x' : Fin n → Bool, ¬ P.IsFeasible x' →
      P.objective x < P.objective x' + M * P.penaltySq x'

/-- Characterization of `Separates` (`main.tex:525`). -/
theorem separates_iff (P : BLP m n) (M : ℝ) :
    P.Separates M ↔
      ∀ x : Fin n → Bool, P.IsFeasible x →
        ∀ x' : Fin n → Bool, ¬ P.IsFeasible x' →
          P.objective x < P.objective x' + M * P.penaltySq x' := by
  rfl

/-- Ratio characterization `cᵀ (x - x') / (A x' - b)ᵀ (A x' - b) < M` (`main.tex:531`). -/
theorem separates_iff_div_lt (P : BLP m n) (M : ℝ) :
    P.Separates M ↔
      ∀ x : Fin n → Bool, P.IsFeasible x →
        ∀ x' : Fin n → Bool, ¬ P.IsFeasible x' →
          (P.objective x - P.objective x') / P.penaltySq x' < M := by
  constructor
  · intro h x hx x' hx'
    have hpos := P.penaltySq_pos_of_not_feasible hx'
    rw [div_lt_iff₀ hpos]
    linarith [h x hx x' hx']
  · intro h x hx x' hx'
    have hpos := P.penaltySq_pos_of_not_feasible hx'
    have h' := h x hx x' hx'
    rw [div_lt_iff₀ hpos] at h'
    linarith

/-- Maximum separation ratio `max_{x, x'} cᵀ(x - x') / (A x' - b)ᵀ(A x' - b)`
(`main.tex:539`). -/
noncomputable def maxSeparationRatio (P : BLP m n)
    (hf : P.feasibleSet.Nonempty) (hi : P.infeasibleSet.Nonempty) : ℝ :=
  (P.feasibleSet ×ˢ P.infeasibleSet).sup' (hf.product hi)
    fun p ↦ (P.objective p.1 - P.objective p.2) / P.penaltySq p.2

/-- Maximum objective difference `max_{x, x'} cᵀ (x - x')` (`main.tex:546`). -/
noncomputable def maxObjectiveDiff (P : BLP m n)
    (hf : P.feasibleSet.Nonempty) (hi : P.infeasibleSet.Nonempty) : ℝ :=
  (P.feasibleSet ×ˢ P.infeasibleSet).sup' (hf.product hi)
    fun p ↦ P.objective p.1 - P.objective p.2

/-- Minimum infeasible squared residual `min_{x'} (A x' - b)ᵀ (A x' - b)` (`main.tex:546`). -/
noncomputable def minPenaltySq (P : BLP m n) (hi : P.infeasibleSet.Nonempty) : ℝ :=
  P.infeasibleSet.inf' hi P.penaltySq

/-- `minPenaltySq` is strictly positive on nonempty infeasible sets (`main.tex:534`). -/
theorem minPenaltySq_pos (P : BLP m n) (hi : P.infeasibleSet.Nonempty) :
    0 < P.minPenaltySq hi := by
  rw [minPenaltySq, Finset.lt_inf'_iff]
  intro x' hx'
  exact P.penaltySq_pos_of_not_feasible (mem_infeasibleSet.mp hx')

/-- `Separates M` holds iff `M` strictly exceeds `maxSeparationRatio` (`main.tex:539`). -/
theorem separates_iff_maxSeparationRatio_lt (P : BLP m n) (M : ℝ)
    (hf : P.feasibleSet.Nonempty) (hi : P.infeasibleSet.Nonempty) :
    P.Separates M ↔ P.maxSeparationRatio hf hi < M := by
  rw [separates_iff_div_lt, maxSeparationRatio, Finset.sup'_lt_iff]
  constructor
  · intro h p hp
    rw [Finset.mem_product, mem_feasibleSet, mem_infeasibleSet] at hp
    exact h p.1 hp.1 p.2 hp.2
  · intro h x hx x' hx'
    exact h (x, x') (Finset.mem_product.mpr ⟨mem_feasibleSet.mpr hx, mem_infeasibleSet.mpr hx'⟩)

/-- Under big-`M` separation on a feasible BLP, global minimizers of `P.toQUBO M` coincide
exactly with optimal solutions of `(BLP)` (`main.tex:122-128`, `main.tex:522-526`). -/
theorem isOptimal_iff_isMinimizer_toQUBO (P : BLP m n) {M : ℝ} (hM : P.Separates M)
    (hf : P.feasibleSet.Nonempty) (x : Fin n → Bool) :
    P.IsOptimal x ↔ (P.toQUBO M).IsMinimizer x := by
  rw [isOptimal_iff, QUBO.isMinimizer_iff]
  constructor
  · rintro ⟨hx, hopt⟩ y
    rw [toQUBO_eval_eq, toQUBO_eval_eq, P.penaltySq_eq_zero_of_feasible hx, mul_zero, add_zero]
    by_cases hy : P.IsFeasible y
    · rw [P.penaltySq_eq_zero_of_feasible hy, mul_zero, add_zero]
      exact hopt y hy
    · exact le_of_lt (hM x hx y hy)
  · intro hmin
    have hx : P.IsFeasible x := by
      by_contra hnx
      obtain ⟨x₀, hx₀⟩ := hf
      have hx₀f : P.IsFeasible x₀ := mem_feasibleSet.mp hx₀
      have hle := hmin x₀
      rw [toQUBO_eval_eq, toQUBO_eval_eq, P.penaltySq_eq_zero_of_feasible hx₀f,
        mul_zero, add_zero] at hle
      linarith [hM x₀ hx₀f x hnx]
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hle := hmin y
    rw [toQUBO_eval_eq, toQUBO_eval_eq, P.penaltySq_eq_zero_of_feasible hx,
      P.penaltySq_eq_zero_of_feasible hy, mul_zero, add_zero, add_zero] at hle
    exact hle

/-- Under big-`M` separation on a feasible BLP, optimal solutions of `(BLP)` coincide with
ground states of the full Ising Hamiltonian `P.toRPH M Finset.univ`. -/
theorem isOptimal_iff_isGroundState_toRPH (P : BLP m n) {M : ℝ} (hM : P.Separates M)
    (hf : P.feasibleSet.Nonempty) (x : Fin n → Bool) :
    P.IsOptimal x ↔ (P.toRPH M Finset.univ).IsGroundState x := by
  rw [P.isOptimal_iff_isMinimizer_toQUBO hM hf x,
    ← P.isMinimizer_rqp_iff_isGroundState_rph M Finset.univ x,
    rqp_eq_relaxed_toQUBO, relaxed_univ]

/-- Numerator bound `cᵀ (x - x') ≤ ∑_i |c_i|` for binary vectors `x, x'` (`main.tex:559`). -/
theorem objective_sub_le_sum_abs (P : BLP m n) (x x' : Fin n → Bool) :
    P.objective x - P.objective x' ≤ ∑ i : Fin n, |P.c i| := by
  rw [objective_eq_sum, objective_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : P.c i * toBinary x i - P.c i * toBinary x' i =
      P.c i * (toBinary x i - toBinary x' i) := by ring
  rw [h1]
  calc
    P.c i * (toBinary x i - toBinary x' i)
        ≤ |P.c i * (toBinary x i - toBinary x' i)| := le_abs_self _
    _ = |P.c i| * |toBinary x i - toBinary x' i| := abs_mul _ _
    _ ≤ |P.c i| * 1 := mul_le_mul_of_nonneg_left (abs_toBinary_sub_le_one x x' i) (abs_nonneg _)
    _ = |P.c i| := mul_one _

/-- Denominator lower bound on a `δ`-grid (`main.tex:551-554`): if every entry of `A` and `b` is
an integer multiple of `δ`, then every infeasible `x'` has squared residual at least `δ²`. -/
theorem penaltySq_ge_sq_of_grid (P : BLP m n) (δ : ℝ)
    (hA : ∀ j i, ∃ k : ℤ, P.A j i = (k : ℝ) * δ)
    (hb : ∀ j, ∃ k : ℤ, P.b j = (k : ℝ) * δ)
    {x' : Fin n → Bool} (hx' : ¬ P.IsFeasible x') :
    δ ^ 2 ≤ P.penaltySq x' := by
  have hne : ∃ j : Fin m, (P.A *ᵥ toBinary x') j ≠ P.b j := by
    by_contra hall
    push Not at hall
    exact hx' ((P.isFeasible_iff_forall x').mpr hall)
  obtain ⟨j₀, hj₀⟩ := hne
  have hrow : ∃ k : ℤ, (P.A *ᵥ toBinary x') j₀ - P.b j₀ = (k : ℝ) * δ := by
    choose kA hkA using hA j₀
    choose kb hkb using hb j₀
    refine ⟨(∑ i : Fin n, if x' i then kA i else 0) - kb, ?_⟩
    rw [Matrix.mulVec, dotProduct, hkb]
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hx : x' i <;> simp [hx, hkA i]
  obtain ⟨k, hk⟩ := hrow
  have hk0 : k ≠ 0 := by
    intro h0
    apply hj₀
    have : (P.A *ᵥ toBinary x') j₀ - P.b j₀ = 0 := by rw [hk, h0]; simp
    linarith
  have habsk : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast h1
  have hterm : δ ^ 2 ≤ ((P.A *ᵥ toBinary x') j₀ - P.b j₀) ^ 2 := by
    rw [hk, mul_pow]
    have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ |(k : ℝ)| ^ 2 := pow_le_pow_left₀ (by norm_num) habsk 2
      simpa [sq_abs] using this
    nlinarith [sq_nonneg δ]
  rw [penaltySq_eq_sum_sq]
  exact le_trans hterm
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((P.A *ᵥ toBinary x') j - P.b j))
      (Finset.mem_univ j₀))

/-- Integer-entry denominator lower bound `κ = 1` (`main.tex:554`): if `A` and `b` are
integer-valued, then every infeasible `x'` satisfies `(A x' - b)ᵀ (A x' - b) ≥ 1`. -/
theorem penaltySq_ge_one_of_int (P : BLP m n)
    (hA : ∀ j i, ∃ k : ℤ, P.A j i = (k : ℝ))
    (hb : ∀ j, ∃ k : ℤ, P.b j = (k : ℝ))
    {x' : Fin n → Bool} (hx' : ¬ P.IsFeasible x') :
    1 ≤ P.penaltySq x' := by
  have h := P.penaltySq_ge_sq_of_grid 1
    (fun j i ↦ (hA j i).imp fun k hk ↦ by simpa using hk)
    (fun j ↦ (hb j).imp fun k hk ↦ by simpa using hk) hx'
  simpa using h

/-- Combined big-`M` upper bound `max_{x, x'} cᵀ(x - x') / (A x' - b)ᵀ(A x' - b) ≤ (1 / κ) ∑ |c_i|`
(`main.tex:565`). -/
theorem maxSeparationRatio_le_inv_kappa_mul_sum_abs (P : BLP m n) {κ : ℝ} (hκ : 0 < κ)
    (hκ_le : ∀ x' : Fin n → Bool, ¬ P.IsFeasible x' → κ ≤ P.penaltySq x')
    (hf : P.feasibleSet.Nonempty) (hi : P.infeasibleSet.Nonempty) :
    P.maxSeparationRatio hf hi ≤ (1 / κ) * ∑ i : Fin n, |P.c i| := by
  rw [maxSeparationRatio, Finset.sup'_le_iff]
  intro p hp
  rw [Finset.mem_product, mem_feasibleSet, mem_infeasibleSet] at hp
  have hden : κ ≤ P.penaltySq p.2 := hκ_le p.2 hp.2
  have hpos : 0 < P.penaltySq p.2 := lt_of_lt_of_le hκ hden
  have hnum : P.objective p.1 - P.objective p.2 ≤ ∑ i : Fin n, |P.c i| :=
    P.objective_sub_le_sum_abs p.1 p.2
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |P.c i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  calc
    (P.objective p.1 - P.objective p.2) / P.penaltySq p.2
        ≤ (∑ i : Fin n, |P.c i|) / P.penaltySq p.2 :=
          div_le_div_of_nonneg_right hnum (le_of_lt hpos)
    _ ≤ (∑ i : Fin n, |P.c i|) / κ :=
          div_le_div_of_nonneg_left hsum_nonneg hκ hden
    _ = (1 / κ) * ∑ i : Fin n, |P.c i| := by ring

/-- Strict separation holds for every `M > (1 / κ) ∑_i |c_i|` (sharp repair of `main.tex:565`
for the strict inequality `main.tex:525`). -/
theorem separates_of_gt_inv_kappa_mul_sum_abs (P : BLP m n) {κ M : ℝ} (hκ : 0 < κ)
    (hκ_le : ∀ x' : Fin n → Bool, ¬ P.IsFeasible x' → κ ≤ P.penaltySq x')
    (hM : (1 / κ) * ∑ i : Fin n, |P.c i| < M) :
    P.Separates M := by
  rw [separates_iff_div_lt]
  intro x _ x' hx'
  have hden : κ ≤ P.penaltySq x' := hκ_le x' hx'
  have hpos : 0 < P.penaltySq x' := lt_of_lt_of_le hκ hden
  have hnum : P.objective x - P.objective x' ≤ ∑ i : Fin n, |P.c i| :=
    P.objective_sub_le_sum_abs x x'
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |P.c i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hle : (P.objective x - P.objective x') / P.penaltySq x' ≤
      (1 / κ) * ∑ i : Fin n, |P.c i| := by
    calc
      (P.objective x - P.objective x') / P.penaltySq x'
          ≤ (∑ i : Fin n, |P.c i|) / P.penaltySq x' :=
            div_le_div_of_nonneg_right hnum (le_of_lt hpos)
      _ ≤ (∑ i : Fin n, |P.c i|) / κ :=
            div_le_div_of_nonneg_left hsum_nonneg hκ hden
      _ = (1 / κ) * ∑ i : Fin n, |P.c i| := by ring
  exact lt_of_le_of_lt hle hM

/-- Sharp repair of `\eqref{eq:app_M}` (`main.tex:546`): the quotient bound
`max_{x, x'} (cᵀ(x - x') / (A x' - b)ᵀ(A x' - b)) ≤ max_{x, x'} cᵀ(x - x') / min_{x'} ...`
holds whenever `max_{x, x'} cᵀ(x - x') ≥ 0`. -/
theorem maxSeparationRatio_le_div_of_nonneg (P : BLP m n)
    (hf : P.feasibleSet.Nonempty) (hi : P.infeasibleSet.Nonempty)
    (hnonneg : 0 ≤ P.maxObjectiveDiff hf hi) :
    P.maxSeparationRatio hf hi ≤ P.maxObjectiveDiff hf hi / P.minPenaltySq hi := by
  rw [maxSeparationRatio, Finset.sup'_le_iff]
  intro p hp
  have hnum : P.objective p.1 - P.objective p.2 ≤ P.maxObjectiveDiff hf hi :=
    Finset.le_sup' (f := fun q : (Fin n → Bool) × (Fin n → Bool) ↦
      P.objective q.1 - P.objective q.2) hp
  have hp2 : p.2 ∈ P.infeasibleSet := (Finset.mem_product.mp hp).2
  have hden : P.minPenaltySq hi ≤ P.penaltySq p.2 := Finset.inf'_le P.penaltySq hp2
  have hmin_pos : 0 < P.minPenaltySq hi := P.minPenaltySq_pos hi
  have hpos : 0 < P.penaltySq p.2 := lt_of_lt_of_le hmin_pos hden
  calc
    (P.objective p.1 - P.objective p.2) / P.penaltySq p.2
        ≤ P.maxObjectiveDiff hf hi / P.penaltySq p.2 :=
          div_le_div_of_nonneg_right hnum (le_of_lt hpos)
    _ ≤ P.maxObjectiveDiff hf hi / P.minPenaltySq hi :=
          div_le_div_of_nonneg_left hnonneg hmin_pos hden

end BLP

/-- **Appendix B `\eqref{eq:app_M}` counterexample** (`main.tex:546`): for `n = 2, m = 1`,
`c = (1, 1)`, `A = [[1, 2]]`, `b = [0]`, we have `max_{x, x'} cᵀ(x - x') = -1 < 0`,
`min_{x'} (A x' - b)ᵀ(A x' - b) = 1`, and `max_{x, x'} ratio = -2 / 9`, so
`max cᵀ(x - x') / min (A x' - b)ᵀ(A x' - b) = -1 < -2 / 9 = max ratio`. -/
theorem eq_app_M_counterexample :
    ∃ (P : BLP 1 2) (hf : P.feasibleSet.Nonempty) (hi : P.infeasibleSet.Nonempty),
      P.maxObjectiveDiff hf hi = -1 ∧
      P.minPenaltySq hi = 1 ∧
      P.maxSeparationRatio hf hi = -(2 / 9 : ℝ) ∧
      P.maxObjectiveDiff hf hi / P.minPenaltySq hi < P.maxSeparationRatio hf hi := by
  let P : BLP 1 2 :=
    ⟨![1, 1], Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 2, fun _ ↦ 0⟩
  let x00 : Fin 2 → Bool := ![false, false]
  let x10 : Fin 2 → Bool := ![true, false]
  let x11 : Fin 2 → Bool := ![true, true]
  have hAx (x : Fin 2 → Bool) :
      (P.A *ᵥ toBinary x) 0 = toBinary x 0 + 2 * toBinary x 1 := by
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hobj (x : Fin 2 → Bool) : P.objective x = toBinary x 0 + toBinary x 1 := by
    simp [P, BLP.objective_eq_sum, Fin.sum_univ_two]
  have hpen (x : Fin 2 → Bool) :
      P.penaltySq x = (toBinary x 0 + 2 * toBinary x 1) ^ 2 := by
    rw [BLP.penaltySq_eq_sum_sq, Fin.sum_univ_one, hAx]
    simp [P]
  have hfeas_iff (x : Fin 2 → Bool) : P.IsFeasible x ↔ x = x00 := by
    rw [BLP.isFeasible_iff_forall, Fin.forall_fin_one, hAx]
    change toBinary x 0 + 2 * toBinary x 1 = 0 ↔ x = x00
    constructor
    · intro h
      funext i
      fin_cases i
      · cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1, x00] at h ⊢
        linarith
      · cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1, x00] at h ⊢
        linarith
    · rintro rfl
      simp [x00, toBinary_apply]
  have hf : P.feasibleSet.Nonempty := ⟨x00, BLP.mem_feasibleSet.mpr ((hfeas_iff x00).mpr rfl)⟩
  have hx10_inf : ¬ P.IsFeasible x10 := by
    rw [hfeas_iff]
    intro h
    have := congrFun h 0
    simp [x10, x00] at this
  have hx11_inf : ¬ P.IsFeasible x11 := by
    rw [hfeas_iff]
    intro h
    have := congrFun h 0
    simp [x11, x00] at this
  have hi : P.infeasibleSet.Nonempty := ⟨x10, BLP.mem_infeasibleSet.mpr hx10_inf⟩
  have hmaxDiff : P.maxObjectiveDiff hf hi = -1 := by
    apply le_antisymm
    · rw [BLP.maxObjectiveDiff, Finset.sup'_le_iff]
      rintro ⟨x, x'⟩ hp
      rw [Finset.mem_product, BLP.mem_feasibleSet, BLP.mem_infeasibleSet, hfeas_iff,
        hfeas_iff] at hp
      rcases hp with ⟨rfl, hne⟩
      rw [hobj, hobj]
      cases h0 : x' 0 <;> cases h1 : x' 1
      · exfalso
        apply hne
        funext i
        fin_cases i <;> simp [h0, h1, x00]
      · simp [x00, h0, h1, toBinary_apply]
      · simp [x00, h0, h1, toBinary_apply]
      · simp [x00, h0, h1, toBinary_apply]
    · have hmem : (x00, x10) ∈ P.feasibleSet ×ˢ P.infeasibleSet :=
        Finset.mem_product.mpr ⟨BLP.mem_feasibleSet.mpr ((hfeas_iff x00).mpr rfl),
          BLP.mem_infeasibleSet.mpr hx10_inf⟩
      have hle : P.objective x00 - P.objective x10 ≤ P.maxObjectiveDiff hf hi :=
        Finset.le_sup' (f := fun q : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
          P.objective q.1 - P.objective q.2) hmem
      have hval : P.objective x00 - P.objective x10 = -1 := by
        rw [hobj, hobj]; simp [x00, x10, toBinary_apply]
      linarith
  have hminPen : P.minPenaltySq hi = 1 := by
    apply le_antisymm
    · have hle : P.minPenaltySq hi ≤ P.penaltySq x10 :=
        Finset.inf'_le P.penaltySq (BLP.mem_infeasibleSet.mpr hx10_inf)
      have hval : P.penaltySq x10 = 1 := by rw [hpen]; simp [x10, toBinary_apply]
      linarith
    · rw [BLP.minPenaltySq, Finset.le_inf'_iff]
      intro x hx
      rw [BLP.mem_infeasibleSet, hfeas_iff] at hx
      rw [hpen]
      cases h0 : x 0 <;> cases h1 : x 1
      · exfalso
        apply hx
        funext i
        fin_cases i <;> simp [h0, h1, x00]
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]; norm_num
  have hmaxRatio : P.maxSeparationRatio hf hi = -(2 / 9 : ℝ) := by
    apply le_antisymm
    · rw [BLP.maxSeparationRatio, Finset.sup'_le_iff]
      rintro ⟨x, x'⟩ hp
      rw [Finset.mem_product, BLP.mem_feasibleSet, BLP.mem_infeasibleSet, hfeas_iff,
        hfeas_iff] at hp
      rcases hp with ⟨rfl, hne⟩
      rw [hobj, hobj, hpen]
      cases h0 : x' 0 <;> cases h1 : x' 1
      · exfalso
        apply hne
        funext i
        fin_cases i <;> simp [h0, h1, x00]
      · simp [x00, h0, h1, toBinary_apply]; norm_num
      · simp [x00, h0, h1, toBinary_apply]; norm_num
      · simp [x00, h0, h1, toBinary_apply]; norm_num
    · have hmem : (x00, x11) ∈ P.feasibleSet ×ˢ P.infeasibleSet :=
        Finset.mem_product.mpr ⟨BLP.mem_feasibleSet.mpr ((hfeas_iff x00).mpr rfl),
          BLP.mem_infeasibleSet.mpr hx11_inf⟩
      have hle : (P.objective x00 - P.objective x11) / P.penaltySq x11 ≤
          P.maxSeparationRatio hf hi :=
        Finset.le_sup' (f := fun q : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
          (P.objective q.1 - P.objective q.2) / P.penaltySq q.2) hmem
      have hval : (P.objective x00 - P.objective x11) / P.penaltySq x11 = -(2 / 9 : ℝ) := by
        rw [hobj, hobj, hpen]; simp [x00, x11, toBinary_apply]; norm_num
      linarith
  refine ⟨P, hf, hi, hmaxDiff, hminPen, hmaxRatio, ?_⟩
  rw [hmaxDiff, hminPen, hmaxRatio]
  norm_num

/-- **Appendix B strict-separation boundary counterexample** (`main.tex:525` vs `main.tex:565`):
for the integer BLP `min {x₁ | x₁ = 1, x₁ ∈ {0, 1}}` with `κ = 1`, setting
`M = (1 / κ) ∑_i |c_i| = 1` violates strict separation (`main.tex:525`), because the infeasible
assignment `x' = (0)` ties the feasible optimum `x = (1)` at QUBO objective value `1`. -/
theorem bigM_equality_not_strict_counterexample :
    ∃ (P : BLP 1 1) (x x' : Fin 1 → Bool),
      (∀ j i, ∃ k : ℤ, P.A j i = (k : ℝ)) ∧
      (∀ j, ∃ k : ℤ, P.b j = (k : ℝ)) ∧
      P.IsFeasible x ∧
      ¬ P.IsFeasible x' ∧
      (1 / 1 : ℝ) * (∑ i : Fin 1, |P.c i|) = 1 ∧
      ¬ P.Separates 1 ∧
      (P.toQUBO 1).eval x' = (P.toQUBO 1).eval x := by
  let P : BLP 1 1 := ⟨fun _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
  let x : Fin 1 → Bool := fun _ ↦ true
  let x' : Fin 1 → Bool := fun _ ↦ false
  have hfeas : P.IsFeasible x := by
    rw [BLP.isFeasible_iff]
    funext j
    fin_cases j
    simp [P, x, Matrix.mulVec, dotProduct]
  have hinfeas : ¬ P.IsFeasible x' := by
    rw [BLP.isFeasible_iff_forall]
    intro h
    have h0 := h 0
    simp [P, x', Matrix.mulVec, dotProduct] at h0
  have hobj_x : P.objective x = 1 := by simp [P, x, BLP.objective_eq_sum]
  have hobj_x' : P.objective x' = 0 := by simp [P, x', BLP.objective_eq_sum]
  have hpen_x' : P.penaltySq x' = 1 := by
    rw [BLP.penaltySq_eq_sum_sq]
    simp [P, x', Matrix.mulVec, dotProduct]
  refine ⟨P, x, x', fun _ _ ↦ ⟨1, by simp [P]⟩, fun _ ↦ ⟨1, by simp [P]⟩,
    hfeas, hinfeas, ?_, ?_, ?_⟩
  · simp [P]
  · intro hsep
    have hlt := hsep x hfeas x' hinfeas
    linarith
  · rw [P.toQUBO_eval_eq 1 x', P.toQUBO_eval_eq 1 x, P.penaltySq_eq_zero_of_feasible hfeas,
      hobj_x, hobj_x', hpen_x']
    ring

end Papers.arxiv_2503_21222
