module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Gioni Mexi, Ksenia Bestuzheva,
   "Sparsity-driven Aggregation of Mixed Integer Programs", arXiv:2502.01192,
   https://arxiv.org/abs/2502.01192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01192.Algorithm

/-!
# Sparsity-driven Aggregation of Mixed Integer Programs: Source Discrepancies and Repaired Bridges

This module formalizes compiling counterexamples and repaired formulations for the statement
discrepancies observed in `lipics-v2021-sample-article.tex`
(`arXiv:2502.01192`), under standard Lean axioms:

1. **Complemented mixed-integer knapsack set omits complemented upper bounds**
   (`\eqref{eq.mks2}` and line 373, lines 358–374 of `lipics-v2021-sample-article.tex`):
   the complemented single-row relaxation $X'$ omits the upper-bound constraints $z_j \le u_j$ for
   $j \in U$, yet line 373 states that the c-MIR inequality `\eqref{ineq.cmir}` is valid for $X'$.
   `erratum_complKnapsack_omits_upperBound` gives a `Fin 1` counterexample in $X'$ violating
   `\eqref{ineq.cmir}`, and `erratum_complKnapsack_repaired` restores validity under the omitted
   hypothesis `∀ j ∈ U, z j ≤ u j`.
2. **Mixed knapsack set omits integrality of upper bounds**
   (`\eqref{eq.mks}`, `\eqref{eq.mks2}`, `\eqref{ineq.cmir}`, and line 373, lines 351–374 of
   `lipics-v2021-sample-article.tex`):
   $u_j$ is not assumed integral in `\eqref{eq.mks}`, so complementing $u_j - z_j$ in
   `\eqref{eq.mks2}` and `\eqref{ineq.cmir}` can produce non-integral complemented terms even for
   $(s, z) \in X$. `erratum_mixedKnapsack_nonintegral_upperBound` gives a `Fin 1` counterexample
   in $X \cap X'$ satisfying $z_j \le u_j$ that violates unfloored `\eqref{ineq.cmir}`, and
   `erratum_mixedKnapsack_floor_repaired` gives the repaired floored c-MIR inequality using
   $\lfloor u_j \rfloor$.
3. **Iterative reweighting assigns weight zero to zero entries**
   (`\eqref{lp.iter}` and `\eqref{eq.reweight}`, lines 607–623 and `\Cref{algo.lp}` line 644 of
   `lipics-v2021-sample-article.tex`):
   beyond writing $w_i$ and $\lambda_i$ instead of the bad-variable weights $w_j$ and absolute
   surrogate coefficients $|a_j|$, `\eqref{eq.reweight}` sets the updated weight to $0$ at zero
   entries rather than $w_j / (\varepsilon + |a_j|)$ as in Candès–Wakin–Boyd reweighted $\ell_1$
   minimization. On the valid MILP `reweightExA` (whose Stage 1 minimizer `lam₀ = ![1, 1]` has
   full active support `activeRows lam₀ = {0, 1}`), `erratum_reweight_zero_branch_increases_l0`
   shows that for every `ε > 0`, every Stage 2 minimizer of the `paperZeroReweight`-updated LP
   on `activeRows lam₀` strictly increases $\ell_0$-sparsity from $1$ to $2$ (and initial-weight
   cosparsity from $1$ to $4$), whereas `erratum_reweight_cwb_preserves_l0` shows that
   `cwbVectorReweight` on `activeRows lam₀` uniquely preserves the sparse iterate of
   $\ell_0$-sparsity $1$.

## Main declarations

- `erratum_complKnapsack_omits_upperBound`, `erratum_complKnapsack_repaired`: counterexample and
  repaired validity for complemented knapsack sets without upper bounds on `U`.
- `erratum_mixedKnapsack_nonintegral_upperBound`, `erratum_mixedKnapsack_floor_repaired`:
  counterexample and repaired floored validity for mixed knapsack sets with non-integral `u`.
- `paperZeroReweight`: zero-at-zero reweighting operator with `_def`, `_eq_zero`, `_eq_of_ne_zero`,
  and nonnegativity lemmas.
- `reweightExA`, `reweightEx_assumptions`, `erratum_reweight_zero_branch_increases_l0`,
  `erratum_reweight_cwb_preserves_l0`: valid MILP instance, standing-assumption verification, and
  Stage 2 comparison of `paperZeroReweight` against `cwbVectorReweight` on `activeRows lam₀`.

## Source correspondence

- `lipics-v2021-sample-article.tex`:
  - Section 2 (`\section{Notation and c-MIR cuts}`, lines 351–374): `\eqref{eq.mks}`,
    `\eqref{eq.mks2}`, `\eqref{ineq.cmir}`, and c-MIR validity claim on line 373.
  - Section 5 (`\section{An Optimization-Driven Aggregation Algorithm}`, lines 607–623 and
    line 644): `\eqref{lp.iter}`, `\eqref{eq.reweight}`, and `\Cref{algo.lp}`.

## Formalization Notes

All three statement discrepancies above are formalized with compiling counterexamples and repaired
statements in this module and documented in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_01192

/-! ### Discrepancy 1: Complemented Knapsack Bounds and Non-Integral Upper Bounds -/

section CMIRDiscrepancies

/-- Counterexample showing that validity of the complemented MIR inequality requires the
complemented upper-bound condition `z j ≤ u j` for `j ∈ U`: there exist `a : Fin 1 → ℝ`,
`u : Fin 1 → ℤ`, `b δ : ℝ`, `T U : Finset (Fin 1)`, `s : ℝ`, and `z : Fin 1 → ℤ` satisfying
`0 < δ`, `Disjoint T U`, `T ∪ U = Finset.univ`, `0 ≤ s`, `∀ j, 0 ≤ z j`, and
`(s, z) ∈ Optimization.complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U`, with `0 ∈ U`,
`u 0 = 0`, and `z 0 = 1`, for which the complemented MIR inequality strictly fails. -/
theorem erratum_complKnapsack_omits_upperBound :
    ∃ (a : Fin 1 → ℝ) (u : Fin 1 → ℤ) (b δ : ℝ) (T U : Finset (Fin 1)) (s : ℝ)
      (z : Fin 1 → ℤ),
      0 < δ ∧ Disjoint T U ∧ T ∪ U = Finset.univ ∧
        0 ≤ s ∧ (∀ j, 0 ≤ z j) ∧
        (s, z) ∈ Optimization.complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U ∧
        0 ∈ U ∧ u 0 = 0 ∧ z 0 = 1 ∧
        let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
        let f : ℝ := Int.fract β
        (⌊β⌋ : ℝ) + s / (δ * (1 - f)) <
          ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
            ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) := by
  obtain ⟨hδ, hTU, hcov, hmem, _, hlt⟩ := Optimization.cmir_sharpness_upperBound_fin1
  have hmem' := Optimization.mem_complKnapsackSet_iff.mp hmem
  exact ⟨fun _ ↦ 1 / 2, fun _ ↦ 0, 1 / 2, 1, ∅, Finset.univ, 0, fun _ ↦ 1,
    hδ, hTU, hcov, hmem'.1, hmem'.2.1, hmem, Finset.mem_univ 0, rfl, rfl, hlt⟩

/-- Repaired complemented MIR validity on `Optimization.complKnapsackSet` when the omitted
upper-bound condition `∀ j ∈ U, z j ≤ u j` is restored. -/
theorem erratum_complKnapsack_repaired {q : Type*} (a : q → ℝ) (u : q → ℤ) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (T U : Finset q) {s : ℝ} {z : q → ℤ}
    (hmem : (s, z) ∈ Optimization.complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U)
    (hU : ∀ j ∈ U, z j ≤ u j) :
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) :=
  cmir_valid_complKnapsack a u b hδ T U hmem hU

/-- Counterexample showing that without integrality of `u`, the unfloored complemented MIR
inequality fails even on `Optimization.mixedKnapsackSet`: there exist `a u : Fin 1 → ℝ`,
`b δ : ℝ`, `T U : Finset (Fin 1)`, `s : ℝ`, and `z : Fin 1 → ℤ` satisfying `0 < δ`,
`Disjoint T U`, `T ∪ U = Finset.univ`, `(s, z) ∈ Optimization.mixedKnapsackSet a u b`,
`(s, z) ∈ Optimization.complKnapsackSet a u b δ T U`, and `∀ j ∈ U, (z j : ℝ) ≤ u j`,
while the unfloored complemented MIR inequality strictly fails. -/
theorem erratum_mixedKnapsack_nonintegral_upperBound :
    ∃ (a u : Fin 1 → ℝ) (b δ : ℝ) (T U : Finset (Fin 1)) (s : ℝ) (z : Fin 1 → ℤ),
      0 < δ ∧ Disjoint T U ∧ T ∪ U = Finset.univ ∧
        (s, z) ∈ Optimization.mixedKnapsackSet a u b ∧
        (s, z) ∈ Optimization.complKnapsackSet a u b δ T U ∧
        (∀ j ∈ U, (z j : ℝ) ≤ u j) ∧
        let β : ℝ := (b - ∑ j ∈ U, a j * u j) / δ
        let f : ℝ := Int.fract β
        (⌊β⌋ : ℝ) + s / (δ * (1 - f)) <
          ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
            ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * (u j - (z j : ℝ)) := by
  obtain ⟨hδ, hTU, hcov, hmix, hcompl, hU, hlt⟩ :=
    Optimization.cmir_sharpness_nonintegral_upperBound_fin1
  exact ⟨fun _ ↦ 1, fun _ ↦ 1 / 2, 0, 1, ∅, Finset.univ, 0, fun _ ↦ 0,
    hδ, hTU, hcov, hmix, hcompl, hU, hlt⟩

/-- Repaired complemented MIR validity on `Optimization.mixedKnapsackSet` for real upper bounds
`u : q → ℝ`, complementing each variable in `U` with the floored integer upper bound
`⌊u j⌋`. -/
theorem erratum_mixedKnapsack_floor_repaired {q : Type*} [Fintype q] [DecidableEq q]
    (a u : q → ℝ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ)
    {s : ℝ} {z : q → ℤ} (hmem : (s, z) ∈ Optimization.mixedKnapsackSet a u b) :
    let uInt : q → ℤ := fun j ↦ ⌊u j⌋
    let β : ℝ := (b - ∑ j ∈ U, a j * (uInt j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, Optimization.mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, Optimization.mirFun f (-a j / δ) * ((uInt j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) :=
  cmir_valid_mixedKnapsack_floor a u b hδ hTU hcov hmem

end CMIRDiscrepancies

/-! ### Discrepancy 2: Iterative Reweighting Update -/

section IterativeReweightingDiscrepancy

/-- Zero-at-zero reweighting rule returning `0` when `a j = 0` and `w j / (ε + |a j|)` when
`a j ≠ 0`. -/
noncomputable def paperZeroReweight {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) (j : α) : ℝ :=
  if a j = 0 then 0 else w j / (ε + |a j|)

/-- Definitional equality for `paperZeroReweight`. -/
lemma paperZeroReweight_def {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) :
    paperZeroReweight w ε a = fun j ↦ if a j = 0 then 0 else w j / (ε + |a j|) :=
  rfl

/-- Evaluation of `paperZeroReweight` at a zero entry `a j = 0`. -/
@[simp, grind =]
lemma paperZeroReweight_eq_zero {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) {j : α}
    (h : a j = 0) :
    paperZeroReweight w ε a j = 0 := by
  simp [paperZeroReweight_def, h]

/-- Evaluation of `paperZeroReweight` at a nonzero entry `a j ≠ 0`. -/
@[simp, grind =]
lemma paperZeroReweight_eq_of_ne_zero {α : Type*} (w : α → ℝ) (ε : ℝ) (a : α → ℝ) {j : α}
    (h : a j ≠ 0) :
    paperZeroReweight w ε a j = w j / (ε + |a j|) := by
  simp [paperZeroReweight_def, h]

/-- Nonnegativity of `paperZeroReweight` when `0 ≤ w` and `0 ≤ ε`. -/
lemma paperZeroReweight_nonneg {α : Type*} {w : α → ℝ} (hw : 0 ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : α → ℝ) :
    0 ≤ paperZeroReweight w ε a := by
  intro j
  by_cases hj : a j = 0
  · simp [hj]
  · simp only [paperZeroReweight_eq_of_ne_zero w ε a hj]
    exact div_nonneg (hw j) (add_nonneg hε (abs_nonneg _))

/-- Constraint matrix for the $2 \times (3 + 0)$ MILP reweighting example, with continuous rows
`(1, 0, 1)` and `(-1, 1, -1)`. -/
def reweightExA : Matrix (Fin 2) (Fin 3 ⊕ Fin 0) ℝ :=
  Matrix.of fun i col ↦
    match col with
    | .inl j => (![![(1 : ℝ), 0, 1], ![-1, 1, -1]] : Fin 2 → Fin 3 → ℝ) i j
    | .inr k => Fin.elim0 k

/-- Definitional equality for `reweightExA`. -/
lemma reweightExA_def :
    reweightExA =
      Matrix.of fun (i : Fin 2) (col : Fin 3 ⊕ Fin 0) ↦
        match col with
        | .inl j => (![![(1 : ℝ), 0, 1], ![-1, 1, -1]] : Fin 2 → Fin 3 → ℝ) i j
        | .inr k => Fin.elim0 k :=
  rfl

/-- Entry evaluation for `reweightExA` on continuous coordinates. -/
@[simp, grind =]
lemma reweightExA_apply_inl (i : Fin 2) (j : Fin 3) :
    reweightExA i (.inl j) = (![![(1 : ℝ), 0, 1], ![-1, 1, -1]] : Fin 2 → Fin 3 → ℝ) i j :=
  rfl

private lemma reweightExSubA_mulVec (lam : ↥(Finset.univ : Finset (Fin 2)) → ℝ)
    (j : (Finset.univ : Finset (Fin 3))) :
    ((aggrSubmatrix reweightExA Finset.univ Finset.univ)ᵀ *ᵥ lam) j =
      (![lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩,
          lam ⟨1, Finset.mem_univ 1⟩,
          lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩] : Fin 3 → ℝ) j.1 := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∀ f : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
        (∑ i : (Finset.univ : Finset (Fin 2)), f i) =
          f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ := by
    intro f
    have heq : (Finset.univ : Finset (Finset.univ : Finset (Fin 2))) =
        {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by
      decide
    rw [heq, Finset.sum_pair (by decide)]
  rw [hsum]
  simp only [Matrix.transpose_apply, aggrSubmatrix_apply, reweightExA_apply_inl]
  rcases j with ⟨j, hj⟩
  fin_cases j <;> simp [sub_eq_add_neg]

private lemma reweightEx_sum_fin3 (g : ↥(Finset.univ : Finset (Fin 3)) → ℝ) :
    (∑ j : (Finset.univ : Finset (Fin 3)), g j) =
      g ⟨0, Finset.mem_univ 0⟩ + g ⟨1, Finset.mem_univ 1⟩ + g ⟨2, Finset.mem_univ 2⟩ := by
  have heq : (Finset.univ : Finset (Finset.univ : Finset (Fin 3))) =
      {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩, ⟨2, Finset.mem_univ 2⟩} := by
    decide
  rw [heq, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Aggregation-factor verification for `![1, 1]` on `reweightExA`. -/
lemma reweightEx_lam0_aggr :
    LinearProgramming.IsAggrFactor (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2)))
      (fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1) := by
  rw [LinearProgramming.isAggrFactor_iff]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  rcases i with ⟨i, hi⟩
  fin_cases i <;> norm_num

private lemma reweightEx_activeRows_eq :
    activeRows (fun i : ↥(Finset.univ : Finset (Fin 2)) ↦ (![1, 1] : Fin 2 → ℝ) i.1) =
      Finset.univ := by
  ext i
  simp only [mem_activeRows_iff, Finset.mem_univ, exists_true_left, iff_true]
  fin_cases i <;> norm_num

private lemma reweightExSubA_active_mulVec
    (lam : ↥(activeRows (fun i : ↥(Finset.univ : Finset (Fin 2)) ↦
      (![1, 1] : Fin 2 → ℝ) i.1)) → ℝ)
    (j : (Finset.univ : Finset (Fin 3))) :
    let I' := activeRows (fun i : ↥(Finset.univ : Finset (Fin 2)) ↦ (![1, 1] : Fin 2 → ℝ) i.1)
    let h0 : (0 : Fin 2) ∈ I' := by
      dsimp only [I']; rw [reweightEx_activeRows_eq]; exact Finset.mem_univ 0
    let h1 : (1 : Fin 2) ∈ I' := by
      dsimp only [I']; rw [reweightEx_activeRows_eq]; exact Finset.mem_univ 1
    ((aggrSubmatrix reweightExA I' Finset.univ)ᵀ *ᵥ lam) j =
      (![lam ⟨0, h0⟩ - lam ⟨1, h1⟩,
          lam ⟨1, h1⟩,
          lam ⟨0, h0⟩ - lam ⟨1, h1⟩] : Fin 3 → ℝ) j.1 := by
  intro I' h0 h1
  rw [Matrix.mulVec, dotProduct]
  have huniv : (Finset.univ : Finset ↥I') = {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext ⟨i, hi⟩
    fin_cases i <;> simp
  have hne : (⟨0, h0⟩ : ↥I') ≠ ⟨1, h1⟩ := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  rw [huniv, Finset.sum_pair hne]
  simp only [Matrix.transpose_apply, aggrSubmatrix_apply, reweightExA_apply_inl]
  rcases j with ⟨j, hj⟩
  fin_cases j <;> simp [sub_eq_add_neg]

private lemma reweightEx_a0_apply (j : (Finset.univ : Finset (Fin 3))) :
    ((aggrSubmatrix reweightExA Finset.univ Finset.univ)ᵀ *ᵥ
        (fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1)) j =
      (![0, 1, 0] : Fin 3 → ℝ) j.1 := by
  rw [reweightExSubA_mulVec]
  rcases j with ⟨j, hj⟩
  fin_cases j <;> norm_num

private lemma reweightEx_a0_l0 :
    LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ))
        ((aggrSubmatrix reweightExA Finset.univ Finset.univ)ᵀ *ᵥ
          (fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1)) = 1 := by
  classical
  rw [LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
  simp only [reweightEx_a0_apply]
  norm_num

/-- `cwbReweight` applied to the full surrogate row of `reweightExA` at `lam₀` agrees with
`cwbVectorReweight` applied to the aggregated continuous vector `a₀`. -/
lemma reweightEx_cwbReweight_eq_cwbVectorReweight (w : Fin 3 → ℝ) (ε : ℝ) :
    let subA := aggrSubmatrix reweightExA Finset.univ Finset.univ
    let lam₀ : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1
    let aFull := LinearProgramming.surrogateRow (reweightExA.submatrix Subtype.val id) lam₀
    ∀ j : (Finset.univ : Finset (Fin 3)),
      cwbReweight w ε aFull j.1 =
        cwbVectorReweight (fun j' : (Finset.univ : Finset (Fin 3)) ↦ w j'.1) ε
          (subAᵀ *ᵥ lam₀) j := by
  intro subA lam₀ aFull j
  rw [cwbReweight_apply, cwbVectorReweight_apply]
  have hrow : aFull (.inl j.1) = (subAᵀ *ᵥ lam₀) j := by
    dsimp only [aFull, subA]
    rw [LinearProgramming.surrogateRow_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, aggrSubmatrix_apply]
  rw [hrow]

/-- Verification of all standing MILP assumptions on `reweightExA`: `0` is LP-feasible and lies in
`boundRegion`, all three continuous variables lie in `badVars` with positive `boundWeights`
`![2, 1, 2]`, both rows lie in `usefulRows`, `slackPenalties` vanish, and `lam₀ = ![1, 1]` is an
aggregation factor for row `0` with full active support `activeRows lam₀ = Finset.univ` that
uniquely minimizes `lassoProb` and yields `a₀ = ![0, 1, 0]` of $\ell_0$-sparsity `1`. -/
theorem reweightEx_assumptions :
    let b : Fin 2 → ℝ := ![0, 0]
    let xTilde : Fin 3 ⊕ Fin 0 → ℝ := 0
    let u : Fin 3 ⊕ Fin 0 → ℝ := Sum.elim ![2, 1, 2] Fin.elim0
    let J : Fin 3 → Finset (Fin 0) := fun _ ↦ ∅
    let uImp : Fin 3 → Fin 0 → ℝ := 0
    let dImp : Fin 3 → Fin 0 → ℝ := 0
    let badJ := badVars u J uImp dImp xTilde
    let I := usefulRows reweightExA badJ
    let i₀ : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
    let subA := aggrSubmatrix reweightExA Finset.univ Finset.univ
    let lam₀ : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1
    let wInit : ↥(Finset.univ : Finset (Fin 3)) → ℝ :=
      fun j ↦ boundWeights u J uImp dImp xTilde j.1
    let a₀ : ↥(Finset.univ : Finset (Fin 3)) → ℝ := subAᵀ *ᵥ lam₀
    reweightExA *ᵥ xTilde ≤ b ∧
      xTilde ∈ boundRegion u J uImp dImp ∧
      badJ = Finset.univ ∧
      (∀ j : Fin 3, boundWeights u J uImp dImp xTilde j = (![2, 1, 2] : Fin 3 → ℝ) j) ∧
      (∀ j : Fin 3, 0 < boundWeights u J uImp dImp xTilde j) ∧
      I = Finset.univ ∧
      slackPenalties reweightExA b xTilde = 0 ∧
      LinearProgramming.IsAggrFactor i₀ lam₀ ∧
      activeRows lam₀ = Finset.univ ∧
      (∀ j : (Finset.univ : Finset (Fin 3)), a₀ j = (![0, 1, 0] : Fin 3 → ℝ) j.1) ∧
      LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) a₀ = 1 ∧
      LinearProgramming.cosparsityObj subA wInit lam₀ = 1 ∧
      IsLeast (lassoProb reweightExA b Finset.univ Finset.univ u J uImp dImp xTilde i₀) 1 ∧
      (∀ lam : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
        LinearProgramming.IsAggrFactor i₀ lam →
        LinearProgramming.lassoAggrObj subA wInit
          (fun i : (Finset.univ : Finset (Fin 2)) ↦ slackPenalties reweightExA b xTilde i.1) lam ≤
          1 →
        lam = lam₀) := by
  dsimp only
  have hfeas : reweightExA *ᵥ (0 : Fin 3 ⊕ Fin 0 → ℝ) ≤ ![0, 0] := by
    intro i
    rw [Matrix.mulVec_zero]
    fin_cases i <;> norm_num
  have hbnd :
      (0 : Fin 3 ⊕ Fin 0 → ℝ) ∈ boundRegion (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0 := by
    rw [mem_boundRegion_iff]
    refine ⟨fun k ↦ ?_, fun _ _ hj ↦ False.elim (Finset.notMem_empty _ hj)⟩
    rcases k with j | k
    · fin_cases j <;> norm_num
    · exact Fin.elim0 k
  have hbw : ∀ j : Fin 3,
      boundWeights (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0 (0 : Fin 3 ⊕ Fin 0 → ℝ) j =
        (![2, 1, 2] : Fin 3 → ℝ) j := by
    intro j
    rw [boundWeights_apply, boundDist_eq_empty _ (fun _ ↦ ∅) _ _ _ rfl]
    fin_cases j <;> norm_num
  have hbw_pos : ∀ j : Fin 3,
      0 < boundWeights (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0
        (0 : Fin 3 ⊕ Fin 0 → ℝ) j := by
    intro j
    rw [hbw j]
    fin_cases j <;> norm_num
  have hbad :
      badVars (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0 (0 : Fin 3 ⊕ Fin 0 → ℝ) =
        Finset.univ := by
    ext j
    simp only [mem_badVars_iff, Finset.mem_univ, iff_true]
    rw [boundDist_eq_empty _ (fun _ ↦ ∅) _ _ _ rfl]
    fin_cases j <;> norm_num
  have huseful :
      usefulRows reweightExA
          (badVars (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0 (0 : Fin 3 ⊕ Fin 0 → ℝ)) =
        Finset.univ := by
    rw [hbad]
    ext i
    simp only [mem_usefulRows_iff, Finset.mem_univ, true_and, iff_true]
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  have hslack : slackPenalties reweightExA ![0, 0] (0 : Fin 3 ⊕ Fin 0 → ℝ) = 0 := by
    ext i
    rw [slackPenalties_apply, Matrix.mulVec_zero]
    fin_cases i <;> simp
  have hcosp :
      LinearProgramming.cosparsityObj (aggrSubmatrix reweightExA Finset.univ Finset.univ)
          (fun j ↦ boundWeights (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0
            (0 : Fin 3 ⊕ Fin 0 → ℝ) j.1)
          (fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1) = 1 := by
    classical
    rw [LinearProgramming.cosparsityObj_def, LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
    simp only [reweightEx_a0_apply]
    rw [hbw 1]
    simp
  have hobj_lam : ∀ lam : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
      LinearProgramming.lassoAggrObj (aggrSubmatrix reweightExA Finset.univ Finset.univ)
          (fun j ↦ boundWeights (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0
            (0 : Fin 3 ⊕ Fin 0 → ℝ) j.1)
          (fun i ↦ slackPenalties reweightExA ![0, 0] 0 i.1) lam =
        4 * |lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩| +
          |lam ⟨1, Finset.mem_univ 1⟩| := by
    intro lam
    rw [LinearProgramming.lassoAggrObj_def, LinearProgramming.weightedL1_def,
      LinearProgramming.weightedL1_def, hslack, reweightEx_sum_fin3]
    simp only [reweightExSubA_mulVec, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hbw 0, hbw 1, hbw 2]
    norm_num
    ring
  have hobj_lam0 :
      LinearProgramming.lassoAggrObj (aggrSubmatrix reweightExA Finset.univ Finset.univ)
          (fun j ↦ boundWeights (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0
            (0 : Fin 3 ⊕ Fin 0 → ℝ) j.1)
          (fun i ↦ slackPenalties reweightExA ![0, 0] 0 i.1)
          (fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1) = 1 := by
    rw [hobj_lam]
    norm_num
  have hleast :
      IsLeast
        (lassoProb reweightExA ![0, 0] Finset.univ Finset.univ (Sum.elim ![2, 1, 2] Fin.elim0)
          (fun _ ↦ ∅) 0 0 0 ⟨0, Finset.mem_univ 0⟩) 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_lassoProb_iff]
      exact ⟨fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1, reweightEx_lam0_aggr, hobj_lam0⟩
    · rintro r ⟨lam, hlam, rfl⟩
      rw [Set.mem_ofPred_eq, LinearProgramming.isAggrFactor_iff] at hlam
      rw [hobj_lam, abs_of_nonneg (hlam.1 ⟨1, Finset.mem_univ 1⟩)]
      linarith [hlam.2,
        le_abs_self (lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩),
        abs_nonneg (lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩)]
  have huniq :
      ∀ lam : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
        LinearProgramming.IsAggrFactor ⟨0, Finset.mem_univ 0⟩ lam →
        LinearProgramming.lassoAggrObj (aggrSubmatrix reweightExA Finset.univ Finset.univ)
          (fun j ↦ boundWeights (Sum.elim ![2, 1, 2] Fin.elim0) (fun _ ↦ ∅) 0 0
            (0 : Fin 3 ⊕ Fin 0 → ℝ) j.1)
          (fun i ↦ slackPenalties reweightExA ![0, 0] 0 i.1) lam ≤ 1 →
        lam = fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1 := by
    intro lam hlam hle
    rw [LinearProgramming.isAggrFactor_iff] at hlam
    rw [hobj_lam, abs_of_nonneg (hlam.1 ⟨1, Finset.mem_univ 1⟩)] at hle
    have habs : |lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩| ≤ 0 := by
      linarith [hlam.2,
        le_abs_self (lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩)]
    have habs0 : |lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩| = 0 :=
      le_antisymm habs (abs_nonneg _)
    have hdiff : lam ⟨0, Finset.mem_univ 0⟩ - lam ⟨1, Finset.mem_univ 1⟩ = 0 :=
      abs_eq_zero.mp habs0
    have h0le : lam ⟨0, Finset.mem_univ 0⟩ ≤ 1 := by linarith
    have h0eq : lam ⟨0, Finset.mem_univ 0⟩ = 1 := le_antisymm h0le hlam.2
    have h1eq : lam ⟨1, Finset.mem_univ 1⟩ = 1 := by linarith
    ext ⟨i, hi⟩
    fin_cases i
    · exact h0eq
    · exact h1eq
  exact ⟨hfeas, hbnd, hbad, hbw, hbw_pos, huseful, hslack, reweightEx_lam0_aggr,
    reweightEx_activeRows_eq, reweightEx_a0_apply, reweightEx_a0_l0, hcosp, hleast, huniq⟩

/-- Under `paperZeroReweight` applied to `wInit = ![2, 1, 2]` at `a₀ = ![0, 1, 0]` for any
`ε > 0`, the updated weights become `![0, 1 / (ε + 1), 0]`, Stage 2 restricted to
`I' := activeRows lam₀ = Finset.univ` admits a minimizer, and every minimizer `lamStar : I' → ℝ`
satisfies `lamStar ⟨1, _⟩ = 0` and `1 ≤ lamStar i₀'`, producing `![lamStar i₀', 0, lamStar i₀']`
whose $\ell_0$-sparsity equals `2 > 1` and whose initial-weight cosparsity equals `4 > 1`. -/
theorem erratum_reweight_zero_branch_increases_l0 {ε : ℝ} (hε : 0 < ε) :
    let subA := aggrSubmatrix reweightExA Finset.univ Finset.univ
    let lam₀ : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1
    let I' := activeRows lam₀
    let subA' := aggrSubmatrix reweightExA I' Finset.univ
    let i₀' : I' := ⟨0, start_mem_activeRows reweightEx_lam0_aggr⟩
    let a₀ : ↥(Finset.univ : Finset (Fin 3)) → ℝ := subAᵀ *ᵥ lam₀
    let wInit : ↥(Finset.univ : Finset (Fin 3)) → ℝ :=
      fun j ↦ (![2, 1, 2] : Fin 3 → ℝ) j.1
    let w' : ↥(Finset.univ : Finset (Fin 3)) → ℝ := paperZeroReweight wInit ε a₀
    I' = Finset.univ ∧
      (∀ j : (Finset.univ : Finset (Fin 3)),
        w' j = (![0, 1 / (ε + 1), 0] : Fin 3 → ℝ) j.1) ∧
      (∃ lamStar : I' → ℝ,
        LinearProgramming.IsAggrFactor i₀' lamStar ∧
        ∀ lam : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam →
          LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lamStar) ≤
            LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lam)) ∧
      (∀ lamStar : I' → ℝ,
        LinearProgramming.IsAggrFactor i₀' lamStar →
        (∀ lam : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam →
          LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lamStar) ≤
            LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lam)) →
        (∀ h₁ : (1 : Fin 2) ∈ I', lamStar ⟨1, h₁⟩ = 0) ∧
          1 ≤ lamStar i₀' ∧
          (∀ j : (Finset.univ : Finset (Fin 3)),
            (subA'ᵀ *ᵥ lamStar) j = (![lamStar i₀', 0, lamStar i₀'] : Fin 3 → ℝ) j.1) ∧
          LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) (subA'ᵀ *ᵥ lamStar) = 2 ∧
          LinearProgramming.cosparsityObj subA' wInit lamStar = 4 ∧
          LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) a₀ <
            LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) (subA'ᵀ *ᵥ lamStar) ∧
          LinearProgramming.cosparsityObj subA wInit lam₀ <
            LinearProgramming.cosparsityObj subA' wInit lamStar) := by
  dsimp only
  set subA := aggrSubmatrix reweightExA Finset.univ Finset.univ
  set lam₀ : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1
  set I' := activeRows lam₀
  set subA' := aggrSubmatrix reweightExA I' Finset.univ
  set i₀' : I' := ⟨0, start_mem_activeRows reweightEx_lam0_aggr⟩
  set a₀ : ↥(Finset.univ : Finset (Fin 3)) → ℝ := subAᵀ *ᵥ lam₀
  set wInit : ↥(Finset.univ : Finset (Fin 3)) → ℝ :=
    fun j ↦ (![2, 1, 2] : Fin 3 → ℝ) j.1
  set w' : ↥(Finset.univ : Finset (Fin 3)) → ℝ := paperZeroReweight wInit ε a₀
  have h1mem : (1 : Fin 2) ∈ I' := by
    dsimp only [I']
    rw [reweightEx_activeRows_eq]
    exact Finset.mem_univ 1
  set i₁' : I' := ⟨1, h1mem⟩
  have hwInit_nonneg : 0 ≤ wInit := by
    rintro ⟨j, hj⟩
    fin_cases j <;> norm_num [wInit]
  have hw' : ∀ j : (Finset.univ : Finset (Fin 3)),
      w' j = (![0, 1 / (ε + 1), 0] : Fin 3 → ℝ) j.1 := by
    rintro ⟨j, hj⟩
    have ha : a₀ ⟨j, hj⟩ = (![0, 1, 0] : Fin 3 → ℝ) j := by
      dsimp only [a₀, subA, lam₀]
      exact reweightEx_a0_apply ⟨j, hj⟩
    dsimp only [w', wInit]
    fin_cases j
    · rw [paperZeroReweight_eq_zero _ _ _ ha]
      rfl
    · rw [paperZeroReweight_eq_of_ne_zero _ _ _ (by rw [ha]; norm_num), ha]
      norm_num
    · rw [paperZeroReweight_eq_zero _ _ _ ha]
      rfl
  have hw'_nonneg : 0 ≤ w' := paperZeroReweight_nonneg hwInit_nonneg hε.le a₀
  have hex : ∃ lamStar : I' → ℝ,
      LinearProgramming.IsAggrFactor i₀' lamStar ∧
      ∀ lam : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam →
        LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lamStar) ≤
          LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lam) :=
    LinearProgramming.exists_reweightedAggrObj_minimizer subA' hw'_nonneg i₀'
  have hobj : ∀ lam : I' → ℝ,
      LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lam) =
        (1 / (ε + 1)) * |lam i₁'| := by
    intro lam
    rw [LinearProgramming.weightedL1_def, reweightEx_sum_fin3]
    rw [hw' ⟨0, Finset.mem_univ 0⟩, hw' ⟨1, Finset.mem_univ 1⟩, hw' ⟨2, Finset.mem_univ 2⟩]
    dsimp only [subA', I'] at lam ⊢
    rw [reweightExSubA_active_mulVec, reweightExSubA_active_mulVec, reweightExSubA_active_mulVec]
    dsimp only [i₁']
    norm_num
  have hsingle_aggr : LinearProgramming.IsAggrFactor i₀' (Pi.single i₀' (1 : ℝ)) :=
    LinearProgramming.isAggrFactor_single zero_le_one i₀'
  have hsingle_obj :
      LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ (Pi.single i₀' (1 : ℝ))) = 0 := by
    rw [hobj]
    have hne : i₁' ≠ i₀' := by
      intro h
      have hv := congrArg Subtype.val h
      norm_num [i₁', i₀'] at hv
    simp [Pi.single_eq_of_ne hne]
  refine ⟨reweightEx_activeRows_eq, hw', hex, fun lamStar hlamStar hmin ↦ ?_⟩
  have hle0 : LinearProgramming.weightedL1 w' (subA'ᵀ *ᵥ lamStar) ≤ 0 := by
    simpa only [hsingle_obj] using hmin (Pi.single i₀' 1) hsingle_aggr
  rw [hobj] at hle0
  have hpos : 0 < 1 / (ε + 1) := div_pos one_pos (by linarith)
  have habs_le : |lamStar i₁'| ≤ 0 := nonpos_of_mul_nonpos_right hle0 hpos
  have h1eq : lamStar i₁' = 0 := abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _))
  have h1all : ∀ h₁ : (1 : Fin 2) ∈ I', lamStar ⟨1, h₁⟩ = 0 := fun _ ↦ h1eq
  have h1le : 1 ≤ lamStar i₀' := (LinearProgramming.isAggrFactor_iff.mp hlamStar).2
  have hmul : ∀ j : (Finset.univ : Finset (Fin 3)),
      (subA'ᵀ *ᵥ lamStar) j = (![lamStar i₀', 0, lamStar i₀'] : Fin 3 → ℝ) j.1 := by
    rintro ⟨j, hj⟩
    dsimp only [subA', I'] at lamStar ⊢
    rw [reweightExSubA_active_mulVec]
    fin_cases j
    · simpa [i₀', i₁', sub_zero] using h1eq
    · simp [i₁', h1eq]
    · simpa [i₀', i₁', sub_zero] using h1eq
  have hl0_star :
      LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) (subA'ᵀ *ᵥ lamStar) = 2 := by
    classical
    rw [LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
    have h0ne : (subA'ᵀ *ᵥ lamStar) ⟨0, Finset.mem_univ 0⟩ ≠ 0 := by
      rw [hmul ⟨0, Finset.mem_univ 0⟩]
      dsimp
      linarith
    have h1eq' : (subA'ᵀ *ᵥ lamStar) ⟨1, Finset.mem_univ 1⟩ = 0 := by
      rw [hmul ⟨1, Finset.mem_univ 1⟩]
      rfl
    have h2ne : (subA'ᵀ *ᵥ lamStar) ⟨2, Finset.mem_univ 2⟩ ≠ 0 := by
      rw [hmul ⟨2, Finset.mem_univ 2⟩]
      dsimp
      linarith
    simp only [h0ne, h1eq', h2ne, ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true]
    norm_num
  have hcosp_star : LinearProgramming.cosparsityObj subA' wInit lamStar = 4 := by
    classical
    rw [LinearProgramming.cosparsityObj_def, LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
    have h0ne : (subA'ᵀ *ᵥ lamStar) ⟨0, Finset.mem_univ 0⟩ ≠ 0 := by
      rw [hmul ⟨0, Finset.mem_univ 0⟩]
      dsimp
      linarith
    have h1eq' : (subA'ᵀ *ᵥ lamStar) ⟨1, Finset.mem_univ 1⟩ = 0 := by
      rw [hmul ⟨1, Finset.mem_univ 1⟩]
      rfl
    have h2ne : (subA'ᵀ *ᵥ lamStar) ⟨2, Finset.mem_univ 2⟩ ≠ 0 := by
      rw [hmul ⟨2, Finset.mem_univ 2⟩]
      dsimp
      linarith
    simp only [h0ne, h1eq', h2ne, ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true]
    norm_num [wInit]
  have hcosp_lam0 : LinearProgramming.cosparsityObj subA wInit lam₀ = 1 := by
    classical
    rw [LinearProgramming.cosparsityObj_def, LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
    simp only [subA, lam₀, reweightEx_a0_apply]
    norm_num [wInit]
  refine ⟨h1all, h1le, hmul, hl0_star, hcosp_star, ?_, ?_⟩
  · rw [reweightEx_a0_l0, hl0_star]
    norm_num
  · rw [hcosp_lam0, hcosp_star]
    norm_num

/-- By contrast, under Candès–Wakin–Boyd reweighting `cwbVectorReweight` applied to
`wInit = ![2, 1, 2]` at `a₀ = ![0, 1, 0]` for any `ε > 0`, the updated weights are
`![2 / ε, 1 / (ε + 1), 2 / ε]`, and on Stage 2 restricted to
`I' := activeRows lam₀ = Finset.univ`, the restricted vector `lam₀'` is the unique global
minimizer of the reweighted LP, preserving both `weightedL0 = 1` and `cosparsityObj = 1`. -/
theorem erratum_reweight_cwb_preserves_l0 {ε : ℝ} (hε : 0 < ε) :
    let subA := aggrSubmatrix reweightExA Finset.univ Finset.univ
    let lam₀ : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1
    let I' := activeRows lam₀
    let subA' := aggrSubmatrix reweightExA I' Finset.univ
    let i₀' : I' := ⟨0, start_mem_activeRows reweightEx_lam0_aggr⟩
    let lam₀' : I' → ℝ := fun i ↦ lam₀ ⟨i.1, activeRows_subset lam₀ i.2⟩
    let a₀ : ↥(Finset.univ : Finset (Fin 3)) → ℝ := subAᵀ *ᵥ lam₀
    let wInit : ↥(Finset.univ : Finset (Fin 3)) → ℝ :=
      fun j ↦ (![2, 1, 2] : Fin 3 → ℝ) j.1
    let wCWB : ↥(Finset.univ : Finset (Fin 3)) → ℝ := cwbVectorReweight wInit ε a₀
    I' = Finset.univ ∧
      (∀ j : (Finset.univ : Finset (Fin 3)),
        wCWB j = (![2 / ε, 1 / (ε + 1), 2 / ε] : Fin 3 → ℝ) j.1) ∧
      LinearProgramming.IsAggrFactor i₀' lam₀' ∧
      (∀ lam : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam →
        LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam₀') ≤
          LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam)) ∧
      (∀ lam : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam →
        (∀ lam' : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam' →
          LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam) ≤
            LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam')) →
        lam = lam₀') ∧
      LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) (subA'ᵀ *ᵥ lam₀') = 1 ∧
      LinearProgramming.cosparsityObj subA' wInit lam₀' = 1 := by
  dsimp only
  set subA := aggrSubmatrix reweightExA Finset.univ Finset.univ
  set lam₀ : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun i ↦ (![1, 1] : Fin 2 → ℝ) i.1
  set I' := activeRows lam₀
  set subA' := aggrSubmatrix reweightExA I' Finset.univ
  set i₀' : I' := ⟨0, start_mem_activeRows reweightEx_lam0_aggr⟩
  set lam₀' : I' → ℝ := fun i ↦ lam₀ ⟨i.1, activeRows_subset lam₀ i.2⟩
  set a₀ : ↥(Finset.univ : Finset (Fin 3)) → ℝ := subAᵀ *ᵥ lam₀
  set wInit : ↥(Finset.univ : Finset (Fin 3)) → ℝ :=
    fun j ↦ (![2, 1, 2] : Fin 3 → ℝ) j.1
  set wCWB : ↥(Finset.univ : Finset (Fin 3)) → ℝ := cwbVectorReweight wInit ε a₀
  have h1mem : (1 : Fin 2) ∈ I' := by
    dsimp only [I']
    rw [reweightEx_activeRows_eq]
    exact Finset.mem_univ 1
  set i₁' : I' := ⟨1, h1mem⟩
  have hwCWB : ∀ j : (Finset.univ : Finset (Fin 3)),
      wCWB j = (![2 / ε, 1 / (ε + 1), 2 / ε] : Fin 3 → ℝ) j.1 := by
    rintro ⟨j, hj⟩
    have ha : a₀ ⟨j, hj⟩ = (![0, 1, 0] : Fin 3 → ℝ) j := by
      dsimp only [a₀, subA, lam₀]
      exact reweightEx_a0_apply ⟨j, hj⟩
    dsimp only [wCWB, wInit]
    rw [cwbVectorReweight_apply, ha]
    fin_cases j <;> norm_num
  have hlam0'_aggr : LinearProgramming.IsAggrFactor i₀' lam₀' := by
    rw [LinearProgramming.isAggrFactor_iff]
    refine ⟨fun i ↦ reweightEx_lam0_aggr.nonneg _, reweightEx_lam0_aggr.one_le⟩
  have hobj : ∀ lam : I' → ℝ,
      LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam) =
        (4 / ε) * |lam i₀' - lam i₁'| + (1 / (ε + 1)) * |lam i₁'| := by
    intro lam
    rw [LinearProgramming.weightedL1_def, reweightEx_sum_fin3]
    rw [hwCWB ⟨0, Finset.mem_univ 0⟩, hwCWB ⟨1, Finset.mem_univ 1⟩,
      hwCWB ⟨2, Finset.mem_univ 2⟩]
    dsimp only [subA', I'] at lam ⊢
    rw [reweightExSubA_active_mulVec, reweightExSubA_active_mulVec, reweightExSubA_active_mulVec]
    dsimp only [i₀', i₁']
    norm_num
    ring
  have hobj_lam0 :
      LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam₀') = 1 / (ε + 1) := by
    rw [hobj]
    have hi0 : lam₀' i₀' = 1 := rfl
    have hi1 : lam₀' i₁' = 1 := rfl
    rw [hi0, hi1]
    simp
  have hpos1 : 0 < 1 / (ε + 1) := div_pos one_pos (by linarith)
  have hdiff_pos : 0 < 4 / ε - 1 / (ε + 1) := by
    have hε1 : 0 < ε + 1 := by linarith
    have heq : 4 / ε - 1 / (ε + 1) = (3 * ε + 4) / (ε * (ε + 1)) := by
      field_simp
      ring
    rw [heq]
    positivity
  have hbound : ∀ lam : I' → ℝ,
      LinearProgramming.IsAggrFactor i₀' lam →
      1 / (ε + 1) + (1 / (ε + 1)) * (lam i₀' - 1) +
          (4 / ε - 1 / (ε + 1)) * |lam i₀' - lam i₁'| ≤
        LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam) := by
    intro lam hlam
    rw [LinearProgramming.isAggrFactor_iff] at hlam
    rw [hobj, abs_of_nonneg (hlam.1 i₁')]
    have h1 : (1 / (ε + 1)) * (lam i₀' - lam i₁') ≤ (1 / (ε + 1)) * |lam i₀' - lam i₁'| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hpos1.le
    linarith
  have hmin : ∀ lam : I' → ℝ,
      LinearProgramming.IsAggrFactor i₀' lam →
      LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam₀') ≤
        LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam) := by
    intro lam hlam
    rw [hobj_lam0]
    have hlam' := LinearProgramming.isAggrFactor_iff.mp hlam
    have ht1 : 0 ≤ (1 / (ε + 1)) * (lam i₀' - 1) :=
      mul_nonneg hpos1.le (sub_nonneg.mpr hlam'.2)
    have ht2 : 0 ≤ (4 / ε - 1 / (ε + 1)) * |lam i₀' - lam i₁'| :=
      mul_nonneg hdiff_pos.le (abs_nonneg _)
    linarith [hbound lam hlam]
  have huniq : ∀ lam : I' → ℝ,
      LinearProgramming.IsAggrFactor i₀' lam →
      (∀ lam' : I' → ℝ, LinearProgramming.IsAggrFactor i₀' lam' →
        LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam) ≤
          LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam')) →
      lam = lam₀' := by
    intro lam hlam hopt
    have hle : LinearProgramming.weightedL1 wCWB (subA'ᵀ *ᵥ lam) ≤ 1 / (ε + 1) := by
      simpa only [hobj_lam0] using hopt lam₀' hlam0'_aggr
    have hlam' := LinearProgramming.isAggrFactor_iff.mp hlam
    have ht1 : 0 ≤ (1 / (ε + 1)) * (lam i₀' - 1) :=
      mul_nonneg hpos1.le (sub_nonneg.mpr hlam'.2)
    have ht2 : 0 ≤ (4 / ε - 1 / (ε + 1)) * |lam i₀' - lam i₁'| :=
      mul_nonneg hdiff_pos.le (abs_nonneg _)
    have hsum_le :
        (1 / (ε + 1)) * (lam i₀' - 1) + (4 / ε - 1 / (ε + 1)) * |lam i₀' - lam i₁'| ≤ 0 := by
      linarith [hbound lam hlam]
    have ht1_zero : (1 / (ε + 1)) * (lam i₀' - 1) = 0 := by linarith
    have ht2_zero : (4 / ε - 1 / (ε + 1)) * |lam i₀' - lam i₁'| = 0 := by linarith
    have h0eq : lam i₀' = 1 := by
      have h := (mul_eq_zero.mp ht1_zero).resolve_left hpos1.ne'
      linarith
    have hdiff_zero : lam i₀' - lam i₁' = 0 :=
      abs_eq_zero.mp ((mul_eq_zero.mp ht2_zero).resolve_left hdiff_pos.ne')
    have h1eq : lam i₁' = 1 := by linarith
    ext ⟨i, hi⟩
    fin_cases i
    · exact h0eq
    · exact h1eq
  have ha0' : ∀ j : (Finset.univ : Finset (Fin 3)),
      (subA'ᵀ *ᵥ lam₀') j = (![0, 1, 0] : Fin 3 → ℝ) j.1 := by
    rintro ⟨j, hj⟩
    dsimp only [subA', I']
    rw [reweightExSubA_active_mulVec]
    fin_cases j <;> simp [lam₀', lam₀]
  have hl0_lam0' : LinearProgramming.weightedL0 (fun _ ↦ (1 : ℝ)) (subA'ᵀ *ᵥ lam₀') = 1 := by
    classical
    rw [LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
    simp only [ha0']
    norm_num
  have hcosp_lam0' : LinearProgramming.cosparsityObj subA' wInit lam₀' = 1 := by
    classical
    rw [LinearProgramming.cosparsityObj_def, LinearProgramming.weightedL0_def, reweightEx_sum_fin3]
    simp only [ha0']
    norm_num [wInit]
  exact ⟨reweightEx_activeRows_eq, hwCWB, hlam0'_aggr, hmin, huniq, hl0_lam0', hcosp_lam0'⟩

end IterativeReweightingDiscrepancy

end Papers.arxiv_2502_01192
