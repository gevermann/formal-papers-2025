module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_07689.CanonicalForms
public import Papers.arxiv_2506_07689.GeneralQuadratic
public import Papers.arxiv_2506_07689.MainDimensionTheorem
public import Papers.arxiv_2506_07689.OrbitStructure
public import Papers.arxiv_2506_07689.RankOneRightHandSide

import PaperLib.Topology.Dimension.TotallyNormal

/-!
# Explicit Solution-Set Examples, Section 7 Witnesses, and Errata Counterexamples

This module formalizes Sections 5 and 7 of Vitalij A. Chatyrko and Alexandre Karassev, *"Simple
polynomial equations over `(2 × 2)`-matrices"* (`arXiv:2506.07689`, 2025-06-09), together with
compiling counterexamples on genuine domain objects for the two source discrepancies identified
during
formalization.

## Main declarations

* `scalarPolySolSet_X_pow_eq_sq`, `scalarPolySolSet_X_pow_eq_orbit_union`: Proposition 5.1,
  identifying the solution set of $X^n = O$ ($n \ge 2$) with $S(D(0, 0)) \sqcup S(J(0))$.
* `scalarPolySolSet_X_sq_add_one_pow_eq`: Proposition 5.2, identifying the solution set of
  $(X^2 + I)^n = O$ ($n \ge 1$) with $S(R(0, 1))$.
* `scalarPolySolSet_X_sq_sub_one_eq_orbit_union`: Proposition 5.3, decomposing the solution set of
  $X^2 - I = O$ into $S(D(-1, -1)) \sqcup S(D(1, 1)) \sqcup S(D(-1, 1))$.
* `scalarPolySolSet_X_sq_sub_one_pow_eq`, `pairwiseDisjoint_X_sq_sub_one_pow_orbits`: Proposition
  5.4, decomposing $(X^2 - I)^n = O$ ($n \ge 2$) into five disjoint similarity orbits.
* `scalarPolySolSet_X_sq_sub_one_sq_sdiff`, `coveringDim_X_sq_sub_one_sq_sdiff`: Corollary 5.5,
  showing $S_1 \neq S_2$, $S_2 = S_1 \cup S(J(-1)) \cup S(J(1))$, and
  $\dim(S_2 \setminus S_1) = 2$.
* `scalarPolySolSet_X_sq_mul_X_sq_sub_one_eq`, `pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits`:
  Proposition 5.6, decomposing $X^2(X^2 - I) = O$ into seven disjoint similarity orbits.
* `scalarPolySolSet_X_sq_mul_sdiff`, `coveringDim_X_sq_mul_sdiff`: Corollary 5.7, showing
  $S \neq S_1 \cup S_2$, $S = S_1 \cup S_2 \cup S(D(-1, 0)) \cup S(D(0, 1))$, and
  $\dim(S \setminus (S_1 \cup S_2)) = 2$.
* `coveringDim_matrixPolySolSet_sq_eq_matTwo_zero_one_zero_zero`,
  `coveringDim_matrixPolySolSet_sq_eq_matTwo_one_one_zero_zero`,
  `coveringDim_matrixPolySolSet_sq_eq_matTwo_one_zero_zero_two`: Section 7 covering-dimension
  witnesses `⊥` (`-1`) and `0` stated directly on `matrixPolySolSet`.
* `erratum_cor_about_S_diagTwo_equal`, `erratum_cor_about_S_rotScaleTwo_zero_imag`,
  `erratum_cor_6_3_line_532_non_equiv`: compiling counterexamples on genuine `2 × 2` matrices
  documenting the missing `p ≠ q`/`b ≠ 0` conditions in Corollary 4.4 (`cor_about_S`) and the
  right-hand side `= O` typo in the proof of Corollary 6.3 (`cor`).

## Source correspondence

* Proposition 5.1 (lines 441–444): `scalarPolySolSet_X_pow_eq_sq`,
  `scalarPolySolSet_X_pow_eq_orbit_union`.
* Proposition 5.2 (lines 446–449): `scalarPolySolSet_X_sq_add_one_pow_eq`.
* Proposition 5.3 (lines 451–453): `scalarPolySolSet_X_sq_sub_one_eq_orbit_union`.
* Proposition 5.4 (lines 455–458): `scalarPolySolSet_X_sq_sub_one_pow_eq`,
  `pairwiseDisjoint_X_sq_sub_one_pow_orbits`.
* Corollary 5.5 (lines 460–463): `scalarPolySolSet_X_sq_sub_one_sq_sdiff`,
  `coveringDim_X_sq_sub_one_sq_sdiff`.
* Proposition 5.6 (lines 465–467): `scalarPolySolSet_X_sq_mul_X_sq_sub_one_eq`,
  `pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits`.
* Corollary 5.7 (lines 469–473): `scalarPolySolSet_X_sq_mul_sdiff`,
  `coveringDim_X_sq_mul_sdiff`.
* Section 7 (lines 564–566): `coveringDim_matrixPolySolSet_sq_eq_matTwo_zero_one_zero_zero`,
  `coveringDim_matrixPolySolSet_sq_eq_matTwo_one_one_zero_zero`,
  `coveringDim_matrixPolySolSet_sq_eq_matTwo_one_zero_zero_two`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

open TopologicalSpace

/-! ### Section 5 examples of solution sets -/

section Examples

/-- For `n ≥ 2`, the solution set of $X^n = O$ equals the disjoint union of `S(D(0, 0))` and
`S(J(0))`. -/
theorem scalarPolySolSet_X_pow_eq_orbit_union {n : ℕ} (hn : 2 ≤ n) :
    scalarPolySolSet (Polynomial.X ^ n) =
        similarityOrbit (diagTwo (0 : ℝ) 0) ∪ similarityOrbit (jordanTwo (0 : ℝ)) ∧
      Disjoint (similarityOrbit (diagTwo (0 : ℝ) 0)) (similarityOrbit (jordanTwo (0 : ℝ))) := by
  let f : Polynomial ℝ := Polynomial.X ^ n
  have hf_ne : f ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have hn_nz : n ≠ 0 := by omega
  have hroot_iff : ∀ p : ℝ, f.IsRoot p ↔ p = 0 := fun p ↦ by
    simp [f, Polynomial.IsRoot, hn_nz]
  have hmult_iff : ∀ p : ℝ, 2 ≤ f.rootMultiplicity p ↔ p = 0 := fun p ↦ by
    by_cases hp : p = 0
    · subst hp
      simp only [iff_true]
      exact hn.trans ((Polynomial.le_rootMultiplicity_iff hf_ne).mpr (by simp [f]))
    · simp only [hp, iff_false]
      intro h2
      exact hp (by
        simpa [f, Polynomial.IsRoot, hn_nz] using
          (Polynomial.rootMultiplicity_pos hf_ne).mp (Nat.lt_of_lt_of_le zero_lt_two h2))
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      have hz : (a : ℂ) + Complex.I * b = 0 := by simpa [f, hn_nz] using haev
      have him := congr_arg Complex.im hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, Complex.ofReal_re, zero_add, Complex.zero_im] at him
      linarith
  refine ⟨?_, disjoint_similarityOrbit_diagTwo_self_jordanTwo (0 : ℝ) 0⟩
  rw [scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne]
  ext X
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (((⟨p, hp, hX⟩ | ⟨p, hp, hX⟩) | ⟨p, q, ⟨hpq, hp, hq⟩, _⟩) | ⟨a, b, hab, _⟩)
    · rw [(hroot_iff p).mp hp] at hX; exact .inl hX
    · rw [(hmult_iff p).mp hp] at hX; exact .inr hX
    · rw [(hroot_iff p).mp hp, (hroot_iff q).mp hq] at hpq; exact absurd hpq (lt_irrefl _)
    · exact absurd hab (hno_c a b)
  · rintro (hX | hX)
    · exact .inl (.inl (.inl ⟨0, (hroot_iff 0).mpr rfl, hX⟩))
    · exact .inl (.inl (.inr ⟨0, (hmult_iff 0).mpr rfl, hX⟩))

/-- For `n ≥ 2`, `scalarPolySolSet (X ^ n) = scalarPolySolSet (X ^ 2)`. -/
theorem scalarPolySolSet_X_pow_eq_sq {n : ℕ} (hn : 2 ≤ n) :
    scalarPolySolSet (Polynomial.X ^ n) = scalarPolySolSet (Polynomial.X ^ 2) := by
  rw [(scalarPolySolSet_X_pow_eq_orbit_union hn).1,
    (scalarPolySolSet_X_pow_eq_orbit_union le_rfl).1]

/-- For `n ≥ 1`, the solution set of $(X^2 + I)^n = O$ equals `S(R(0, 1))`, which also equals the
solution set of $X^2 + I = O$. -/
theorem scalarPolySolSet_X_sq_add_one_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    scalarPolySolSet ((Polynomial.X ^ 2 + 1) ^ n) = similarityOrbit (rotScaleTwo 0 1) ∧
      scalarPolySolSet ((Polynomial.X ^ 2 + 1) ^ n) =
        scalarPolySolSet (Polynomial.X ^ 2 + 1) := by
  have hnonreal :
      ∀ z : ℂ, Polynomial.aeval z (Polynomial.X ^ 2 + 1 : Polynomial ℝ) = 0 → z.im ≠ 0 := by
    intro z hz him
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz_eq, map_add, map_pow, map_one, Polynomial.aeval_X] at hz
    have hre := congr_arg Complex.re hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.one_re, Complex.zero_re] at hre
    linarith [sq_nonneg z.re]
  have hpow := scalarPolySolSet_pow_eq_of_nonreal hn hnonreal
  have hbase : scalarPolySolSet (Polynomial.X ^ 2 + 1) = similarityOrbit (rotScaleTwo 0 1) := by
    have hq : scalarPolySolSet (Polynomial.X ^ 2 + 1) = quadScalarSolSet 0 1 := by
      rw [quadScalarSolSet_eq_scalarPolySolSet]; simp
    rw [hq, quadScalarSolSet_zero_eq_orbit_of_pos one_pos, abs_one, Real.sqrt_one]
  exact ⟨hpow.trans hbase, hpow⟩

/-- The solution set of $X^2 - I = O$ is the disjoint union of `S(D(-1, -1))`, `S(D(1, 1))`, and
`S(D(-1, 1))`. -/
theorem scalarPolySolSet_X_sq_sub_one_eq_orbit_union :
    scalarPolySolSet (Polynomial.X ^ 2 - 1) =
        similarityOrbit (diagTwo (-1 : ℝ) (-1)) ∪ similarityOrbit (diagTwo (1 : ℝ) 1) ∪
          similarityOrbit (diagTwo (-1 : ℝ) 1) ∧
      Disjoint (similarityOrbit (diagTwo (-1 : ℝ) (-1))) (similarityOrbit (diagTwo (1 : ℝ) 1)) ∧
      Disjoint (similarityOrbit (diagTwo (-1 : ℝ) (-1))) (similarityOrbit (diagTwo (-1 : ℝ) 1)) ∧
      Disjoint (similarityOrbit (diagTwo (1 : ℝ) 1)) (similarityOrbit (diagTwo (-1 : ℝ) 1)) := by
  have hq : scalarPolySolSet (Polynomial.X ^ 2 - 1) = quadScalarSolSet 0 (-1) := by
    rw [quadScalarSolSet_eq_scalarPolySolSet]
    simp [sub_eq_add_neg]
  rw [hq]
  have h := quadScalarSolSet_zero_orbit_decomp_of_lt (a₀ := -1) (by norm_num)
  simpa only [abs_neg, abs_one, Real.sqrt_one] using h

private theorem scalarPolySolSet_X_sq_sub_one_pow_decomp {n : ℕ} (hn : 2 ≤ n) :
    scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ n) =
      similarityOrbit (diagTwo (-1) (-1)) ∪ similarityOrbit (diagTwo 1 1) ∪
        similarityOrbit (jordanTwo (-1)) ∪ similarityOrbit (jordanTwo 1) ∪
        similarityOrbit (diagTwo (-1) 1) := by
  let f : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ n
  have hbase_ne : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_arg (Polynomial.eval 0) h0; norm_num at this
  have hf_ne : f ≠ 0 := pow_ne_zero n hbase_ne
  have hn_nz : n ≠ 0 := by omega
  have hroot_iff : ∀ p : ℝ, f.IsRoot p ↔ p = -1 ∨ p = 1 := fun p ↦ by
    simp only [f, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, pow_eq_zero_iff hn_nz, sub_eq_zero]
    rw [← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg, one_pow, or_comm]
  have hmult_iff : ∀ p : ℝ, 2 ≤ f.rootMultiplicity p ↔ p = -1 ∨ p = 1 := fun p ↦ by
    constructor
    · intro hp
      exact (hroot_iff p).mp ((Polynomial.rootMultiplicity_pos hf_ne).mp
        (Nat.lt_of_lt_of_le zero_lt_two hp))
    · rintro (rfl | rfl)
      · refine hn.trans ((Polynomial.le_rootMultiplicity_iff hf_ne).mpr ?_)
        dsimp only [f]
        rw [show (Polynomial.X ^ 2 - 1 : Polynomial ℝ) =
            (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - 1) by simp; ring, mul_pow]
        exact dvd_mul_right _ _
      · refine hn.trans ((Polynomial.le_rootMultiplicity_iff hf_ne).mpr ?_)
        dsimp only [f]
        rw [show (Polynomial.X ^ 2 - 1 : Polynomial ℝ) =
            (Polynomial.X - Polynomial.C 1) * (Polynomial.X + 1) by simp; ring, mul_pow]
        exact dvd_mul_right _ _
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      simp only [f, map_pow, map_sub, map_one, Polynomial.aeval_X,
        pow_eq_zero_iff hn_nz, sub_eq_zero] at haev
      have hfac : (((a : ℂ) + Complex.I * b) - 1) * (((a : ℂ) + Complex.I * b) + 1) = 0 := by
        linear_combination haev
      rcases mul_eq_zero.mp hfac with h | h <;>
        (have him := congr_arg Complex.im h
         simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
           Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.ofReal_re, zero_add,
           Complex.one_im, sub_zero, add_zero, Complex.zero_im] at him
         linarith)
  rw [show scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ n) = scalarPolySolSet f from rfl,
    scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne]
  ext X
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (((⟨p, hp, hX⟩ | ⟨p, hp, hX⟩) | ⟨p, q, ⟨hpq, hp, hq⟩, hX⟩) | ⟨a, b, hab, _⟩)
    · rcases (hroot_iff p).mp hp with rfl | rfl
      · exact .inl (.inl (.inl (.inl hX)))
      · exact .inl (.inl (.inl (.inr hX)))
    · rcases (hmult_iff p).mp hp with rfl | rfl
      · exact .inl (.inl (.inr hX))
      · exact .inl (.inr hX)
    · rcases (hroot_iff p).mp hp with rfl | rfl <;>
        rcases (hroot_iff q).mp hq with rfl | rfl
      · exact absurd hpq (lt_irrefl _)
      · exact .inr hX
      · norm_num at hpq
      · exact absurd hpq (lt_irrefl _)
    · exact absurd hab (hno_c a b)
  · rintro ((((hX | hX) | hX) | hX) | hX)
    · exact .inl (.inl (.inl ⟨-1, (hroot_iff _).mpr (.inl rfl), hX⟩))
    · exact .inl (.inl (.inl ⟨1, (hroot_iff _).mpr (.inr rfl), hX⟩))
    · exact .inl (.inl (.inr ⟨-1, (hmult_iff _).mpr (.inl rfl), hX⟩))
    · exact .inl (.inl (.inr ⟨1, (hmult_iff _).mpr (.inr rfl), hX⟩))
    · exact .inl (.inr ⟨-1, 1, ⟨by norm_num, (hroot_iff _).mpr (.inl rfl),
        (hroot_iff _).mpr (.inr rfl)⟩, hX⟩)

/-- For `n ≥ 2`, the solution set of $(X^2 - I)^n = O$ is the union of the five similarity orbits
`S(D(-1, -1))`, `S(D(1, 1))`, `S(J(-1))`, `S(J(1))`, and `S(D(-1, 1))`, which also equals the
solution set of $(X^2 - I)^2 = O$. -/
theorem scalarPolySolSet_X_sq_sub_one_pow_eq {n : ℕ} (hn : 2 ≤ n) :
    scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ n) =
        similarityOrbit (diagTwo (-1) (-1)) ∪ similarityOrbit (diagTwo 1 1) ∪
          similarityOrbit (jordanTwo (-1)) ∪ similarityOrbit (jordanTwo 1) ∪
          similarityOrbit (diagTwo (-1) 1) ∧
      scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ n) =
        scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2) :=
  ⟨scalarPolySolSet_X_sq_sub_one_pow_decomp hn,
    (scalarPolySolSet_X_sq_sub_one_pow_decomp hn).trans
      (scalarPolySolSet_X_sq_sub_one_pow_decomp le_rfl).symm⟩

private theorem pairwiseDisjoint_fin_cons {α : Type*} :
    ∀ {n : ℕ} (S : Set α) (v : Fin n → Set α),
      (∀ j, Disjoint S (v j)) →
      Set.PairwiseDisjoint (Set.univ : Set (Fin n)) v →
      Set.PairwiseDisjoint (Set.univ : Set (Fin (n + 1))) (Matrix.vecCons S v)
  | _, S, v, hS, hv, i, _, j, _, hij => by
    dsimp only [Function.onFun]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hS j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (hS i).symm
      | succ j =>
        simp only [Matrix.cons_val_succ]
        exact hv (Set.mem_univ i) (Set.mem_univ j) (fun h ↦ hij (congrArg Fin.succ h))

private theorem pairwiseDisjoint_fin_zero {α : Type*} :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 0)) (Matrix.vecEmpty : Fin 0 → Set α) :=
  fun i ↦ i.elim0

/-- The five similarity orbits decomposing $(X^2 - I)^n = O$ are pairwise disjoint. -/
theorem pairwiseDisjoint_X_sq_sub_one_pow_orbits :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 5))
      ![similarityOrbit (diagTwo (-1 : ℝ) (-1)),
        similarityOrbit (diagTwo (1 : ℝ) 1),
        similarityOrbit (jordanTwo (-1 : ℝ)),
        similarityOrbit (jordanTwo (1 : ℝ)),
        similarityOrbit (diagTwo (-1 : ℝ) 1)] := by
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨disjoint_similarityOrbit_diagTwo_self_iff.mpr (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _,
      disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _,
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _,
      disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _,
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨disjoint_similarityOrbit_jordanTwo_iff.mpr (by norm_num),
      disjoint_similarityOrbit_jordanTwo_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact disjoint_similarityOrbit_jordanTwo_diagTwo (by norm_num)
  exact pairwiseDisjoint_fin_cons _ _ (fun j ↦ j.elim0) pairwiseDisjoint_fin_zero

/-- The solution sets $S_1$ of $X^2 - I = O$ and $S_2$ of $(X^2 - I)^2 = O$ are distinct
(`S₁ ≠ S₂`), with `S₂ = S₁ ∪ S(J(-1)) ∪ S(J(1))` and `S₂ \ S₁ = S(J(-1)) ∪ S(J(1))`. -/
theorem scalarPolySolSet_X_sq_sub_one_sq_sdiff :
    let S₁ := scalarPolySolSet (Polynomial.X ^ 2 - 1)
    let S₂ := scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2)
    S₁ ≠ S₂ ∧
      S₂ = S₁ ∪ similarityOrbit (jordanTwo (-1)) ∪ similarityOrbit (jordanTwo 1) ∧
      S₂ \ S₁ = similarityOrbit (jordanTwo (-1)) ∪ similarityOrbit (jordanTwo 1) := by
  intro S₁ S₂
  have h1 := scalarPolySolSet_X_sq_sub_one_eq_orbit_union.1
  have h2 := (scalarPolySolSet_X_sq_sub_one_pow_eq (n := 2) le_rfl).1
  have hj1_mem : jordanTwo (1 : ℝ) ∈ S₂ := by
    change jordanTwo (1 : ℝ) ∈ scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2)
    rw [h2]; exact .inl (.inr (self_mem_similarityOrbit _))
  have hj1_not : jordanTwo (1 : ℝ) ∉ S₁ := by
    change jordanTwo (1 : ℝ) ∉ scalarPolySolSet (Polynomial.X ^ 2 - 1)
    rw [h1]
    rintro ((h | h) | h)
    · exact (pairwiseDisjoint_X_sq_sub_one_pow_orbits (Set.mem_univ (0 : Fin 5))
        (Set.mem_univ (3 : Fin 5)) (by decide)).notMem_of_mem_right
        (self_mem_similarityOrbit _) h
    · exact (pairwiseDisjoint_X_sq_sub_one_pow_orbits (Set.mem_univ (1 : Fin 5))
        (Set.mem_univ (3 : Fin 5)) (by decide)).notMem_of_mem_right
        (self_mem_similarityOrbit _) h
    · exact (pairwiseDisjoint_X_sq_sub_one_pow_orbits (Set.mem_univ (4 : Fin 5))
        (Set.mem_univ (3 : Fin 5)) (by decide)).notMem_of_mem_right
        (self_mem_similarityOrbit _) h
  refine ⟨fun heq ↦ hj1_not (heq ▸ hj1_mem), ?_, ?_⟩
  · change scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2) =
      scalarPolySolSet (Polynomial.X ^ 2 - 1) ∪ _ ∪ _
    rw [h1, h2]
    ext X
    simp only [Set.mem_union]
    tauto
  · change scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2) \
        scalarPolySolSet (Polynomial.X ^ 2 - 1) = _
    rw [h1, h2]
    ext X
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨((((hX | hX) | hX) | hX) | hX), hnot⟩
      · exact absurd (.inl (.inl hX)) hnot
      · exact absurd (.inl (.inr hX)) hnot
      · exact .inl hX
      · exact .inr hX
      · exact absurd (.inr hX) hnot
    · rintro (hX | hX)
      · refine ⟨.inl (.inl (.inr hX)), ?_⟩
        rintro ((h | h) | h)
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_sub_one_pow_orbits
            (Set.mem_univ (0 : Fin 5)) (Set.mem_univ (2 : Fin 5)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_sub_one_pow_orbits
            (Set.mem_univ (1 : Fin 5)) (Set.mem_univ (2 : Fin 5)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_sub_one_pow_orbits
            (Set.mem_univ (4 : Fin 5)) (Set.mem_univ (2 : Fin 5)) (by decide)) h hX
      · refine ⟨.inl (.inr hX), ?_⟩
        rintro ((h | h) | h)
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_sub_one_pow_orbits
            (Set.mem_univ (0 : Fin 5)) (Set.mem_univ (3 : Fin 5)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_sub_one_pow_orbits
            (Set.mem_univ (1 : Fin 5)) (Set.mem_univ (3 : Fin 5)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_sub_one_pow_orbits
            (Set.mem_univ (4 : Fin 5)) (Set.mem_univ (3 : Fin 5)) (by decide)) h hX

/-- The difference between the solution sets of $(X^2 - I)^2 = O$ and $X^2 - I = O$, namely
$S(J(-1)) \cup S(J(1))$, has covering dimension `2`. -/
theorem coveringDim_X_sq_sub_one_sq_sdiff :
    coveringDim ↥(scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2) \
        scalarPolySolSet (Polynomial.X ^ 2 - 1)) = 2 ∧
      coveringDim ↥(similarityOrbit (jordanTwo (-1 : ℝ)) ∪
        similarityOrbit (jordanTwo (1 : ℝ))) = 2 := by
  have hSdiff := scalarPolySolSet_X_sq_sub_one_sq_sdiff.2.2
  have hsub_orbit : similarityOrbit (jordanTwo (1 : ℝ)) ⊆
      similarityOrbit (jordanTwo (-1 : ℝ)) ∪ similarityOrbit (jordanTwo (1 : ℝ)) :=
    Set.subset_union_right
  have hsub_S2 : similarityOrbit (jordanTwo (-1 : ℝ)) ∪ similarityOrbit (jordanTwo (1 : ℝ)) ⊆
      scalarPolySolSet ((Polynomial.X ^ 2 - 1) ^ 2) := by
    rw [scalarPolySolSet_X_sq_sub_one_sq_sdiff.2.1]
    intro X hX
    rcases hX with h | h
    · exact .inl (.inr h)
    · exact .inr h
  have hdeg : (2 : ℕ) ≤ ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ 2).natDegree := by
    have hmon : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).Monic := by
      simpa using (Polynomial.monic_X_pow_sub_C (1 : ℝ) (by decide : 2 ≠ 0))
    rw [hmon.natDegree_pow]
    have hsub : (Polynomial.X ^ 2 - (1 : Polynomial ℝ)).natDegree = 2 := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℝ))
    omega
  have hlow : 2 ≤ coveringDim
      ↥(similarityOrbit (jordanTwo (-1 : ℝ)) ∪ similarityOrbit (jordanTwo (1 : ℝ))) := by
    rw [← coveringDim_similarityOrbit_jordanTwo 1]
    exact (Topology.IsEmbedding.inclusion hsub_orbit).coveringDim_le
  have hup : coveringDim
      ↥(similarityOrbit (jordanTwo (-1 : ℝ)) ∪ similarityOrbit (jordanTwo (1 : ℝ))) ≤ 2 := by
    rw [← coveringDim_scalarPolySolSet hdeg]
    exact (Topology.IsEmbedding.inclusion hsub_S2).coveringDim_le
  have heq : coveringDim
      ↥(similarityOrbit (jordanTwo (-1 : ℝ)) ∪ similarityOrbit (jordanTwo (1 : ℝ))) = 2 :=
    le_antisymm hup hlow
  exact ⟨hSdiff.symm ▸ heq, heq⟩

/-- The solution set of $X^2(X^2 - I) = O$ equals the union of the seven similarity orbits
`S(D(0, 0))`, `S(J(0))`, `S(D(-1, -1))`, `S(D(1, 1))`, `S(D(-1, 1))`, `S(D(-1, 0))`, and
`S(D(0, 1))`. -/
theorem scalarPolySolSet_X_sq_mul_X_sq_sub_one_eq :
    scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)) =
      similarityOrbit (diagTwo 0 0) ∪ similarityOrbit (jordanTwo 0) ∪
        similarityOrbit (diagTwo (-1) (-1)) ∪ similarityOrbit (diagTwo 1 1) ∪
        similarityOrbit (diagTwo (-1) 1) ∪ similarityOrbit (diagTwo (-1) 0) ∪
        similarityOrbit (diagTwo 0 1) := by
  let f : Polynomial ℝ := Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)
  have hbase_ne : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_arg (Polynomial.eval 0) h0; norm_num at this
  have hf_ne : f ≠ 0 := mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hbase_ne
  have hroot_iff : ∀ p : ℝ, f.IsRoot p ↔ p = -1 ∨ p = 0 ∨ p = 1 := fun p ↦ by
    simp only [f, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero]
    rw [← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg, one_pow]
    tauto
  have hmult_iff : ∀ p : ℝ, 2 ≤ f.rootMultiplicity p ↔ p = 0 := fun p ↦ by
    constructor
    · intro hp
      have hroot := (hroot_iff p).mp ((Polynomial.rootMultiplicity_pos hf_ne).mp
        (Nat.lt_of_lt_of_le zero_lt_two hp))
      rcases hroot with rfl | rfl | rfl
      · have hfac : f = (Polynomial.X - Polynomial.C (-1)) *
            (Polynomial.X ^ 2 * (Polynomial.X - 1)) := by simp [f]; ring
        have h1 : (Polynomial.X ^ 2 * (Polynomial.X - 1) : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
          have := congr_arg (Polynomial.eval (-1)) h0; norm_num at this
        have hrm := Polynomial.rootMultiplicity_mul
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero (-1)) h1) (x := -1)
        rw [← hfac] at hrm
        have hr0 : (Polynomial.X ^ 2 * (Polynomial.X - 1) : Polynomial ℝ).rootMultiplicity (-1) =
            0 :=
          Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]; norm_num)
        have hr1 : (Polynomial.X - Polynomial.C (-1 : ℝ)).rootMultiplicity (-1) = 1 :=
          Polynomial.rootMultiplicity_X_sub_C_self
        omega
      · rfl
      · have hfac : f = (Polynomial.X - Polynomial.C (1 : ℝ)) *
            (Polynomial.X ^ 2 * (Polynomial.X + 1)) := by simp [f]; ring
        have h1 : (Polynomial.X ^ 2 * (Polynomial.X + 1) : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
          have := congr_arg (Polynomial.eval 1) h0; norm_num at this
        have hrm := Polynomial.rootMultiplicity_mul
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) h1) (x := 1)
        rw [← hfac] at hrm
        have hr0 : (Polynomial.X ^ 2 * (Polynomial.X + 1) : Polynomial ℝ).rootMultiplicity 1 = 0 :=
          Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
        have hr1 : (Polynomial.X - Polynomial.C (1 : ℝ)).rootMultiplicity 1 = 1 :=
          Polynomial.rootMultiplicity_X_sub_C_self
        omega
    · rintro rfl
      refine (Polynomial.le_rootMultiplicity_iff hf_ne).mpr ?_
      dsimp only [f]
      exact dvd_mul_of_dvd_left (by simp) _
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      simp only [f, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X, mul_eq_zero,
        pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero] at haev
      rcases haev with hz | hsq
      · have him := congr_arg Complex.im hz
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, Complex.ofReal_re, zero_add, Complex.zero_im] at him
        linarith
      · have hfac : (((a : ℂ) + Complex.I * b) - 1) * (((a : ℂ) + Complex.I * b) + 1) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with h | h <;>
          (have him := congr_arg Complex.im h
           simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
             Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.ofReal_re, zero_add,
             Complex.one_im, sub_zero, add_zero, Complex.zero_im] at him
           linarith)
  rw [show scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)) =
      scalarPolySolSet f from rfl,
    scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne]
  ext X
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (((⟨p, hp, hX⟩ | ⟨p, hp, hX⟩) | ⟨p, q, ⟨hpq, hp, hq⟩, hX⟩) | ⟨a, b, hab, _⟩)
    · rcases (hroot_iff p).mp hp with rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inr hX))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl hX)))))
      · exact .inl (.inl (.inl (.inr hX)))
    · rw [(hmult_iff p).mp hp] at hX
      exact .inl (.inl (.inl (.inl (.inl (.inr hX)))))
    · rcases (hroot_iff p).mp hp with rfl | rfl | rfl <;>
        rcases (hroot_iff q).mp hq with rfl | rfl | rfl
      · exact absurd hpq (lt_irrefl _)
      · exact .inl (.inr hX)
      · exact .inl (.inl (.inr hX))
      · norm_num at hpq
      · exact absurd hpq (lt_irrefl _)
      · exact .inr hX
      · norm_num at hpq
      · norm_num at hpq
      · exact absurd hpq (lt_irrefl _)
    · exact absurd hab (hno_c a b)
  · rintro ((((((hX | hX) | hX) | hX) | hX) | hX) | hX)
    · exact .inl (.inl (.inl ⟨0, (hroot_iff 0).mpr (.inr (.inl rfl)), hX⟩))
    · exact .inl (.inl (.inr ⟨0, (hmult_iff 0).mpr rfl, hX⟩))
    · exact .inl (.inl (.inl ⟨-1, (hroot_iff _).mpr (.inl rfl), hX⟩))
    · exact .inl (.inl (.inl ⟨1, (hroot_iff _).mpr (.inr (.inr rfl)), hX⟩))
    · exact .inl (.inr ⟨-1, 1, ⟨by norm_num, (hroot_iff _).mpr (.inl rfl),
        (hroot_iff _).mpr (.inr (.inr rfl))⟩, hX⟩)
    · exact .inl (.inr ⟨-1, 0, ⟨by norm_num, (hroot_iff _).mpr (.inl rfl),
        (hroot_iff _).mpr (.inr (.inl rfl))⟩, hX⟩)
    · exact .inl (.inr ⟨0, 1, ⟨by norm_num, (hroot_iff _).mpr (.inr (.inl rfl)),
        (hroot_iff _).mpr (.inr (.inr rfl))⟩, hX⟩)

/-- The seven similarity orbits decomposing $X^2(X^2 - I) = O$ are pairwise disjoint. -/
theorem pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 7))
      ![similarityOrbit (diagTwo (0 : ℝ) 0),
        similarityOrbit (jordanTwo (0 : ℝ)),
        similarityOrbit (diagTwo (-1 : ℝ) (-1)),
        similarityOrbit (diagTwo (1 : ℝ) 1),
        similarityOrbit (diagTwo (-1 : ℝ) 1),
        similarityOrbit (diagTwo (-1 : ℝ) 0),
        similarityOrbit (diagTwo (0 : ℝ) 1)] := by
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _,
      disjoint_similarityOrbit_diagTwo_self_iff.mpr (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_iff.mpr (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨(disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _).symm,
      (disjoint_similarityOrbit_diagTwo_self_jordanTwo _ _).symm,
      disjoint_similarityOrbit_jordanTwo_diagTwo (by norm_num),
      disjoint_similarityOrbit_jordanTwo_diagTwo (by norm_num),
      disjoint_similarityOrbit_jordanTwo_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨disjoint_similarityOrbit_diagTwo_self_iff.mpr (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num),
      disjoint_similarityOrbit_diagTwo_self_diagTwo (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨(disjoint_similarityOrbit_diagTwo_iff_of_lt (by norm_num) (by norm_num)).mpr
        (by norm_num),
      (disjoint_similarityOrbit_diagTwo_iff_of_lt (by norm_num) (by norm_num)).mpr
        (by norm_num)⟩
  refine pairwiseDisjoint_fin_cons _ _ ?_ ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact (disjoint_similarityOrbit_diagTwo_iff_of_lt (by norm_num) (by norm_num)).mpr
      (by norm_num)
  exact pairwiseDisjoint_fin_cons _ _ (fun j ↦ j.elim0) pairwiseDisjoint_fin_zero

/-- The solution set $S$ of $X^2(X^2 - I) = O$ differs from $S_1 \cup S_2$ (the union of solution
sets of $X^2 = O$ and $X^2 - I = O$), satisfies
`S = S₁ ∪ S₂ ∪ S(D(-1, 0)) ∪ S(D(0, 1))`, and `S \ (S₁ ∪ S₂) = S(D(-1, 0)) ∪ S(D(0, 1))`. -/
theorem scalarPolySolSet_X_sq_mul_sdiff :
    let S := scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1))
    let S₁ := scalarPolySolSet (Polynomial.X ^ 2)
    let S₂ := scalarPolySolSet (Polynomial.X ^ 2 - 1)
    S ≠ S₁ ∪ S₂ ∧
      S = S₁ ∪ S₂ ∪ similarityOrbit (diagTwo (-1) 0) ∪ similarityOrbit (diagTwo 0 1) ∧
      S \ (S₁ ∪ S₂) = similarityOrbit (diagTwo (-1) 0) ∪ similarityOrbit (diagTwo 0 1) := by
  intro S S₁ S₂
  have hS := scalarPolySolSet_X_sq_mul_X_sq_sub_one_eq
  have hS1 := (scalarPolySolSet_X_pow_eq_orbit_union (n := 2) le_rfl).1
  have hS2 := scalarPolySolSet_X_sq_sub_one_eq_orbit_union.1
  have hd01_mem : diagTwo (0 : ℝ) 1 ∈ S := by
    change diagTwo (0 : ℝ) 1 ∈ scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1))
    rw [hS]; exact .inr (self_mem_similarityOrbit _)
  have hd01_not : diagTwo (0 : ℝ) 1 ∉ S₁ ∪ S₂ := by
    change diagTwo (0 : ℝ) 1 ∉
      scalarPolySolSet (Polynomial.X ^ 2) ∪ scalarPolySolSet (Polynomial.X ^ 2 - 1)
    rw [hS1, hS2]
    rintro ((h | h) | ((h | h) | h))
    · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
        (Set.mem_univ (0 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h
        (self_mem_similarityOrbit _)
    · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
        (Set.mem_univ (1 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h
        (self_mem_similarityOrbit _)
    · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
        (Set.mem_univ (2 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h
        (self_mem_similarityOrbit _)
    · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
        (Set.mem_univ (3 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h
        (self_mem_similarityOrbit _)
    · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
        (Set.mem_univ (4 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h
        (self_mem_similarityOrbit _)
  refine ⟨fun heq ↦ hd01_not (heq ▸ hd01_mem), ?_, ?_⟩
  · change scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)) =
      scalarPolySolSet (Polynomial.X ^ 2) ∪ scalarPolySolSet (Polynomial.X ^ 2 - 1) ∪ _ ∪ _
    rw [hS, hS1, hS2]
    ext X
    simp only [Set.mem_union]
    tauto
  · change scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)) \
        (scalarPolySolSet (Polynomial.X ^ 2) ∪ scalarPolySolSet (Polynomial.X ^ 2 - 1)) = _
    rw [hS, hS1, hS2]
    ext X
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨((((((hX | hX) | hX) | hX) | hX) | hX) | hX), hnot⟩
      · exact absurd (.inl (.inl hX)) hnot
      · exact absurd (.inl (.inr hX)) hnot
      · exact absurd (.inr (.inl (.inl hX))) hnot
      · exact absurd (.inr (.inl (.inr hX))) hnot
      · exact absurd (.inr (.inr hX)) hnot
      · exact .inl hX
      · exact .inr hX
    · rintro (hX | hX)
      · refine ⟨.inl (.inr hX), ?_⟩
        rintro ((h | h) | ((h | h) | h))
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (0 : Fin 7)) (Set.mem_univ (5 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (1 : Fin 7)) (Set.mem_univ (5 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (2 : Fin 7)) (Set.mem_univ (5 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (3 : Fin 7)) (Set.mem_univ (5 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (4 : Fin 7)) (Set.mem_univ (5 : Fin 7)) (by decide)) h hX
      · refine ⟨.inr hX, ?_⟩
        rintro ((h | h) | ((h | h) | h))
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (0 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (1 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (2 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (3 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h hX
        · exact Set.disjoint_left.mp (pairwiseDisjoint_X_sq_mul_X_sq_sub_one_orbits
            (Set.mem_univ (4 : Fin 7)) (Set.mem_univ (6 : Fin 7)) (by decide)) h hX

/-- The difference between the solution set of $X^2(X^2 - I) = O$ and the union of the solution sets
of $X^2 = O$ and $X^2 - I = O$, namely $S(D(-1, 0)) \cup S(D(0, 1))$, has covering dimension `2`. -/
theorem coveringDim_X_sq_mul_sdiff :
    coveringDim ↥(scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)) \
        (scalarPolySolSet (Polynomial.X ^ 2) ∪ scalarPolySolSet (Polynomial.X ^ 2 - 1))) = 2 ∧
      coveringDim ↥(similarityOrbit (diagTwo (-1 : ℝ) 0) ∪
        similarityOrbit (diagTwo (0 : ℝ) 1)) = 2 := by
  have hSdiff := scalarPolySolSet_X_sq_mul_sdiff.2.2
  have hsub_orbit : similarityOrbit (diagTwo (0 : ℝ) 1) ⊆
      similarityOrbit (diagTwo (-1 : ℝ) 0) ∪ similarityOrbit (diagTwo (0 : ℝ) 1) :=
    Set.subset_union_right
  have hsub_S : similarityOrbit (diagTwo (-1 : ℝ) 0) ∪ similarityOrbit (diagTwo (0 : ℝ) 1) ⊆
      scalarPolySolSet (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)) := by
    rw [scalarPolySolSet_X_sq_mul_sdiff.2.1]
    intro X hX
    rcases hX with h | h
    · exact .inl (.inr h)
    · exact .inr h
  have hdeg : (2 : ℕ) ≤ (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1 : Polynomial ℝ)).natDegree := by
    have hmon1 : (Polynomial.X ^ 2 : Polynomial ℝ).Monic := Polynomial.monic_X_pow 2
    have hmon2 : (Polynomial.X ^ 2 - (1 : Polynomial ℝ)).Monic := by
      simpa using (Polynomial.monic_X_pow_sub_C (1 : ℝ) (by decide : 2 ≠ 0))
    rw [Polynomial.natDegree_mul' (by
      rw [hmon1.leadingCoeff, hmon2.leadingCoeff, mul_one]; exact one_ne_zero)]
    have h2 : (Polynomial.X ^ 2 - (1 : Polynomial ℝ)).natDegree = 2 := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℝ))
    simp [h2]
  have hlow : 2 ≤ coveringDim
      ↥(similarityOrbit (diagTwo (-1 : ℝ) 0) ∪ similarityOrbit (diagTwo (0 : ℝ) 1)) := by
    rw [← coveringDim_similarityOrbit_diagTwo (by norm_num : (0 : ℝ) ≠ 1)]
    exact (Topology.IsEmbedding.inclusion hsub_orbit).coveringDim_le
  have hup : coveringDim
      ↥(similarityOrbit (diagTwo (-1 : ℝ) 0) ∪ similarityOrbit (diagTwo (0 : ℝ) 1)) ≤ 2 := by
    rw [← coveringDim_scalarPolySolSet hdeg]
    exact (Topology.IsEmbedding.inclusion hsub_S).coveringDim_le
  have heq : coveringDim
      ↥(similarityOrbit (diagTwo (-1 : ℝ) 0) ∪ similarityOrbit (diagTwo (0 : ℝ) 1)) = 2 :=
    le_antisymm hup hlow
  exact ⟨hSdiff.symm ▸ heq, heq⟩

end Examples

/-! ### Section 7 `matrixPolySolSet` dimension witnesses and errata counterexamples -/

section WitnessesAndErrata

private theorem matrixPolySolSet_two_neg_eq (C : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixPolySolSet 2 ![-C, (0 : Matrix (Fin 2) (Fin 2) ℝ)] =
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = C} := by
  ext X
  simp only [mem_matrixPolySolSet_iff, evalMonicMatrixPoly_def, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one,
    Matrix.mul_one, zero_mul, add_zero, neg_mul, Set.mem_ofPred_eq, sub_eq_zero,
    ← sub_eq_add_neg]

/-- The empty solution set of $X^2 + (- \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}) = O$ in
`matrixPolySolSet` has covering dimension `⊥` (`-1`). -/
theorem coveringDim_matrixPolySolSet_sq_eq_matTwo_zero_one_zero_zero :
    coveringDim ↥(matrixPolySolSet 2 ![-(matTwo (0 : ℝ) 1 0 0), 0]) = ⊥ := by
  rw [matrixPolySolSet_two_neg_eq]
  exact coveringDim_sq_eq_matTwo_zero_one_zero_zero

/-- The finite two-element solution set of $X^2 - \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix} = O$
in `matrixPolySolSet` has covering dimension `0`. -/
theorem coveringDim_matrixPolySolSet_sq_eq_matTwo_one_one_zero_zero :
    coveringDim ↥(matrixPolySolSet 2 ![-(matTwo (1 : ℝ) 1 0 0), 0]) = 0 := by
  rw [matrixPolySolSet_two_neg_eq]
  exact coveringDim_sq_eq_matTwo_one_one_zero_zero

/-- The finite four-element solution set of $X^2 - \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix} = O$
in `matrixPolySolSet` has covering dimension `0`. -/
theorem coveringDim_matrixPolySolSet_sq_eq_matTwo_one_zero_zero_two :
    coveringDim ↥(matrixPolySolSet 2 ![-(matTwo (1 : ℝ) 0 0 2), 0]) = 0 := by
  rw [matrixPolySolSet_two_neg_eq]
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | X ^ 2 = matTwo 1 0 0 2}
  have _ : Finite ↥S := finite_sq_eq_matTwo_one_zero_zero_two
  have hpos : 0 < S.ncard := by rw [ncard_sq_eq_matTwo_one_zero_zero_two]; norm_num
  have _ : Nonempty ↥S := ((Set.ncard_pos finite_sq_eq_matTwo_one_zero_zero_two).mp hpos).to_subtype
  exact coveringDim_eq_zero_of_finite_of_t1Space ↥S

private theorem not_exists_subset_homeomorph_euclideanTwo_of_subsingleton
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hsub : S.Subsingleton) :
    ¬ ∃ T ⊆ S, Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨T, hTS, ⟨e⟩⟩
  have hT_sub : Subsingleton ↥T := ⟨fun x y ↦ Subtype.ext (hsub (hTS x.2) (hTS y.2))⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hne : v₀ ≠ v₁ := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [v₀, v₁] at h0
  exact hne (e.symm.injective (Subsingleton.elim _ _))

/-- When `p = q = 0`, the similarity orbit of `diagTwo 0 0` has covering dimension `0 ≠ 2` and
contains no subset homeomorphic to `EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum_cor_about_S_diagTwo_equal :
    coveringDim ↥(similarityOrbit (diagTwo (0 : ℝ) 0)) ≠ 2 ∧
      ¬ ∃ T ⊆ similarityOrbit (diagTwo (0 : ℝ) 0),
        Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨by rw [coveringDim_similarityOrbit_diagTwo_self]; norm_num, ?_⟩
  rw [similarityOrbit_diagTwo_self]
  exact not_exists_subset_homeomorph_euclideanTwo_of_subsingleton Set.subsingleton_singleton

/-- For `(a, b) = (1, 0)`, `a ^ 2 + b ^ 2 ≠ 0` holds, yet `rotScaleTwo 1 0 = 1` has similarity orbit
of covering dimension `0 ≠ 2` with no subset homeomorphic to `EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum_cor_about_S_rotScaleTwo_zero_imag :
    (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 ∧
      coveringDim ↥(similarityOrbit (rotScaleTwo (1 : ℝ) 0)) ≠ 2 ∧
      ¬ ∃ T ⊆ similarityOrbit (rotScaleTwo (1 : ℝ) 0),
        Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have horb : similarityOrbit (rotScaleTwo (1 : ℝ) 0) = {diagTwo (1 : ℝ) 1} := by
    rw [rotScaleTwo_zero_right, similarityOrbit_diagTwo_self]
  have hdim : coveringDim ↥(similarityOrbit (rotScaleTwo (1 : ℝ) 0)) = 0 := by
    rw [rotScaleTwo_zero_right, coveringDim_similarityOrbit_diagTwo_self]
  refine ⟨by norm_num, by rw [hdim]; norm_num, ?_⟩
  rw [horb]
  exact not_exists_subset_homeomorph_euclideanTwo_of_subsingleton Set.subsingleton_singleton

/-- For the rank-one matrix $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ ($A \neq 0$,
$\det A = 0$) and `(a₁, a₀) = (0, 1)` ($-a_1^2 + 4a_0 > 0$), the homogeneous equation
$(X + \frac{a_1}{2} I)^2 + (-\frac{a_1^2}{4} + a_0) I = 0$ has solutions whereas
`quadScalarRhsSolSet 0 1 A` is empty. -/
theorem erratum_cor_6_3_line_532_non_equiv :
    let A : Matrix (Fin 2) (Fin 2) ℝ := matTwo 1 0 0 0
    A ≠ 0 ∧ A.det = 0 ∧ 0 < -(0 : ℝ) ^ 2 + 4 * 1 ∧
      {X : Matrix (Fin 2) (Fin 2) ℝ |
          (X + ((0 : ℝ) / 2) • 1) ^ 2 + (-(0 : ℝ) ^ 2 / 4 + 1) • 1 = 0} ≠
        quadScalarRhsSolSet 0 1 A := by
  intro A
  have hA_ne : A ≠ 0 := by
    intro h0; have := congr_fun₂ h0 0 0; norm_num [A] at this
  have hA_det : A.det = 0 := by simp [A]
  have hne : {X : Matrix (Fin 2) (Fin 2) ℝ |
        (X + ((0 : ℝ) / 2) • 1) ^ 2 + (-(0 : ℝ) ^ 2 / 4 + 1) • 1 = 0} ≠
      quadScalarRhsSolSet 0 1 A := by
    intro heq
    have hmem_hom : rotScaleTwo (0 : ℝ) 1 ∈ {X : Matrix (Fin 2) (Fin 2) ℝ |
        (X + ((0 : ℝ) / 2) • 1) ^ 2 + (-(0 : ℝ) ^ 2 / 4 + 1) • 1 = 0} := by
      simp [rotScaleTwo_def, sq_matTwo, one_eq_matTwo, add_matTwo]
    have hmem_rhs : rotScaleTwo (0 : ℝ) 1 ∈ quadScalarRhsSolSet 0 1 A := heq ▸ hmem_hom
    rw [quadScalarRhsSolSet_eq_empty_of_disc_pos hA_ne hA_det (by norm_num)] at hmem_rhs
    exact hmem_rhs
  exact ⟨hA_ne, hA_det, by norm_num, hne⟩

end WitnessesAndErrata

end Papers.arxiv_2506_07689
