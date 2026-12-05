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

public import Cslib.Probability.PMF
public import Papers.arxiv_2503_21222.QuboIsing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement 2: Monotonicity of Expected Feasible Samples (Appendix D)

This module formalizes Statement 2 (`main.tex:613-629`) of Czégel and G.-Tóth
(`arXiv:2503.21222`):

* the low-energy region `S_{RQP^{(i)}} = {x ∈ {0, 1}ⁿ | RQP^{(i)}(x) < M}` (`main.tex:618`) and
  its exact relationship to the relaxed BLP feasible set `{x ∈ {0, 1}ⁿ | Â^{(i)} x = b̂^{(i)}}`
  (including a counterexample showing they can differ if `c` has negative entries, and sufficient
  conditions `c ≥ 0`, `∑ c_i < M`, `κ ≥ 1` under which they coincide);
* exact derivation of `\eqref{eq:piXi}` (`main.tex:621`),
  `π(X^{(i)}) = q |S_BLP ∩ S| / |S|` (and `= q |S_BLP| / |S|` when `S_BLP ⊆ S`), directly from
  the uniform distribution on `S^q` and `PMF.uniformOfFinset`;
* **Statement 2** (`statement2_rqp_cutoff` and `statement2_relaxed_feasible`): monotonicity
  `π(X^{(i)}) ≤ π(X^{(i+1)})` across successive constraint-generation iterations;
* a concrete non-vacuity witness on a 2-variable Weighted Exact Cover BLP where
  `π(X^{(0)}) = 5 < 10 = π(X^{(1)})`.
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

namespace BLP

variable {m n : ℕ}

/-! ### Low-energy region `S_{RQP}` vs relaxed BLP feasible region -/

/-- Low-energy sublevel set `S_{RQP^{(i)}} = {x ∈ {0, 1}ⁿ | RQP^{(i)}(x) < M}`
(`main.tex:613, 618`). -/
noncomputable def rqpFeasibleSet (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun x ↦ P.rqpEval M I x < M)

@[simp] theorem mem_rqpFeasibleSet (P : BLP m n) (M : ℝ) (I : Finset (Fin m))
    (x : Fin n → Bool) :
    x ∈ P.rqpFeasibleSet M I ↔ P.rqpEval M I x < M := by
  classical
  simp [rqpFeasibleSet]

/-- Adding constraints monotonically shrinks the low-energy region `S_{RQP}` whenever `M ≥ 0`
(`main.tex:623`). -/
theorem rqpFeasibleSet_antitone (P : BLP m n) {M : ℝ} (hM : 0 ≤ M) {I I' : Finset (Fin m)}
    (hI : I ⊆ I') :
    P.rqpFeasibleSet M I' ⊆ P.rqpFeasibleSet M I := by
  intro x hx
  rw [mem_rqpFeasibleSet] at hx ⊢
  exact lt_of_le_of_lt (P.rqpEval_mono hM hI x) hx

/-- The intersection `S_BLP ∩ S_{RQP^{(i)}}` depends only on `c` and `M`, not on `I`. -/
theorem feasibleSet_inter_rqpFeasibleSet_eq (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    P.feasibleSet ∩ P.rqpFeasibleSet M I =
      by classical exact P.feasibleSet.filter (fun x ↦ P.objective x < M) := by
  classical
  ext x
  simp only [Finset.mem_inter, mem_feasibleSet, mem_rqpFeasibleSet, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hlt⟩
    rw [P.rqpEval_of_isFeasible M I hx] at hlt
    exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    rw [P.rqpEval_of_isFeasible M I hx]
    exact ⟨hx, hlt⟩

/-- If every BLP-feasible solution has objective `< M`, then `S_BLP ⊆ S_{RQP^{(i)}}`. -/
theorem feasibleSet_subset_rqpFeasibleSet (P : BLP m n) {M : ℝ} (I : Finset (Fin m))
    (hM : ∀ x : Fin n → Bool, P.IsFeasible x → P.objective x < M) :
    P.feasibleSet ⊆ P.rqpFeasibleSet M I := by
  intro x hx
  rw [mem_feasibleSet] at hx
  rw [mem_rqpFeasibleSet, P.rqpEval_of_isFeasible M I hx]
  exact hM x hx

/-- Any `M > ∑_i |c_i|` guarantees `S_BLP ⊆ S_{RQP^{(i)}}` for every active set `I`. -/
theorem feasibleSet_subset_rqpFeasibleSet_of_sum_abs_lt (P : BLP m n) {M : ℝ} (I : Finset (Fin m))
    (hM : ∑ i : Fin n, |P.c i| < M) :
    P.feasibleSet ⊆ P.rqpFeasibleSet M I := by
  refine P.feasibleSet_subset_rqpFeasibleSet I fun x _ ↦ ?_
  have hobj : P.objective x ≤ ∑ i : Fin n, |P.c i| := by
    rw [objective_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases hx : x i
    · simp [hx]
    · simp [hx, le_abs_self]
  exact lt_of_le_of_lt hobj hM

/-- When `c ≥ 0`, `∑ c_i < M`, and every infeasible point of `P.relaxed I` has squared residual
at least `1` (in particular for integer `A, b`), the energy sublevel set `S_{RQP^{(i)}}` equals
the relaxed BLP feasible region `(P.relaxed I).feasibleSet`. -/
theorem rqpFeasibleSet_eq_relaxed_feasibleSet (P : BLP m n) {M : ℝ} (I : Finset (Fin m))
    (hc : ∀ i : Fin n, 0 ≤ P.c i) (hM : ∑ i : Fin n, P.c i < M)
    (hpen : ∀ x : Fin n → Bool, ¬ (P.relaxed I).IsFeasible x → 1 ≤ (P.relaxed I).penaltySq x) :
    P.rqpFeasibleSet M I = (P.relaxed I).feasibleSet := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hc i) hM
  ext x
  rw [mem_rqpFeasibleSet, mem_feasibleSet, P.rqpEval_eq M I x]
  constructor
  · intro hlt
    by_contra hnf
    have hobj_nonneg : 0 ≤ P.objective x := by
      rw [objective_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (toBinary_nonneg x i)
    have h1 : 1 ≤ (P.relaxed I).penaltySq x := hpen x hnf
    nlinarith
  · intro hfeas
    rw [penaltySq_eq_zero_of_feasible _ hfeas, mul_zero, add_zero]
    have hle : P.objective x ≤ ∑ i : Fin n, P.c i := by
      rw [objective_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (toBinary_le_one x i) (hc i)
      simpa using this
    exact lt_of_le_of_lt hle hM

/-! ### Uniform sampling and expected feasible count `π(X)` (`\eqref{eq:piXi}`) -/

/-- Single-sample probability that a uniform draw from `S` (via
`Cslib.Probability.PMF.uniformOfFinset`) is feasible for `(BLP)` (`main.tex:618`). -/
noncomputable def singleSampleFeasibleProb (P : BLP m n) (S : Finset (Fin n → Bool))
    (hS : S.Nonempty) : ℝ :=
  ((Cslib.Probability.PMF.uniformOfFinset S hS).toOuterMeasure
    (P.feasibleSet : Set (Fin n → Bool))).toReal

/-- Exact formula `|S_BLP ∩ S| / |S|` for a single uniform sample from `S` (`main.tex:618`). -/
theorem singleSampleFeasibleProb_eq (P : BLP m n) (S : Finset (Fin n → Bool))
    (hS : S.Nonempty) :
    P.singleSampleFeasibleProb S hS = ((P.feasibleSet ∩ S).card : ℝ) / (S.card : ℝ) := by
  classical
  rw [singleSampleFeasibleProb, PMF.toOuterMeasure_apply_fintype]
  have hsum :
      (∑ x : Fin n → Bool,
          (P.feasibleSet : Set (Fin n → Bool)).indicator
            (Cslib.Probability.PMF.uniformOfFinset S hS) x) =
        ((P.feasibleSet ∩ S).card : ENNReal) * ((S.card : ENNReal)⁻¹) := by
    calc
      (∑ x : Fin n → Bool,
          (P.feasibleSet : Set (Fin n → Bool)).indicator
            (Cslib.Probability.PMF.uniformOfFinset S hS) x)
          = ∑ _x ∈ P.feasibleSet ∩ S, ((S.card : ENNReal)⁻¹) := by
            rw [← Finset.sum_subset (Finset.subset_univ (P.feasibleSet ∩ S))]
            · refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Finset.mem_inter] at hx
              simp [Set.indicator, hx.1, hx.2, Cslib.Probability.PMF.uniformOfFinset_apply]
            · intro x _ hx
              rw [Finset.mem_inter] at hx
              by_cases h1 : x ∈ P.feasibleSet
              · have h2 : x ∉ S := fun h2 ↦ hx ⟨h1, h2⟩
                simp [Set.indicator, h1, h2, Cslib.Probability.PMF.uniformOfFinset_apply]
              · simp [Set.indicator, h1]
      _ = ((P.feasibleSet ∩ S).card : ENNReal) * ((S.card : ENNReal)⁻¹) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Expected number `π(X)` of BLP-feasible samples among `q` i.i.d. uniform draws from `S`
(`main.tex:613-622`), defined directly as the expectation over the product sample space `S^q`. -/
noncomputable def expectedFeasibleCount (P : BLP m n) (q : ℕ) (S : Finset (Fin n → Bool)) : ℝ :=
  by
    classical
    exact (∑ X ∈ Fintype.piFinset (fun _ : Fin q ↦ S),
      ((Finset.univ.filter (fun l : Fin q ↦ P.IsFeasible (X l))).card : ℝ)) /
        (S.card : ℝ) ^ q

/-- **Equation `\eqref{eq:piXi}`** (`main.tex:621`): for any nonempty finite sample set `S`,
the expected number of BLP-feasible samples out of `q` i.i.d. uniform draws from `S` is
`q * |S_BLP ∩ S| / |S|`. -/
theorem expectedFeasibleCount_eq (P : BLP m n) (q : ℕ) {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) :
    P.expectedFeasibleCount q S =
      (q : ℝ) * ((P.feasibleSet ∩ S).card : ℝ) / (S.card : ℝ) := by
  classical
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hScard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hScard_pos
  rw [expectedFeasibleCount]
  cases q with
  | zero =>
    simp
  | succ q' =>
    have hsum_swap :
        (∑ X ∈ Fintype.piFinset (fun _ : Fin (q' + 1) ↦ S),
            ((Finset.univ.filter (fun l : Fin (q' + 1) ↦ P.IsFeasible (X l))).card : ℝ)) =
          ∑ l : Fin (q' + 1),
            (((Fintype.piFinset (fun _ : Fin (q' + 1) ↦ S)).filter
              (fun X ↦ P.IsFeasible (X l))).card : ℝ) := by
      have hinner (X : Fin (q' + 1) → Fin n → Bool) :
          ((Finset.univ.filter (fun l : Fin (q' + 1) ↦ P.IsFeasible (X l))).card : ℝ) =
            ∑ l : Fin (q' + 1), if P.IsFeasible (X l) then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      split_ifs <;> simp
    have hcoord (l : Fin (q' + 1)) :
        ((Fintype.piFinset (fun _ : Fin (q' + 1) ↦ S)).filter
          (fun X ↦ P.IsFeasible (X l))).card =
          (P.feasibleSet ∩ S).card * S.card ^ q' := by
      have hfilt :
          (Fintype.piFinset (fun _ : Fin (q' + 1) ↦ S)).filter
              (fun X ↦ P.IsFeasible (X l)) =
            Fintype.piFinset (fun k : Fin (q' + 1) ↦ if k = l then P.feasibleSet ∩ S else S) := by
        ext X
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hXS, hXl⟩ k
          by_cases hk : k = l
          · subst hk
            simp only [↓reduceIte, Finset.mem_inter, mem_feasibleSet]
            exact ⟨hXl, hXS k⟩
          · simp [hk, hXS k]
        · intro hX
          constructor
          · intro k
            have hk := hX k
            by_cases hkl : k = l
            · subst hkl
              simp only [↓reduceIte, Finset.mem_inter] at hk
              exact hk.2
            · simpa [hkl] using hk
          · have hl := hX l
            simp only [↓reduceIte, Finset.mem_inter, mem_feasibleSet] at hl
            exact hl.1
      rw [hfilt, Fintype.card_piFinset]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp only [↓reduceIte]
      congr 1
      have hprod :
          ∏ k ∈ Finset.univ.erase l, (if k = l then P.feasibleSet ∩ S else S).card =
            ∏ _k ∈ Finset.univ.erase l, S.card := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne : k ≠ l := (Finset.mem_erase.mp hk).1
        simp [hne]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hsum_swap]
    simp_rw [hcoord]
    simp only [Nat.cast_mul, Nat.cast_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [pow_succ']
    field_simp [hScard_ne]

/-- **Equation `\eqref{eq:piXi}` when `S_BLP ⊆ S`** (`main.tex:621`):
`π(X) = q * |S_BLP| / |S|`. -/
theorem expectedFeasibleCount_eq_of_subset (P : BLP m n) (q : ℕ) {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hsub : P.feasibleSet ⊆ S) :
    P.expectedFeasibleCount q S = (q : ℝ) * (P.feasibleSet.card : ℝ) / (S.card : ℝ) := by
  rw [P.expectedFeasibleCount_eq q hS, Finset.inter_eq_left.mpr hsub]

/-- **Statement 2 (energy-cutoff form)** (`main.tex:613-629`): for `M ≥ 0` and successive
constraint sets `I ⊆ I'` with `S_{RQP^{(i+1)}}` nonempty, the expected number of BLP-feasible
samples among `q` uniform draws from `S_{RQP}` is monotonically nondecreasing:
`π(X^{(i)}) ≤ π(X^{(i+1)})`. -/
theorem statement2_rqp_cutoff (P : BLP m n) (q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {I I' : Finset (Fin m)} (hI : I ⊆ I') (hI'_nonempty : (P.rqpFeasibleSet M I').Nonempty) :
    P.expectedFeasibleCount q (P.rqpFeasibleSet M I) ≤
      P.expectedFeasibleCount q (P.rqpFeasibleSet M I') := by
  have hsub : P.rqpFeasibleSet M I' ⊆ P.rqpFeasibleSet M I := P.rqpFeasibleSet_antitone hM hI
  have hI_nonempty : (P.rqpFeasibleSet M I).Nonempty := hI'_nonempty.mono hsub
  rw [P.expectedFeasibleCount_eq q hI_nonempty, P.expectedFeasibleCount_eq q hI'_nonempty]
  have hinter :
      P.feasibleSet ∩ P.rqpFeasibleSet M I = P.feasibleSet ∩ P.rqpFeasibleSet M I' := by
    rw [P.feasibleSet_inter_rqpFeasibleSet_eq M I, P.feasibleSet_inter_rqpFeasibleSet_eq M I']
  rw [hinter]
  have hcard_pos : (0 : ℝ) < ((P.rqpFeasibleSet M I').card : ℝ) :=
    Nat.cast_pos.mpr hI'_nonempty.card_pos
  have hcard_le : ((P.rqpFeasibleSet M I').card : ℝ) ≤ ((P.rqpFeasibleSet M I).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hnum_nonneg : 0 ≤ (q : ℝ) * ((P.feasibleSet ∩ P.rqpFeasibleSet M I').card : ℝ) := by
    positivity
  exact div_le_div_of_nonneg_left hnum_nonneg hcard_pos hcard_le

/-- **Statement 2 (relaxed-BLP feasible region form)** (`main.tex:613-629`): for successive
constraint sets `I ⊆ I'` with `(P.relaxed I').feasibleSet` nonempty, the expected number of
BLP-feasible samples among `q` uniform draws from the relaxed feasible region satisfies
`π(X^{(i)}) ≤ π(X^{(i+1)})`. -/
theorem statement2_relaxed_feasible (P : BLP m n) (q : ℕ) {I I' : Finset (Fin m)} (hI : I ⊆ I')
    (hI'_nonempty : (P.relaxed I').feasibleSet.Nonempty) :
    P.expectedFeasibleCount q (P.relaxed I).feasibleSet ≤
      P.expectedFeasibleCount q (P.relaxed I').feasibleSet := by
  have hsub : (P.relaxed I').feasibleSet ⊆ (P.relaxed I).feasibleSet :=
    P.feasibleSet_relaxed_antitone hI
  have hI_nonempty : (P.relaxed I).feasibleSet.Nonempty := hI'_nonempty.mono hsub
  rw [P.expectedFeasibleCount_eq_of_subset q hI_nonempty (P.feasibleSet_subset_relaxed I),
    P.expectedFeasibleCount_eq_of_subset q hI'_nonempty (P.feasibleSet_subset_relaxed I')]
  have hcard_pos : (0 : ℝ) < ((P.relaxed I').feasibleSet.card : ℝ) :=
    Nat.cast_pos.mpr hI'_nonempty.card_pos
  have hcard_le :
      ((P.relaxed I').feasibleSet.card : ℝ) ≤ ((P.relaxed I).feasibleSet.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hnum_nonneg : 0 ≤ (q : ℝ) * (P.feasibleSet.card : ℝ) := by positivity
  exact div_le_div_of_nonneg_left hnum_nonneg hcard_pos hcard_le

end BLP

/-- Counterexample showing that without `c ≥ 0`, the energy cutoff `RQP(x) < M` can admit
infeasible points (`S_{RQP} ≠ S_{relaxed}`) even when `A, b` are integer-valued and
`M > ∑ |c_i|`. -/
theorem rqpFeasibleSet_ne_relaxed_counterexample :
    ∃ (P : BLP 1 1) (M : ℝ) (x : Fin 1 → Bool),
      (∑ i : Fin 1, |P.c i| < M) ∧
      ¬ (P.relaxed Finset.univ).IsFeasible x ∧
      x ∈ P.rqpFeasibleSet M Finset.univ ∧
      P.rqpFeasibleSet M Finset.univ ≠ (P.relaxed Finset.univ).feasibleSet := by
  let P : BLP 1 1 := ⟨fun _ ↦ -10, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let x : Fin 1 → Bool := fun _ ↦ true
  have hnf : ¬ (P.relaxed Finset.univ).IsFeasible x := by
    rw [BLP.relaxed_univ, BLP.isFeasible_iff_forall]
    intro h
    have h0 := h 0
    simp [P, x, Matrix.mulVec, dotProduct] at h0
  have hmem : x ∈ P.rqpFeasibleSet 11 Finset.univ := by
    rw [BLP.mem_rqpFeasibleSet, P.rqpEval_eq 11 Finset.univ x, BLP.relaxed_univ,
      BLP.objective_eq_sum, BLP.penaltySq_eq_sum_sq]
    simp [P, x, Matrix.mulVec, dotProduct]
  refine ⟨P, 11, x, ?_, hnf, hmem, ?_⟩
  · simp [P]
    norm_num
  · intro heq
    have : x ∈ (P.relaxed Finset.univ).feasibleSet := heq ▸ hmem
    exact hnf (BLP.mem_feasibleSet.mp this)

/-- Non-degenerate intended-domain witness for Statement 2 (`main.tex:613-629`): on the 2-variable
Weighted Exact Cover BLP `min {x₁ + 2 x₂ | x₁ + x₂ = 1}` with `M = 4 > |1| + |2|` and `q = 10`,
the energy sublevel sets coincide with the relaxed feasible regions and the expected feasible
sample count strictly increases from `5` (iteration `0`) to `10` (iteration `1`). -/
theorem statement2_nonvacuity :
    ∃ (P : BLP 1 2) (M : ℝ) (q : ℕ),
      0 < M ∧
      (∑ i : Fin 2, |P.c i| < M) ∧
      P.rqpFeasibleSet M ∅ = (P.relaxed ∅).feasibleSet ∧
      P.rqpFeasibleSet M Finset.univ = (P.relaxed Finset.univ).feasibleSet ∧
      P.expectedFeasibleCount q (P.rqpFeasibleSet M ∅) = 5 ∧
      P.expectedFeasibleCount q (P.rqpFeasibleSet M Finset.univ) = 10 ∧
      P.expectedFeasibleCount q (P.rqpFeasibleSet M ∅) <
        P.expectedFeasibleCount q (P.rqpFeasibleSet M Finset.univ) := by
  let P : BLP 1 2 := ⟨![1, 2], Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
  have hc : ∀ i : Fin 2, 0 ≤ P.c i := by
    intro i; fin_cases i <;> simp [P]
  have hsum : ∑ i : Fin 2, P.c i < 4 := by
    rw [Fin.sum_univ_two]; simp [P]; norm_num
  have hsum_abs : ∑ i : Fin 2, |P.c i| < 4 := by
    rw [Fin.sum_univ_two]; simp [P]; norm_num
  have hAx (x : Fin 2 → Bool) : (P.A *ᵥ toBinary x) 0 = toBinary x 0 + toBinary x 1 := by
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfeas_iff (x : Fin 2 → Bool) : P.IsFeasible x ↔ x 0 ≠ x 1 := by
    rw [BLP.isFeasible_iff_forall, Fin.forall_fin_one, hAx]
    change toBinary x 0 + toBinary x 1 = 1 ↔ x 0 ≠ x 1
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  have hpen_univ (x : Fin 2 → Bool) (hx : ¬ (P.relaxed Finset.univ).IsFeasible x) :
      1 ≤ (P.relaxed Finset.univ).penaltySq x := by
    rw [BLP.relaxed_univ, hfeas_iff] at hx
    rw [BLP.relaxed_univ, BLP.penaltySq_eq_sum_sq, Fin.sum_univ_one, hAx]
    change 1 ≤ (toBinary x 0 + toBinary x 1 - 1) ^ 2
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] at hx ⊢
  have hpen_empty (x : Fin 2 → Bool) (hx : ¬ (P.relaxed ∅).IsFeasible x) :
      1 ≤ (P.relaxed ∅).penaltySq x := by
    exfalso
    exact hx ((P.isFeasible_relaxed_iff ∅ x).mpr fun _ hj ↦ (Finset.notMem_empty _ hj).elim)
  have heq0 : P.rqpFeasibleSet 4 ∅ = (P.relaxed ∅).feasibleSet :=
    P.rqpFeasibleSet_eq_relaxed_feasibleSet ∅ hc hsum hpen_empty
  have heq1 : P.rqpFeasibleSet 4 Finset.univ = (P.relaxed Finset.univ).feasibleSet :=
    P.rqpFeasibleSet_eq_relaxed_feasibleSet Finset.univ hc hsum hpen_univ
  have hrel0_univ : (P.relaxed ∅).feasibleSet = Finset.univ := by
    ext x
    simp [BLP.isFeasible_relaxed_iff]
  have hcard0 : (P.relaxed ∅).feasibleSet.card = 4 := by
    rw [hrel0_univ, Finset.card_univ, Fintype.card_pi]
    simp
  have hfeas_set : P.feasibleSet = {![true, false], ![false, true]} := by
    ext x
    rw [BLP.mem_feasibleSet, hfeas_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      cases h0 : x 0 <;> cases h1 : x 1
      · exact (hne (h0.trans h1.symm)).elim
      · right; funext i; fin_cases i <;> simp [h0, h1]
      · left; funext i; fin_cases i <;> simp [h0, h1]
      · exact (hne (h0.trans h1.symm)).elim
    · rintro (rfl | rfl) <;> simp
  have hcard_feas : P.feasibleSet.card = 2 := by
    rw [hfeas_set, Finset.card_pair]
    intro h
    have := congrFun h 0
    simp at this
  have hne0 : (P.relaxed ∅).feasibleSet.Nonempty := Finset.card_pos.mp (by omega)
  have hne1 : (P.relaxed Finset.univ).feasibleSet.Nonempty := by
    rw [BLP.relaxed_univ]
    exact Finset.card_pos.mp (by omega)
  have hpi0 : P.expectedFeasibleCount 10 (P.rqpFeasibleSet 4 ∅) = 5 := by
    rw [heq0, P.expectedFeasibleCount_eq_of_subset 10 hne0 (P.feasibleSet_subset_relaxed ∅),
      hcard_feas, hcard0]
    norm_num
  have hpi1 : P.expectedFeasibleCount 10 (P.rqpFeasibleSet 4 Finset.univ) = 10 := by
    rw [heq1, P.expectedFeasibleCount_eq_of_subset 10 hne1 (P.feasibleSet_subset_relaxed _),
      BLP.relaxed_univ, hcard_feas]
    norm_num
  refine ⟨P, 4, 10, by norm_num, hsum_abs, heq0, heq1, hpi0, hpi1, ?_⟩
  linarith

end Papers.arxiv_2503_21222
