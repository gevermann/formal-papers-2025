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

public import Papers.arxiv_2504_17020.ABPToPMC
public import Papers.arxiv_2504_17020.Reductions
public import Papers.arxiv_2504_17020.ValueCircuits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17020.AcyclicBuilder
import Papers.arxiv_2504_17020.PartialDerivatives
import Papers.arxiv_2504_17020.SignCircuits

/-!
# Quasi-Polynomial Partial-Derivative pMCs (Theorem 10)

This module formalizes Theorem 10 (`thm:quasi`, `main.tex:485–487`) and the resulting
quasi-polynomial monotonicity-to-NWR reduction (`main.tex:365`) of `arXiv:2504.17020`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `IsSimple.vars_le_pmcSize`: every variable of a simple pMC appears in some transition polynomial
  (`m ≤ M.pmcSize`).
* `thm_quasi_literal_false` & `thm_quasi_cex_witness`: verified disproof of the literal unweighted
  equation `∂g_i/∂x_k = β + N g'_1` for general cyclic simple well-formed pMCs (4-state witness
  `quasiCexPMC` with `∂g_0/∂x(t, t) → +∞` as `t → 0⁺`).
* `thm_quasi_repaired`: sharp repaired Theorem 10 constructing a simple well-formed acyclic pMC
  `M'` and a width-4 strictly positive denominator ABP `D` of size `|M|^{O(log(nd))}` such that
  `0 < D(v)` and `D(v) · ∂g_i/∂x_k(v) = β + N g'_0(v)`.
* `thm_quasi_acyclic`: exact literal `D = 1` version when `M.valueDen = 1` (e.g., acyclic pMCs).
* `quasi_poly_mon_to_nwr` (`main.tex:365`): unconditional quasi-polynomial reduction from
  monotonicity to NWR for all simple well-formed pMCs.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix

/-! ### Theorem 10 (`thm:quasi`, `main.tex:485–487`): Disproof, Sharp Repair, and Acyclic Form -/

/-- Every parameter of a simple pMC must appear in some transition polynomial, hence
`m ≤ M.pmcSize`. -/
theorem IsSimple.vars_le_pmcSize {m n : ℕ} {M : ParametricMC m n} (hsimple : M.IsSimple) :
    m ≤ M.pmcSize := by
  classical
  let used : Finset (Fin m) :=
    Finset.univ.biUnion fun rc : Fin n × Fin n => (M.P rc.1 rc.2).support.biUnion Finsupp.support
  have hall : ∀ k : Fin m, k ∈ used := by
    intro k
    by_contra hk
    let v0 : Fin m → ℝ := fun _ => 1 / 2
    let v1 : Fin m → ℝ := Function.update v0 k 2
    have hv0 : M.IsGraphPreserving v0 := (hsimple v0).mpr (fun _ => ⟨by norm_num, by norm_num⟩)
    have hnot : ¬ M.IsGraphPreserving v1 := by
      rw [hsimple v1]; intro h; have := (h k).2; simp [v1] at this
    have heval_ind : ∀ p : MvPolynomial (Fin m) ℚ,
        (∀ α ∈ p.support, k ∉ α.support) → evalReal p v1 = evalReal p v0 := by
      intro p hp
      have hsum_eq : p = ∑ α ∈ p.support, C (p.coeff α) * ∏ j ∈ α.support, X j ^ α j := by
        conv_lhs => rw [MvPolynomial.as_sum p]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have heval_sum : ∀ (S : Finset (Fin m →₀ ℕ)) (f : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℚ)
          (v : Fin m → ℝ), evalReal (∑ α ∈ S, f α) v = ∑ α ∈ S, evalReal (f α) v := by
        intro S f v
        induction S using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalReal_add, ih]
      have heval_prod : ∀ (S : Finset (Fin m)) (f : Fin m → MvPolynomial (Fin m) ℚ)
          (v : Fin m → ℝ), evalReal (∏ j ∈ S, f j) v = ∏ j ∈ S, evalReal (f j) v := by
        intro S f v
        induction S using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, evalReal_mul, ih]
      have heval_pow : ∀ (f : MvPolynomial (Fin m) ℚ) (e : ℕ) (v : Fin m → ℝ),
          evalReal (f ^ e) v = (evalReal f v) ^ e := by
        intro f e v
        induction e with
        | zero => simp
        | succ e ih => rw [pow_succ, pow_succ, evalReal_mul, ih]
      rw [hsum_eq, heval_sum, heval_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [evalReal_mul, evalReal_mul, evalReal_C, evalReal_C, heval_prod, heval_prod]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j ≠ k := fun h => hp α hα (h ▸ hj)
      rw [heval_pow, heval_pow, evalReal_X, evalReal_X]
      simp [v1, Function.update_of_ne hjk]
    have heval : ∀ r c : Fin n, evalReal (M.P r c) v1 = evalReal (M.P r c) v0 := fun r c =>
      heval_ind (M.P r c) fun α hα hkα => hk
        (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨α, hα, hkα⟩⟩)
    apply hnot
    refine ⟨fun r c hne => ?_, fun r => ?_⟩
    · rw [heval r c]; exact hv0.1 r c hne
    · simp_rw [heval]; exact hv0.2 r
  have hcard : m ≤ used.card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ used.card := Finset.card_le_card fun k _ => hall k
  refine hcard.trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ rc : Fin n × Fin n, ((M.P rc.1 rc.2).support.biUnion Finsupp.support).card
      ≤ ∑ rc : Fin n × Fin n, polyRepSize (M.P rc.1 rc.2) := by
        refine Finset.sum_le_sum fun rc _ => (Finset.card_biUnion_le).trans ?_
        calc ∑ α ∈ (M.P rc.1 rc.2).support, α.support.card
            ≤ ∑ _α ∈ (M.P rc.1 rc.2).support, (M.P rc.1 rc.2).totalDegree := by
              refine Finset.sum_le_sum fun α hα => ?_
              have hc : α.support.card ≤ α.sum (fun _ e => e) := by
                rw [Finsupp.sum]
                calc α.support.card = ∑ _k ∈ α.support, 1 := by simp
                  _ ≤ ∑ k ∈ α.support, α k :=
                      Finset.sum_le_sum fun k hk =>
                        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              exact hc.trans (MvPolynomial.le_totalDegree hα)
          _ = (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree := by simp
          _ ≤ polyRepSize (M.P rc.1 rc.2) := by
              rw [polyRepSize_eq_mul]
              have h1 : (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree ≤
                  (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree + 1 := Nat.le_succ _
              have h2 : 1 ≤ Nat.log 2 (maxCoeff (M.P rc.1 rc.2)) + 2 := by omega
              calc (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree
                  = ((M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree) * 1 :=
                    (mul_one _).symm
                _ ≤ ((M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree + 1) *
                      (Nat.log 2 (maxCoeff (M.P rc.1 rc.2)) + 2) := Nat.mul_le_mul h1 h2
    _ = M.pmcSize := by rw [ParametricMC.pmcSize_eq_sum, Fintype.sum_prod_type]

/-! #### Case-1 Disproof of the Literal Unweighted Form of Theorem 10 (`main.tex:485–487`) -/

/-- A 4-state simple well-formed linear cyclic pMC over 2 variables `(x, y)` (`0 --x--> 3=target`,
`0 --(1-x)--> 1`, `1 --y--> 2=sink`, `1 --(1-y)--> 0`), whose value function at state `0` is
`g_0(x, y) = x / (x + y - xy)` with unbounded partial derivative
`∂g_0/∂x(t, t) = 1 / (t (2 - t)²) → +∞` as `t → 0⁺`. -/
noncomputable def quasiCexPMC : ParametricMC 2 4 where
  P i j :=
    match i.val, j.val with
    | 0, 3 => X 0
    | 0, 1 => 1 - X 0
    | 1, 2 => X 1
    | 1, 0 => 1 - X 1
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0
  hn := by decide

theorem quasiCexPMC_isSimple : quasiCexPMC.IsSimple := by
  intro v
  have hX0 : (X (R := ℚ) (0 : Fin 2)) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1 : (X (R := ℚ) (1 : Fin 2)) ≠ 0 := MvPolynomial.X_ne_zero 1
  have h1X0 : (1 : MvPolynomial (Fin 2) ℚ) - X 0 ≠ 0 := fun h => by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) h; simp at h0
  have h1X1 : (1 : MvPolynomial (Fin 2) ℚ) - X 1 ≠ 0 := fun h => by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) h; simp at h0
  constructor
  · intro ⟨hpos, _⟩ k
    fin_cases k
    · change 0 < v 0 ∧ v 0 < 1
      have h1 := hpos 0 3 (show quasiCexPMC.P 0 3 ≠ 0 from hX0)
      have h2 := hpos 0 1 (show quasiCexPMC.P 0 1 ≠ 0 from h1X0)
      rw [show quasiCexPMC.P 0 3 = X 0 from rfl, evalReal_X] at h1
      rw [show quasiCexPMC.P 0 1 = 1 - X 0 from rfl, evalReal_sub, evalReal_one, evalReal_X] at h2
      exact ⟨h1.1, by linarith⟩
    · change 0 < v 1 ∧ v 1 < 1
      have h1 := hpos 1 2 (show quasiCexPMC.P 1 2 ≠ 0 from hX1)
      have h2 := hpos 1 0 (show quasiCexPMC.P 1 0 ≠ 0 from h1X1)
      rw [show quasiCexPMC.P 1 2 = X 1 from rfl, evalReal_X] at h1
      rw [show quasiCexPMC.P 1 0 = 1 - X 1 from rfl, evalReal_sub, evalReal_one, evalReal_X] at h2
      exact ⟨h1.1, by linarith⟩
  · intro hv
    have hx := hv 0; have hy := hv 1
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [quasiCexPMC] at hij ⊢ <;> constructor <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_four, quasiCexPMC]

theorem quasiCexPMC_isWellFormed : quasiCexPMC.IsWellFormed := by
  have hX0 : (X (R := ℚ) (0 : Fin 2)) ≠ 0 := MvPolynomial.X_ne_zero 0
  have h1X1 : (1 : MvPolynomial (Fin 2) ℚ) - X 1 ≠ 0 := fun h => by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) h; simp at h0
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · fin_cases j <;> simp [quasiCexPMC, ParametricMC.target_eq]
  · fin_cases j <;> simp [quasiCexPMC, ParametricMC.sink_eq]
  · fin_cases i
    · exact Relation.ReflTransGen.single (show quasiCexPMC.P 0 quasiCexPMC.target ≠ 0 from hX0)
    · exact Relation.ReflTransGen.head (show quasiCexPMC.P 1 0 ≠ 0 from h1X1)
        (Relation.ReflTransGen.single (show quasiCexPMC.P 0 quasiCexPMC.target ≠ 0 from hX0))
    · exact absurd rfl hi
    · exact .refl

theorem quasiCexPMC_valueFunction (v : Fin 2 → ℝ) (hv : v ∈ ParametricMC.unitCube 2) :
    quasiCexPMC.valueFunction 0 v = v 0 / (v 0 + v 1 - v 0 * v 1) := by
  have hgp : quasiCexPMC.IsGraphPreserving v := (quasiCexPMC_isSimple v).mpr hv
  have hdet := quasiCexPMC_isWellFormed.det_evalReachMatrix_ne_zero hgp
  have hx := hv 0; have hy := hv 1
  have hden_pos : 0 < v 0 + v 1 - v 0 * v 1 := by nlinarith
  have hden_ne : v 0 + v 1 - v 0 * v 1 ≠ 0 := ne_of_gt hden_pos
  let y : Fin 4 → ℝ := ![v 0 / (v 0 + v 1 - v 0 * v 1),
    (1 - v 1) * v 0 / (v 0 + v 1 - v 0 * v 1), 0, 1]
  have hy_sol : quasiCexPMC.evalReachMatrix v *ᵥ y = quasiCexPMC.reachRhs := by
    rw [quasiCexPMC.evalReachMatrix_mulVec_iff]
    refine ⟨rfl, rfl, fun s hss hst => ?_⟩
    fin_cases s
    · change y 0 = ∑ j : Fin 4, evalReal (quasiCexPMC.P 0 j) v * y j
      rw [Fin.sum_univ_four]
      rw [show quasiCexPMC.P 0 0 = 0 from rfl, show quasiCexPMC.P 0 1 = 1 - X 0 from rfl,
        show quasiCexPMC.P 0 2 = 0 from rfl, show quasiCexPMC.P 0 3 = X 0 from rfl]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        evalReal_zero, evalReal_X, evalReal_sub, evalReal_one, zero_mul, zero_add, add_zero,
        mul_one]
      field_simp [hden_ne]; ring
    · change y 1 = ∑ j : Fin 4, evalReal (quasiCexPMC.P 1 j) v * y j
      rw [Fin.sum_univ_four]
      rw [show quasiCexPMC.P 1 0 = 1 - X 1 from rfl, show quasiCexPMC.P 1 1 = 0 from rfl,
        show quasiCexPMC.P 1 2 = X 1 from rfl, show quasiCexPMC.P 1 3 = 0 from rfl]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        evalReal_zero, evalReal_X, evalReal_sub, evalReal_one, zero_mul, add_zero, mul_zero]
      field_simp [hden_ne]
    · exact absurd rfl hss
    · exact absurd rfl hst
  exact (congrFun (quasiCexPMC.eq_valueFunction_of_mulVec v hdet hy_sol) 0).symm

theorem quasiCexPMC_valuePartialDeriv (v : Fin 2 → ℝ) (hv : v ∈ ParametricMC.unitCube 2) :
    quasiCexPMC.valuePartialDeriv 0 0 v = v 1 / (v 0 + v 1 - v 0 * v 1) ^ 2 := by
  have hgp : quasiCexPMC.IsGraphPreserving v := (quasiCexPMC_isSimple v).mpr hv
  have hdet := quasiCexPMC_isWellFormed.det_evalReachMatrix_ne_zero hgp
  have hd1 := quasiCexPMC.hasDerivAt_valueFunction_update 0 0 v hdet
  have hx := hv 0; have hy := hv 1
  have hden_pos : 0 < v 0 + v 1 - v 0 * v 1 := by nlinarith
  have hden_ne : v 0 + v 1 - v 0 * v 1 ≠ 0 := ne_of_gt hden_pos
  have hd_lin : HasDerivAt (fun t : ℝ => t + v 1 - t * v 1) (1 - v 1) (v 0) := by
    have h1 : HasDerivAt (fun t : ℝ => t + v 1) (1 + 0) (v 0) :=
      HasDerivAt.add (hasDerivAt_id (v 0)) (hasDerivAt_const (v 0) (v 1))
    have h2 : HasDerivAt (fun t : ℝ => t * v 1) (1 * v 1) (v 0) :=
      HasDerivAt.mul_const (hasDerivAt_id (v 0)) (v 1)
    have h12 : HasDerivAt (fun t : ℝ => t + v 1 - t * v 1) ((1 + 0) - 1 * v 1) (v 0) :=
      HasDerivAt.sub h1 h2
    rwa [add_zero, one_mul] at h12
  have hd2 : HasDerivAt (fun t : ℝ => t / (t + v 1 - t * v 1))
      (v 1 / (v 0 + v 1 - v 0 * v 1) ^ 2) (v 0) := by
    have hdiv : HasDerivAt (fun t : ℝ => t / (t + v 1 - t * v 1))
        ((1 * (v 0 + v 1 - v 0 * v 1) - v 0 * (1 - v 1)) / (v 0 + v 1 - v 0 * v 1) ^ 2) (v 0) :=
      HasDerivAt.div (hasDerivAt_id (v 0)) hd_lin hden_ne
    have hval : (1 * (v 0 + v 1 - v 0 * v 1) - v 0 * (1 - v 1)) / (v 0 + v 1 - v 0 * v 1) ^ 2 =
        v 1 / (v 0 + v 1 - v 0 * v 1) ^ 2 := by ring
    rwa [hval] at hdiv
  have heq_nhds : (fun t : ℝ => quasiCexPMC.valueFunction 0 (Function.update v 0 t)) =ᶠ[nhds (v 0)]
      (fun t : ℝ => t / (t + v 1 - t * v 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have hvt : Function.update v 0 t ∈ ParametricMC.unitCube 2 := fun r => by
      fin_cases r
      · simpa using ht
      · simpa using hy
    rw [quasiCexPMC_valueFunction _ hvt]
    simp
  exact hd1.unique (hd2.congr_of_eventuallyEq heq_nhds)

/-- **Disproof of the literal unweighted form of Theorem 10 (`thm:quasi`, `main.tex:485–487`)**:
Under all standing hypotheses (simple, well-formed, linear transition polynomials), `quasiCexPMC`
cannot satisfy `∂g_0 / ∂x_0(v) = β + N * g'_s(v)` on `(0, 1)²` for ANY `N : ℕ`, `β : ℚ`, and ANY
simple well-formed pMC `M'` with any state `s`, because `∂g_0 / ∂x_0` is unbounded on `(0, 1)²`
whereas `β + N * g'_s ≤ β + N`. -/
theorem thm_quasi_literal_false :
    ¬ (∀ {m n : ℕ} (M : ParametricMC m n), M.IsSimple → M.IsWellFormed →
        ∀ (i : Fin n) (k : Fin m),
          ∃ (N : ℕ) (β : ℚ) (n' : ℕ) (M' : ParametricMC m n') (s : Fin n'),
            0 < N ∧ M'.IsSimple ∧ M'.IsWellFormed ∧
            ∀ v ∈ ParametricMC.unitCube m,
              M.valuePartialDeriv i k v = (β : ℝ) + (N : ℝ) * M'.valueFunction s v) := by
  intro hall
  obtain ⟨N, β, n', M', s, -, hM's, hM'wf, heq⟩ :=
    hall quasiCexPMC quasiCexPMC_isSimple quasiCexPMC_isWellFormed 0 0
  let B : ℝ := |(β : ℝ)| + (N : ℝ) + 1
  have hBpos : 0 < B := by dsimp only [B]; positivity
  let t : ℝ := 1 / (4 * B)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_lt1 : t < 1 := by
    dsimp only [t, B]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ |(β : ℝ)| := abs_nonneg _
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  let v : Fin 2 → ℝ := fun _ => t
  have hv : v ∈ ParametricMC.unitCube 2 := fun _ => ⟨ht_pos, ht_lt1⟩
  have h1 := heq v hv
  rw [quasiCexPMC_valuePartialDeriv v hv] at h1
  have hM'det := hM'wf.det_evalReachMatrix_ne_zero ((hM's v).mpr hv)
  have hle1 : M'.valueFunction s v ≤ 1 := (M'.valueFunction_mem_Icc ((hM's v).mpr hv) hM'det s).2
  have hrhs : (β : ℝ) + (N : ℝ) * M'.valueFunction s v ≤ B - 1 := by
    have hβ : (β : ℝ) ≤ |(β : ℝ)| := le_abs_self _
    have hN : (N : ℝ) * M'.valueFunction s v ≤ (N : ℝ) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    dsimp only [B]; linarith
  have hden_pos : 0 < t + t - t * t := by nlinarith
  have hden_lt : t + t - t * t < 2 * t := by nlinarith
  have hsq_lt : (t + t - t * t) ^ 2 < (2 * t) ^ 2 := by nlinarith
  have hlhs : B < t / (t + t - t * t) ^ 2 := by
    have h4t : 1 / (4 * t) = B := by dsimp only [t]; field_simp [ne_of_gt hBpos]
    rw [← h4t, div_lt_div_iff₀ (by positivity) (pow_pos hden_pos 2)]
    have : (2 * t) ^ 2 = 4 * t * t := by ring
    nlinarith
  simp only [v] at h1
  linarith

/-- Non-vacuity witness confirming `quasiCexPMC` satisfies all standing hypotheses of Theorem 10
(`IsSimple`, `IsWellFormed`, non-degenerate `2` parameters and `4` states, `maxDegree = 1`). -/
theorem thm_quasi_cex_witness :
    quasiCexPMC.IsSimple ∧ quasiCexPMC.IsWellFormed ∧
      quasiCexPMC.valuePartialDeriv 0 0 (fun _ => 1 / 2) = 8 / 9 := by
  refine ⟨quasiCexPMC_isSimple, quasiCexPMC_isWellFormed, ?_⟩
  rw [quasiCexPMC_valuePartialDeriv _ (fun _ => ⟨by norm_num, by norm_num⟩)]
  norm_num

/-! #### Sharp Repaired Theorem 10 and Acyclic Literal Form -/

private theorem lem_ind_constr_bounded {m : ℕ} (A : ABP m) {Q : ℕ} (hQ1 : 1 ≤ Q)
    (hAw : A.width ≤ 4) (hAs : A.maxEdgeSupport ≤ 1) (hAR : A.maxEdgeRepSize ≤ 4)
    (hAsz : A.size ≤ Q) :
    ∃ (N : ℕ) (β : ℚ) (n' : ℕ) (M' : ParametricMC m n'),
      0 < N ∧ M'.IsSimple ∧ M'.IsWellFormed ∧ M'.valueDen = 1 ∧
      (∀ v : Fin m → ℝ,
        evalReal A.eval v = (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v) ∧
      n' ≤ 18 * Q + m + 2 ∧
      bitLen N ≤ 6040 * Q ∧
      bitLen β.num.natAbs ≤ 6040 * Q ∧
      bitLen β.den ≤ 6040 * Q ∧
      ∀ r c : Fin n', polyRepSize (M'.P r c) ≤ 6040 * Q := by
  by_cases hpos : ∀ t : Fin (A.numLayers + 1), 1 ≤ A.layerWidth t
  · obtain ⟨N, β, n', M', hNpos, hM's, hM'wf, hM'den, -, hA_ev, hn'_le, hN_bit, hβn_bit,
      hβd_bit, hP_bit⟩ := lem_ind_constr A
    have hnumL : A.numLayers + 1 ≤ A.size := by
      change A.numLayers + 1 ≤ ∑ t : Fin (A.numLayers + 1), A.layerWidth t
      calc A.numLayers + 1 = ∑ _t : Fin (A.numLayers + 1), 1 := by simp
        _ ≤ ∑ t : Fin (A.numLayers + 1), A.layerWidth t := Finset.sum_le_sum fun t _ => hpos t
    have hbits_le : 20 * (A.numLayers + 1) *
        ((A.width + 1) ^ 2 * (A.maxEdgeSupport + 1) * (A.maxEdgeRepSize + 2) + 2) ≤ 6040 * Q := by
      have h1 : A.numLayers + 1 ≤ Q := hnumL.trans hAsz
      have h2 : (A.width + 1) ^ 2 * (A.maxEdgeSupport + 1) * (A.maxEdgeRepSize + 2) + 2 ≤ 302 := by
        have hw : (A.width + 1) ^ 2 ≤ 25 := by nlinarith
        have hs : A.maxEdgeSupport + 1 ≤ 2 := by omega
        have hR : A.maxEdgeRepSize + 2 ≤ 6 := by omega
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul hw hs) hR
        omega
      calc 20 * (A.numLayers + 1) *
            ((A.width + 1) ^ 2 * (A.maxEdgeSupport + 1) * (A.maxEdgeRepSize + 2) + 2)
          ≤ 20 * Q * 302 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 h1) h2
        _ = 6040 * Q := by ring
    have hn'_bound : n' ≤ 18 * Q + m + 2 := by
      have hsw : 4 * A.maxEdgeSupport * A.width + 2 ≤ 18 := by nlinarith
      have hmul := Nat.mul_le_mul hsw hAsz
      omega
    exact ⟨N, β, n', M', hNpos, hM's, hM'wf, hM'den, hA_ev, hn'_bound, hN_bit.trans hbits_le,
      hβn_bit.trans hbits_le, hβd_bit.trans hbits_le, fun r c => (hP_bit r c).trans hbits_le⟩
  · push Not at hpos
    obtain ⟨t0, ht0⟩ := hpos
    have hA0 : A.eval = 0 := by
      rw [ABP.eval_eq_sum_paths]
      have : IsEmpty ((t : Fin (A.numLayers + 1)) → Fin (A.layerWidth t)) :=
        ⟨fun p => by have := (p t0).isLt; omega⟩
      exact Fintype.sum_empty _
    let G0 : AcyclicPMC m := AcyclicPMC.initGuards m
    let G1 : AcyclicPMC m := G0.addConvexState 4 (by decide) dvd_rfl false [] (by simp) 6
      (le_refl 6) (by decide)
    have hval0 : ∀ v : Fin m → ℝ,
        G1.toPMC.valueFunction ⟨0, by have := G1.toPMC.hn; omega⟩ v = 1 / 4 := fun v => by
      have h0 : (⟨0, by have := G1.toPMC.hn; omega⟩ : Fin (G1.numAux + 2)) = 0 := rfl
      rw [h0, G1.toPMC_valueFunction 0 v]
      have hv := G0.addConvexState_valPoly_zero 4 (by decide) dvd_rfl false [] (by simp) 6
        (le_refl 6) (by decide)
      simp only [Bool.false_eq_true, ite_false, List.map_nil, List.sum_nil, add_zero] at hv
      change evalReal (G1.valPoly 0) v = 1 / 4
      rw [hv, evalReal_C]; norm_num
    refine ⟨1, -(1 / 4 : ℚ), G1.numAux + 2, G1.toPMC, Nat.one_pos, G1.toPMC_isSimple,
      G1.toPMC_isWellFormed, G1.toPMC_valueDen, fun v => ?_, ?_, ?_, ?_, ?_, fun r c => ?_⟩
    · rw [hA0, evalReal_zero, hval0 v]; norm_num
    · have hnum : G1.numAux = m + 1 := rfl
      omega
    · have : bitLen 1 = 1 := by rw [bitLen_eq_log_add_one]; decide
      omega
    · have hnum : (-(1 / 4 : ℚ)).num.natAbs = 1 := by norm_num
      rw [hnum]; have : bitLen 1 = 1 := by rw [bitLen_eq_log_add_one]; decide
      omega
    · have hden : (-(1 / 4 : ℚ)).den = 4 := by norm_num
      rw [hden]; have : bitLen 4 = 3 := by rw [bitLen_eq_log_add_one]; decide
      omega
    · exact (G1.hbound r c).trans (by change 6 ≤ 6040 * Q; omega)

private theorem rat_divInt_num_natAbs_le (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
  have h1 : (Rat.divInt a b).num * (b : ℤ) = a * ((Rat.divInt a b).den : ℤ) := by
    have hq : ((Rat.divInt a b).num : ℚ) / ((Rat.divInt a b).den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, Rat.divInt_eq_div]; push_cast; rfl
    have hd : ((Rat.divInt a b).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.divInt a b).den_nz
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hmul : ((Rat.divInt a b).num : ℚ) * (b : ℚ) = (a : ℚ) * ((Rat.divInt a b).den : ℚ) := by
      field_simp [hd, hb'] at hq; linarith
    exact_mod_cast hmul
  have h2 := congrArg Int.natAbs h1
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
  have hdvd : (Rat.divInt a b).den ≤ b :=
    Nat.le_of_dvd hb (Int.ofNat_dvd.mp (Rat.den_dvd a b))
  have h3 : (Rat.divInt a b).num.natAbs * b ≤ a.natAbs * b := by
    rw [h2]; exact Nat.mul_le_mul_left _ hdvd
  exact Nat.le_of_mul_le_mul_right h3 hb

/-- **Theorem 10 (sharp repaired form, `thm:quasi`, `main.tex:485–487`)**: For any pMC
`M : ParametricMC m n`, state `i`, and variable `k`, there exist `N > 0`, `β : ℚ`, a width-4
quasi-polynomial ABP `D` (whose polynomial is strictly positive at every nonsingular valuation),
and a simple well-formed acyclic pMC `M' : ParametricMC m n'` (`M'.valueDen = 1`) such that:
* `0 < evalReal D.eval v` and `evalReal D.eval v * M.valuePartialDeriv i k v =
  β + N * M'.valueFunction 0 v`
  at every nonsingular valuation `v`,
* `D.width ≤ 4`, `D.size ≤ L ^ (884 * H)`,
* `n' ≤ 18 * L ^ (884 * H) + m + 2` (and `n' ≤ 20 * L ^ (884 * H)` whenever `M.IsSimple`),
* `bitLen N`, `bitLen β.num.natAbs`, `bitLen β.den`, and `polyRepSize (M'.P r c)` are all bounded
  by `6040 * L ^ (884 * H)` (where `L = M.pmcSize`, `H = ⌈log₂(n · d + 2)⌉ + 1`),
* hence `M'.pmcSize ≤ (18 * L ^ (884 * H) + m + 2) ^ 2 * (6040 * L ^ (884 * H))`
  (and `M'.pmcSize ≤ L ^ (2660 * H)` whenever `M.IsSimple`). -/
theorem thm_quasi_repaired {m n : ℕ} (M : ParametricMC m n) (i : Fin n) (k : Fin m) :
    let L := M.pmcSize
    let H := Nat.clog 2 (n * M.maxDegree + 2) + 1
    let Q := L ^ (884 * H)
    ∃ (N : ℕ) (β : ℚ) (D : ABP m) (n' : ℕ) (M' : ParametricMC m n'),
      0 < N ∧
      M'.IsSimple ∧
      M'.IsWellFormed ∧
      M'.valueDen = 1 ∧
      D.width ≤ 4 ∧
      D.size ≤ Q ∧
      (∀ v : Fin m → ℝ, (M.evalReachMatrix v).det ≠ 0 →
        0 < evalReal D.eval v ∧
        evalReal D.eval v * M.valuePartialDeriv i k v =
          (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v) ∧
      n' ≤ 18 * Q + m + 2 ∧
      bitLen N ≤ 6040 * Q ∧
      bitLen β.num.natAbs ≤ 6040 * Q ∧
      bitLen β.den ≤ 6040 * Q ∧
      (∀ r c : Fin n', polyRepSize (M'.P r c) ≤ 6040 * Q) ∧
      (M.IsSimple → M'.pmcSize ≤ L ^ (2660 * H)) := by
  intro L H Q
  obtain ⟨AN, AD, hW, hSz, hEdge, hReal, -⟩ := thm_pmc2pds M
  let A := AN i k
  let D := AD i k
  have hL8 : 8 ≤ L := by have := M.two_mul_sq_le_pmcSize; have := M.hn; nlinarith
  have hH1 : 1 ≤ H := Nat.succ_pos _
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  obtain ⟨N, β, n', M', hNpos, hM's, hM'wf, hM'den, hA_ev, hn'_bound, hN_bit, hβn_bit,
    hβd_bit, hP_bit⟩ :=
    lem_ind_constr_bounded A hQ1 (hW i k).1 (hEdge i k).1 (hEdge i k).2.2.1 (hSz i k).1
  refine ⟨N, β, D, n', M', hNpos, hM's, hM'wf, hM'den, (hW i k).2, (hSz i k).2, ?_,
    hn'_bound, hN_bit, hβn_bit, hβd_bit, hP_bit, ?_⟩
  · intro v hdet
    obtain ⟨hDpos, hdiv, -⟩ := hReal i k v hdet
    refine ⟨hDpos, ?_⟩
    rw [← hA_ev v, ← hdiv, mul_div_cancel₀ _ (ne_of_gt hDpos)]
  · intro hMs
    have hm_le : m ≤ L := IsSimple.vars_le_pmcSize hMs
    have hL_le_Q : L ≤ Q := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (884 * H) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn'_simple : n' ≤ 20 * Q := by omega
    have hpmc : M'.pmcSize ≤ n' * n' * (6040 * Q) := by
      rw [ParametricMC.pmcSize_eq_sum]
      calc ∑ r : Fin n', ∑ c : Fin n', polyRepSize (M'.P r c)
          ≤ ∑ _r : Fin n', ∑ _c : Fin n', (6040 * Q) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => hP_bit r c
        _ = n' * (n' * (6040 * Q)) := by simp
        _ = n' * n' * (6040 * Q) := by ring
    have hconst : 20 * 20 * 6040 ≤ L ^ (8 * H) := by
      have h8 : 8 ≤ 8 * H := by omega
      have hL8pow : 8 ^ 8 ≤ L ^ (8 * H) := by
        calc 8 ^ 8 ≤ L ^ 8 := Nat.pow_le_pow_left hL8 8
          _ ≤ L ^ (8 * H) := Nat.pow_le_pow_right (by omega) h8
      have hnum : 20 * 20 * 6040 ≤ 8 ^ 8 := by decide
      exact hnum.trans hL8pow
    have hexp : 8 * H + (884 * H + (884 * H + 884 * H)) = 2660 * H := by ring
    calc M'.pmcSize ≤ n' * n' * (6040 * Q) := hpmc
      _ ≤ (20 * Q) * (20 * Q) * (6040 * Q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hn'_simple hn'_simple)
      _ = (20 * 20 * 6040) * (Q * (Q * Q)) := by ring
      _ ≤ L ^ (8 * H) * (L ^ (884 * H) * (L ^ (884 * H) * L ^ (884 * H))) :=
          Nat.mul_le_mul_right _ hconst
      _ = L ^ (2660 * H) := by
          rw [← pow_add, ← pow_add, ← pow_add, hexp]

/-- **Quasi-polynomial Monotonicity-to-NWR Reduction (`main.tex:365`)**: Combining the repaired
Theorem 10 (`thm_quasi_repaired`) with the generalized Theorem 4 (`thm_conditional_posDen_pmc`),
every monotonicity instance `(M, i, k)` on a simple well-formed pMC reduces to an NWR instance
`(M'', u, w)` on a simple well-formed pMC of size `|M|^{O(log(nd))}`. -/
theorem quasi_poly_mon_to_nwr {m n : ℕ} (M : ParametricMC m n) (hMs : M.IsSimple)
    (hMwf : M.IsWellFormed) (i : Fin n) (k : Fin m) :
    let L := M.pmcSize
    let H := Nat.clog 2 (n * M.maxDegree + 2) + 1
    ∃ (n'' : ℕ) (M'' : ParametricMC m n'') (u w : Fin n''),
      n'' ≤ 20 * L ^ (884 * H) + 1 ∧ M''.IsSimple ∧ M''.IsWellFormed ∧
      (M.IsMonotoneInc i k ↔ M''.NeverWorse u w) := by
  intro L H
  obtain ⟨N, β, D, n', M', hNpos, hM's, hM'wf, -, -, -, hEval, hn'_le, -, -, -, -, -⟩ :=
    thm_quasi_repaired M i k
  have hMdet : ∀ v ∈ ParametricMC.unitCube m, (M.evalReachMatrix v).det ≠ 0 :=
    fun v hv => hMwf.det_evalReachMatrix_ne_zero ((hMs v).mpr hv)
  obtain ⟨n'', M'', u, w, hn''_le, hM''s, hM''wf, hiff⟩ :=
    thm_conditional_posDen_pmc M M' hMs hMwf hM's hM'wf i k N hNpos β (fun v => evalReal D.eval v)
      (fun v hv => (hEval v (hMdet v hv)).1) (fun v hv => (hEval v (hMdet v hv)).2)
  have hL8 : 8 ≤ L := by have := M.two_mul_sq_le_pmcSize; have := M.hn; nlinarith
  have hH1 : 1 ≤ H := Nat.succ_pos _
  have hm_le : m ≤ L := IsSimple.vars_le_pmcSize hMs
  have hL_le_Q : L ≤ L ^ (884 * H) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (884 * H) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn'_le' : n' ≤ 18 * L ^ (884 * H) + m + 2 := hn'_le
  refine ⟨n'', M'', u, w, ?_, hM''s, hM''wf, hiff⟩
  have h1 : n' + 1 ≤ 20 * L ^ (884 * H) + 1 := by omega
  have h2 : m + 2 ≤ 20 * L ^ (884 * H) + 1 := by omega
  exact hn''_le.trans (max_le h1 h2)

private theorem polyRepSize_C_le {m : ℕ} (x : ℚ) (B : ℕ) (hx1 : x.num.natAbs ≤ B)
    (hx2 : x.den ≤ B) : polyRepSize (C (σ := Fin m) x) ≤ Nat.log 2 B + 2 := by
  have hmc : maxCoeff (C (σ := Fin m) x) ≤ B := by
    rw [maxCoeff_le_iff]
    intro α hα
    have hα0 : α = 0 := by
      by_contra h
      have h0 : (C (σ := Fin m) x).coeff α = 0 := by
        rw [MvPolynomial.coeff_C]; simp [Ne.symm h]
      exact (MvPolynomial.mem_support_iff.mp hα) h0
    subst hα0; rw [MvPolynomial.coeff_C]; simp only [ite_true]; exact ⟨hx1, hx2⟩
  rw [polyRepSize_eq_mul, MvPolynomial.totalDegree_C, mul_zero, zero_add, one_mul]
  exact Nat.add_le_add_right (Nat.log_mono_right hmc) 2

/-- **Theorem 10 (literal `D = 1` form for unit-denominator / acyclic pMCs, `thm:quasi`,
`main.tex:485–487`)**: Whenever `M.valueDen = 1` (for instance, every acyclic pMC), the exact
literal equation `M.valuePartialDeriv i k v = β + N * M'.valueFunction 0 v` holds for a simple
well-formed acyclic pMC `M'` of quasi-polynomial size and bitsize. -/
theorem thm_quasi_acyclic {m n : ℕ} (M : ParametricMC m n) (hden1 : M.valueDen = 1)
    (i : Fin n) (k : Fin m) :
    let L := M.pmcSize
    let H := Nat.clog 2 (n * M.maxDegree + 2) + 1
    let Q := L ^ (884 * H)
    ∃ (N : ℕ) (β : ℚ) (n' : ℕ) (M' : ParametricMC m n'),
      0 < N ∧
      M'.IsSimple ∧
      M'.IsWellFormed ∧
      M'.valueDen = 1 ∧
      (∀ v : Fin m → ℝ,
        M.valuePartialDeriv i k v =
          (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v) ∧
      n' ≤ 18 * Q + m + 3 ∧
      bitLen N ≤ 6040 * Q ∧
      bitLen β.num.natAbs ≤ 6040 * Q ∧
      bitLen β.den ≤ 6040 * Q + 2 * n * L + 2 ∧
      (∀ r c : Fin n', polyRepSize (M'.P r c) ≤ 12090 * Q + 4 * n * L + 10) := by
  intro L H Q
  have hL8 : 8 ≤ L := by have := M.two_mul_sq_le_pmcSize; have := M.hn; nlinarith
  have hH1 : 1 ≤ H := Nat.succ_pos _
  -- Build a SignConst circuit for `det(A_i) = C(rowDenProd M) * M.valueNum i` and its `k`-th
  -- pderiv.
  let A_i := (intReachMatrix M).updateRow M.target (Pi.single i 1)
  obtain ⟨cN₀, hcN₀_poly, -, hcN₀_dep⟩ :=
    exists_signCircuit_det_of_intReachMatrix M A_i fun r c => by
      by_cases hrt : r = M.target
      · subst hrt; simp only [A_i, Matrix.updateRow_self]
        by_cases hci : c = i
        · subst hci; right; right; simp [Pi.single_eq_same]
        · right; left; simp [Pi.single_eq_of_ne hci]
      · left; simp [A_i, Matrix.updateRow_ne hrt]
  obtain ⟨cN', -, hcN'_dep, -, hcN'_pd⟩ := thm_part_der_sign cN₀
  let c1 : Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature SignConst) m 1 :=
    ⟨cN'.program, fun _ => cN'.outputs k.succ⟩
  have hc1_poly : signCircPoly c1 0 = C (rowDenProd M : ℚ) * pderiv k (M.valueNum i) := by
    change signCircPoly cN' k.succ = _
    rw [hcN'_pd k, hcN₀_poly, adjugate_intReachMatrix_eq_det, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, pderiv_C, mul_zero, add_zero]
  have hc1_dep : c1.depth ≤ 220 * (Nat.clog 2 L + 1) * H := by
    have h1 : c1.depth ≤ cN'.depth := by
      rw [Cslib.Circuits.Circuit.depth_le_iff]
      intro _; exact (Cslib.Circuits.Circuit.depth_le_iff cN').mp le_rfl k.succ
    have h2 : cN₀.depth ≤ 50 * (Nat.clog 2 L + 1) * H := hcN₀_dep
    have h3 : 1 ≤ (Nat.clog 2 L + 1) * H := Nat.mul_pos (Nat.succ_pos _) hH1
    have h4 : 4 * (50 * (Nat.clog 2 L + 1) * H) + 2 ≤ 220 * (Nat.clog 2 L + 1) * H := by
      have : 4 * (50 * (Nat.clog 2 L + 1) * H) = 200 * ((Nat.clog 2 L + 1) * H) := by ring
      have : 220 * (Nat.clog 2 L + 1) * H = 220 * ((Nat.clog 2 L + 1) * H) := by ring
      omega
    omega
  obtain ⟨A, hA_ev, hAw, hAsz_raw, hAs, -, hAR⟩ := thm_ben_or_cleve_sign c1
  have hAsz : A.size ≤ Q := by
    have h2clog : 2 ^ Nat.clog 2 L ≤ 2 * L := by
      have hk_pos : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
      have hprev : 2 ^ (Nat.clog 2 L - 1) < L := by
        by_contra h; push Not at h
        have := Nat.clog_le_of_le_pow h; omega
      have hsplit : 2 ^ Nat.clog 2 L = 2 * 2 ^ (Nat.clog 2 L - 1) := by
        conv_lhs => rw [show Nat.clog 2 L = (Nat.clog 2 L - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have h4L : 4 ^ (Nat.clog 2 L + 1) ≤ L ^ 4 := by
      have h4eq : 4 ^ (Nat.clog 2 L + 1) = 4 * (2 ^ Nat.clog 2 L) ^ 2 := by
        rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 (Nat.clog 2 L),
          pow_mul, mul_comm]
      rw [h4eq]
      have h16 : 16 ≤ L ^ 2 := by nlinarith
      calc 4 * (2 ^ Nat.clog 2 L) ^ 2 ≤ 4 * (2 * L) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2clog 2)
        _ = 16 * L ^ 2 := by ring
        _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) h16
        _ = L ^ 4 := by ring
    have hdep2 : c1.depth + 2 ≤ (Nat.clog 2 L + 1) * (221 * H) := by
      have hmul : 2 ≤ (Nat.clog 2 L + 1) * H := by
        have hclog1 : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
        calc 2 = 2 * 1 := (mul_one 2).symm
          _ ≤ (Nat.clog 2 L + 1) * H := Nat.mul_le_mul (by omega) hH1
      calc c1.depth + 2 ≤ 220 * (Nat.clog 2 L + 1) * H + 2 := Nat.add_le_add_right hc1_dep 2
        _ ≤ 220 * (Nat.clog 2 L + 1) * H + (Nat.clog 2 L + 1) * H := Nat.add_le_add_left hmul _
        _ = (Nat.clog 2 L + 1) * (221 * H) := by ring
    refine hAsz_raw.trans ?_
    calc 3 * 4 ^ c1.depth + 2 ≤ 4 ^ (c1.depth + 2) := by
          have : 1 ≤ 4 ^ c1.depth := Nat.one_le_pow _ 4 (by decide)
          rw [pow_succ, pow_succ]; omega
      _ ≤ 4 ^ ((Nat.clog 2 L + 1) * (221 * H)) := Nat.pow_le_pow_right (by decide) hdep2
      _ = (4 ^ (Nat.clog 2 L + 1)) ^ (221 * H) := by rw [pow_mul]
      _ ≤ (L ^ 4) ^ (221 * H) := Nat.pow_le_pow_left h4L _
      _ = Q := by rw [← pow_mul, show 4 * (221 * H) = 884 * H by ring]
  -- Translate ABP `A` to a simple acyclic pMC `M₀`.
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  obtain ⟨N₀, β₀, n₀, M₀, hN₀pos, hM₀s, hM₀wf, hM₀den, hM₀_ev, hn₀_bound, hN₀_bit, hβ₀n_bit,
    hβ₀d_bit, hP₀_bit⟩ := lem_ind_constr_bounded A hQ1 hAw hAs hAR hAsz
  -- Bound `R_den := rowDenProd M ≤ 2 ^ (n * L)` and divide `N₀, β₀` by `R_den` via a 1-state scale.
  let R_den : ℕ := rowDenProd M
  have hRpos : 1 ≤ R_den := rowDenProd_pos M
  have hRposR : (0 : ℝ) < (R_den : ℝ) := by exact_mod_cast hRpos
  have hRneR : (R_den : ℝ) ≠ 0 := ne_of_gt hRposR
  have hR_le : R_den ≤ 2 ^ (n * L) := rowDenProd_le_two_pow M
  have hR_log : Nat.log 2 R_den ≤ n * L :=
    (Nat.log_mono_right hR_le).trans (by rw [Nat.log_pow (by decide)])
  -- Express `M.valuePartialDeriv i k v = evalReal A.eval v / R_den`.
  have hpd_eq : ∀ v : Fin m → ℝ,
      M.valuePartialDeriv i k v =
        ((β₀ / (R_den : ℚ) : ℚ) : ℝ) +
          ((N₀ : ℝ) / (R_den : ℝ)) * M₀.valueFunction ⟨0, by have := M₀.hn; omega⟩ v := by
    intro v
    have hA_eq_v : evalReal A.eval v = (R_den : ℝ) * evalReal (pderiv k (M.valueNum i)) v := by
      rw [hA_ev, hc1_poly, evalReal_mul, evalReal_C]; norm_cast
    rw [ParametricMC.valuePartialDeriv_eq_div, ParametricMC.valuePartialDerivNum_eq,
      ParametricMC.valuePartialDerivDen_eq, hden1]
    simp only [pderiv_one, mul_one, mul_zero, sub_zero, one_pow, evalReal_one, div_one]
    have h2 := hM₀_ev v
    rw [hA_eq_v] at h2
    push_cast
    field_simp [hRneR]
    linarith
  -- Choose integer `N := ⌈N₀ / R_den⌉ ≥ 1` and rational scale `q := N₀ / (N * R_den) ∈ (0, 1]`.
  let N : ℕ := (N₀ + R_den - 1) / R_den
  have hNpos : 0 < N := by
    dsimp only [N]
    exact Nat.div_pos (by omega) hRpos
  have hN_le_N₀ : N ≤ N₀ := by
    dsimp only [N]
    have h1 : N₀ + R_den - 1 < (N₀ + 1) * R_den := by
      have : (N₀ + 1) * R_den = N₀ * R_den + R_den := by ring
      have : N₀ ≤ N₀ * R_den := Nat.le_mul_of_pos_right N₀ hRpos
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hRpos).mpr h1)
  have hN₀_le_NR : N₀ ≤ N * R_den := by
    dsimp only [N]
    have hmod := Nat.div_add_mod (N₀ + R_den - 1) R_den
    have hlt : (N₀ + R_den - 1) % R_den < R_den := Nat.mod_lt _ hRpos
    rw [mul_comm]; omega
  let β : ℚ := β₀ / (R_den : ℚ)
  have hβ_divInt : β = Rat.divInt β₀.num ((β₀.den * R_den : ℕ) : ℤ) := by
    dsimp only [β]
    rw [Rat.divInt_eq_div]
    conv_lhs => rw [← β₀.num_div_den]
    push_cast; rw [div_div]
  have hβ_num_le : β.num.natAbs ≤ β₀.num.natAbs := by
    rw [hβ_divInt]
    exact rat_divInt_num_natAbs_le β₀.num (β₀.den * R_den) (Nat.mul_pos β₀.pos hRpos)
  have hβ_den_le : β.den ≤ β₀.den * R_den := by
    have hdvd : (β.den : ℤ) ∣ ((β₀.den * R_den : ℕ) : ℤ) := by
      rw [hβ_divInt]; exact Rat.den_dvd _ _
    exact Nat.le_of_dvd (Nat.mul_pos β₀.pos hRpos) (Int.ofNat_dvd.mp hdvd)
  have hN_bit : bitLen N ≤ 6040 * Q :=
    (Nat.add_le_add_right (Nat.log_mono_right hN_le_N₀) 1).trans hN₀_bit
  have hβn_bit : bitLen β.num.natAbs ≤ 6040 * Q :=
    (Nat.add_le_add_right (Nat.log_mono_right hβ_num_le) 1).trans hβ₀n_bit
  have hβd_bit : bitLen β.den ≤ 6040 * Q + 2 * n * L + 2 := by
    have hlog_mul : Nat.log 2 (β₀.den * R_den) ≤ Nat.log 2 β₀.den + Nat.log 2 R_den + 1 := by
      have h1 : β₀.den < 2 ^ (Nat.log 2 β₀.den + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have h2 : R_den < 2 ^ (Nat.log 2 R_den + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hprod : β₀.den * R_den < 2 ^ (Nat.log 2 β₀.den + Nat.log 2 R_den + 2) := by
        calc β₀.den * R_den < 2 ^ (Nat.log 2 β₀.den + 1) * 2 ^ (Nat.log 2 R_den + 1) :=
              Nat.mul_lt_mul'' h1 h2
          _ = 2 ^ (Nat.log 2 β₀.den + Nat.log 2 R_den + 2) := by
              rw [← pow_add]; congr 1; ring
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide)
        (Nat.ne_of_gt (Nat.mul_pos β₀.pos hRpos))).mpr hprod)
    have hle := (Nat.log_mono_right hβ_den_le).trans hlog_mul
    have h2nL : n * L ≤ 2 * n * L := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    rw [bitLen_eq_log_add_one] at hβ₀d_bit ⊢
    omega
  -- Split on whether `N₀ = N * R_den` (no scaling needed) or `N₀ < N * R_den` (prepend 1 state).
  by_cases hEq : N₀ = N * R_den
  · refine ⟨N, β, n₀, M₀, hNpos, hM₀s, hM₀wf, hM₀den, fun v => ?_, by omega, hN_bit, hβn_bit,
      hβd_bit, fun r c => (hP₀_bit r c).trans (by omega)⟩
    rw [hpd_eq v, hEq]
    dsimp only [β]
    push_cast
    rw [mul_div_cancel_right₀ _ hRneR]
  · have hLt : N₀ < N * R_den := lt_of_le_of_ne hN₀_le_NR hEq
    let q : ℚ := (N₀ : ℚ) / ((N * R_den : ℕ) : ℚ)
    have hNR_pos : 0 < N * R_den := Nat.mul_pos hNpos hRpos
    have hNR_posQ : (0 : ℚ) < ((N * R_den : ℕ) : ℚ) := by exact_mod_cast hNR_pos
    have hq_pos : (0 : ℚ) < q := div_pos (by exact_mod_cast hN₀pos) hNR_posQ
    have hq_lt1 : q < 1 := by
      dsimp only [q]; rw [div_lt_one hNR_posQ]; exact_mod_cast hLt
    have h1q_pos : (0 : ℚ) < 1 - q := sub_pos.mpr hq_lt1
    have hq_ne : C (σ := Fin m) q ≠ 0 := fun h =>
      (ne_of_gt hq_pos) (MvPolynomial.C_injective (Fin m) ℚ (by simpa using h))
    let s0 : Fin n₀ := ⟨0, by have := M₀.hn; omega⟩
    by_cases hs0_sink : s0 = M₀.sink
    · refine ⟨N, β, n₀, M₀, hNpos, hM₀s, hM₀wf, hM₀den, fun v => ?_, by omega, hN_bit, hβn_bit,
        hβd_bit, fun r c => (hP₀_bit r c).trans (by omega)⟩
      have hdet0 : (M₀.evalReachMatrix v).det ≠ 0 := by
        rw [← ParametricMC.evalReal_valueDen, hM₀den, evalReal_one]; exact one_ne_zero
      have h0v : M₀.valueFunction s0 v = 0 := by rw [hs0_sink]; exact M₀.valueFunction_sink hdet0
      rw [hpd_eq v]
      change _ = (β : ℝ) + (N : ℝ) * M₀.valueFunction s0 v
      dsimp only [β, s0] at h0v ⊢
      rw [h0v]; ring
    · -- Prepend state `0` transitioning `q → s0` and `(1 - q) → M₀.sink`!
      let row : Fin n₀ → MvPolynomial (Fin m) ℚ := fun r =>
        if r = s0 then C q else if r = M₀.sink then C (1 - q) else 0
      let M' := M₀.prependRow row
      have hrow_gp : ∀ v : Fin m → ℝ,
          (∀ r : Fin n₀, row r ≠ 0 → 0 < evalReal (row r) v ∧ evalReal (row r) v ≤ 1) ∧
          ∑ r : Fin n₀, evalReal (row r) v = 1 := fun v => by
        refine ⟨fun r hr => ?_, ?_⟩
        · by_cases hr0 : r = s0
          · simp only [row, hr0, ite_true, evalReal_C]
            exact ⟨by exact_mod_cast hq_pos, by exact_mod_cast hq_lt1.le⟩
          · by_cases hrs : r = M₀.sink
            · simp only [row, hrs, Ne.symm hs0_sink, ite_false, ite_true, evalReal_C]
              have hle1 : (1 - q : ℚ) ≤ 1 := by linarith
              exact ⟨by exact_mod_cast h1q_pos, by exact_mod_cast hle1⟩
            · exfalso; apply hr; simp [row, hr0, hrs]
        · have hsub : ∑ r : Fin n₀, evalReal (row r) v =
              evalReal (row s0) v + evalReal (row M₀.sink) v := by
            rw [← Finset.sum_subset (s₁ := {s0, M₀.sink}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hs0_sink]
            · intro r _ hr
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              simp [row, hr.1, hr.2]
          rw [hsub]
          simp only [row, ite_true, Ne.symm hs0_sink, ite_false, evalReal_C]
          push_cast; ring
      have hM's : M'.IsSimple := fun v => by
        rw [ParametricMC.prependRow_isGraphPreserving_iff, hM₀s v]
        exact ⟨fun h => h.1, fun hv => ⟨hv, (hrow_gp v).1, (hrow_gp v).2⟩⟩
      have hM'wf : M'.IsWellFormed :=
        ParametricMC.prependRow_isWellFormed hM₀wf row ⟨s0, by simp [row, hq_ne], hs0_sink⟩
      have hM'den : M'.valueDen = 1 := by rw [ParametricMC.prependRow_valueDen, hM₀den]
      have hval0 : ∀ v : Fin m → ℝ, M'.valueFunction 0 v = (q : ℝ) * M₀.valueFunction s0 v := by
        intro v
        have hdet0 : (M₀.evalReachMatrix v).det ≠ 0 := by
          rw [← ParametricMC.evalReal_valueDen, hM₀den, evalReal_one]; exact one_ne_zero
        rw [ParametricMC.prependRow_valueFunction_zero]
        have hsub : ∑ r : Fin n₀, evalReal (row r) v * M₀.valueFunction r v =
            evalReal (row s0) v * M₀.valueFunction s0 v +
            evalReal (row M₀.sink) v * M₀.valueFunction M₀.sink v := by
          rw [← Finset.sum_subset (s₁ := {s0, M₀.sink}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hs0_sink]
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp [row, hr.1, hr.2]
        rw [hsub, M₀.valueFunction_sink hdet0]
        simp [row]
      -- Bound `polyRepSize (C q)` and `polyRepSize (C (1 - q))`.
      have hNR_log : Nat.log 2 (N * R_den) ≤ 6040 * Q + n * L + 2 := by
        have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have h2 : R_den < 2 ^ (Nat.log 2 R_den + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hprod : N * R_den < 2 ^ (Nat.log 2 N + Nat.log 2 R_den + 2) := by
          calc N * R_den < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 R_den + 1) :=
                Nat.mul_lt_mul'' h1 h2
            _ = 2 ^ (Nat.log 2 N + Nat.log 2 R_den + 2) := by rw [← pow_add]; congr 1; ring
        have hlt := (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hNR_pos)).mpr hprod
        rw [bitLen_eq_log_add_one] at hN_bit
        omega
      have hpolyC_le : ∀ x : ℚ, x.num.natAbs ≤ N * R_den → x.den ≤ N * R_den →
          polyRepSize (C (σ := Fin m) x) ≤ 12090 * Q + 4 * n * L + 10 := fun x hx1 hx2 => by
        have h1 := polyRepSize_C_le (m := m) x (N * R_den) hx1 hx2
        have h4nL : n * L ≤ 4 * n * L := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
        omega
      have hq_rep : polyRepSize (C (σ := Fin m) q) ≤ 12090 * Q + 4 * n * L + 10 := by
        have hdiv : q = Rat.divInt (N₀ : ℤ) ((N * R_den : ℕ) : ℤ) := by
          dsimp only [q]; rw [Rat.divInt_eq_div]; push_cast; rfl
        refine hpolyC_le q ?_ ?_
        · rw [hdiv]
          exact (rat_divInt_num_natAbs_le (N₀ : ℤ) (N * R_den) hNR_pos).trans (by simp; omega)
        · have hdvd : (q.den : ℤ) ∣ ((N * R_den : ℕ) : ℤ) := by rw [hdiv]; exact Rat.den_dvd _ _
          exact Nat.le_of_dvd hNR_pos (Int.ofNat_dvd.mp hdvd)
      have h1q_rep : polyRepSize (C (σ := Fin m) (1 - q)) ≤ 12090 * Q + 4 * n * L + 10 := by
        have hdiv : 1 - q = Rat.divInt ((N * R_den - N₀ : ℕ) : ℤ) ((N * R_den : ℕ) : ℤ) := by
          dsimp only [q]; rw [Rat.divInt_eq_div]
          have hsub : ((N * R_den - N₀ : ℕ) : ℚ) = ((N * R_den : ℕ) : ℚ) - (N₀ : ℚ) := by
            exact_mod_cast Nat.cast_sub (R := ℚ) hN₀_le_NR
          rw [Int.cast_natCast, Int.cast_natCast, hsub, sub_div,
            div_self (ne_of_gt hNR_posQ)]
        refine hpolyC_le (1 - q) ?_ ?_
        · rw [hdiv]
          exact (rat_divInt_num_natAbs_le ((N * R_den - N₀ : ℕ) : ℤ) (N * R_den) hNR_pos).trans
            (by simp)
        · have hdvd : ((1 - q).den : ℤ) ∣ ((N * R_den : ℕ) : ℤ) := by
            rw [hdiv]; exact Rat.den_dvd _ _
          exact Nat.le_of_dvd hNR_pos (Int.ofNat_dvd.mp hdvd)
      have h0_rep : polyRepSize (0 : MvPolynomial (Fin m) ℚ) ≤ 12090 * Q + 4 * n * L + 10 := by
        rw [polyRepSize_eq_mul]; simp [maxCoeff_zero]
      refine ⟨N, β, n₀ + 1, M', hNpos, hM's, hM'wf, hM'den, fun v => ?_, by omega, hN_bit,
        hβn_bit, hβd_bit, fun r c => ?_⟩
      · change M.valuePartialDeriv i k v = (β : ℝ) + (N : ℝ) * M'.valueFunction 0 v
        rw [hpd_eq v, hval0 v]
        have hqR : (q : ℝ) = (N₀ : ℝ) / ((N : ℝ) * (R_den : ℝ)) := by
          dsimp only [q]; push_cast; rfl
        have hNneR : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hNpos
        dsimp only [β, s0]
        rw [hqR]; field_simp [hNneR, hRneR]
      · induction r using Fin.cases with
        | zero =>
          induction c using Fin.cases with
          | zero => rw [ParametricMC.prependRow_P_zero_zero]; exact h0_rep
          | succ c' =>
            rw [ParametricMC.prependRow_P_zero_succ]
            dsimp only [row]
            split_ifs
            · exact hq_rep
            · exact h1q_rep
            · exact h0_rep
        | succ r' =>
          induction c using Fin.cases with
          | zero => rw [ParametricMC.prependRow_P_succ_zero]; exact h0_rep
          | succ c' =>
            rw [ParametricMC.prependRow_P_succ_succ]
            exact (hP₀_bit r' c').trans (by omega)

end Papers.arxiv_2504_17020
