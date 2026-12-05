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

public import Papers.arxiv_2504_17020.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NWR Equivalence Classes and Algorithm 1 (`algo:eq`)

This module formalizes the core definitions, soundness, and partition properties of Section 5
(`main.tex:568–595`) of Engelen, Pérez, and Rao, *Analyzing Value Functions of States in Parametric
Markov Chains* (`arXiv:2504.17020`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Trivially parametric Markov chains (`main.tex:569–571`)**:
  `IsTriviallyParametric`, `ParametricMC.toTriviallyParametric`, and `triv_nwr_imp_nwr`
  (any NWR relation or equivalence in the trivialized pMC transfers to the original pMC).
* **Extremal-value contraction (`main.tex:579`)**:
  `IsContracted` and characterization of extremal-value states
  (`valueFunction_eq_one_of_not_canReach_sink`, `valueFunction_lt_one_of_canReach_sink`,
  `valueFunction_pos_of_canReach_target`).
* **Computable Algorithm 1 (`algo:eq`, `main.tex:575–595`)**:
  `canReachIn`, `canReachSet`, `shortestDist`, `reverseBFSOrder`, `avoidsSet`, `domClass`,
  `algoEqLoop`, and `algoEqExits`.
* **Soundness & Partition Theorem (all well-formed / contracted pMCs)**:
  `domClass_nwrEquiv` and `algoEqExits_partition`.

Completeness of Algorithm 1 on trivially parametric MCs, quotient collapsing, and Remark 1 are
formalized in `Papers.arxiv_2504_17020.Collapse`.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix

/-! ### Trivially Parametric Markov Chains (`main.tex:569–571`) -/

/-- A pMC `M` is *trivially parametric* (`main.tex:571`) if every non-extremal transition edge
`(i, j)` is labeled by a distinct parameter `x_{i, j}`. -/
@[expose] def IsTriviallyParametric {m n : ℕ} (M : ParametricMC m n) : Prop :=
  ∃ var : Fin n → Fin n → Fin m,
    (∀ i j : Fin n, i ≠ M.sink → i ≠ M.target → M.HasEdge i j → M.P i j = X (var i j)) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin n,
      i₁ ≠ M.sink → i₁ ≠ M.target → M.HasEdge i₁ j₁ →
      i₂ ≠ M.sink → i₂ ≠ M.target → M.HasEdge i₂ j₂ →
      var i₁ j₁ = var i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)

private theorem fin_pair_lt {n : ℕ} (i j : Fin n) : i.val * n + j.val < n * n := by
  have hi := i.isLt; have hj := j.isLt
  calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
    _ = (i.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hi

/-- Boolean adjacency matrix of a pMC `M` (using classical decidability of `M.HasEdge`). -/
noncomputable def ParametricMC.adjBool {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) : Bool :=
  @decide (M.HasEdge i j) (Classical.propDecidable _)

theorem ParametricMC.adjBool_eq_true {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    M.adjBool i j = true ↔ M.HasEdge i j := by
  unfold adjBool; simp

/-- Obtain a trivially parametric MC from any pMC `M` by replacing every non-extremal transition
polynomial `p_{ij} ≢ 0` with a unique fresh variable `x_{i, j}` (`main.tex:569`). -/
noncomputable def ParametricMC.toTriviallyParametric {m n : ℕ} (M : ParametricMC m n) :
    ParametricMC (n * n) n where
  P i j :=
    if i = M.target then (if j = M.target then 1 else 0)
    else if i = M.sink then (if j = M.sink then 1 else 0)
    else if M.adjBool i j = true then X ⟨i.val * n + j.val, fin_pair_lt i j⟩
    else 0
  hn := M.hn

theorem ParametricMC.toTriviallyParametric_isTriviallyParametric {m n : ℕ} (M : ParametricMC m n) :
    IsTriviallyParametric M.toTriviallyParametric := by
  let var : Fin n → Fin n → Fin (n * n) := fun i j => ⟨i.val * n + j.val, fin_pair_lt i j⟩
  have ht_eq : M.toTriviallyParametric.target = M.target := rfl
  have hs_eq : M.toTriviallyParametric.sink = M.sink := rfl
  refine ⟨var, fun i j his hit hedge => ?_, fun i₁ j₁ i₂ j₂ _ _ _ _ _ _ heq => ?_⟩
  · rw [hs_eq] at his; rw [ht_eq] at hit
    have hMedge : M.adjBool i j = true := by
      by_contra h0
      apply hedge
      change (if i = M.target then _ else if i = M.sink then _ else
        if M.adjBool i j = true then _ else 0) = 0
      simp [hit, his, h0]
    change (if i = M.target then _ else if i = M.sink then _ else
      if M.adjBool i j = true then _ else 0) = _
    simp [hit, his, hMedge, var]
  · have hval := congrArg Fin.val heq
    dsimp only [var] at hval
    have hn_pos : 0 < n := by have := M.hn; omega
    have hj_eq : j₁.val = j₂.val := by
      have h1 := congrArg (· % n) hval
      simp only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt j₁.isLt,
        Nat.mod_eq_of_lt j₂.isLt] at h1
      exact h1
    have hi_eq : i₁.val = i₂.val := by
      have h1 : i₁.val * n = i₂.val * n := by omega
      exact Nat.eq_of_mul_eq_mul_right hn_pos h1
    exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩

theorem ParametricMC.toTriviallyParametric_hasEdge_iff {m n : ℕ} {M : ParametricMC m n}
    (hwf : M.IsWellFormed) (i j : Fin n) :
    M.toTriviallyParametric.HasEdge i j ↔ M.HasEdge i j := by
  by_cases hit : i = M.target
  · subst hit
    have h1 := hwf.1 j
    change (if M.target = M.target then (if j = M.target then (1 : MvPolynomial (Fin (n * n)) ℚ)
      else 0) else _) ≠ 0 ↔ M.P M.target j ≠ 0
    simp only [ite_true, h1]
    by_cases hj : j = M.target <;> simp [hj]
  · by_cases his : i = M.sink
    · subst his
      have h1 := hwf.2.1 j
      change (if M.sink = M.target then _ else if M.sink = M.sink then
        (if j = M.sink then (1 : MvPolynomial (Fin (n * n)) ℚ) else 0) else _) ≠ 0 ↔
        M.P M.sink j ≠ 0
      simp only [hit, ite_false, ite_true, h1]
      by_cases hj : j = M.sink <;> simp [hj]
    · rw [ParametricMC.hasEdge_iff]
      conv_lhs => unfold ParametricMC.toTriviallyParametric; dsimp only
      simp only [hit, his, ite_false]
      by_cases he : M.adjBool i j = true
      · simp only [he, ite_true, (M.adjBool_eq_true i j).mp he, iff_true]
        exact MvPolynomial.X_ne_zero _
      · have hne : ¬ M.HasEdge i j := fun h => he ((M.adjBool_eq_true i j).mpr h)
        simp [he, hne]

theorem ParametricMC.toTriviallyParametric_isWellFormed {m n : ℕ} {M : ParametricMC m n}
    (hwf : M.IsWellFormed) : M.toTriviallyParametric.IsWellFormed := by
  have hreach : ∀ a b : Fin n, M.CanReach a b → M.toTriviallyParametric.CanReach a b := by
    intro a b hr
    induction hr with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((M.toTriviallyParametric_hasEdge_iff hwf _ _).mpr h)
  have ht_eq : M.toTriviallyParametric.target = M.target := rfl
  have hs_eq : M.toTriviallyParametric.sink = M.sink := rfl
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => hreach i M.target (hwf.2.2 i hi)⟩
  · rw [ht_eq]
    change (if M.target = M.target then (if j = M.target then _ else _) else _) = _; simp
  · rw [hs_eq]
    have hst := M.sink_ne_target
    change (if M.sink = M.target then _ else if M.sink = M.sink then
      (if j = M.sink then _ else _) else _) = _
    simp [hst]

/-- Any NWR relation in the trivialized pMC `M.toTriviallyParametric` transfers to `M`
(`main.tex:569`). -/
theorem triv_nwr_imp_nwr {m n : ℕ} (M : ParametricMC m n) (hwf : M.IsWellFormed) (i j : Fin n)
    (h : M.toTriviallyParametric.NeverWorse i j) : M.NeverWorse i j := by
  intro v hv
  have hn_pos : 0 < n := by have := M.hn; omega
  let w : Fin (n * n) → ℝ := fun r =>
    evalReal (M.P ⟨r.val / n, Nat.div_lt_of_lt_mul r.isLt⟩ ⟨r.val % n, Nat.mod_lt _ hn_pos⟩) v
  have hw_idx : ∀ a b : Fin n, w ⟨a.val * n + b.val, fin_pair_lt a b⟩ = evalReal (M.P a b) v := by
    intro a b
    dsimp only [w]
    have hdiv : (a.val * n + b.val) / n = a.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt b.isLt, zero_add]
    have hmod : (a.val * n + b.val) % n = b.val := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt]
    congr 2 <;> exact Fin.ext (by assumption)
  have heval_eq : ∀ a b : Fin n, evalReal (M.toTriviallyParametric.P a b) w =
      evalReal (M.P a b) v := fun a b => by
    by_cases hat : a = M.target
    · subst hat; rw [hwf.1 b]
      change evalReal (if M.target = M.target then (if b = M.target then 1 else 0) else _) w = _
      by_cases hb : b = M.target <;> simp [hb]
    · by_cases has : a = M.sink
      · subst has; rw [hwf.2.1 b]
        change evalReal (if M.sink = M.target then _ else if M.sink = M.sink then
          (if b = M.sink then 1 else 0) else _) w = _
        by_cases hb : b = M.sink <;> simp [hat, hb]
      · change evalReal (if a = M.target then _ else if a = M.sink then _ else
          if M.adjBool a b = true then X ⟨a.val * n + b.val, fin_pair_lt a b⟩ else 0) w = _
        simp only [hat, has, ite_false]
        by_cases he : M.adjBool a b = true
        · simp [he, hw_idx]
        · have hne : ¬ M.HasEdge a b := fun h => he ((M.adjBool_eq_true a b).mpr h)
          have h0 : M.P a b = 0 := Classical.not_not.mp hne
          simp [he, h0]
  have hw_gp : M.toTriviallyParametric.IsGraphPreserving w := by
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · rw [heval_eq a b]
      exact hv.1 a b ((M.toTriviallyParametric_hasEdge_iff hwf a b).mp hab)
    · simp_rw [heval_eq]; exact hv.2 a
  have hmat : M.toTriviallyParametric.evalReachMatrix w = M.evalReachMatrix v := by
    ext a b
    simp only [ParametricMC.evalReachMatrix_apply]
    change (if a = b then 1 else 0) -
        (if a = M.sink ∨ a = M.target then 0 else evalReal (M.toTriviallyParametric.P a b) w) = _
    rw [heval_eq]
  have hvf : ∀ s : Fin n, M.toTriviallyParametric.valueFunction s w = M.valueFunction s v := by
    intro s
    rw [ParametricMC.valueFunction_eq_div, ParametricMC.valueFunction_eq_div,
      ParametricMC.evalReal_valueNum, ParametricMC.evalReal_valueDen,
      ParametricMC.evalReal_valueNum, ParametricMC.evalReal_valueDen, hmat]
    rfl
  rw [← hvf i, ← hvf j]
  exact h w hw_gp

/-- Any NWR equivalence in `M.toTriviallyParametric` transfers to `M` (`main.tex:569`). -/
theorem triv_nwrEquiv_imp_nwrEquiv {m n : ℕ} (M : ParametricMC m n) (hwf : M.IsWellFormed)
    (i j : Fin n) (h : M.toTriviallyParametric.NWREquiv i j) : M.NWREquiv i j :=
  ⟨triv_nwr_imp_nwr M hwf i j h.1, triv_nwr_imp_nwr M hwf j i h.2⟩

/-! ### Extremal-Value Characterization and Contraction (`main.tex:579`) -/

/-- A pMC is *contracted* (post Step 1 of Algorithm 1, `main.tex:579`) if it is well-formed (every
`i ≠ sink` reaches `target`) and every `i ≠ target` reaches `sink` (so no non-extremal state has
constant value `0` or `1`). -/
@[expose] def IsContracted {m n : ℕ} (M : ParametricMC m n) : Prop :=
  M.IsWellFormed ∧ ∀ i : Fin n, i ≠ M.target → M.CanReach i M.sink

/-- Every state that can reach `target` has strictly positive value at every graph-preserving
valuation of a well-formed pMC. -/
theorem valueFunction_pos_of_canReach_target {m n : ℕ} {M : ParametricMC m n}
    (hwf : M.IsWellFormed) {v : Fin m → ℝ} (hv : M.IsGraphPreserving v) {s : Fin n}
    (hr : M.CanReach s M.target) : 0 < M.valueFunction s v := by
  have hdet := hwf.det_evalReachMatrix_ne_zero hv
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => rw [M.valueFunction_target hdet]; exact zero_lt_one
  | head hedge hrest ih =>
    rename_i a b
    by_cases hat : a = M.target
    · subst hat; rw [M.valueFunction_target hdet]; exact zero_lt_one
    · have has : a ≠ M.sink := by
        intro h; subst h
        have h1 := hwf.2.1 b
        have hab : b = M.sink := by
          by_contra hne; exact hedge (by simpa [hne] using h1)
        subst hab
        -- `sink` cannot reach `target` since its only outgoing edge is to itself.
        have hstay : ∀ t, M.CanReach M.sink t → t = M.sink := by
          intro t hst
          induction hst with
          | refl => rfl
          | @tail b' c' _ he ihs =>
            subst ihs; by_contra hne; exact he (by simpa [hne] using hwf.2.1 c')
        exact M.sink_ne_target (hstay M.target hrest).symm
      rw [M.valueFunction_eq_sum hdet has hat]
      have hterm_pos : 0 < evalReal (M.P a b) v * M.valueFunction b v :=
        mul_pos ((hv.eval_pos_iff a b).mpr hedge) ih
      have hterm_le : evalReal (M.P a b) v * M.valueFunction b v ≤
          ∑ j : Fin n, evalReal (M.P a j) v * M.valueFunction j v :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hv.eval_nonneg a j)
          (M.valueFunction_mem_Icc hv hdet j).1) (Finset.mem_univ b)
      linarith

/-- Every state that can reach `sink` has value strictly less than `1` at every graph-preserving
valuation of a well-formed pMC. -/
theorem valueFunction_lt_one_of_canReach_sink {m n : ℕ} {M : ParametricMC m n}
    (hwf : M.IsWellFormed) {v : Fin m → ℝ} (hv : M.IsGraphPreserving v) {s : Fin n}
    (hr : M.CanReach s M.sink) : M.valueFunction s v < 1 := by
  have hdet := hwf.det_evalReachMatrix_ne_zero hv
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => rw [M.valueFunction_sink hdet]; exact zero_lt_one
  | head hedge hrest ih =>
    rename_i a b
    by_cases has : a = M.sink
    · subst has; rw [M.valueFunction_sink hdet]; exact zero_lt_one
    · have hat : a ≠ M.target := by
        intro h; subst h
        have hab : b = M.target := by
          by_contra hne; exact hedge (by simpa [hne] using hwf.1 b)
        subst hab
        have hstay : ∀ t, M.CanReach M.target t → t = M.target := by
          intro t htt
          induction htt with
          | refl => rfl
          | @tail b' c' _ he iht =>
            subst iht; by_contra hne; exact he (by simpa [hne] using hwf.1 c')
        exact M.sink_ne_target (hstay M.sink hrest)
      rw [M.valueFunction_eq_sum hdet has hat]
      have hsub : 1 - ∑ j : Fin n, evalReal (M.P a j) v * M.valueFunction j v =
          ∑ j : Fin n, evalReal (M.P a j) v * (1 - M.valueFunction j v) := by
        calc 1 - ∑ j : Fin n, evalReal (M.P a j) v * M.valueFunction j v
            = (∑ j : Fin n, evalReal (M.P a j) v) * 1 -
                ∑ j : Fin n, evalReal (M.P a j) v * M.valueFunction j v := by rw [hv.2 a, one_mul]
          _ = ∑ j : Fin n, evalReal (M.P a j) v * (1 - M.valueFunction j v) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
      have hpos : 0 < evalReal (M.P a b) v * (1 - M.valueFunction b v) :=
        mul_pos ((hv.eval_pos_iff a b).mpr hedge) (sub_pos.mpr ih)
      have hle : evalReal (M.P a b) v * (1 - M.valueFunction b v) ≤
          ∑ j : Fin n, evalReal (M.P a j) v * (1 - M.valueFunction j v) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hv.eval_nonneg a j)
          (sub_nonneg.mpr (M.valueFunction_mem_Icc hv hdet j).2)) (Finset.mem_univ b)
      linarith

/-- Any state of a well-formed pMC that cannot reach `sink` has value identically `1` (hence is
NWR-equivalent to `target`, justifying extremal-value contraction in Step 1 of Algorithm 1). -/
theorem valueFunction_eq_one_of_not_canReach_sink {m n : ℕ} {M : ParametricMC m n}
    (hwf : M.IsWellFormed) {s : Fin n} (hno : ¬ M.CanReach s M.sink) :
    M.NWREquiv s M.target := by
  classical
  rw [M.nwrEquiv_iff]
  intro v hv
  have hdet := hwf.det_evalReachMatrix_ne_zero hv
  rw [M.valueFunction_target hdet]
  let D : Finset (Fin n) := Finset.univ.filter fun x => ¬ M.CanReach x M.sink
  have hsD : s ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hno⟩
  obtain ⟨imax, himaxD, himax⟩ := Finset.exists_max_image D (fun x => 1 - M.valueFunction x v)
    ⟨s, hsD⟩
  have hmax_le0 : 1 - M.valueFunction imax v ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hstep : ∀ a b : Fin n, a ∈ D → 1 - M.valueFunction a v = 1 - M.valueFunction imax v →
        M.HasEdge a b → b ∈ D ∧ 1 - M.valueFunction b v = 1 - M.valueFunction imax v := by
      intro a b haD hamax hedge
      have ha_no : ¬ M.CanReach a M.sink := (Finset.mem_filter.mp haD).2
      have hb_no : ¬ M.CanReach b M.sink := fun hr => ha_no (Relation.ReflTransGen.head hedge hr)
      have hbD : b ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_no⟩
      have has : a ≠ M.sink := fun h => ha_no (h ▸ .refl)
      have hat : a ≠ M.target := by
        intro h; rw [h, M.valueFunction_target hdet, sub_self] at hamax; linarith
      have hclosed : ∀ j : Fin n, M.HasEdge a j → j ∈ D := fun j hj =>
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, fun hr => ha_no (Relation.ReflTransGen.head hj hr)⟩
      have hval_a := M.valueFunction_eq_sum hdet has hat
      have hsum_eq : ∑ j : Fin n, evalReal (M.P a j) v *
          ((1 - M.valueFunction imax v) - (1 - M.valueFunction j v)) = 0 := by
        calc ∑ j : Fin n, evalReal (M.P a j) v *
              ((1 - M.valueFunction imax v) - (1 - M.valueFunction j v))
            = (∑ j : Fin n, evalReal (M.P a j) v) * (1 - M.valueFunction imax v) -
                ((∑ j : Fin n, evalReal (M.P a j) v) -
                  ∑ j : Fin n, evalReal (M.P a j) v * M.valueFunction j v) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = 1 * (1 - M.valueFunction imax v) - (1 - M.valueFunction a v) := by
              rw [hv.2 a, ← hval_a]
          _ = 0 := by linarith
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ evalReal (M.P a j) v *
            ((1 - M.valueFunction imax v) - (1 - M.valueFunction j v)) := fun j _ => by
        by_cases hj : M.HasEdge a j
        · exact mul_nonneg (hv.eval_nonneg a j) (sub_nonneg.mpr (himax j (hclosed j hj)))
        · have h0 : M.P a j = 0 := Classical.not_not.mp hj
          simp [h0]
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq b (Finset.mem_univ b)
      have hppos := (hv.eval_pos_iff a b).mpr hedge
      rcases mul_eq_zero.mp hb0 with h1 | h2
      · linarith
      · exact ⟨hbD, by linarith⟩
    have himax_ne_sink : imax ≠ M.sink := fun h => (Finset.mem_filter.mp himaxD).2 (h ▸ .refl)
    have hprop : ∀ t : Fin n, M.CanReach imax t →
        t ∈ D ∧ 1 - M.valueFunction t v = 1 - M.valueFunction imax v := by
      intro t hr
      induction hr with
      | refl => exact ⟨himaxD, rfl⟩
      | tail _ hedge ih => exact hstep _ _ ih.1 ih.2 hedge
    have ht := (hprop M.target (hwf.2.2 imax himax_ne_sink)).2
    rw [M.valueFunction_target hdet, sub_self] at ht
    linarith
  have hs_le1 := (M.valueFunction_mem_Icc hv hdet s).2
  have hs_ge1 : 1 - M.valueFunction s v ≤ 0 := (himax s hsD).trans hmax_le0
  linarith

/-! ### Computable Graph Primitives and Algorithm 1 (`algo:eq`, `main.tex:575–595`) -/

/-- Bounded-step backward reachability in a directed graph `adj` avoiding `avoid` to `targets`. -/
@[expose] def canReachIn {n : ℕ} (adj : Fin n → Fin n → Bool) (avoid targets : Fin n → Bool) :
    ℕ → Fin n → Bool
  | 0, i => !avoid i && targets i
  | k + 1, i =>
    canReachIn adj avoid targets k i ||
      (!avoid i && (List.finRange n).any fun j => adj i j && canReachIn adj avoid targets k j)

/-- Exact reachability in an `n`-vertex graph avoiding `avoid` to `targets` (converges in `≤ n`
steps). -/
@[expose] def canReachSet {n : ℕ} (adj : Fin n → Fin n → Bool) (avoid targets : Fin n → Bool) :
    Fin n → Bool :=
  canReachIn adj avoid targets n

/-- Shortest-path distance from `u` to `target` in `adj` (`n + 1` if unreachable). -/
@[expose] def shortestDist {n : ℕ} (adj : Fin n → Fin n → Bool) (target : Fin n) (u : Fin n) : ℕ :=
  ((List.range (n + 1)).find? fun d =>
    canReachIn adj (fun _ => false) (fun x => decide (x = target)) d u).getD (n + 1)

/-- Reverse BFS ordering of all `n` vertices by nondecreasing distance to `target`
(`main.tex:582`). -/
@[expose] def reverseBFSOrder {n : ℕ} (adj : Fin n → Fin n → Bool) (target : Fin n) :
    List (Fin n) :=
  (List.range (n + 2)).flatMap fun d =>
    (List.finRange n).filter fun u => decide (shortestDist adj target u = d)

/-- Set `U` of states having a path to `target` or `sink` avoiding `u` (`main.tex:587`). -/
@[expose] def avoidsSet {n : ℕ} (adj : Fin n → Fin n → Bool) (sink target u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun s =>
    canReachSet adj (fun x => decide (x = u)) (fun x => decide (x = target ∨ x = sink)) s = true

theorem mem_avoidsSet_iff {n : ℕ} (adj : Fin n → Fin n → Bool) (sink target u s : Fin n) :
    s ∈ avoidsSet adj sink target u ↔
      canReachSet adj (fun x => decide (x = u))
        (fun x => decide (x = target ∨ x = sink)) s = true := by
  simp [avoidsSet]

/-- Dominance class `ũ = {u} ∪ (V \ U)` of Algorithm 1 (`main.tex:588`). -/
@[expose] def domClass {n : ℕ} (adj : Fin n → Fin n → Bool) (sink target u : Fin n) :
    Finset (Fin n) :=
  insert u (Finset.univ \ avoidsSet adj sink target u)

theorem mem_domClass_iff {n : ℕ} (adj : Fin n → Fin n → Bool) (sink target u s : Fin n) :
    s ∈ domClass adj sink target u ↔ s = u ∨ s ∉ avoidsSet adj sink target u := by
  simp [domClass]

/-- Main loop of Algorithm 1 (`algo:eq`, `main.tex:583–591`) returning the selected exits `EC`. -/
@[expose] def algoEqLoop {n : ℕ} (adj : Fin n → Fin n → Bool) (sink target : Fin n)
    (order : List (Fin n)) (todo : Finset (Fin n)) (ec : List (Fin n)) : List (Fin n) :=
  match order with
  | [] => ec.reverse
  | u :: rest =>
    if u ∈ todo then
      algoEqLoop adj sink target rest (todo \ domClass adj sink target u) (u :: ec)
    else
      algoEqLoop adj sink target rest todo ec

/-- Exits `EC` computed by Algorithm 1 (`algo:eq`, `main.tex:575–595`). -/
@[expose] def algoEqExits {n : ℕ} (adj : Fin n → Fin n → Bool) (sink target : Fin n) :
    List (Fin n) :=
  algoEqLoop adj sink target (reverseBFSOrder adj target) Finset.univ []

/-- Number of outer loop iterations of Algorithm 1 (`≤ n`, visiting each state once,
`main.tex:573`). -/
theorem reverseBFSOrder_perm_finRange {n : ℕ} (adj : Fin n → Fin n → Bool) (target : Fin n) :
    (reverseBFSOrder adj target).Nodup ∧ ∀ u : Fin n, u ∈ reverseBFSOrder adj target := by
  have hdist_le : ∀ u : Fin n, shortestDist adj target u < n + 2 := fun u => by
    unfold shortestDist
    cases h : (List.range (n + 1)).find? (fun d =>
        canReachIn adj (fun _ => false) (fun x => decide (x = target)) d u) with
    | none => simp
    | some d =>
      have hmem := List.mem_of_find?_eq_some h
      rw [List.mem_range] at hmem
      simp; omega
  constructor
  · unfold reverseBFSOrder
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => (List.nodup_finRange n).filter _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij u hui huj
    simp only [List.getElem_range, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hui huj
    omega
  · intro u
    unfold reverseBFSOrder
    rw [List.mem_flatMap]
    exact ⟨shortestDist adj target u, List.mem_range.mpr (hdist_le u),
      List.mem_filter.mpr ⟨List.mem_finRange u, by simp⟩⟩

theorem reverseBFSOrder_length {n : ℕ} (adj : Fin n → Fin n → Bool) (target : Fin n) :
    (reverseBFSOrder adj target).length = n := by
  obtain ⟨hnd, hmem⟩ := reverseBFSOrder_perm_finRange adj target
  have h1 : (reverseBFSOrder adj target).toFinset = Finset.univ := by
    ext u; simp [hmem u]
  rw [← List.toFinset_card_of_nodup hnd, h1, Finset.card_univ, Fintype.card_fin]

/-- Relational characterization of `canReachIn`: avoiding `avoid`, there is a path of length `≤ d`
from `u` to some `t` with `targets t = true`. -/
inductive AvoidsPathLe {n : ℕ} (adj : Fin n → Fin n → Bool) (avoid : Fin n → Bool) :
    ℕ → Fin n → Fin n → Prop
  | refl {d : ℕ} {u : Fin n} (hu : avoid u = false) : AvoidsPathLe adj avoid d u u
  | step {d : ℕ} {a b c : Fin n} (ha : avoid a = false) (hab : adj a b = true)
      (hbc : AvoidsPathLe adj avoid d b c) : AvoidsPathLe adj avoid (d + 1) a c

private theorem avoidsPathLe_mono {n : ℕ} {adj : Fin n → Fin n → Bool} {avoid : Fin n → Bool}
    {d₁ d₂ : ℕ} {a b : Fin n} (h : AvoidsPathLe adj avoid d₁ a b) (hle : d₁ ≤ d₂) :
    AvoidsPathLe adj avoid d₂ a b := by
  induction h generalizing d₂ with
  | refl hu => exact .refl hu
  | step ha hab _ ih =>
    cases d₂ with
    | zero => omega
    | succ d₂' => exact .step ha hab (ih (by omega))

private theorem avoidsPathLe_trans {n : ℕ} {adj : Fin n → Fin n → Bool} {avoid : Fin n → Bool}
    {d₁ d₂ : ℕ} {a b c : Fin n} (h1 : AvoidsPathLe adj avoid d₁ a b)
    (h2 : AvoidsPathLe adj avoid d₂ b c) : AvoidsPathLe adj avoid (d₁ + d₂) a c := by
  induction h1 with
  | refl _ => exact avoidsPathLe_mono h2 (Nat.le_add_left _ _)
  | step ha hab _ ih =>
    rw [Nat.succ_add]
    exact .step ha hab (ih h2)

private theorem canReachIn_iff {n : ℕ} (adj : Fin n → Fin n → Bool) (avoid targets : Fin n → Bool)
    (d : ℕ) (u : Fin n) :
    canReachIn adj avoid targets d u = true ↔
      ∃ t : Fin n, targets t = true ∧ AvoidsPathLe adj avoid d u t := by
  induction d generalizing u with
  | zero =>
    simp only [canReachIn, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hu, ht⟩; exact ⟨u, ht, .refl hu⟩
    · rintro ⟨t, ht, hp⟩; cases hp with | refl hu => exact ⟨hu, ht⟩
  | succ d ih =>
    simp only [canReachIn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro (hprev | ⟨hu, b, hab, hb⟩)
      · obtain ⟨t, ht, hp⟩ := (ih u).mp hprev
        exact ⟨t, ht, avoidsPathLe_mono hp (Nat.le_succ d)⟩
      · obtain ⟨t, ht, hp⟩ := (ih b).mp hb
        exact ⟨t, ht, .step hu hab hp⟩
    · rintro ⟨t, ht, hp⟩
      cases hp with
      | refl hu =>
        left; exact (ih u).mpr ⟨u, ht, .refl hu⟩
      | step hu hab hrest =>
        right; exact ⟨hu, _, hab, (ih _).mpr ⟨t, ht, hrest⟩⟩

/-- Any path avoiding `avoid` in an `n`-vertex graph can be shortened to length `≤ n`. -/
private theorem avoidsPathLe_shorten {n : ℕ} {adj : Fin n → Fin n → Bool} {avoid : Fin n → Bool}
    {d : ℕ} {a b : Fin n} (hp : AvoidsPathLe adj avoid d a b) :
    AvoidsPathLe adj avoid n a b := by
  -- Extract the list of vertices visited along the path.
  have hex : ∀ {k : ℕ} {x y : Fin n}, AvoidsPathLe adj avoid k x y →
      ∃ L : List (Fin n), L.length ≤ k + 1 ∧ L.head? = some x ∧ L.getLast? = some y ∧
        (∀ z ∈ L, avoid z = false) ∧ L.IsChain (fun p q => adj p q = true) := by
    intro k x y h
    induction h with
    | @refl _ u' hu =>
      exact ⟨[u'], by simp, rfl, List.getLast?_singleton, fun z hz => by simp_all,
        List.isChain_singleton _⟩
    | step ha hab hrest ih =>
      obtain ⟨L, hlen, hhd, hlast, hav, hch⟩ := ih
      cases L with
      | nil => simp at hhd
      | cons b' bs =>
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        refine ⟨_ :: b' :: bs, by simp at hlen ⊢; omega, rfl, by simpa using hlast,
          fun z hz => by
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact hav z hz,
          List.isChain_cons_cons.mpr ⟨hab, hch⟩⟩
  -- Shorten any valid chain to a nodup chain (hence length `≤ n`, so `≤ n - 1` steps).
  have hshort : ∀ (m : ℕ) (L : List (Fin n)), L.length ≤ m → L.head? = some a →
      L.getLast? = some b → (∀ z ∈ L, avoid z = false) →
      L.IsChain (fun p q => adj p q = true) →
      ∃ L' : List (Fin n), L'.Nodup ∧ L'.head? = some a ∧ L'.getLast? = some b ∧
        (∀ z ∈ L', avoid z = false) ∧ L'.IsChain (fun p q => adj p q = true) := by
    intro m
    induction m with
    | zero => intro L hlen hhd; cases L <;> simp at hlen hhd
    | succ m ih =>
      intro L hlen hhd hlast hav hch
      by_cases hnd : L.Nodup
      · exact ⟨L, hnd, hhd, hlast, hav, hch⟩
      · -- Duplicate vertex `z`: split `L = pre ++ [z] ++ mid ++ [z] ++ suf` and shortcut `mid`.
        have hdup : ∃ pre mid suf : List (Fin n), ∃ z : Fin n,
            L = pre ++ z :: mid ++ z :: suf := by
          clear hlen hhd hlast hav hch ih
          induction L with
          | nil => exact absurd List.nodup_nil hnd
          | cons x xs ihL =>
            rw [List.nodup_cons] at hnd
            by_cases hx : x ∈ xs
            · obtain ⟨mid, suf, rfl⟩ := List.append_of_mem hx
              exact ⟨[], mid, suf, x, rfl⟩
            · push Not at hnd
              obtain ⟨pre, mid, suf, z, rfl⟩ := ihL (hnd hx)
              exact ⟨x :: pre, mid, suf, z, rfl⟩
        obtain ⟨pre, mid, suf, z, rfl⟩ := hdup
        let L1 := pre ++ z :: suf
        have hlen1 : L1.length ≤ m := by simp [L1] at hlen ⊢; omega
        have hhd1 : L1.head? = some a := by
          cases pre with
          | nil => simpa [L1] using hhd
          | cons x xs => simpa [L1] using hhd
        have hlast1 : L1.getLast? = some b := by
          have h1 : (pre ++ z :: mid ++ z :: suf).getLast? = (z :: suf).getLast? := by
            have hsp : pre ++ z :: mid ++ z :: suf = (pre ++ z :: mid) ++ (z :: suf) := by
              simp [List.append_assoc]
            rw [hsp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z suf)]
          have h2 : (pre ++ z :: suf).getLast? = (z :: suf).getLast? :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z suf)
          rw [h2, ← h1]; exact hlast
        have hav1 : ∀ w ∈ L1, avoid w = false := fun w hw => by
          apply hav w
          simp only [L1, List.mem_append, List.mem_cons] at hw ⊢
          rcases hw with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        have hch1 : L1.IsChain (fun p q => adj p q = true) := by
          have hA : (pre ++ [z]).IsChain (fun p q => adj p q = true) := by
            have hprefix : (pre ++ [z]) ++ (mid ++ z :: suf) = pre ++ z :: mid ++ z :: suf := by
              simp [List.append_assoc]
            rw [← hprefix] at hch
            exact hch.left_of_append
          have hB : (z :: suf).IsChain (fun p q => adj p q = true) := by
            have hsp : pre ++ z :: mid ++ z :: suf = (pre ++ z :: mid) ++ (z :: suf) := by
              simp [List.append_assoc]
            rw [hsp] at hch
            exact hch.right_of_append
          cases pre with
          | nil => simpa [L1] using hB
          | cons x xs =>
            have hjoin : ∀ (u v : List (Fin n)) (c : Fin n),
                (u ++ [c]).IsChain (fun p q => adj p q = true) →
                (c :: v).IsChain (fun p q => adj p q = true) →
                (u ++ c :: v).IsChain (fun p q => adj p q = true) := by
              intro u
              induction u with
              | nil => intro v c _ hv; exact hv
              | cons p ps ihu =>
                intro v c hu hv
                cases ps with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at hu ⊢
                  exact ⟨hu.1, hv⟩
                | cons q qs =>
                  simp only [List.cons_append, List.isChain_cons_cons] at hu ⊢
                  exact ⟨hu.1, ihu v c hu.2 hv⟩
            exact hjoin (x :: xs) suf z hA hB
        exact ih L1 hlen1 hhd1 hlast1 hav1 hch1
  -- Convert a chain of length `≤ n` back to `AvoidsPathLe adj avoid n a b`.
  have hback : ∀ (L : List (Fin n)) (x y : Fin n), L.head? = some x → L.getLast? = some y →
      (∀ z ∈ L, avoid z = false) → L.IsChain (fun p q => adj p q = true) →
      AvoidsPathLe adj avoid L.length x y := by
    intro L
    induction L with
    | nil => intro x _ hhd; simp at hhd
    | cons p ps ihL =>
      intro x y hhd hlast hav hch
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      cases ps with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        exact .refl (hav p (List.mem_cons_self ..))
      | cons q qs =>
        rw [List.isChain_cons_cons] at hch
        have hstep := ihL q y rfl (by simpa using hlast)
          (fun z hz => hav z (List.mem_cons_of_mem p hz)) hch.2
        exact .step (hav p (List.mem_cons_self ..)) hch.1 hstep
  obtain ⟨L, _, hhd, hlast, hav, hch⟩ := hex hp
  obtain ⟨L', hnd, hhd', hlast', hav', hch'⟩ := hshort L.length L le_rfl hhd hlast hav hch
  have hlen' : L'.length ≤ n := by
    have hcard := List.toFinset_card_of_nodup hnd
    calc L'.length = L'.toFinset.card := hcard.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  exact avoidsPathLe_mono (hback L' a b hhd' hlast' hav' hch') hlen'

theorem canReachSet_iff {n : ℕ} (adj : Fin n → Fin n → Bool) (avoid targets : Fin n → Bool)
    (u : Fin n) :
    canReachSet adj avoid targets u = true ↔
      ∃ (d : ℕ) (t : Fin n), targets t = true ∧ AvoidsPathLe adj avoid d u t := by
  unfold canReachSet
  rw [canReachIn_iff]
  constructor
  · rintro ⟨t, ht, hp⟩; exact ⟨n, t, ht, hp⟩
  · rintro ⟨d, t, ht, hp⟩; exact ⟨t, ht, avoidsPathLe_shorten hp⟩

theorem canReach_iff_avoidsPath_false {m n : ℕ} (M : ParametricMC m n) (a b : Fin n) :
    M.CanReach a b ↔ ∃ d : ℕ, AvoidsPathLe M.adjBool (fun _ => false) d a b := by
  constructor
  · intro hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl rfl⟩
    | head hedge _ ih =>
      obtain ⟨d, hp⟩ := ih
      exact ⟨d + 1, .step rfl ((M.adjBool_eq_true _ _).mpr hedge) hp⟩
  · rintro ⟨d, hp⟩
    induction hp with
    | refl _ => exact .refl
    | step _ hab _ ih => exact Relation.ReflTransGen.head ((M.adjBool_eq_true _ _).mp hab) ih

private theorem shortestDist_eq_of_min {n : ℕ} (adj : Fin n → Fin n → Bool) (target u : Fin n)
    (d : ℕ) (hd : d ≤ n) (hreach : AvoidsPathLe adj (fun _ => false) d u target)
    (hmin : ∀ d' < d, ¬ AvoidsPathLe adj (fun _ => false) d' u target) :
    shortestDist adj target u = d := by
  have hpred : ∀ k : ℕ,
      canReachIn adj (fun _ => false) (fun x => decide (x = target)) k u = true ↔
      AvoidsPathLe adj (fun _ => false) k u target := fun k => by
    rw [canReachIn_iff]
    constructor
    · rintro ⟨t, ht, hp⟩; simp only [decide_eq_true_eq] at ht; subst ht; exact hp
    · intro hp; exact ⟨target, by simp, hp⟩
  have hfind : (List.range (n + 1)).find? (fun k =>
      canReachIn adj (fun _ => false) (fun x => decide (x = target)) k u) = some d := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨(hpred d).mpr hreach, List.range d, (List.range (n + 1)).drop (d + 1), ?_, ?_⟩
    · have h1 : List.range (n + 1) = List.range (d + 1) ++ (List.range (n + 1)).drop (d + 1) := by
        conv_lhs => rw [← List.take_append_drop (d + 1) (List.range (n + 1))]
        rw [List.take_range, Nat.min_eq_left (by omega : d + 1 ≤ n + 1)]
      calc List.range (n + 1)
          = List.range (d + 1) ++ (List.range (n + 1)).drop (d + 1) := h1
        _ = List.range d ++ d :: (List.range (n + 1)).drop (d + 1) := by
            rw [List.range_succ, List.append_assoc, List.singleton_append]
    · intro k hk
      rw [List.mem_range] at hk
      simp only [Bool.not_eq_true']
      rw [Bool.eq_false_iff]; intro ht
      exact hmin k hk ((hpred k).mp ht)
  unfold shortestDist; rw [hfind]; rfl

theorem shortestDist_le_of_path {n : ℕ} (adj : Fin n → Fin n → Bool) (target u : Fin n)
    {d : ℕ} (hp : AvoidsPathLe adj (fun _ => false) d u target) :
    shortestDist adj target u ≤ d := by
  classical
  have hex : ∃ k ≤ n, AvoidsPathLe adj (fun _ => false) k u target :=
    ⟨n, le_rfl, avoidsPathLe_shorten hp⟩
  let d₀ := Nat.find hex
  have hd₀_spec := Nat.find_spec hex
  have hd₀_min : ∀ k < d₀, ¬ AvoidsPathLe adj (fun _ => false) k u target := fun k hk hpk =>
    Nat.find_min hex hk ⟨(hk.trans_le hd₀_spec.1).le, hpk⟩
  have heq : shortestDist adj target u = d₀ :=
    shortestDist_eq_of_min adj target u d₀ hd₀_spec.1 hd₀_spec.2 hd₀_min
  rw [heq]
  by_cases hdn : d ≤ n
  · exact Nat.find_min' hex ⟨hdn, hp⟩
  · exact hd₀_spec.1.trans (by omega)

theorem exists_shortestPath {n : ℕ} (adj : Fin n → Fin n → Bool) (target u : Fin n)
    (hreach : ∃ d, AvoidsPathLe adj (fun _ => false) d u target) :
    shortestDist adj target u ≤ n ∧
      AvoidsPathLe adj (fun _ => false) (shortestDist adj target u) u target := by
  classical
  obtain ⟨d, hp⟩ := hreach
  have hex : ∃ k ≤ n, AvoidsPathLe adj (fun _ => false) k u target :=
    ⟨n, le_rfl, avoidsPathLe_shorten hp⟩
  let d₀ := Nat.find hex
  have hd₀_spec := Nat.find_spec hex
  have hd₀_min : ∀ k < d₀, ¬ AvoidsPathLe adj (fun _ => false) k u target := fun k hk hpk =>
    Nat.find_min hex hk ⟨(hk.trans_le hd₀_spec.1).le, hpk⟩
  rw [shortestDist_eq_of_min adj target u d₀ hd₀_spec.1 hd₀_spec.2 hd₀_min]
  exact hd₀_spec

/-! ### Soundness and Partition Theorem for Algorithm 1 (`algo:eq`, `main.tex:575–595`) -/

/-- **Soundness of `domClass` for ALL well-formed pMCs**: Every state `w ∈ domClass M u` is
NWR-equivalent to `u` (`M.NWREquiv w u`). -/
theorem domClass_nwrEquiv {m n : ℕ} {M : ParametricMC m n} (hwf : M.IsWellFormed)
    (u w : Fin n) (hw : w ∈ domClass M.adjBool M.sink M.target u) : M.NWREquiv w u := by
  classical
  rw [M.nwrEquiv_iff]
  intro v hv
  have hdet := hwf.det_evalReachMatrix_ne_zero hv
  let D : Finset (Fin n) := domClass M.adjBool M.sink M.target u \ {u}
  by_cases hwu : w = u
  · rw [hwu]
  · have hwD : w ∈ D := Finset.mem_sdiff.mpr ⟨hw, by simp [hwu]⟩
    have hD_not_av : ∀ s ∈ D, s ≠ u ∧ s ∉ avoidsSet M.adjBool M.sink M.target u := fun s hs => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.mp hs
      have hne : s ≠ u := by simpa using hs2
      have hs3 : s ∈ Finset.univ \ avoidsSet M.adjBool M.sink M.target u := by
        simpa [domClass, hne] using hs1
      exact ⟨hne, (Finset.mem_sdiff.mp hs3).2⟩
    have hD_nonext : ∀ s ∈ D, s ≠ M.sink ∧ s ≠ M.target := fun s hs => by
      obtain ⟨hne, hnav⟩ := hD_not_av s hs
      constructor <;> intro h <;> apply hnav <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, (canReachSet_iff _ _ _ _).mpr
          ⟨0, s, by simp [h], .refl (by simp [hne])⟩⟩
    have hD_closed : ∀ s ∈ D, ∀ j : Fin n, M.HasEdge s j → j = u ∨ j ∈ D := by
      intro s hs j hedge
      by_cases hju : j = u
      · exact Or.inl hju
      · right
        obtain ⟨hsu, hsnav⟩ := hD_not_av s hs
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun hjav => hsnav ?_⟩), by simp [hju]⟩
        obtain ⟨d, t, ht, hp⟩ := (canReachSet_iff _ _ _ _).mp (Finset.mem_filter.mp hjav).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, (canReachSet_iff _ _ _ _).mpr
          ⟨d + 1, t, ht, .step (by simp [hsu]) ((M.adjBool_eq_true s j).mpr hedge) hp⟩⟩
    -- Discrete maximum principle on `y x := |g_x(v) - g_u(v)|` over `D`.
    let y : Fin n → ℝ := fun x => M.valueFunction x v - M.valueFunction u v
    obtain ⟨imax, himaxD, himax⟩ := Finset.exists_max_image D (fun x => |y x|) ⟨w, hwD⟩
    have hmax0 : |y imax| = 0 := by
      by_contra hne0
      have hmax_pos : 0 < |y imax| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
      have hstep : ∀ s j : Fin n, s ∈ D → |y s| = |y imax| → M.HasEdge s j →
          j ∈ D ∧ |y j| = |y imax| := by
        intro s j hsD hsmax hedge
        obtain ⟨hss, hst⟩ := hD_nonext s hsD
        have hys : y s = ∑ k : Fin n, evalReal (M.P s k) v * y k := by
          dsimp only [y]
          rw [M.valueFunction_eq_sum hdet hss hst]
          calc ∑ k : Fin n, evalReal (M.P s k) v * M.valueFunction k v - M.valueFunction u v
              = ∑ k : Fin n, evalReal (M.P s k) v * M.valueFunction k v -
                  (∑ k : Fin n, evalReal (M.P s k) v) * M.valueFunction u v := by
                rw [hv.2 s, one_mul]
            _ = ∑ k : Fin n,
                  evalReal (M.P s k) v * (M.valueFunction k v - M.valueFunction u v) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
        have hbound : ∀ k : Fin n, M.HasEdge s k → |y k| ≤ |y imax| := fun k hk => by
          rcases hD_closed s hsD k hk with rfl | hkD
          · simp [y]
          · exact himax k hkD
        have hle_sum : |y s| ≤ ∑ k : Fin n, evalReal (M.P s k) v * |y k| := by
          rw [hys]
          calc |∑ k : Fin n, evalReal (M.P s k) v * y k|
              ≤ ∑ k : Fin n, |evalReal (M.P s k) v * y k| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k : Fin n, evalReal (M.P s k) v * |y k| := Finset.sum_congr rfl fun k _ => by
                rw [abs_mul, abs_of_nonneg (hv.eval_nonneg s k)]
        have hsum_le : ∑ k : Fin n, evalReal (M.P s k) v * |y k| ≤ |y imax| := by
          calc ∑ k : Fin n, evalReal (M.P s k) v * |y k|
              ≤ ∑ k : Fin n, evalReal (M.P s k) v * |y imax| :=
                Finset.sum_le_sum fun k _ => by
                  by_cases hk : M.HasEdge s k
                  · exact mul_le_mul_of_nonneg_left (hbound k hk) (hv.eval_nonneg s k)
                  · have h0 : M.P s k = 0 := Classical.not_not.mp hk; simp [h0]
            _ = |y imax| := by rw [← Finset.sum_mul, hv.2 s, one_mul]
        have hsum_eq : ∑ k : Fin n, evalReal (M.P s k) v * (|y imax| - |y k|) = 0 := by
          have h1 : ∑ k : Fin n, evalReal (M.P s k) v * |y k| = |y imax| :=
            le_antisymm hsum_le (hsmax ▸ hle_sum)
          calc ∑ k : Fin n, evalReal (M.P s k) v * (|y imax| - |y k|)
              = (∑ k : Fin n, evalReal (M.P s k) v) * |y imax| -
                  ∑ k : Fin n, evalReal (M.P s k) v * |y k| := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
            _ = 0 := by rw [hv.2 s, one_mul, h1, sub_self]
        have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ evalReal (M.P s k) v * (|y imax| - |y k|) := fun k _ => by
          by_cases hk : M.HasEdge s k
          · exact mul_nonneg (hv.eval_nonneg s k) (sub_nonneg.mpr (hbound k hk))
          · have h0 : M.P s k = 0 := Classical.not_not.mp hk; simp [h0]
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq j (Finset.mem_univ j)
        have hppos := (hv.eval_pos_iff s j).mpr hedge
        have hjmax : |y j| = |y imax| := by
          rcases mul_eq_zero.mp hj0 with h1 | h2 <;> linarith
        have hjD : j ∈ D := by
          rcases hD_closed s hsD j hedge with rfl | hjD
          · simp [y] at hjmax; linarith
          · exact hjD
        exact ⟨hjD, hjmax⟩
      have hprop : ∀ t : Fin n, M.CanReach imax t → t ∈ D ∧ |y t| = |y imax| := by
        intro t hr
        induction hr with
        | refl => exact ⟨himaxD, rfl⟩
        | tail _ hedge ih => exact hstep _ _ ih.1 ih.2 hedge
      have htD := (hprop M.target (hwf.2.2 imax (hD_nonext imax himaxD).1)).1
      exact (hD_nonext M.target htD).2 rfl
    have hw0 : |y w| = 0 := le_antisymm ((himax w hwD).trans hmax0.le) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hw0)

/-- Ordering property of `reverseBFSOrder`: if `u` appears before `w` in `reverseBFSOrder`, then
`shortestDist u ≤ shortestDist w`. -/
private theorem reverseBFSOrder_mono_dist {n : ℕ} (adj : Fin n → Fin n → Bool) (target : Fin n) :
    (reverseBFSOrder adj target).Pairwise fun u w =>
      shortestDist adj target u ≤ shortestDist adj target w := by
  unfold reverseBFSOrder
  rw [List.pairwise_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have hi' := (List.mem_filter.mp (List.getElem_mem hi)).2
    have hj' := (List.mem_filter.mp (List.getElem_mem hj)).2
    simp only [decide_eq_true_eq] at hi' hj'
    omega
  · refine (List.pairwise_lt_range.imp fun h => le_of_lt h).imp_of_mem ?_
    intro d₁ d₂ _ _ hle u hu w hw
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu hw
    omega

/-- In a contracted well-formed pMC, if `u₁` precedes `u₂` in `reverseBFSOrder` and
`u₂ ∉ domClass u₁`, then `domClass u₁` and `domClass u₂` are disjoint! -/
private theorem domClass_disjoint_of_dist_le {m n : ℕ} {M : ParametricMC m n}
    (hc : IsContracted M) {u₁ u₂ : Fin n} (hle : shortestDist M.adjBool M.target u₁ ≤
      shortestDist M.adjBool M.target u₂)
    (hnot : u₂ ∉ domClass M.adjBool M.sink M.target u₁) :
    Disjoint (domClass M.adjBool M.sink M.target u₁) (domClass M.adjBool M.sink M.target u₂) := by
  have hne : u₁ ≠ u₂ := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
  have hu2_av1 : u₂ ∈ avoidsSet M.adjBool M.sink M.target u₁ := by
    by_contra h
    exact hnot (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₂, h⟩))
  -- Show `u₁ ∈ avoidsSet M u₂`: a shortest path from `u₁` to `target` (or `u₁ = sink`) avoids `u₂`.
  have hu1_av2 : u₁ ∈ avoidsSet M.adjBool M.sink M.target u₂ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, (canReachSet_iff _ _ _ _).mpr ?_⟩
    by_cases h1s : u₁ = M.sink
    · exact ⟨0, u₁, by simp [h1s], .refl (by simp [hne])⟩
    · obtain ⟨_, hsp⟩ := exists_shortestPath M.adjBool M.target u₁
        ((canReach_iff_avoidsPath_false M u₁ M.target).mp (hc.1.2.2 u₁ h1s))
      -- Every vertex `z ≠ u₁` on a shortest path from `u₁` to `target` has strictly smaller dist.
      have havoid : ∀ {d : ℕ} {a t : Fin n},
          AvoidsPathLe M.adjBool (fun _ => false) d a t → t = M.target →
          d ≤ shortestDist M.adjBool M.target u₂ → a ≠ u₂ →
          AvoidsPathLe M.adjBool (fun x => decide (x = u₂)) d a M.target := by
        intro d a t hp
        induction hp with
        | refl _ => intro ht _ ha; subst ht; exact .refl (by simp [ha])
        | @step d' a' b' c' _ hab hrest ih =>
          intro ht hd ha
          subst ht
          have hb_ne : b' ≠ u₂ := by
            intro h; subst h
            have hle' := shortestDist_le_of_path M.adjBool M.target b' hrest
            omega
          exact .step (by simp [ha]) hab (ih rfl (by omega) hb_ne)
      exact ⟨shortestDist M.adjBool M.target u₁, M.target, by simp, havoid hsp rfl hle hne⟩
  -- Now prove disjointness: suppose `w ∈ domClass u₁ ∩ domClass u₂`.
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have hw_not_av : ∀ u, w ∈ domClass M.adjBool M.sink M.target u → w ≠ u →
      w ∉ avoidsSet M.adjBool M.sink M.target u := fun u hwu hne' => by
    simpa [domClass, hne'] using hwu
  by_cases hw1eq : w = u₁
  · subst hw1eq; exact hw_not_av u₂ hw2 hne hu1_av2
  · by_cases hw2eq : w = u₂
    · subst hw2eq; exact hw_not_av u₁ hw1 hne.symm hu2_av1
    · have hws : w ≠ M.sink := by
        intro h; subst h
        apply hw_not_av u₁ hw1 hw1eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canReachSet_iff _ _ _ _).mpr
          ⟨0, M.sink, by simp, .refl (by simp [hw1eq])⟩⟩
      obtain ⟨d, hp⟩ := (canReach_iff_avoidsPath_false M w M.target).mp (hc.1.2.2 w hws)
      have hcontra : ∀ {k : ℕ} {a t : Fin n},
          AvoidsPathLe M.adjBool (fun _ => false) k a t → t = M.target →
          a ≠ u₁ → a ≠ u₂ →
          a ∈ avoidsSet M.adjBool M.sink M.target u₁ ∨
            a ∈ avoidsSet M.adjBool M.sink M.target u₂ := by
        intro k a t h
        induction h with
        | refl _ =>
          intro ht h1 _
          subst ht
          left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canReachSet_iff _ _ _ _).mpr
            ⟨0, M.target, by simp, .refl (by simp [h1])⟩⟩
        | @step k' a' b' c' _ hab hrest ih =>
          intro ht ha1 ha2
          subst ht
          by_cases hb1 : b' = u₁
          · subst hb1; right
            obtain ⟨d2, t2, ht2, hp2⟩ := (canReachSet_iff _ _ _ _).mp
              (Finset.mem_filter.mp hu1_av2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a', (canReachSet_iff _ _ _ _).mpr
              ⟨d2 + 1, t2, ht2, .step (by simp [ha2]) hab hp2⟩⟩
          · by_cases hb2 : b' = u₂
            · subst hb2; left
              obtain ⟨d1, t1, ht1, hp1⟩ := (canReachSet_iff _ _ _ _).mp
                (Finset.mem_filter.mp hu2_av1).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ a', (canReachSet_iff _ _ _ _).mpr
                ⟨d1 + 1, t1, ht1, .step (by simp [ha1]) hab hp1⟩⟩
            · rcases ih rfl hb1 hb2 with h1 | h2
              · left
                obtain ⟨d1, t1, ht1, hp1⟩ := (canReachSet_iff _ _ _ _).mp
                  (Finset.mem_filter.mp h1).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a', (canReachSet_iff _ _ _ _).mpr
                  ⟨d1 + 1, t1, ht1, .step (by simp [ha1]) hab hp1⟩⟩
              · right
                obtain ⟨d2, t2, ht2, hp2⟩ := (canReachSet_iff _ _ _ _).mp
                  (Finset.mem_filter.mp h2).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a', (canReachSet_iff _ _ _ _).mpr
                  ⟨d2 + 1, t2, ht2, .step (by simp [ha2]) hab hp2⟩⟩
      rcases hcontra hp rfl hw1eq hw2eq with h1 | h2
      · exact hw_not_av u₁ hw1 hw1eq h1
      · exact hw_not_av u₂ hw2 hw2eq h2

/-- **Partition Theorem for Algorithm 1 (`algo:eq`, `main.tex:575–595`)**: On any contracted
well-formed pMC `M`, `algoEqExits` produces a duplicate-free list of exits containing `M.sink` and
`M.target` whose dominance classes `{domClass u | u ∈ exits}` form an exact disjoint partition of
`Fin n`, and every state is NWR-equivalent to its class exit. -/
theorem algoEqExits_partition {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) :
    let exits := algoEqExits M.adjBool M.sink M.target
    exits.Nodup ∧
    M.sink ∈ exits ∧ M.target ∈ exits ∧
    domClass M.adjBool M.sink M.target M.sink = {M.sink} ∧
    domClass M.adjBool M.sink M.target M.target = {M.target} ∧
    (∀ u ∈ exits, ∀ v ∈ exits, u ≠ v →
      Disjoint (domClass M.adjBool M.sink M.target u) (domClass M.adjBool M.sink M.target v)) ∧
    (∀ w : Fin n, ∃ u ∈ exits, w ∈ domClass M.adjBool M.sink M.target u) := by
  intro exits
  have hsink_stays : ∀ {d : ℕ} {a : Fin n},
      AvoidsPathLe M.adjBool (fun _ => false) d M.sink a → a = M.sink := by
    intro d a hp
    have hrec : ∀ {k : ℕ} {x y : Fin n}, AvoidsPathLe M.adjBool (fun _ => false) k x y →
        x = M.sink → y = M.sink := by
      intro k x y h
      induction h with
      | refl _ => intro hx; exact hx
      | @step k' x' y' z' _ hab _ ih =>
        intro hx; subst hx
        have he := (M.adjBool_eq_true _ _).mp hab
        have hby : y' = M.sink := by
          by_contra hne; exact he (by simpa [hne] using hc.1.2.1 y')
        exact ih hby
    exact hrec hp rfl
  have htarget_stays : ∀ {d : ℕ} {a : Fin n},
      AvoidsPathLe M.adjBool (fun _ => false) d M.target a → a = M.target := by
    intro d a hp
    have hrec : ∀ {k : ℕ} {x y : Fin n}, AvoidsPathLe M.adjBool (fun _ => false) k x y →
        x = M.target → y = M.target := by
      intro k x y h
      induction h with
      | refl _ => intro hx; exact hx
      | @step k' x' y' z' _ hab _ ih =>
        intro hx; subst hx
        have he := (M.adjBool_eq_true _ _).mp hab
        have hby : y' = M.target := by
          by_contra hne; exact he (by simpa [hne] using hc.1.1 y')
        exact ih hby
    exact hrec hp rfl
  have hdom_sink : domClass M.adjBool M.sink M.target M.sink = {M.sink} := by
    ext x
    simp only [domClass, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, or_iff_left_iff_imp]
    intro hnav
    by_contra hxs
    apply hnav
    obtain ⟨d, hp⟩ := (canReach_iff_avoidsPath_false M x M.target).mp (hc.1.2.2 x hxs)
    have hp' : ∀ {k : ℕ} {a t : Fin n}, AvoidsPathLe M.adjBool (fun _ => false) k a t →
        t = M.target → AvoidsPathLe M.adjBool (fun z => decide (z = M.sink)) k a M.target := by
      intro k a t h
      induction h with
      | refl _ => intro ht; subst ht; exact .refl (by simp [M.sink_ne_target.symm])
      | @step k' a' b' c' _ hab hrest ih =>
        intro ht; subst ht
        have ha_ne : a' ≠ M.sink := fun ha =>
          M.sink_ne_target (hsink_stays (ha ▸ AvoidsPathLe.step rfl hab hrest)).symm
        exact .step (by simp [ha_ne]) hab (ih rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (canReachSet_iff _ _ _ _).mpr
      ⟨d, M.target, by simp, hp' hp rfl⟩⟩
  have hdom_target : domClass M.adjBool M.sink M.target M.target = {M.target} := by
    ext x
    simp only [domClass, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, or_iff_left_iff_imp]
    intro hnav
    by_contra hxt
    apply hnav
    obtain ⟨d, hp⟩ := (canReach_iff_avoidsPath_false M x M.sink).mp (hc.2 x hxt)
    have hp' : ∀ {k : ℕ} {a t : Fin n}, AvoidsPathLe M.adjBool (fun _ => false) k a t →
        t = M.sink → AvoidsPathLe M.adjBool (fun z => decide (z = M.target)) k a M.sink := by
      intro k a t h
      induction h with
      | refl _ => intro ht; subst ht; exact .refl (by simp [M.sink_ne_target])
      | @step k' a' b' c' _ hab hrest ih =>
        intro ht; subst ht
        have ha_ne : a' ≠ M.target := fun ha =>
          M.sink_ne_target (htarget_stays (ha ▸ AvoidsPathLe.step rfl hab hrest))
        exact .step (by simp [ha_ne]) hab (ih rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (canReachSet_iff _ _ _ _).mpr
      ⟨d, M.sink, by simp, hp' hp rfl⟩⟩
  -- Main loop invariant for `algoEqLoop`.
  have hloop : ∀ (order : List (Fin n)) (todo : Finset (Fin n)) (ec : List (Fin n)),
      order.Pairwise (fun u w => shortestDist M.adjBool M.target u ≤
        shortestDist M.adjBool M.target w) →
      (∀ u ∈ ec, ∀ w ∈ order, shortestDist M.adjBool M.target u ≤
        shortestDist M.adjBool M.target w) →
      ec.Nodup →
      (∀ u ∈ ec, ∀ v ∈ ec, u ≠ v →
        Disjoint (domClass M.adjBool M.sink M.target u) (domClass M.adjBool M.sink M.target v)) →
      (∀ w : Fin n, w ∈ todo ↔ ∀ u ∈ ec, w ∉ domClass M.adjBool M.sink M.target u) →
      (∀ w : Fin n, w ∈ todo → w ∈ order) →
      let res := algoEqLoop M.adjBool M.sink M.target order todo ec
      res.Nodup ∧
      (∀ u ∈ res, ∀ v ∈ res, u ≠ v →
        Disjoint (domClass M.adjBool M.sink M.target u) (domClass M.adjBool M.sink M.target v)) ∧
      (∀ w : Fin n, ∃ u ∈ res, w ∈ domClass M.adjBool M.sink M.target u) := by
    intro order
    induction order with
    | nil =>
      intro todo ec _ _ hec_nd hec_disj htodo hcov
      refine ⟨List.nodup_reverse.mpr hec_nd, fun u hu v hv hne =>
        hec_disj u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv) hne, fun w => ?_⟩
      by_contra hall; push Not at hall
      have hw_todo : w ∈ todo := (htodo w).mpr fun u hu => hall u (List.mem_reverse.mpr hu)
      exact List.not_mem_nil (hcov w hw_todo)
    | cons u rest ih =>
      intro todo ec hord_mono hec_le hec_nd hec_disj htodo hcov
      obtain ⟨hu_le_rest, hrest_mono⟩ := List.pairwise_cons.mp hord_mono
      simp only [algoEqLoop]
      split_ifs with hut
      · have hu_not_ec : u ∉ ec := fun hu =>
          (htodo u).mp hut u hu (Finset.mem_insert_self _ _)
        have hdisj_u : ∀ e ∈ ec, Disjoint (domClass M.adjBool M.sink M.target e)
            (domClass M.adjBool M.sink M.target u) := fun e he =>
          domClass_disjoint_of_dist_le hc (hec_le e he u (List.mem_cons_self ..))
            ((htodo u).mp hut e he)
        refine ih (todo \ domClass M.adjBool M.sink M.target u) (u :: ec) hrest_mono
          (fun e he w hw => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact hu_le_rest w hw
            · exact hec_le e he' w (List.mem_cons_of_mem u hw))
          (List.nodup_cons.mpr ⟨hu_not_ec, hec_nd⟩)
          (fun a ha b hb hab => by
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact (hdisj_u b hb').symm
            · exact hdisj_u a ha'
            · exact hec_disj a ha' b hb' hab)
          (fun w => by
            simp only [Finset.mem_sdiff, htodo, List.mem_cons, forall_eq_or_imp, and_comm])
          (fun w hw => by
            obtain ⟨hwt, hw_nu⟩ := Finset.mem_sdiff.mp hw
            rcases List.mem_cons.mp (hcov w hwt) with rfl | hwr
            · exact absurd (Finset.mem_insert_self _ _) hw_nu
            · exact hwr)
      · refine ih todo ec hrest_mono
          (fun e he w hw => hec_le e he w (List.mem_cons_of_mem u hw))
          hec_nd hec_disj htodo
          (fun w hw => by
            rcases List.mem_cons.mp (hcov w hw) with rfl | hwr
            · exact absurd hw hut
            · exact hwr)
  obtain ⟨hnd, hdisj, hcov⟩ := hloop (reverseBFSOrder M.adjBool M.target) Finset.univ []
    (reverseBFSOrder_mono_dist M.adjBool M.target)
    (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
    (fun _ h => absurd h List.not_mem_nil) (fun _ => by simp)
    (fun w _ => (reverseBFSOrder_perm_finRange M.adjBool M.target).2 w)
  have hsink_mem : M.sink ∈ exits := by
    obtain ⟨u, hu, hsu⟩ := hcov M.sink
    by_cases heq : u = M.sink
    · exact heq ▸ hu
    · exfalso
      have hnav : M.sink ∉ avoidsSet M.adjBool M.sink M.target u := by
        simpa [domClass, Ne.symm heq] using hsu
      exact hnav (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canReachSet_iff _ _ _ _).mpr
        ⟨0, M.sink, by simp, .refl (by simp [Ne.symm heq])⟩⟩)
  have htarget_mem : M.target ∈ exits := by
    obtain ⟨u, hu, htu⟩ := hcov M.target
    by_cases heq : u = M.target
    · exact heq ▸ hu
    · exfalso
      have hnav : M.target ∉ avoidsSet M.adjBool M.sink M.target u := by
        simpa [domClass, Ne.symm heq] using htu
      exact hnav (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canReachSet_iff _ _ _ _).mpr
        ⟨0, M.target, by simp, .refl (by simp [Ne.symm heq])⟩⟩)
  exact ⟨hnd, hsink_mem, htarget_mem, hdom_sink, hdom_target, hdisj, hcov⟩

end Papers.arxiv_2504_17020
