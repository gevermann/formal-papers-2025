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
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic Simple pMC Builder and Linear-Gadget Primitives

This module provides the `AcyclicPMC` builder and linear-gadget primitives used in `ABPToPMC.lean`
to prove Lemma 2 (`lem:ind-constr`, `main.tex:480–564`) of `arXiv:2504.17020`, unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `AcyclicPMC`: strictly forward-ordered simple well-formed acyclic pMCs with `valueDen = 1` and
  exact polynomial value functions `valPoly`.
* `AcyclicPMC.initGuards`, `AcyclicPMC.prepend`, `AcyclicPMC.addVarGadget`,
  `AcyclicPMC.addDualVarGadget`, and `AcyclicPMC.addConvexState`.
* `affine_decomp` and `affine_vars_card_le`: affine-linear decomposition of degree-`≤ 1` edge
  labels.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix ParametricMC

/-! ### Acyclic Simple pMC Builder -/

/-- A strictly forward-ordered acyclic pMC with `numAux` non-extremal states (`0, …, numAux - 1`),
followed by `sink = numAux` and `target = numAux + 1`. -/
structure AcyclicPMC (m : ℕ) where
  /-- Number of non-extremal states (`0, …, numAux - 1`). -/
  numAux : ℕ
  /-- Transition polynomial matrix on `Fin (numAux + 2)`. -/
  P : Fin (numAux + 2) → Fin (numAux + 2) → MvPolynomial (Fin m) ℚ
  hforward : ∀ i j : Fin (numAux + 2), i.val < numAux → P i j ≠ 0 → i.val < j.val
  htarget : ∀ j : Fin (numAux + 2), P ⟨numAux + 1, by omega⟩ j =
    if j = ⟨numAux + 1, by omega⟩ then 1 else 0
  hsink : ∀ j : Fin (numAux + 2), P ⟨numAux, by omega⟩ j =
    if j = ⟨numAux, by omega⟩ then 1 else 0
  hreach : ∀ i : Fin (numAux + 2), i ≠ ⟨numAux, by omega⟩ →
    Relation.ReflTransGen (fun a b => P a b ≠ 0) i ⟨numAux + 1, by omega⟩
  hgp_of_cube : ∀ v ∈ unitCube m,
    (∀ i j, P i j ≠ 0 → 0 < evalReal (P i j) v ∧ evalReal (P i j) v ≤ 1) ∧
    (∀ i, ∑ j, evalReal (P i j) v = 1)
  hcube_of_gp : ∀ v : Fin m → ℝ,
    ((∀ i j, P i j ≠ 0 → 0 < evalReal (P i j) v ∧ evalReal (P i j) v ≤ 1) ∧
     (∀ i, ∑ j, evalReal (P i j) v = 1)) → v ∈ unitCube m
  /-- Exact reachability value polynomial of each state. -/
  valPoly : Fin (numAux + 2) → MvPolynomial (Fin m) ℚ
  hval_target : valPoly ⟨numAux + 1, by omega⟩ = 1
  hval_sink : valPoly ⟨numAux, by omega⟩ = 0
  hval_step : ∀ i : Fin (numAux + 2), i.val < numAux →
    valPoly i = ∑ j : Fin (numAux + 2), P i j * valPoly j
  /-- Uniform upper bound on `polyRepSize (P i j)` across all transition entries. -/
  entryBound : ℕ
  hbound : ∀ i j, polyRepSize (P i j) ≤ entryBound

/-- Underlying `ParametricMC m (G.numAux + 2)` of `G`. -/
@[expose] def AcyclicPMC.toPMC {m : ℕ} (G : AcyclicPMC m) : ParametricMC m (G.numAux + 2) where
  P := G.P
  hn := Nat.le_add_left 2 G.numAux

/-- `G.toPMC` is simple (`IsGraphPreserving ↔ unitCube m`). -/
theorem AcyclicPMC.toPMC_isSimple {m : ℕ} (G : AcyclicPMC m) : G.toPMC.IsSimple :=
  fun v => ⟨G.hcube_of_gp v, G.hgp_of_cube v⟩

/-- `G.toPMC` is well-formed. -/
theorem AcyclicPMC.toPMC_isWellFormed {m : ℕ} (G : AcyclicPMC m) : G.toPMC.IsWellFormed :=
  ⟨G.htarget, G.hsink, G.hreach⟩

/-- Because `G` is strictly acyclic, `G.toPMC.valueDen = 1`. -/
theorem AcyclicPMC.toPMC_valueDen {m : ℕ} (G : AcyclicPMC m) : G.toPMC.valueDen = 1 := by
  rw [ParametricMC.valueDen_eq_det]
  have htri : G.toPMC.reachMatrix.BlockTriangular id := by
    intro i j hij
    have hlt : j.val < i.val := hij
    rw [ParametricMC.reachMatrix_apply]
    have hne : i ≠ j := ne_of_gt hij
    simp only [hne, ite_false, zero_sub, neg_eq_zero]
    split_ifs with hex
    · rfl
    · by_contra hp
      have hi_lt : i.val < G.numAux := by
        have h1 : i.val ≠ G.numAux := fun h => hex (Or.inl (Fin.ext h))
        have h2 : i.val ≠ G.numAux + 1 := fun h => hex (Or.inr (Fin.ext h))
        omega
      have := G.hforward i j hi_lt hp
      omega
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [ParametricMC.reachMatrix_apply]
  simp only [ite_true]
  split_ifs with hex
  · simp
  · have hi_lt : i.val < G.numAux := by
      have h1 : i.val ≠ G.numAux := fun h => hex (Or.inl (Fin.ext h))
      have h2 : i.val ≠ G.numAux + 1 := fun h => hex (Or.inr (Fin.ext h))
      omega
    have h0 : G.P i i = 0 := by
      by_contra hne
      exact Nat.lt_irrefl i.val (G.hforward i i hi_lt hne)
    change 1 - G.P i i = 1
    rw [h0, sub_zero]

/-- `G.toPMC.valueNum i` equals `G.valPoly i`. -/
theorem AcyclicPMC.toPMC_valueNum {m : ℕ} (G : AcyclicPMC m) (i : Fin (G.numAux + 2)) :
    G.toPMC.valueNum i = G.valPoly i := by
  have hmulVec : G.toPMC.reachMatrix *ᵥ G.valPoly =
      fun r => if r = G.toPMC.target then 1 else 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct]
    by_cases hrt : r = G.toPMC.target
    · subst hrt
      simp only [ite_true]
      rw [Finset.sum_eq_single G.toPMC.target]
      · rw [ParametricMC.reachMatrix_apply]
        simp [AcyclicPMC.toPMC, ParametricMC.target_eq, G.hval_target]
      · intro c _ hne
        rw [ParametricMC.reachMatrix_apply]
        simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hrt, ite_false]
      by_cases hrs : r = G.toPMC.sink
      · subst hrs
        rw [Finset.sum_eq_single G.toPMC.sink]
        · rw [ParametricMC.reachMatrix_apply]
          simp [AcyclicPMC.toPMC, ParametricMC.sink_eq, G.hval_sink]
        · intro c _ hne
          rw [ParametricMC.reachMatrix_apply]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hr_lt : r.val < G.numAux := by
          have h1 : r.val ≠ G.numAux := fun h => hrs (Fin.ext h)
          have h2 : r.val ≠ G.numAux + 1 := fun h => hrt (Fin.ext h)
          omega
        have hex : ¬ (r = G.toPMC.sink ∨ r = G.toPMC.target) := fun h => h.elim hrs hrt
        have hstep : ∀ c, G.toPMC.reachMatrix r c * G.valPoly c =
            (if r = c then G.valPoly r else 0) - G.P r c * G.valPoly c := fun c => by
          rw [ParametricMC.reachMatrix_apply]
          simp only [hex, ite_false, sub_mul]
          by_cases hrc : r = c <;> simp [hrc, AcyclicPMC.toPMC]
        simp_rw [hstep, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq Finset.univ r (fun _ => G.valPoly r)]
        simp only [Finset.mem_univ, ite_true, ← G.hval_step r hr_lt, sub_self]
  have h1 : (Matrix.adjugate G.toPMC.reachMatrix * G.toPMC.reachMatrix) *ᵥ G.valPoly =
      Matrix.adjugate G.toPMC.reachMatrix *ᵥ (G.toPMC.reachMatrix *ᵥ G.valPoly) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  have hdet1 : G.toPMC.reachMatrix.det = 1 := by
    rw [← ParametricMC.valueDen_eq_det]; exact G.toPMC_valueDen
  rw [Matrix.adjugate_mul, hdet1, one_smul, Matrix.one_mulVec, hmulVec] at h1
  have hi := congrFun h1 i
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hi
  rw [ParametricMC.valueNum_eq_adjugate]
  exact hi.symm

/-- Pointwise value function of `G.toPMC` equals `evalReal (G.valPoly i)`. -/
theorem AcyclicPMC.toPMC_valueFunction {m : ℕ} (G : AcyclicPMC m)
    (i : Fin (G.numAux + 2)) (v : Fin m → ℝ) :
    G.toPMC.valueFunction i v = evalReal (G.valPoly i) v := by
  rw [ParametricMC.valueFunction_eq_div, G.toPMC_valueNum, G.toPMC_valueDen, evalReal_one, div_one]

/-- Prepend a single new non-extremal state at index `0` with outgoing transitions `row` into the
existing `G.numAux + 2` states. -/
@[expose] noncomputable def AcyclicPMC.prepend {m : ℕ} (G : AcyclicPMC m)
    (row : Fin (G.numAux + 2) → MvPolynomial (Fin m) ℚ)
    (hreach0 : ∃ j : Fin (G.numAux + 2), row j ≠ 0 ∧ j ≠ ⟨G.numAux, by omega⟩)
    (hgp0 : ∀ v ∈ unitCube m,
      (∀ j, row j ≠ 0 → 0 < evalReal (row j) v ∧ evalReal (row j) v ≤ 1) ∧
      ∑ j, evalReal (row j) v = 1)
    (B : ℕ) (hBG : G.entryBound ≤ B) (hBrow : ∀ j, polyRepSize (row j) ≤ B)
    (hB0 : polyRepSize (0 : MvPolynomial (Fin m) ℚ) ≤ B) : AcyclicPMC m where
  numAux := G.numAux + 1
  P i j := Fin.cases (Fin.cases 0 row j) (fun i' => Fin.cases 0 (fun j' => G.P i' j') j) i
  hforward i j hi hne := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j' => exact Nat.succ_pos j'.val
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [Fin.cases_succ] at hne
        exact Nat.succ_lt_succ (G.hforward i' j' (by simpa using hi) hne)
  htarget j := by
    have ht : (⟨G.numAux + 1 + 1, by omega⟩ : Fin (G.numAux + 1 + 2)) =
        (⟨G.numAux + 1, by omega⟩ : Fin (G.numAux + 2)).succ := Fin.ext rfl
    rw [ht]
    induction j using Fin.cases with
    | zero => simp
    | succ j' =>
      simp only [Fin.cases_succ, Fin.succ_inj]
      exact G.htarget j'
  hsink j := by
    have hs : (⟨G.numAux + 1, by omega⟩ : Fin (G.numAux + 1 + 2)) =
        (⟨G.numAux, by omega⟩ : Fin (G.numAux + 2)).succ := Fin.ext rfl
    rw [hs]
    induction j using Fin.cases with
    | zero => simp
    | succ j' =>
      simp only [Fin.cases_succ, Fin.succ_inj]
      exact G.hsink j'
  hreach i hne := by
    have hlift : ∀ a b : Fin (G.numAux + 2),
        Relation.ReflTransGen (fun x y => G.P x y ≠ 0) a b →
        Relation.ReflTransGen
          (fun x y : Fin (G.numAux + 1 + 2) =>
            Fin.cases (Fin.cases (0 : MvPolynomial (Fin m) ℚ) row y)
              (fun i' => Fin.cases (0 : MvPolynomial (Fin m) ℚ) (fun j' => G.P i' j') y) x ≠
              (0 : MvPolynomial (Fin m) ℚ))
          a.succ b.succ := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (by simpa using hstep)
    have ht : (⟨G.numAux + 1 + 1, by omega⟩ : Fin (G.numAux + 1 + 2)) =
        (⟨G.numAux + 1, by omega⟩ : Fin (G.numAux + 2)).succ := Fin.ext rfl
    rw [ht]
    induction i using Fin.cases with
    | zero =>
      obtain ⟨j, hjne, hjsink⟩ := hreach0
      exact Relation.ReflTransGen.head (by simpa using hjne) (hlift j _ (G.hreach j hjsink))
    | succ i' =>
      have hi' : i' ≠ ⟨G.numAux, by omega⟩ := fun h => hne (Fin.ext (by simp [h]))
      exact hlift i' _ (G.hreach i' hi')
  hgp_of_cube v hv := by
    obtain ⟨hgpG_e, hgpG_s⟩ := G.hgp_of_cube v hv
    obtain ⟨hgp0_e, hgp0_s⟩ := hgp0 v hv
    refine ⟨fun i j hne => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hne
        | succ j' => exact hgp0_e j' hne
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hne
        | succ j' => exact hgpG_e i' j' hne
    · induction i using Fin.cases with
      | zero => rw [Fin.sum_univ_succ]; simp [hgp0_s]
      | succ i' => rw [Fin.sum_univ_succ]; simp [hgpG_s i']
  hcube_of_gp v hgp := by
    refine G.hcube_of_gp v ⟨fun i j hne => hgp.1 i.succ j.succ hne, fun i => ?_⟩
    have h := hgp.2 i.succ
    rw [Fin.sum_univ_succ] at h
    simpa using h
  valPoly := Fin.cases (∑ j : Fin (G.numAux + 2), row j * G.valPoly j) G.valPoly
  hval_target := by
    have ht : (⟨G.numAux + 1 + 1, by omega⟩ : Fin (G.numAux + 1 + 2)) =
        (⟨G.numAux + 1, by omega⟩ : Fin (G.numAux + 2)).succ := Fin.ext rfl
    rw [ht, Fin.cases_succ]
    exact G.hval_target
  hval_sink := by
    have hs : (⟨G.numAux + 1, by omega⟩ : Fin (G.numAux + 1 + 2)) =
        (⟨G.numAux, by omega⟩ : Fin (G.numAux + 2)).succ := Fin.ext rfl
    rw [hs, Fin.cases_succ]
    exact G.hval_sink
  hval_step i hi := by
    induction i using Fin.cases with
    | zero =>
      conv_rhs => rw [Fin.sum_univ_succ]
      simp
    | succ i' =>
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
      have hi' : i'.val < G.numAux := by simpa using hi
      exact G.hval_step i' hi'
  entryBound := B
  hbound i j := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact hB0
      | succ j' => exact hBrow j'
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact hB0
      | succ j' => exact (G.hbound i' j').trans hBG

private theorem polyRepSize_zero {m : ℕ} : polyRepSize (0 : MvPolynomial (Fin m) ℚ) = 2 := by
  simp [polyRepSize_eq_mul, maxCoeff_zero]

private theorem polyRepSize_one {m : ℕ} : polyRepSize (1 : MvPolynomial (Fin m) ℚ) = 2 := by
  have hmc : maxCoeff (1 : MvPolynomial (Fin m) ℚ) = 1 := by
    rw [maxCoeff_eq_sup, MvPolynomial.support_one]
    simp
  simp [polyRepSize_eq_mul, hmc]

private theorem polyRepSize_X {m : ℕ} (k : Fin m) :
    polyRepSize (X k : MvPolynomial (Fin m) ℚ) = 4 := by
  have hmc : maxCoeff (X k : MvPolynomial (Fin m) ℚ) = 1 := by
    rw [maxCoeff_eq_sup, MvPolynomial.support_X]
    simp
  have hsupp : (X k : MvPolynomial (Fin m) ℚ).support.card = 1 := by
    rw [MvPolynomial.support_X, Finset.card_singleton]
  simp [polyRepSize_eq_mul, hmc, hsupp, MvPolynomial.totalDegree_X]

private theorem coeff_sub_eq {m : ℕ} (p q : MvPolynomial (Fin m) ℚ) (α : Fin m →₀ ℕ) :
    (p - q).coeff α = p.coeff α - q.coeff α := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private theorem polyRepSize_one_sub_X {m : ℕ} (k : Fin m) :
    polyRepSize (1 - X k : MvPolynomial (Fin m) ℚ) ≤ 6 := by
  have hsub : (1 - X k : MvPolynomial (Fin m) ℚ).support ⊆ {0, Finsupp.single k 1} := by
    intro α hα
    rw [MvPolynomial.mem_support_iff, coeff_sub_eq, MvPolynomial.coeff_one,
      MvPolynomial.coeff_X] at hα
    by_cases h0 : α = 0
    · simp [h0]
    · by_cases hk : Finsupp.single k 1 = α
      · simp [← hk]
      · simp [Ne.symm h0, hk] at hα
  have hcard : (1 - X k : MvPolynomial (Fin m) ℚ).support.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hdeg : (1 - X k : MvPolynomial (Fin m) ℚ).totalDegree ≤ 1 := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun α hα => ?_
    have hα' := hsub hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα'
    rcases hα' with rfl | rfl
    · simp
    · simp [Finsupp.sum_single_index]
  have hmc : maxCoeff (1 - X k : MvPolynomial (Fin m) ℚ) ≤ 1 := by
    rw [maxCoeff_le_iff]
    intro α hα
    have hα' := hsub hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα'
    have hne : Finsupp.single k 1 ≠ (0 : Fin m →₀ ℕ) := by
      intro h; have := congrFun (congrArg DFunLike.coe h) k; simp at this
    rcases hα' with rfl | rfl
    · rw [coeff_sub_eq, MvPolynomial.coeff_one, MvPolynomial.coeff_X]
      simp [hne]
    · rw [coeff_sub_eq, MvPolynomial.coeff_one, MvPolynomial.coeff_X]
      simp [Ne.symm hne]
  rw [polyRepSize_eq_mul]
  have hlog : Nat.log 2 (maxCoeff (1 - X k : MvPolynomial (Fin m) ℚ)) ≤ 0 :=
    (Nat.log_mono_right hmc).trans (by simp)
  have : (1 - X k : MvPolynomial (Fin m) ℚ).support.card *
      (1 - X k : MvPolynomial (Fin m) ℚ).totalDegree + 1 ≤ 3 := by nlinarith
  nlinarith

private theorem polyRepSize_C_le {m : ℕ} (q : ℚ) {D : ℕ}
    (hnum : q.num.natAbs ≤ D) (hden : q.den ≤ D) :
    polyRepSize (C q : MvPolynomial (Fin m) ℚ) ≤ Nat.log 2 D + 2 := by
  have hmc : maxCoeff (C q : MvPolynomial (Fin m) ℚ) ≤ D := by
    rw [maxCoeff_le_iff]
    intro α hα
    have hα0 : α = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hα
      by_contra hne; exact hα (by simp [Ne.symm hne])
    subst hα0
    simpa [MvPolynomial.coeff_C] using ⟨hnum, hden⟩
  rw [polyRepSize_eq_mul, MvPolynomial.totalDegree_C, mul_zero, zero_add, one_mul]
  exact Nat.add_le_add_right (Nat.log_mono_right hmc) 2

/-- Initial acyclic pMC with `m` variable-guard states (`k ↦ (X k → target, 1 - X k → sink)`)
ensuring `IsGraphPreserving v ↔ v ∈ unitCube m` unconditionally. -/
@[expose] noncomputable def AcyclicPMC.initGuards (m : ℕ) : AcyclicPMC m where
  numAux := m
  P i j :=
    if hi : i.val < m then
      if j.val = m + 1 then X ⟨i.val, hi⟩
      else if j.val = m then 1 - X ⟨i.val, hi⟩
      else 0
    else if i.val = m then (if j = ⟨m, by omega⟩ then 1 else 0)
    else (if j = ⟨m + 1, by omega⟩ then 1 else 0)
  hforward i j hi hne := by
    simp only [hi, dite_true] at hne
    split_ifs at hne with h1 h2
    · omega
    · omega
    · exact absurd rfl hne
  htarget j := by
    have h1 : ¬ (m + 1 < m) := by omega
    have h2 : m + 1 ≠ m := by omega
    simp only [h1, h2, dite_false, ite_false]
  hsink j := by
    have h1 : ¬ (m < m) := by omega
    simp only [h1, dite_false, ite_true]
  hreach i hne := by
    by_cases hi : i.val < m
    · refine Relation.ReflTransGen.single ?_
      simp only [hi, dite_true, ite_true]
      exact MvPolynomial.X_ne_zero _
    · have ht : i = ⟨m + 1, by omega⟩ := by
        apply Fin.ext
        have hlt := i.isLt
        have hns : i.val ≠ m := fun h => hne (Fin.ext h)
        change i.val = m + 1
        omega
      rw [ht]
  hgp_of_cube v hv := by
    refine ⟨fun i j hne => ?_, fun i => ?_⟩
    · by_cases hi : i.val < m
      · simp only [hi, dite_true] at hne ⊢
        obtain ⟨hpos, hlt1⟩ := hv ⟨i.val, hi⟩
        split_ifs at hne ⊢
        · simp only [evalReal_X]; exact ⟨hpos, hlt1.le⟩
        · simp only [evalReal_sub, evalReal_one, evalReal_X]; constructor <;> linarith
        · exact absurd rfl hne
      · simp only [hi, dite_false] at hne ⊢
        by_cases hm : i.val = m
        · simp only [hm, ite_true] at hne ⊢
          split_ifs at hne ⊢
          · simp
          · exact absurd rfl hne
        · simp only [hm, ite_false] at hne ⊢
          split_ifs at hne ⊢
          · simp
          · exact absurd rfl hne
    · by_cases hi : i.val < m
      · simp only [hi, dite_true]
        let t : Fin (m + 2) := ⟨m + 1, by omega⟩
        let s : Fin (m + 2) := ⟨m, by omega⟩
        have hst : s ≠ t := fun h => by have := congrArg Fin.val h; simp [s, t] at this
        have hsum : (∑ j : Fin (m + 2),
            evalReal (if j.val = m + 1 then X ⟨i.val, hi⟩
              else if j.val = m then 1 - X ⟨i.val, hi⟩ else 0) v) =
            evalReal (X ⟨i.val, hi⟩) v + evalReal (1 - X ⟨i.val, hi⟩) v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase t).erase s,
              evalReal (if j.val = m + 1 then X ⟨i.val, hi⟩
                else if j.val = m then 1 - X ⟨i.val, hi⟩ else 0) v = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
            have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have h1 : j.val ≠ m + 1 := fun h => hjt (Fin.ext h)
            have h2 : j.val ≠ m := fun h => hjs (Fin.ext h)
            simp [h1, h2]
          rw [hrest, add_zero]
          have hne_s : s.val ≠ m + 1 := by simp [s]
          simp [t, s]
        rw [hsum]; simp
      · simp only [hi, dite_false]
        by_cases hm : i.val = m
        · simp only [hm, ite_true]
          rw [Finset.sum_eq_single ⟨m, by omega⟩]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hm, ite_false]
          rw [Finset.sum_eq_single ⟨m + 1, by omega⟩]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  hcube_of_gp v hgp k := by
    let ik : Fin (m + 2) := ⟨k.val, by omega⟩
    let t : Fin (m + 2) := ⟨m + 1, by omega⟩
    let s : Fin (m + 2) := ⟨m, by omega⟩
    have h1 := hgp.1 ik t (by simp [ik, t, k.isLt, MvPolynomial.X_ne_zero])
    have hne_1sub : (1 - X k : MvPolynomial (Fin m) ℚ) ≠ 0 := by
      intro h
      have h0 := congrArg (fun p : MvPolynomial (Fin m) ℚ => p.coeff 0) h
      rw [coeff_sub_eq, MvPolynomial.coeff_one, MvPolynomial.coeff_X] at h0
      have hne0 : Finsupp.single k 1 ≠ (0 : Fin m →₀ ℕ) := by
        intro hz; have := congrFun (congrArg DFunLike.coe hz) k; simp at this
      simp [hne0] at h0
    have h2 := hgp.1 ik s (by
      have hns : s.val ≠ m + 1 := by simp [s]
      simp only [ik, k.isLt, dite_true, hns, ite_false, s, ite_true]
      exact hne_1sub)
    simp only [ik, t, k.isLt, dite_true, ite_true, evalReal_X] at h1
    have hns : s.val ≠ m + 1 := by simp [s]
    simp only [ik, s, k.isLt, dite_true, hns, ite_false, ite_true, evalReal_sub, evalReal_one,
      evalReal_X] at h2
    exact ⟨h1.1, by linarith⟩
  valPoly i :=
    if hi : i.val < m then X ⟨i.val, hi⟩
    else if i.val = m then 0 else 1
  hval_target := by
    have h1 : ¬ (m + 1 < m) := by omega
    have h2 : m + 1 ≠ m := by omega
    simp only [h1, h2, dite_false, ite_false]
  hval_sink := by
    have h1 : ¬ (m < m) := by omega
    simp only [h1, dite_false, ite_true]
  hval_step i hi := by
    simp only [hi, dite_true]
    let t : Fin (m + 2) := ⟨m + 1, by omega⟩
    let s : Fin (m + 2) := ⟨m, by omega⟩
    have hst : s ≠ t := fun h => by have := congrArg Fin.val h; simp [s, t] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase t).erase s,
        ((if j.val = m + 1 then (X ⟨i.val, hi⟩ : MvPolynomial (Fin m) ℚ)
          else if j.val = m then 1 - X ⟨i.val, hi⟩ else 0) *
         (if hj : j.val < m then (X ⟨j.val, hj⟩ : MvPolynomial (Fin m) ℚ)
          else if j.val = m then 0 else 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
      have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have h1 : j.val ≠ m + 1 := fun h => hjt (Fin.ext h)
      have h2 : j.val ≠ m := fun h => hjs (Fin.ext h)
      simp [h1, h2]
    rw [hrest, add_zero]
    simp [t, s]
  entryBound := 6
  hbound i j := by
    by_cases hi : i.val < m
    · simp only [hi, dite_true]
      split_ifs
      · rw [polyRepSize_X]; omega
      · exact polyRepSize_one_sub_X _
      · rw [polyRepSize_zero]; omega
    · simp only [hi, dite_false]
      by_cases hm : i.val = m
      · simp only [hm, ite_true]
        split_ifs
        · rw [polyRepSize_one]; omega
        · rw [polyRepSize_zero]; omega
      · simp only [hm, ite_false]
        split_ifs
        · rw [polyRepSize_one]; omega
        · rw [polyRepSize_zero]; omega

/-! ### Gadget Constructors: Linear Variable Gadgets and Convex Combination States -/

/-- Add a 1-step variable gadget state computing `(if flip then 1 - X k else X k) * valPoly dest`.
Requires `dest ≠ sink`. -/
@[expose] noncomputable def AcyclicPMC.addVarGadget {m : ℕ} (G : AcyclicPMC m)
    (k : Fin m) (flip : Bool) (dest : Fin (G.numAux + 2))
    (hdest : dest ≠ ⟨G.numAux, by omega⟩) (hB : 6 ≤ G.entryBound) : AcyclicPMC m :=
  let lit : MvPolynomial (Fin m) ℚ := if flip then 1 - X k else X k
  let colit : MvPolynomial (Fin m) ℚ := if flip then X k else 1 - X k
  let sinkIdx : Fin (G.numAux + 2) := ⟨G.numAux, by omega⟩
  let row : Fin (G.numAux + 2) → MvPolynomial (Fin m) ℚ :=
    fun j => if j = dest then lit else if j = sinkIdx then colit else 0
  G.prepend row
    ⟨dest, by
      simp only [row, ite_true]
      cases flip
      · exact MvPolynomial.X_ne_zero k
      · intro h
        have h0 := congrArg (fun p : MvPolynomial (Fin m) ℚ => p.coeff 0) h
        simp only [lit, ite_true] at h0
        rw [coeff_sub_eq, MvPolynomial.coeff_one, MvPolynomial.coeff_X] at h0
        have hne0 : Finsupp.single k 1 ≠ (0 : Fin m →₀ ℕ) := by
          intro hz; have := congrFun (congrArg DFunLike.coe hz) k; simp at this
        simp [hne0] at h0, hdest⟩
    (fun v hv => by
      obtain ⟨hpos, hlt1⟩ := hv k
      have hlit : 0 < evalReal lit v ∧ evalReal lit v ≤ 1 := by
        cases flip <;> simp [lit] <;> constructor <;> linarith
      have hcolit : 0 < evalReal colit v ∧ evalReal colit v ≤ 1 := by
        cases flip <;> simp [colit] <;> constructor <;> linarith
      refine ⟨fun j hne => ?_, ?_⟩
      · dsimp only [row] at hne ⊢
        split_ifs at hne ⊢
        · exact hlit
        · exact hcolit
        · exact absurd rfl hne
      · have hsum : (∑ j : Fin (G.numAux + 2), evalReal (row j) v) =
            evalReal lit v + evalReal colit v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ dest),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hdest.symm, Finset.mem_univ sinkIdx⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase dest).erase sinkIdx, evalReal (row j) v = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have h1 : j ≠ sinkIdx := (Finset.mem_erase.mp hj).1
            have h2 : j ≠ dest := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [row, h1, h2]
          rw [hrest, add_zero]
          simp only [row, sinkIdx, ite_true, hdest.symm, ite_false]
        rw [hsum]
        cases flip <;> simp [lit, colit])
    G.entryBound le_rfl
    (fun j => by
      dsimp only [row]
      split_ifs
      · cases flip
        · rw [show lit = X k from rfl, polyRepSize_X]; omega
        · exact (polyRepSize_one_sub_X k).trans hB
      · cases flip
        · exact (polyRepSize_one_sub_X k).trans hB
        · rw [show colit = X k from rfl, polyRepSize_X]; omega
      · rw [polyRepSize_zero]; omega)
    (by rw [polyRepSize_zero]; omega)

theorem AcyclicPMC.addVarGadget_numAux {m : ℕ} (G : AcyclicPMC m)
    (k : Fin m) (flip : Bool) (dest : Fin (G.numAux + 2))
    (hdest : dest ≠ ⟨G.numAux, by omega⟩) (hB : 6 ≤ G.entryBound) :
    (G.addVarGadget k flip dest hdest hB).numAux = G.numAux + 1 := rfl

/-- Value polynomial of the new primal variable gadget state. -/
theorem AcyclicPMC.addVarGadget_valPoly_zero {m : ℕ} (G : AcyclicPMC m)
    (k : Fin m) (flip : Bool) (dest : Fin (G.numAux + 2))
    (hdest : dest ≠ ⟨G.numAux, by omega⟩) (hB : 6 ≤ G.entryBound) :
    (G.addVarGadget k flip dest hdest hB).valPoly 0 =
      (if flip then 1 - X k else X k) * G.valPoly dest := by
  let sinkIdx : Fin (G.numAux + 2) := ⟨G.numAux, by omega⟩
  change ∑ j : Fin (G.numAux + 2),
      (if j = dest then (if flip then 1 - X k else X k)
        else if j = sinkIdx then (if flip then X k else 1 - X k) else 0) * G.valPoly j = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ dest),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hdest.symm, Finset.mem_univ sinkIdx⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase dest).erase sinkIdx,
      (if j = dest then (if flip then 1 - X k else X k)
        else if j = sinkIdx then (if flip then X k else 1 - X k) else 0) * G.valPoly j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 : j ≠ sinkIdx := (Finset.mem_erase.mp hj).1
    have h2 : j ≠ dest := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [h1, h2]
  rw [hrest, add_zero]
  simp [hdest.symm, sinkIdx, G.hval_sink]

/-- Add a dual 1-step variable gadget state computing
`1 - (if flip then 1 - X k else X k) * (1 - valPoly destDual)` (i.e. transitioning with `lit` to
`destDual` and with `colit` to `target`). Requires `destDual ≠ target`. -/
@[expose] noncomputable def AcyclicPMC.addDualVarGadget {m : ℕ} (G : AcyclicPMC m)
    (k : Fin m) (flip : Bool) (destDual : Fin (G.numAux + 2))
    (hdest : destDual ≠ ⟨G.numAux + 1, by omega⟩) (hB : 6 ≤ G.entryBound) : AcyclicPMC m :=
  let lit : MvPolynomial (Fin m) ℚ := if flip then 1 - X k else X k
  let colit : MvPolynomial (Fin m) ℚ := if flip then X k else 1 - X k
  let targetIdx : Fin (G.numAux + 2) := ⟨G.numAux + 1, by omega⟩
  let row : Fin (G.numAux + 2) → MvPolynomial (Fin m) ℚ :=
    fun j => if j = destDual then lit else if j = targetIdx then colit else 0
  G.prepend row
    ⟨targetIdx, by
      have hts : targetIdx ≠ destDual := hdest.symm
      simp only [row, hts, ite_false, ite_true]
      cases flip
      · intro h
        have h0 := congrArg (fun p : MvPolynomial (Fin m) ℚ => p.coeff 0) h
        simp only [colit, Bool.false_eq_true, ite_false] at h0
        rw [coeff_sub_eq, MvPolynomial.coeff_one, MvPolynomial.coeff_X] at h0
        have hne0 : Finsupp.single k 1 ≠ (0 : Fin m →₀ ℕ) := by
          intro hz; have := congrFun (congrArg DFunLike.coe hz) k; simp at this
        simp [hne0] at h0
      · exact MvPolynomial.X_ne_zero k,
      by intro h; have := congrArg Fin.val h; simp [targetIdx] at this⟩
    (fun v hv => by
      obtain ⟨hpos, hlt1⟩ := hv k
      have hlit : 0 < evalReal lit v ∧ evalReal lit v ≤ 1 := by
        cases flip <;> simp [lit] <;> constructor <;> linarith
      have hcolit : 0 < evalReal colit v ∧ evalReal colit v ≤ 1 := by
        cases flip <;> simp [colit] <;> constructor <;> linarith
      refine ⟨fun j hne => ?_, ?_⟩
      · dsimp only [row] at hne ⊢
        split_ifs at hne ⊢
        · exact hlit
        · exact hcolit
        · exact absurd rfl hne
      · have hsum : (∑ j : Fin (G.numAux + 2), evalReal (row j) v) =
            evalReal lit v + evalReal colit v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ destDual),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨hdest.symm, Finset.mem_univ targetIdx⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase destDual).erase targetIdx,
              evalReal (row j) v = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have h1 : j ≠ targetIdx := (Finset.mem_erase.mp hj).1
            have h2 : j ≠ destDual := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [row, h1, h2]
          rw [hrest, add_zero]
          simp only [row, targetIdx, ite_true, hdest.symm, ite_false]
        rw [hsum]
        cases flip <;> simp [lit, colit])
    G.entryBound le_rfl
    (fun j => by
      dsimp only [row]
      split_ifs
      · cases flip
        · rw [show lit = X k from rfl, polyRepSize_X]; omega
        · exact (polyRepSize_one_sub_X k).trans hB
      · cases flip
        · exact (polyRepSize_one_sub_X k).trans hB
        · rw [show colit = X k from rfl, polyRepSize_X]; omega
      · rw [polyRepSize_zero]; omega)
    (by rw [polyRepSize_zero]; omega)

/-- Value polynomial of the new dual variable gadget state. -/
theorem AcyclicPMC.addDualVarGadget_valPoly_zero {m : ℕ} (G : AcyclicPMC m)
    (k : Fin m) (flip : Bool) (destDual : Fin (G.numAux + 2))
    (hdest : destDual ≠ ⟨G.numAux + 1, by omega⟩) (hB : 6 ≤ G.entryBound)
    {g : MvPolynomial (Fin m) ℚ} (hdual : G.valPoly destDual = 1 - g) :
    (G.addDualVarGadget k flip destDual hdest hB).valPoly 0 =
      1 - (if flip then 1 - X k else X k) * g := by
  let targetIdx : Fin (G.numAux + 2) := ⟨G.numAux + 1, by omega⟩
  change ∑ j : Fin (G.numAux + 2),
      (if j = destDual then (if flip then 1 - X k else X k)
        else if j = targetIdx then (if flip then X k else 1 - X k) else 0) * G.valPoly j = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ destDual),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hdest.symm, Finset.mem_univ targetIdx⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase destDual).erase targetIdx,
      (if j = destDual then (if flip then 1 - X k else X k)
        else if j = targetIdx then (if flip then X k else 1 - X k) else 0) * G.valPoly j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 : j ≠ targetIdx := (Finset.mem_erase.mp hj).1
    have h2 : j ≠ destDual := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [h1, h2]
  rw [hrest, add_zero]
  simp only [ite_true, hdest.symm, ite_false, targetIdx, G.hval_target, mul_one, hdual]
  cases flip <;> simp <;> ring

theorem AcyclicPMC.addDualVarGadget_numAux {m : ℕ} (G : AcyclicPMC m)
    (k : Fin m) (flip : Bool) (destDual : Fin (G.numAux + 2))
    (hdest : destDual ≠ ⟨G.numAux + 1, by omega⟩) (hB : 6 ≤ G.entryBound) :
    (G.addDualVarGadget k flip destDual hdest hB).numAux = G.numAux + 1 := rfl

/-- Add a convex-combination state with common denominator `D` (`4 ∣ D`, `1 ≤ D`), integer weights
`(w, dst) ∈ terms` with `2 * ∑ w ≤ D`, and `1/4` baseline mass to `target` (if `isDual = false`)
or `sink` (if `isDual = true`). -/
@[expose] noncomputable def AcyclicPMC.addConvexState {m : ℕ} (G : AcyclicPMC m)
    (D : ℕ) (hDpos : 1 ≤ D) (hD4 : 4 ∣ D) (isDual : Bool)
    (terms : List (ℕ × Fin (G.numAux + 2)))
    (hsum : 2 * (terms.map Prod.fst).sum ≤ D)
    (B : ℕ) (hBG : G.entryBound ≤ B) (hBD : Nat.log 2 D + 2 ≤ B) : AcyclicPMC m :=
  let S := (terms.map Prod.fst).sum
  let q4 := D / 4
  let targetIdx : Fin (G.numAux + 2) := ⟨G.numAux + 1, by omega⟩
  let sinkIdx : Fin (G.numAux + 2) := ⟨G.numAux, by omega⟩
  let numFor (j : Fin (G.numAux + 2)) : ℕ :=
    (if j = (if isDual then sinkIdx else targetIdx) then q4 else 0) +
    (if j = (if isDual then targetIdx else sinkIdx) then 3 * q4 - S else 0) +
    ((terms.filter fun p => decide (p.2 = j)).map Prod.fst).sum
  let row (j : Fin (G.numAux + 2)) : MvPolynomial (Fin m) ℚ := C ((numFor j : ℚ) / (D : ℚ))
  have h4q : 4 * q4 = D := by obtain ⟨k, hk⟩ := hD4; dsimp only [q4]; omega
  have hS_le : S ≤ 2 * q4 := by omega
  have hts_ne : targetIdx ≠ sinkIdx := fun h => by
    have := congrArg Fin.val h; simp [targetIdx, sinkIdx] at this
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hsum_filt : (∑ j : Fin (G.numAux + 2),
      ((terms.filter fun p => decide (p.2 = j)).map Prod.fst).sum) = S := by
    suffices hgen : ∀ L : List (ℕ × Fin (G.numAux + 2)),
        (∑ j : Fin (G.numAux + 2), ((L.filter fun p => decide (p.2 = j)).map Prod.fst).sum) =
          (L.map Prod.fst).sum from hgen terms
    intro L
    induction L with
    | nil => simp
    | cons p ps ih =>
      have hstep : ∀ j : Fin (G.numAux + 2),
          (((p :: ps).filter fun q => decide (q.2 = j)).map Prod.fst).sum =
          (if p.2 = j then p.1 else 0) +
            ((ps.filter fun q => decide (q.2 = j)).map Prod.fst).sum := fun j => by
        by_cases h : p.2 = j <;> simp [h]
      simp_rw [hstep, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ p.2) h
  have hsum_num : ∑ j : Fin (G.numAux + 2), numFor j = D := by
    simp only [numFor, Finset.sum_add_distrib, hsum_filt]
    have h1 : (∑ j : Fin (G.numAux + 2),
        if j = (if isDual then sinkIdx else targetIdx) then q4 else 0) = q4 := by
      simp
    have h2 : (∑ j : Fin (G.numAux + 2),
        if j = (if isDual then targetIdx else sinkIdx) then 3 * q4 - S else 0) = 3 * q4 - S := by
      simp
    rw [h1, h2]; omega
  have hnum_le : ∀ j, numFor j ≤ D := fun j => by
    rw [← hsum_num]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have htarget_pos : 0 < numFor targetIdx := by
    dsimp only [numFor]
    cases isDual
    · simp only [Bool.false_eq_true, ite_false, ite_true]; omega
    · simp only [ite_true, hts_ne, ite_false]; omega
  G.prepend row
    ⟨targetIdx, by
      dsimp only [row]
      intro h0
      have hq0 : ((numFor targetIdx : ℚ) / (D : ℚ)) = 0 :=
        MvPolynomial.C_injective (Fin m) ℚ (by simpa using h0)
      have hnum0 : (numFor targetIdx : ℚ) = 0 := (div_eq_zero_iff.mp hq0).resolve_right hDne
      have : numFor targetIdx = 0 := by exact_mod_cast hnum0
      omega, hts_ne⟩
    (fun v _ => by
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
      refine ⟨fun j hne => ?_, ?_⟩
      · have hnum_pos : 0 < numFor j := by
          by_contra h0; apply hne
          have h0' : numFor j = 0 := by omega
          simp [row, h0']
        have hnum_posR : (0 : ℝ) < (numFor j : ℝ) := by exact_mod_cast hnum_pos
        have hnum_leR : (numFor j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnum_le j
        simp only [row, evalReal_C, Rat.cast_div, Rat.cast_natCast]
        exact ⟨div_pos hnum_posR hDposR, (div_le_one hDposR).mpr hnum_leR⟩
      · simp only [row, evalReal_C, Rat.cast_div, Rat.cast_natCast, ← Finset.sum_div]
        have hsR : (∑ j : Fin (G.numAux + 2), (numFor j : ℝ)) = (D : ℝ) := by
          exact_mod_cast hsum_num
        rw [hsR, div_self (ne_of_gt hDposR)])
    B hBG
    (fun j => by
      dsimp only [row]
      let q : ℚ := (numFor j : ℚ) / (D : ℚ)
      have hq_eq : q = Rat.divInt (numFor j : ℤ) (D : ℤ) := by
        simp [q, Rat.divInt_eq_div]
      have hden_le' : q.den ≤ D := by
        have h1 : (q.den : ℤ) ∣ (D : ℤ) := by rw [hq_eq]; exact Rat.den_dvd (numFor j : ℤ) (D : ℤ)
        exact Nat.le_of_dvd hDpos (Int.ofNat_dvd.mp h1)
      have hnum_le' : q.num.natAbs ≤ D := by
        have hq_nat : q.num.natAbs ≤ numFor j := by
          have hmul : q.num.natAbs * D = numFor j * q.den := by
            have h1 : q * (D : ℚ) = (numFor j : ℚ) := div_mul_cancel₀ _ hDne
            have h2 : (q.num : ℚ) / (q.den : ℚ) * (D : ℚ) = (numFor j : ℚ) := by
              rwa [Rat.num_div_den]
            have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
            have h3 : (q.num : ℚ) * (D : ℚ) = (numFor j : ℚ) * (q.den : ℚ) := by
              field_simp [hqden] at h2; linarith
            have h4 : q.num * (D : ℤ) = (numFor j : ℤ) * (q.den : ℤ) := by exact_mod_cast h3
            have h5 := congrArg Int.natAbs h4
            simpa [Int.natAbs_mul] using h5
          have h1 : q.num.natAbs * D ≤ numFor j * D := by
            rw [hmul]; exact Nat.mul_le_mul_left _ hden_le'
          exact Nat.le_of_mul_le_mul_right h1 hDpos
        exact hq_nat.trans (hnum_le j)
      exact (polyRepSize_C_le q hnum_le' hden_le').trans hBD)
    (by rw [polyRepSize_zero]; exact (by omega : 2 ≤ Nat.log 2 D + 2).trans hBD)

/-- Value polynomial of the new convex-combination state. -/
theorem AcyclicPMC.addConvexState_valPoly_zero {m : ℕ} (G : AcyclicPMC m)
    (D : ℕ) (hDpos : 1 ≤ D) (hD4 : 4 ∣ D) (isDual : Bool)
    (terms : List (ℕ × Fin (G.numAux + 2)))
    (hsum : 2 * (terms.map Prod.fst).sum ≤ D)
    (B : ℕ) (hBG : G.entryBound ≤ B) (hBD : Nat.log 2 D + 2 ≤ B) :
    (G.addConvexState D hDpos hD4 isDual terms hsum B hBG hBD).valPoly 0 =
      (if isDual then C ((3 : ℚ) / 4 - ((terms.map Prod.fst).sum : ℚ) / (D : ℚ))
        else C ((1 : ℚ) / 4)) +
      (terms.map fun p => C ((p.1 : ℚ) / (D : ℚ)) * G.valPoly p.2).sum := by
  let S := (terms.map Prod.fst).sum
  let q4 := D / 4
  let targetIdx : Fin (G.numAux + 2) := ⟨G.numAux + 1, by omega⟩
  let sinkIdx : Fin (G.numAux + 2) := ⟨G.numAux, by omega⟩
  have h4q : 4 * q4 = D := by obtain ⟨k, hk⟩ := hD4; dsimp only [q4]; omega
  have hS_le : S ≤ 3 * q4 := by omega
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hfilt_sum : (∑ j : Fin (G.numAux + 2),
      C ((((terms.filter fun p => decide (p.2 = j)).map Prod.fst).sum : ℚ) / (D : ℚ)) *
        G.valPoly j) = (terms.map fun p => C ((p.1 : ℚ) / (D : ℚ)) * G.valPoly p.2).sum := by
    suffices hgen : ∀ L : List (ℕ × Fin (G.numAux + 2)),
        (∑ j : Fin (G.numAux + 2),
          C ((((L.filter fun p => decide (p.2 = j)).map Prod.fst).sum : ℚ) / (D : ℚ)) *
            G.valPoly j) =
        (L.map fun p => C ((p.1 : ℚ) / (D : ℚ)) * G.valPoly p.2).sum from hgen terms
    intro L
    induction L with
    | nil => simp
    | cons p ps ih =>
      have hstep : ∀ j : Fin (G.numAux + 2),
          C (((( (p :: ps).filter fun q => decide (q.2 = j)).map Prod.fst).sum : ℚ) / (D : ℚ)) *
            G.valPoly j =
          (if p.2 = j then C ((p.1 : ℚ) / (D : ℚ)) * G.valPoly j else 0) +
          C ((((ps.filter fun q => decide (q.2 = j)).map Prod.fst).sum : ℚ) / (D : ℚ)) *
            G.valPoly j := fun j => by
        by_cases h : p.2 = j
        · simp only [List.filter_cons, h, decide_true, List.map_cons, List.sum_cons, Nat.cast_add,
            add_div, map_add, add_mul, ite_true]
        · simp [h]
      simp_rw [hstep, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ p.2) h
  change ∑ j : Fin (G.numAux + 2),
      C ((((if j = (if isDual then sinkIdx else targetIdx) then q4 else 0) +
           (if j = (if isDual then targetIdx else sinkIdx) then 3 * q4 - S else 0) +
           ((terms.filter fun p => decide (p.2 = j)).map Prod.fst).sum : ℕ) : ℚ) / (D : ℚ)) *
        G.valPoly j = _
  have hsplit : ∀ j : Fin (G.numAux + 2),
      C ((((if j = (if isDual then sinkIdx else targetIdx) then q4 else 0) +
           (if j = (if isDual then targetIdx else sinkIdx) then 3 * q4 - S else 0) +
           ((terms.filter fun p => decide (p.2 = j)).map Prod.fst).sum : ℕ) : ℚ) / (D : ℚ)) *
        G.valPoly j =
      C (((if j = (if isDual then sinkIdx else targetIdx) then (q4 : ℚ) else 0) +
          (if j = (if isDual then targetIdx else sinkIdx) then ((3 * q4 - S : ℕ) : ℚ) else 0)) /
          (D : ℚ)) * G.valPoly j +
      C ((((terms.filter fun p => decide (p.2 = j)).map Prod.fst).sum : ℚ) / (D : ℚ)) *
        G.valPoly j := fun j => by
    push_cast
    rw [add_div, map_add, add_mul]
  simp_rw [hsplit, Finset.sum_add_distrib, hfilt_sum]
  congr 1
  have hts_ne : targetIdx ≠ sinkIdx := fun h => by
    have := congrArg Fin.val h; simp [targetIdx, sinkIdx] at this
  have hq4_rat : (q4 : ℚ) / (D : ℚ) = (1 : ℚ) / 4 := by
    have h4q' : (4 : ℚ) * (q4 : ℚ) = (D : ℚ) := by exact_mod_cast h4q
    field_simp [hDne]; linarith
  have h3q4_rat : ((3 * q4 - S : ℕ) : ℚ) / (D : ℚ) = (3 : ℚ) / 4 - (S : ℚ) / (D : ℚ) := by
    have h4q' : (4 : ℚ) * (q4 : ℚ) = (D : ℚ) := by exact_mod_cast h4q
    rw [Nat.cast_sub hS_le, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDne]; linarith
  have hvt : G.valPoly targetIdx = 1 := G.hval_target
  have hvs : G.valPoly sinkIdx = 0 := G.hval_sink
  cases isDual
  · simp only [Bool.false_eq_true, ite_false]
    rw [Finset.sum_eq_single targetIdx]
    · simp [hts_ne, hvt, hq4_rat]
    · intro j _ hne
      by_cases hjs : j = sinkIdx
      · subst hjs; simp [hvs]
      · simp [hne, hjs]
    · intro h; exact absurd (Finset.mem_univ targetIdx) h
  · simp only [ite_true]
    rw [Finset.sum_eq_single targetIdx]
    · simp only [hts_ne, ite_false, ite_true, zero_add, hvt, mul_one]
      rw [h3q4_rat]
    · intro j _ hne
      by_cases hjs : j = sinkIdx
      · subst hjs; simp [hvs]
      · simp [hne, hjs]
    · intro h; exact absurd (Finset.mem_univ targetIdx) h

/-! ### Affine-Linear Decomposition of Edge Labels -/

/-- Affine-linear expansion of any polynomial of total degree `≤ 1`. -/
theorem affine_decomp {m : ℕ} (f : MvPolynomial (Fin m) ℚ) (hdeg : f.totalDegree ≤ 1) :
    f = C (f.coeff 0) +
      ∑ k ∈ (f.support.erase 0).biUnion Finsupp.support,
        C (f.coeff (Finsupp.single k 1)) * X k := by
  classical
  have hsupp_each : ∀ α ∈ f.support, α = 0 ∨ ∃ k : Fin m, α = Finsupp.single k 1 := by
    intro α hα
    by_cases h0 : α = 0
    · exact Or.inl h0
    · right
      have hsum1 : α.sum (fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hα).trans hdeg
      obtain ⟨k, hk⟩ : ∃ k : Fin m, 0 < α k := by
        by_contra hall; push Not at hall
        exact h0 (Finsupp.ext fun k => Nat.eq_zero_of_le_zero (hall k))
      refine ⟨k, Finsupp.ext fun j => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        have hle : α j ≤ α.sum (fun _ e => e) := by
          rw [Finsupp.sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        simp; omega
      · simp only [Finsupp.single_apply, Ne.symm hjk, ↓reduceIte]
        by_contra hne
        have hge2 : α k + α j ≤ α.sum (fun _ e => e) := by
          rw [Finsupp.sum]
          have hsub : {k, j} ⊆ α.support := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by omega)
          calc α k + α j = ∑ r ∈ ({k, j} : Finset (Fin m)), α r := by
                rw [Finset.sum_pair (Ne.symm hjk)]
            _ ≤ ∑ r ∈ α.support, α r := Finset.sum_le_sum_of_subset hsub
        omega
  ext α
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases h0 : α = 0
  · subst h0
    simp only [ite_true]
    have hzero : ∑ k ∈ (f.support.erase 0).biUnion Finsupp.support,
        f.coeff (Finsupp.single k 1) * (if Finsupp.single k 1 = (0 : Fin m →₀ ℕ) then 1 else 0) =
        0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : Finsupp.single k 1 ≠ (0 : Fin m →₀ ℕ) := by
        intro h; have := congrFun (congrArg DFunLike.coe h) k; simp at this
      simp [hne]
    rw [hzero, add_zero]
  · simp only [Ne.symm h0, ite_false, zero_add]
    by_cases hmem : α ∈ f.support
    · rcases hsupp_each α hmem with rfl | ⟨k, rfl⟩
      · exact absurd rfl h0
      · have hk_mem : k ∈ (f.support.erase 0).biUnion Finsupp.support := by
          rw [Finset.mem_biUnion]
          exact ⟨Finsupp.single k 1, Finset.mem_erase.mpr ⟨h0, hmem⟩, by simp⟩
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hne
          have hne' : Finsupp.single r 1 ≠ Finsupp.single k 1 := fun h => by
            have := congrFun (congrArg DFunLike.coe h) r
            simp [Finsupp.single_eq_of_ne hne] at this
          simp [hne']
        · intro h; exact absurd hk_mem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hEq : Finsupp.single k 1 = α
      · subst hEq; rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
      · simp [hEq]

/-- Cardinality of occurring variables of a degree-`≤ 1` polynomial is at most `support.card`. -/
theorem affine_vars_card_le {m : ℕ} (f : MvPolynomial (Fin m) ℚ) (hdeg : f.totalDegree ≤ 1) :
    ((f.support.erase 0).biUnion Finsupp.support).card ≤ f.support.card := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ α ∈ f.support.erase 0, α.support.card
      ≤ ∑ _α ∈ f.support.erase 0, 1 := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hle : α.support.card ≤ α.sum (fun _ e => e) := by
          rw [Finsupp.sum]
          calc α.support.card = ∑ _r ∈ α.support, 1 := by simp
            _ ≤ ∑ r ∈ α.support, α r :=
                Finset.sum_le_sum fun r hr => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
        exact hle.trans ((MvPolynomial.le_totalDegree (Finset.mem_erase.mp hα).2).trans hdeg)
    _ = (f.support.erase 0).card := by simp
    _ ≤ f.support.card := Finset.card_le_card (Finset.erase_subset _ _)
theorem AcyclicPMC.addConvexState_numAux {m : ℕ} (G : AcyclicPMC m)
    (D : ℕ) (hDpos : 1 ≤ D) (hD4 : 4 ∣ D) (isDual : Bool)
    (terms : List (ℕ × Fin (G.numAux + 2)))
    (hsum : 2 * (terms.map Prod.fst).sum ≤ D)
    (B : ℕ) (hBG : G.entryBound ≤ B) (hBD : Nat.log 2 D + 2 ≤ B) :
    (G.addConvexState D hDpos hD4 isDual terms hsum B hBG hBD).numAux = G.numAux + 1 := rfl

end Papers.arxiv_2504_17020
