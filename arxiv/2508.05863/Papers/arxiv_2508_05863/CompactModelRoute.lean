module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05863.CompactModelMatrices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Route-Level Matrix-Vector Identities and Cost Equivalence for BFEP

Proves the linear objective identity `compactCostVec ⬝ᵥ y = operationalCost` and row-by-row
matrix-vector inequality characterizations for the linking constraints `(3b)` and route-separable
constraints `(3c)` in Section 3.3 of Legault, Cabral, and Sun (`arXiv:2508.05863v3`).

## Main declarations

- `BFEPInstance.compactCostVec_dotProduct_eq`, `BFEPInstance.linkingMat_mulVec_depot`,
  `BFEPInstance.linkingMat_mulVec_term`, `BFEPInstance.routeMat_mulVec_le_iff`.

## Source correspondence

- `main_revision_arxiv.tex:338-350`: compact matrix-vector
  operational objective, linking constraints `(3b)`, and route-separable constraints `(3c)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863

namespace BFEPInstance

section CompactForm

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

private lemma sum_zmod_filter_card {T : ℕ} [NeZero T] (m : ℕ) (g : ZMod T → ℝ)
    (t : ZMod T) :
    ∑ t' : ZMod T, ((Finset.range m).filter
        (fun l : ℕ ↦ t - ((l : ℕ) : ZMod T) = t')).card * g t' =
      ∑ l ∈ Finset.range m, g (t - ((l : ℕ) : ZMod T)) := by
  have h1 : ∀ l ∈ Finset.range m,
      g (t - ((l : ℕ) : ZMod T)) =
        ∑ t' : ZMod T, if t - ((l : ℕ) : ZMod T) = t' then g t' else 0 := fun l _ ↦ by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]

private lemma sum_opVar_routeVec
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (fw : (b : B) → Fin (inst.batteryCap b) → ZMod inst.numIntervals → ℝ)
    (fv : (b : B) → Fin (inst.batteryCap b + 1) → ZMod inst.numIntervals → ℝ)
    (fz : (b : B) → I → K → Fin (inst.batteryCap b) → ZMod inst.numIntervals → ℝ)
    (fwt : J → ZMod inst.numIntervals → ℝ)
    (fwh : ZMod inst.numIntervals → ℝ) :
    (∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
      (match col with
        | .w b s t => fw b s t
        | .v b s t => fv b s t
        | .z b i k s t => fz b i k s t
        | .wTilde j t => fwt j t
        | .wHat t => fwh t) * y.routeVec inst r col) =
    (∑ b : B, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
        fw b s t * y.w r b s t) +
    (∑ b : B, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
        fv b s t * y.v r b s t) +
    (∑ b : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ t : ZMod inst.numIntervals, fz b i k s t * y.z r b i k s t) +
    (∑ j : J, ∑ t : ZMod inst.numIntervals, fwt j t * y.wTilde r j t) +
    (∑ t : ZMod inst.numIntervals, fwh t * y.wHat r t) := by
  let equivSum :
      OpVarIdx B I J K inst.batteryCap inst.numIntervals ≃
        (Σ b : B, Fin (inst.batteryCap b) × ZMod inst.numIntervals) ⊕
        (Σ b : B, Fin (inst.batteryCap b + 1) × ZMod inst.numIntervals) ⊕
        (Σ b : B, I × K × Fin (inst.batteryCap b) × ZMod inst.numIntervals) ⊕
        (J × ZMod inst.numIntervals) ⊕
        ZMod inst.numIntervals :=
    { toFun := fun
        | .w b s t => .inl ⟨b, s, t⟩
        | .v b s t => .inr (.inl ⟨b, s, t⟩)
        | .z b i k s t => .inr (.inr (.inl ⟨b, i, k, s, t⟩))
        | .wTilde j t => .inr (.inr (.inr (.inl ⟨j, t⟩)))
        | .wHat t => .inr (.inr (.inr (.inr t)))
      invFun := fun
        | .inl ⟨b, s, t⟩ => .w b s t
        | .inr (.inl ⟨b, s, t⟩) => .v b s t
        | .inr (.inr (.inl ⟨b, i, k, s, t⟩)) => .z b i k s t
        | .inr (.inr (.inr (.inl ⟨j, t⟩))) => .wTilde j t
        | .inr (.inr (.inr (.inr t))) => .wHat t
      left_inv := by rintro (⟨b, s, t⟩ | ⟨b, s, t⟩ | ⟨b, i, k, s, t⟩ | ⟨j, t⟩ | t) <;> rfl
      right_inv := by rintro (⟨b, s, t⟩ | ⟨b, s, t⟩ | ⟨b, i, k, s, t⟩ | ⟨j, t⟩ | t) <;> rfl }
  rw [← Equiv.sum_comp equivSum.symm]
  simp only [equivSum, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type, OperationalVars.routeVec_w,
    OperationalVars.routeVec_v, OperationalVars.routeVec_z, OperationalVars.routeVec_wTilde,
    OperationalVars.routeVec_wHat, Fintype.sum_sigma, Fintype.sum_prod_type]
  ring

/-- Equivalence of `compactCostVec ⬝ᵥ vec` with `operationalCost`. -/
lemma compactCostVec_dotProduct_eq (p : Fin inst.numPeriods)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.compactCostVec p ⬝ᵥ (fun ⟨r, idx⟩ ↦ y.routeVec inst r idx) =
      inst.operationalCost p y := by
  rw [dotProduct, Fintype.sum_prod_type, operationalCost_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsum := sum_opVar_routeVec inst y r
    (fun b s t ↦ inst.serviceCost p r b s t)
    (fun b s t ↦ inst.idleCost p r b s t)
    (fun b i k s t ↦ inst.chargeCost p r b i k s t)
    (fun j t ↦ if j ∈ inst.terminalsOf r then inst.onRouteCost p r j t else 0)
    (fun t ↦ inst.convCost p r t)
  have hmatch :
      (∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        inst.compactCostVec p (r, col) * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b s t => inst.serviceCost p r b s t
          | .v b s t => inst.idleCost p r b s t
          | .z b i k s t => inst.chargeCost p r b i k s t
          | .wTilde j t => if j ∈ inst.terminalsOf r then inst.onRouteCost p r j t else 0
          | .wHat t => inst.convCost p r t) * y.routeVec inst r col := by
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [compactCostVec_def]
    cases col <;> rfl
  rw [hmatch, hsum]
  have hwt :
      (∑ j : J, ∑ t : ZMod inst.numIntervals,
        (if j ∈ inst.terminalsOf r then inst.onRouteCost p r j t else 0) * y.wTilde r j t) =
      ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
        inst.onRouteCost p r j t * y.wTilde r j t := by
    trans ∑ j : J, if j ∈ inst.terminalsOf r then
        ∑ t : ZMod inst.numIntervals, inst.onRouteCost p r j t * y.wTilde r j t else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    · rw [Finset.sum_ite_mem Finset.univ (inst.terminalsOf r), Finset.univ_inter]
  rw [hwt]

lemma linkingMat_mulVec_depot
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (i : I) (k : K) (t : ZMod inst.numIntervals) :
    (∑ r : R, ((inst.linkingMat r) *ᵥ (y.routeVec inst r)) (.depotCap i k t)) =
      ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  have hs := sum_opVar_routeVec inst y r
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0)
    (fun b i' k' s t' ↦
      if i' = i ∧ k' = k then
        (((Finset.range (inst.chargeTime r b i k s)).filter
          (fun l : ℕ ↦ t - ((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ)
      else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hmatch : (∑ col, inst.linkingMat r (.depotCap i k t) col * y.routeVec inst r col) =
      ∑ col, (match col with
        | .w _ _ _ => (0 : ℝ)
        | .v _ _ _ => 0
        | .z b i' k' s t' =>
          if i' = i ∧ k' = k then
            (((Finset.range (inst.chargeTime r b i k s)).filter
              (fun l : ℕ ↦ t - ((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ)
          else 0
        | .wTilde _ _ => 0
        | .wHat _ => 0) * y.routeVec inst r col := by
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [linkingMat_def]
    cases col <;> rfl
  rw [hmatch, hs]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hi : ∑ i' : I, ∑ k' : K, ∑ s : Fin (inst.batteryCap b), ∑ t' : ZMod inst.numIntervals,
      (if i' = i ∧ k' = k then
        (((Finset.range (inst.chargeTime r b i k s)).filter
          (fun l : ℕ ↦ t - ((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ)
      else 0) * y.z r b i' k' s t' =
      ∑ s : Fin (inst.batteryCap b), ∑ t' : ZMod inst.numIntervals,
        (((Finset.range (inst.chargeTime r b i k s)).filter
          (fun l : ℕ ↦ t - ((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ) *
            y.z r b i k s t' := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro i' _ hi'; simp [hi']
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  rw [hi]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact sum_zmod_filter_card (inst.chargeTime r b i k s) (y.z r b i k s) t

lemma linkingMat_mulVec_term
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (j : J) (t : ZMod inst.numIntervals) :
    (∑ r : R, ((inst.linkingMat r) *ᵥ (y.routeVec inst r)) (.termCap j t)) =
      ∑ r ∈ inst.routesOf j, y.wTilde r j t := by
  rw [routesOf_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  have hs := sum_opVar_routeVec inst y r
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun j' t' ↦ if j' = j ∧ t' = t ∧ j ∈ inst.terminalsOf r then (1 : ℝ) else 0)
    (fun _ ↦ 0)
  have hmatch : (∑ col, inst.linkingMat r (.termCap j t) col * y.routeVec inst r col) =
      ∑ col, (match col with
        | .w _ _ _ => (0 : ℝ)
        | .v _ _ _ => 0
        | .z _ _ _ _ _ => 0
        | .wTilde j' t' => if j' = j ∧ t' = t ∧ j ∈ inst.terminalsOf r then (1 : ℝ) else 0
        | .wHat _ => 0) * y.routeVec inst r col := by
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [linkingMat_def]
    cases col <;> rfl
  rw [hmatch, hs]
  by_cases hj : j ∈ inst.terminalsOf r
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero, hj, and_true, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [ite_mul, Finset.sum_ite_eq']
    · intro j' _ hj'; simp [hj']
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  · simp [hj]

private lemma sum_fin_eq {N : ℕ} (k : ℕ) (hk : k < N) (g : Fin N → ℝ) :
    ∑ s : Fin N, (if s.1 = k then g s else 0) = g ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro s _ hs; have hne : s.1 ≠ k := fun h ↦ hs (Fin.ext h); simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma sum_b_w_term
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (k : ℕ) (hk : k < inst.batteryCap b) (t : ZMod inst.numIntervals) (c : ℝ) :
    (∑ b' : B, ∑ s' : Fin (inst.batteryCap b'), ∑ t' : ZMod inst.numIntervals,
      (if b' = b ∧ s'.1 = k ∧ t' = t then c else 0) * y.w r b' s' t') =
      c * y.w r b ⟨k, hk⟩ t := by
  rw [Finset.sum_eq_single b]
  · rw [← sum_fin_eq k hk (fun s' ↦ c * y.w r b s' t)]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [true_and, ite_and]
    split_ifs
    · simp [ite_mul, Finset.sum_ite_eq']
    · simp
  · intro b' _ hb'; simp [hb']
  · intro hm; exact (hm (Finset.mem_univ b)).elim

private lemma sum_b_w_sub_term
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (k1 k2 : ℕ) (hk1 : k1 < inst.batteryCap b) (hk2 : k2 < inst.batteryCap b)
    (t1 t2 : ZMod inst.numIntervals) :
    (∑ b' : B, ∑ s' : Fin (inst.batteryCap b'), ∑ t' : ZMod inst.numIntervals,
      (if b' = b then
        (if s'.1 = k1 ∧ t' = t1 then (1 : ℝ) else 0) -
          (if s'.1 = k2 ∧ t' = t2 then 1 else 0)
      else 0) * y.w r b' s' t') =
      y.w r b ⟨k1, hk1⟩ t1 - y.w r b ⟨k2, hk2⟩ t2 := by
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [← sum_fin_eq k1 hk1 (fun s' ↦ y.w r b s' t1)]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp only [ite_and, ite_mul, one_mul, zero_mul]
      split_ifs
      · simp [Finset.sum_ite_eq']
      · simp
    · rw [← sum_fin_eq k2 hk2 (fun s' ↦ y.w r b s' t2)]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp only [ite_and, ite_mul, one_mul, zero_mul]
      split_ifs
      · simp [Finset.sum_ite_eq']
      · simp
  · intro b' _ hb'; simp [hb']
  · intro hm; exact (hm (Finset.mem_univ b)).elim

private lemma sum_b_v_sub_term
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (k : ℕ) (hk : k < inst.batteryCap b + 1) (t1 t2 : ZMod inst.numIntervals) :
    (∑ b' : B, ∑ s' : Fin (inst.batteryCap b' + 1), ∑ t' : ZMod inst.numIntervals,
      (if b' = b ∧ s'.1 = k then
        (if t' = t1 then (1 : ℝ) else 0) - (if t' = t2 then 1 else 0) else 0) *
        y.v r b' s' t') =
      y.v r b ⟨k, hk⟩ t1 - y.v r b ⟨k, hk⟩ t2 := by
  rw [Finset.sum_eq_single b]
  · rw [← sum_fin_eq k hk (fun s' ↦ y.v r b s' t1 - y.v r b s' t2)]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [true_and]
    split_ifs
    · simp [sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    · simp
  · intro b' _ hb'; simp [hb']
  · intro hm; exact (hm (Finset.mem_univ b)).elim

private lemma sum_b_z_term
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (k : ℕ) (hk : k < inst.batteryCap b) (t : ZMod inst.numIntervals) (c : ℝ) :
    (∑ b' : B, ∑ i : I, ∑ k' : K, ∑ s' : Fin (inst.batteryCap b'),
      ∑ t' : ZMod inst.numIntervals,
        (if b' = b ∧ s'.1 = k ∧ t' = t then c else 0) * y.z r b' i k' s' t') =
      c * ∑ i : I, ∑ k' : K, y.z r b i k' ⟨k, hk⟩ t := by
  rw [Finset.sum_eq_single b]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← sum_fin_eq k hk (fun s' ↦ c * y.z r b i k' s' t)]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [true_and, ite_and]
    split_ifs
    · simp [ite_mul, Finset.sum_ite_eq']
    · simp
  · intro b' _ hb'; simp [hb']
  · intro hm; exact (hm (Finset.mem_univ b)).elim

private lemma routeMat_mulVec_demand (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (t : ZMod inst.numIntervals) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.demand t) ≤ inst.routeRHS p xp r (.demand t) ↔
      (inst.demand p r t : ℝ) ≤
        (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
        (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t := by
  rw [Matrix.mulVec, dotProduct]
  have hs := sum_opVar_routeVec inst y r
    (fun _ _ t' ↦ if t' = t then (-1 : ℝ) else 0) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun j t' ↦ if t' = t ∧ j ∈ inst.terminalsOf r then -1 else 0)
    (fun t' ↦ if t' = t then -1 else 0)
  have hm : (∑ col, inst.routeMat r (.demand t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w _ _ t' => if t' = t then (-1 : ℝ) else 0
          | .v _ _ _ => 0
          | .z _ _ _ _ _ => 0
          | .wTilde j t' => if t' = t ∧ j ∈ inst.terminalsOf r then -1 else 0
          | .wHat t' => if t' = t then -1 else 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  rw [hm, hs, routeRHS_def]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_and, ite_mul, neg_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
  have hwt :
      (∑ j : J, if j ∈ inst.terminalsOf r then -y.wTilde r j t else 0) =
        -(∑ j ∈ inst.terminalsOf r, y.wTilde r j t) := by
    rw [Finset.sum_ite_mem Finset.univ (inst.terminalsOf r), Finset.univ_inter,
      Finset.sum_neg_distrib]
  rw [hwt]
  constructor <;> intro h <;> linarith

private lemma routeMat_mulVec_flowFull
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (t : ZMod inst.numIntervals) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.flowFullPos b t) ≤ 0 ∧
    (inst.routeMat r *ᵥ y.routeVec inst r) (.flowFullNeg b t) ≤ 0 ↔
      y.w r b ⟨inst.batteryCap b - 1, Nat.sub_lt (inst.batteryCap_pos b) Nat.one_pos⟩ t +
        y.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ t =
        (∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b),
          y.z r b i k s'
            (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
        y.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ (t - 1) := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  have hs1 := sum_opVar_routeVec inst y r
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = inst.batteryCap b - 1 ∧ t' = t then (1 : ℝ) else 0)
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = inst.batteryCap b then
      (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0) else 0)
    (fun b' i k s' t' ↦
      if hb : b' = b then
        if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
            ZMod inst.numIntervals)
        then -1 else 0
      else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hm1 : (∑ col, inst.routeMat r (.flowFullPos b t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' s' t' =>
            if b' = b ∧ s'.1 = inst.batteryCap b - 1 ∧ t' = t then (1 : ℝ) else 0
          | .v b' s' t' =>
            if b' = b ∧ s'.1 = inst.batteryCap b then
              (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
            else 0
          | .z b' i k s' t' =>
            if hb : b' = b then
              if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
                  ZMod inst.numIntervals)
              then -1 else 0
            else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hs2 := sum_opVar_routeVec inst y r
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = inst.batteryCap b - 1 ∧ t' = t then (-1 : ℝ) else 0)
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = inst.batteryCap b then
      (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0) else 0)
    (fun b' i k s' t' ↦
      if hb : b' = b then
        if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
            ZMod inst.numIntervals)
        then 1 else 0
      else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hm2 : (∑ col, inst.routeMat r (.flowFullNeg b t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' s' t' =>
            if b' = b ∧ s'.1 = inst.batteryCap b - 1 ∧ t' = t then (-1 : ℝ) else 0
          | .v b' s' t' =>
            if b' = b ∧ s'.1 = inst.batteryCap b then
              (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
            else 0
          | .z b' i k s' t' =>
            if hb : b' = b then
              if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
                  ZMod inst.numIntervals)
              then 1 else 0
            else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  rw [hm1, hs1, hm2, hs2]
  have hwb := sum_b_w_term inst y r b (inst.batteryCap b - 1)
    (Nat.sub_lt (inst.batteryCap_pos b) Nat.one_pos) t 1
  have hwbNeg := sum_b_w_term inst y r b (inst.batteryCap b - 1)
    (Nat.sub_lt (inst.batteryCap_pos b) Nat.one_pos) t (-1)
  have hvb := sum_b_v_sub_term inst y r b (inst.batteryCap b) (Nat.lt_succ_self _) t (t - 1)
  have hvbNeg := sum_b_v_sub_term inst y r b (inst.batteryCap b) (Nat.lt_succ_self _) (t - 1) t
  have hzb : (∑ b' : B, ∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b'),
      ∑ t' : ZMod inst.numIntervals,
        (if hb : b' = b then
          if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
              ZMod inst.numIntervals)
          then (-1 : ℝ) else 0
        else 0) * y.z r b' i k s' t') =
      -(∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b),
        y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) := by
    rw [Finset.sum_eq_single b]
    · simp [ite_mul, Finset.sum_ite_eq', Finset.sum_neg_distrib]
    · intro b' _ hb'; simp [hb']
    · intro hmem; exact (hmem (Finset.mem_univ b)).elim
  have hzbNeg : (∑ b' : B, ∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b'),
      ∑ t' : ZMod inst.numIntervals,
        (if hb : b' = b then
          if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
              ZMod inst.numIntervals)
          then (1 : ℝ) else 0
        else 0) * y.z r b' i k s' t') =
      ∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b),
        y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals)) := by
    rw [Finset.sum_eq_single b]
    · simp [ite_mul, Finset.sum_ite_eq']
    · intro b' _ hb'; simp [hb']
    · intro hmem; exact (hmem (Finset.mem_univ b)).elim
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [hwb, hvb, hzb, hwbNeg, hvbNeg, hzbNeg, one_mul, neg_one_mul]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

private lemma routeMat_mulVec_flowMid
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (t : ZMod inst.numIntervals) (s : Fin (inst.batteryCap b)) (hs1 : 1 ≤ s.1) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.flowMidPos b s t) ≤ 0 ∧
    (inst.routeMat r *ᵥ y.routeVec inst r) (.flowMidNeg b s t) ≤ 0 ↔
      y.w r b ⟨s.1 - 1, by omega⟩ t + y.v r b ⟨s.1, by omega⟩ t +
          (∑ i : I, ∑ k : K, y.z r b i k s t) =
        y.w r b s (t - 1) + y.v r b ⟨s.1, by omega⟩ (t - 1) := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  have hm1 : (∑ col, inst.routeMat r (.flowMidPos b s t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' s' t' => if b' = b then
            (if s'.1 = s.1 - 1 ∧ t' = t then (1 : ℝ) else 0) -
              (if s'.1 = s.1 ∧ t' = t - 1 then 1 else 0) else 0
          | .v b' s' t' => if b' = b ∧ s'.1 = s.1 then
            (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0) else 0
          | .z b' _ _ s' t' => if b' = b ∧ s'.1 = s.1 ∧ t' = t then 1 else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by
      rw [routeMat_def]; dsimp only; simp only [hs1, ↓reduceIte]; cases col <;> rfl
  have hm2 : (∑ col, inst.routeMat r (.flowMidNeg b s t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' s' t' => if b' = b then
            (if s'.1 = s.1 ∧ t' = t - 1 then (1 : ℝ) else 0) -
              (if s'.1 = s.1 - 1 ∧ t' = t then 1 else 0) else 0
          | .v b' s' t' => if b' = b ∧ s'.1 = s.1 then
            (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0) else 0
          | .z b' _ _ s' t' => if b' = b ∧ s'.1 = s.1 ∧ t' = t then -1 else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by
      rw [routeMat_def]; dsimp only; simp only [hs1, ↓reduceIte]; cases col <;> rfl
  have hs1' := sum_opVar_routeVec inst y r
    (fun b' s' t' ↦ if b' = b then
      (if s'.1 = s.1 - 1 ∧ t' = t then (1 : ℝ) else 0) -
        (if s'.1 = s.1 ∧ t' = t - 1 then 1 else 0) else 0)
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = s.1 then
      (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0) else 0)
    (fun b' _ _ s' t' ↦ if b' = b ∧ s'.1 = s.1 ∧ t' = t then 1 else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hs2' := sum_opVar_routeVec inst y r
    (fun b' s' t' ↦ if b' = b then
      (if s'.1 = s.1 ∧ t' = t - 1 then (1 : ℝ) else 0) -
        (if s'.1 = s.1 - 1 ∧ t' = t then 1 else 0) else 0)
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = s.1 then
      (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0) else 0)
    (fun b' _ _ s' t' ↦ if b' = b ∧ s'.1 = s.1 ∧ t' = t then -1 else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  rw [hm1, hs1', hm2, hs2']
  have hwb := sum_b_w_sub_term inst y r b (s.1 - 1) s.1 (by omega) s.2 t (t - 1)
  have hwbNeg := sum_b_w_sub_term inst y r b s.1 (s.1 - 1) s.2 (by omega) (t - 1) t
  have hvb := sum_b_v_sub_term inst y r b s.1 (by omega) t (t - 1)
  have hvbNeg := sum_b_v_sub_term inst y r b s.1 (by omega) (t - 1) t
  have hzb := sum_b_z_term inst y r b s.1 s.2 t 1
  have hzbNeg := sum_b_z_term inst y r b s.1 s.2 t (-1)
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [hwb, hvb, hzb, hwbNeg, hvbNeg, hzbNeg, one_mul, neg_one_mul]
  change (y.w r b ⟨s.1 - 1, _⟩ t - y.w r b s (t - 1) +
      (y.v r b ⟨s.1, _⟩ t - y.v r b ⟨s.1, _⟩ (t - 1)) +
      ∑ i : I, ∑ k : K, y.z r b i k s t ≤ 0 ∧
    y.w r b s (t - 1) - y.w r b ⟨s.1 - 1, _⟩ t +
      (y.v r b ⟨s.1, _⟩ (t - 1) - y.v r b ⟨s.1, _⟩ t) +
      -(∑ i : I, ∑ k : K, y.z r b i k s t) ≤ 0) ↔ _
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

private lemma routeMat_mulVec_flowEmpty
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (b : B) (t : ZMod inst.numIntervals) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.flowEmptyPos b t) ≤ 0 ∧
    (inst.routeMat r *ᵥ y.routeVec inst r) (.flowEmptyNeg b t) ≤ 0 ↔
      (∑ i : I, ∑ k : K, y.z r b i k ⟨0, inst.batteryCap_pos b⟩ t) +
        y.v r b ⟨0, Nat.succ_pos _⟩ t =
        y.w r b ⟨0, inst.batteryCap_pos b⟩ (t - 1) +
          y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1) := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  have hm1 : (∑ col, inst.routeMat r (.flowEmptyPos b t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then (-1 : ℝ) else 0
          | .v b' s' t' => if b' = b ∧ s'.1 = 0 then
            (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0) else 0
          | .z b' _ _ s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t then 1 else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hm2 : (∑ col, inst.routeMat r (.flowEmptyNeg b t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then (1 : ℝ) else 0
          | .v b' s' t' => if b' = b ∧ s'.1 = 0 then
            (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0) else 0
          | .z b' _ _ s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t then -1 else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hs1' := sum_opVar_routeVec inst y r
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then (-1 : ℝ) else 0)
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = 0 then
      (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0) else 0)
    (fun b' _ _ s' t' ↦ if b' = b ∧ s'.1 = 0 ∧ t' = t then 1 else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hs2' := sum_opVar_routeVec inst y r
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then (1 : ℝ) else 0)
    (fun b' s' t' ↦ if b' = b ∧ s'.1 = 0 then
      (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0) else 0)
    (fun b' _ _ s' t' ↦ if b' = b ∧ s'.1 = 0 ∧ t' = t then -1 else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  rw [hm1, hs1', hm2, hs2']
  have hwb := sum_b_w_term inst y r b 0 (inst.batteryCap_pos b) (t - 1) (-1)
  have hwbNeg := sum_b_w_term inst y r b 0 (inst.batteryCap_pos b) (t - 1) 1
  have hvb := sum_b_v_sub_term inst y r b 0 (Nat.succ_pos _) t (t - 1)
  have hvbNeg := sum_b_v_sub_term inst y r b 0 (Nat.succ_pos _) (t - 1) t
  have hzb := sum_b_z_term inst y r b 0 (inst.batteryCap_pos b) t 1
  have hzbNeg := sum_b_z_term inst y r b 0 (inst.batteryCap_pos b) t (-1)
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [hwb, hvb, hzb, hwbNeg, hvbNeg, hzbNeg, one_mul, neg_one_mul]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

private lemma routeMat_mulVec_depotFleet (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R) (b : B) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.depotFleet b) ≤
      inst.routeRHS p xp r (.depotFleet b) ↔
      (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
      (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
      (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (xp.depotBeb r b : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hm : (∑ col, inst.routeMat r (.depotFleet b) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w b' _ t' => if b' = b ∧ t' = 0 then (1 : ℝ) else 0
          | .v b' _ t' => if b' = b ∧ t' = 0 then 1 else 0
          | .z b' i k s t' => if hb : b' = b then
            (((Finset.range (inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s))).filter
              (fun l : ℕ ↦ -((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ) else 0
          | .wTilde _ _ => 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hs := sum_opVar_routeVec inst y r
    (fun b' _ t' ↦ if b' = b ∧ t' = 0 then (1 : ℝ) else 0)
    (fun b' _ t' ↦ if b' = b ∧ t' = 0 then 1 else 0)
    (fun b' i k s t' ↦ if hb : b' = b then
      (((Finset.range (inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s))).filter
        (fun l : ℕ ↦ -((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ) else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
  rw [hm, hs, routeRHS_def]
  have hwb : (∑ b' : B, ∑ s : Fin (inst.batteryCap b'), ∑ t' : ZMod inst.numIntervals,
      (if b' = b ∧ t' = 0 then (1 : ℝ) else 0) * y.w r b' s t') =
      ∑ s : Fin (inst.batteryCap b), y.w r b s 0 := by
    rw [Finset.sum_eq_single b]
    · simp [ite_mul, Finset.sum_ite_eq']
    · intro b' _ hb'; simp [hb']
    · intro hmem; exact (hmem (Finset.mem_univ b)).elim
  have hvb : (∑ b' : B, ∑ s : Fin (inst.batteryCap b' + 1), ∑ t' : ZMod inst.numIntervals,
      (if b' = b ∧ t' = 0 then (1 : ℝ) else 0) * y.v r b' s t') =
      ∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0 := by
    rw [Finset.sum_eq_single b]
    · simp [ite_mul, Finset.sum_ite_eq']
    · intro b' _ hb'; simp [hb']
    · intro hmem; exact (hmem (Finset.mem_univ b)).elim
  have hzsum : (∑ b' : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b'),
      ∑ t' : ZMod inst.numIntervals,
        (if hb : b' = b then
          (((Finset.range (inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s))).filter
            (fun l : ℕ ↦ -((l : ℕ) : ZMod inst.numIntervals) = t')).card : ℝ)
        else 0) * y.z r b' i k s t') =
      ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals)) := by
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun s _ ↦ ?_
      simpa using sum_zmod_filter_card (inst.chargeTime r b i k s) (y.z r b i k s) 0
    · intro b' _ hb'; simp [hb']
    · intro hmem; exact (hmem (Finset.mem_univ b)).elim
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [hwb, hvb, hzsum]

private lemma routeMat_mulVec_onRouteFleet (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (t : ZMod inst.numIntervals) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.onRouteFleet t) ≤
      inst.routeRHS p xp r (.onRouteFleet t) ↔
      ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ (xp.onRouteBeb r : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hm : (∑ col, inst.routeMat r (.onRouteFleet t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w _ _ _ => (0 : ℝ)
          | .v _ _ _ => 0
          | .z _ _ _ _ _ => 0
          | .wTilde j t' => if t' = t ∧ j ∈ inst.terminalsOf r then (1 : ℝ) else 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hs := sum_opVar_routeVec inst y r
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun j t' ↦ if t' = t ∧ j ∈ inst.terminalsOf r then (1 : ℝ) else 0) (fun _ ↦ 0)
  rw [hm, hs, routeRHS_def]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_and, ite_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_ite_mem Finset.univ (inst.terminalsOf r), Finset.univ_inter]

private lemma routeMat_mulVec_convFleet (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (t : ZMod inst.numIntervals) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.convFleet t) ≤
      inst.routeRHS p xp r (.convFleet t) ↔ y.wHat r t ≤ (xp.convBus r : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hm : (∑ col, inst.routeMat r (.convFleet t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w _ _ _ => (0 : ℝ)
          | .v _ _ _ => 0
          | .z _ _ _ _ _ => 0
          | .wTilde _ _ => 0
          | .wHat t' => if t' = t then (1 : ℝ) else 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hs := sum_opVar_routeVec inst y r
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun t' ↦ if t' = t then (1 : ℝ) else 0)
  rw [hm, hs, routeRHS_def]
  simp [ite_mul, Finset.sum_ite_eq', Finset.mem_univ]

private lemma routeMat_mulVec_unusedTerm
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R)
    (j : J) (t : ZMod inst.numIntervals) :
    (inst.routeMat r *ᵥ y.routeVec inst r) (.unusedTermPos j t) ≤ 0 ∧
    (inst.routeMat r *ᵥ y.routeVec inst r) (.unusedTermNeg j t) ≤ 0 ↔
      (j ∉ inst.terminalsOf r → y.wTilde r j t = 0) := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  have hm1 : (∑ col, inst.routeMat r (.unusedTermPos j t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w _ _ _ => (0 : ℝ)
          | .v _ _ _ => 0
          | .z _ _ _ _ _ => 0
          | .wTilde j' t' => if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then (1 : ℝ) else 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hm2 : (∑ col, inst.routeMat r (.unusedTermNeg j t) col * y.routeVec inst r col) =
      ∑ col : OpVarIdx B I J K inst.batteryCap inst.numIntervals,
        (match col with
          | .w _ _ _ => (0 : ℝ)
          | .v _ _ _ => 0
          | .z _ _ _ _ _ => 0
          | .wTilde j' t' => if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then (-1 : ℝ) else 0
          | .wHat _ => 0) * y.routeVec inst r col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [routeMat_def]; cases col <;> rfl
  have hs1 := sum_opVar_routeVec inst y r
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun j' t' ↦ if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then (1 : ℝ) else 0)
    (fun _ ↦ 0)
  have hs2 := sum_opVar_routeVec inst y r
    (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun j' t' ↦ if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then (-1 : ℝ) else 0)
    (fun _ ↦ 0)
  rw [hm1, hs1, hm2, hs2]
  by_cases hj : j ∉ inst.terminalsOf r
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero, eq_true hj, true_and]
    have h1 : (∑ j' : J, ∑ t' : ZMod inst.numIntervals,
        (if j' = j ∧ t' = t then (1 : ℝ) else 0) * y.wTilde r j' t') = y.wTilde r j t := by
      rw [Finset.sum_eq_single j]
      · simp [ite_mul, Finset.sum_ite_eq']
      · intro j' _ hj'; simp [hj']
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    have h2 : (∑ j' : J, ∑ t' : ZMod inst.numIntervals,
        (if j' = j ∧ t' = t then (-1 : ℝ) else 0) * y.wTilde r j' t') = -y.wTilde r j t := by
      rw [Finset.sum_eq_single j]
      · simp [ite_mul, Finset.sum_ite_eq']
      · intro j' _ hj'; simp [hj']
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    rw [h1, h2]
    constructor
    · rintro ⟨hp, hn⟩ _; linarith
    · intro hy; have := hy trivial; exact ⟨by linarith, by linarith⟩
  · simp [hj]

lemma routeMat_mulVec_le_iff (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    (∀ r : R, ∀ rrow, (inst.routeMat r *ᵥ y.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow) ↔
      (∀ r t, (inst.demand p r t : ℝ) ≤
        (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
        (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
      (∀ r b t,
        let sb := inst.batteryCap b
        let hpos := inst.batteryCap_pos b
        y.w r b ⟨sb - 1, Nat.sub_lt hpos Nat.one_pos⟩ t + y.v r b ⟨sb, Nat.lt_succ_self sb⟩ t =
          (∑ i : I, ∑ k : K, ∑ s' : Fin sb,
            y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
          y.v r b ⟨sb, Nat.lt_succ_self sb⟩ (t - 1)) ∧
      (∀ r b t (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s < inst.batteryCap b),
        y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t +
            (∑ i : I, ∑ k : K, y.z r b i k ⟨s, hs2⟩ t) =
          y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1)) ∧
      (∀ r b t,
        let hpos := inst.batteryCap_pos b
        (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) + y.v r b ⟨0, Nat.succ_pos _⟩ t =
          y.w r b ⟨0, hpos⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) ∧
      (∀ r b,
        (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
        (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
        (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (xp.depotBeb r b : ℝ)) ∧
      (∀ r t, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ (xp.onRouteBeb r : ℝ)) ∧
      (∀ r t, y.wHat r t ≤ (xp.convBus r : ℝ)) ∧
      (∀ r j, j ∉ inst.terminalsOf r → ∀ t, y.wTilde r j t = 0) := by
  have hRow (r : R) :
      (∀ rrow, (inst.routeMat r *ᵥ y.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow) ↔
      ((∀ t, (inst.demand p r t : ℝ) ≤
        (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
        (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
      (∀ b t,
        y.w r b ⟨inst.batteryCap b - 1, Nat.sub_lt (inst.batteryCap_pos b) Nat.one_pos⟩ t +
          y.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ t =
          (∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b),
            y.z r b i k s'
              (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
          y.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ (t - 1)) ∧
      (∀ b t (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s < inst.batteryCap b),
        y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t +
            (∑ i : I, ∑ k : K, y.z r b i k ⟨s, hs2⟩ t) =
          y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1)) ∧
      (∀ b t,
        (∑ i : I, ∑ k : K, y.z r b i k ⟨0, inst.batteryCap_pos b⟩ t) +
          y.v r b ⟨0, Nat.succ_pos _⟩ t =
          y.w r b ⟨0, inst.batteryCap_pos b⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) ∧
      (∀ b,
        (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
        (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
        (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (xp.depotBeb r b : ℝ)) ∧
      (∀ t, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ (xp.onRouteBeb r : ℝ)) ∧
      (∀ t, y.wHat r t ≤ (xp.convBus r : ℝ)) ∧
      (∀ j, j ∉ inst.terminalsOf r → ∀ t, y.wTilde r j t = 0)) := by
    constructor
    · intro hAll
      refine ⟨fun t ↦ (routeMat_mulVec_demand inst p xp y r t).mp (hAll (.demand t)),
        fun b t ↦ (routeMat_mulVec_flowFull inst y r b t).mp
          ⟨by have h := hAll (.flowFullPos b t); rwa [routeRHS_def] at h,
           by have h := hAll (.flowFullNeg b t); rwa [routeRHS_def] at h⟩,
        fun b t s hs1 hs2 ↦ (routeMat_mulVec_flowMid inst y r b t ⟨s, hs2⟩ hs1).mp
          ⟨by have h := hAll (.flowMidPos b ⟨s, hs2⟩ t); rwa [routeRHS_def] at h,
           by have h := hAll (.flowMidNeg b ⟨s, hs2⟩ t); rwa [routeRHS_def] at h⟩,
        fun b t ↦ (routeMat_mulVec_flowEmpty inst y r b t).mp
          ⟨by have h := hAll (.flowEmptyPos b t); rwa [routeRHS_def] at h,
           by have h := hAll (.flowEmptyNeg b t); rwa [routeRHS_def] at h⟩,
        fun b ↦ (routeMat_mulVec_depotFleet inst p xp y r b).mp (hAll (.depotFleet b)),
        fun t ↦ (routeMat_mulVec_onRouteFleet inst p xp y r t).mp (hAll (.onRouteFleet t)),
        fun t ↦ (routeMat_mulVec_convFleet inst p xp y r t).mp (hAll (.convFleet t)),
        fun j hj t ↦ (routeMat_mulVec_unusedTerm inst y r j t).mp
          ⟨by have h := hAll (.unusedTermPos j t); rwa [routeRHS_def] at h,
           by have h := hAll (.unusedTermNeg j t); rwa [routeRHS_def] at h⟩ hj⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ rrow
      cases rrow with
      | demand t => exact (routeMat_mulVec_demand inst p xp y r t).mpr (h1 t)
      | flowFullPos b t =>
        rw [routeRHS_def]; exact ((routeMat_mulVec_flowFull inst y r b t).mpr (h2 b t)).1
      | flowFullNeg b t =>
        rw [routeRHS_def]; exact ((routeMat_mulVec_flowFull inst y r b t).mpr (h2 b t)).2
      | flowMidPos b s t =>
        by_cases hs1 : 1 ≤ s.1
        · rw [routeRHS_def]
          exact ((routeMat_mulVec_flowMid inst y r b t s hs1).mpr (h3 b t s.1 hs1 s.2)).1
        · simp [Matrix.mulVec, dotProduct, routeMat_def, hs1, routeRHS_def]
      | flowMidNeg b s t =>
        by_cases hs1 : 1 ≤ s.1
        · rw [routeRHS_def]
          exact ((routeMat_mulVec_flowMid inst y r b t s hs1).mpr (h3 b t s.1 hs1 s.2)).2
        · simp [Matrix.mulVec, dotProduct, routeMat_def, hs1, routeRHS_def]
      | flowEmptyPos b t =>
        rw [routeRHS_def]; exact ((routeMat_mulVec_flowEmpty inst y r b t).mpr (h4 b t)).1
      | flowEmptyNeg b t =>
        rw [routeRHS_def]; exact ((routeMat_mulVec_flowEmpty inst y r b t).mpr (h4 b t)).2
      | depotFleet b => exact (routeMat_mulVec_depotFleet inst p xp y r b).mpr (h5 b)
      | onRouteFleet t => exact (routeMat_mulVec_onRouteFleet inst p xp y r t).mpr (h6 t)
      | convFleet t => exact (routeMat_mulVec_convFleet inst p xp y r t).mpr (h7 t)
      | unusedTermPos j t =>
        rw [routeRHS_def]; exact ((routeMat_mulVec_unusedTerm inst y r j t).mpr (h8 j · t)).1
      | unusedTermNeg j t =>
        rw [routeRHS_def]; exact ((routeMat_mulVec_unusedTerm inst y r j t).mpr (h8 j · t)).2
  constructor
  · intro hAll
    exact ⟨fun r t ↦ ((hRow r).mp (hAll r)).1 t,
      fun r b t ↦ ((hRow r).mp (hAll r)).2.1 b t,
      fun r b t s hs1 hs2 ↦ ((hRow r).mp (hAll r)).2.2.1 b t s hs1 hs2,
      fun r b t ↦ ((hRow r).mp (hAll r)).2.2.2.1 b t,
      fun r b ↦ ((hRow r).mp (hAll r)).2.2.2.2.1 b,
      fun r t ↦ ((hRow r).mp (hAll r)).2.2.2.2.2.1 t,
      fun r t ↦ ((hRow r).mp (hAll r)).2.2.2.2.2.2.1 t,
      fun r j hj t ↦ ((hRow r).mp (hAll r)).2.2.2.2.2.2.2 j hj t⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ r
    exact (hRow r).mpr ⟨h1 r, h2 r, h3 r, h4 r, h5 r, h6 r, h7 r, h8 r⟩

end CompactForm

end BFEPInstance

end Papers.arxiv_2508_05863
