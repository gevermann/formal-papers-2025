module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.KTheoreticBetheVectors
public import Papers.arxiv_2510_21653.PartitionFunctions
public import Papers.arxiv_2510_21653.QuantumKPieri
public import Papers.arxiv_2510_21653.RMatrices

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transfer Matrix Commutativity with Quantum Multiplication $M(z)$ in $\mathrm{QK}_T(\mathrm{Gr}(k,
n))$

Formalization of the Introduction theorem (`maindraft.tex`, lines 141--146) of Xingyu Cheng,
Reese Lance, Nikhil Nagabandi, and Andrey Smirnov, *Quantum Difference Equations for Grassmannians*
(`arXiv:2510.21653v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_21653

open Matrix Finset YoungDiagram Polynomial

/-! ### Spin-weight preservation and weight-`k` subspace restriction -/

/-- A matrix on `Fin n → Fin 2` preserves spin weight if all entries connecting configurations
with distinct numbers of `1`-spins vanish. -/
def PreservesSpinWeight {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) : Prop :=
  ∀ s' s : Fin n → Fin 2, M s' s ≠ 0 → (finsetOfState s').card = (finsetOfState s).card

/-- Unfolds `PreservesSpinWeight`. -/
theorem preservesSpinWeight_def {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) :
    PreservesSpinWeight M = (∀ s' s : Fin n → Fin 2, M s' s ≠ 0 →
      (finsetOfState s').card = (finsetOfState s).card) := (rfl)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma finsetOfState_eq_filter {n : ℕ} (s : Fin n → Fin 2) :
    finsetOfState s = Finset.univ.filter fun j ↦ s j = 1 := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := congrFun (stateOfFinset_finsetOfState s) j; rw [stateOfFinset_apply] at h
  by_cases hm : j ∈ finsetOfState s <;> simp [hm] at h <;> simp [hm, ← h]

private lemma card_finsetOfState_eq_sum {n : ℕ} (s : Fin n → Fin 2) :
    (finsetOfState s).card = ∑ j : Fin n, (s j).val := by
  rw [finsetOfState_eq_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by rcases fin2_cases (s j) with h | h <;> simp [h]

private lemma embedAuxSite_fiveVertexR_weight {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    {α β : R} {a' a : Fin 2} {s' s : Fin n → Fin 2}
    (h : embedAuxSite n i (fiveVertexR α β) (a', s') (a, s) ≠ 0) :
    a'.val + (finsetOfState s').card = a.val + (finsetOfState s).card := by
  rw [embedAuxSite_apply] at h
  by_cases hrest : ∀ j : Fin n, j ≠ i → s' j = s j
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hrest hn)] at h
    have hw : a'.val + (s' i).val = a.val + (s i).val := by
      fin_cases a' <;> fin_cases a <;>
        rcases fin2_cases (s' i) with h1 | h1 <;> rcases fin2_cases (s i) with h2 | h2 <;>
        simp_all [fiveVertexR_apply]
    rw [card_finsetOfState_eq_sum, card_finsetOfState_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (hrest j (Finset.ne_of_mem_erase hj))]
    omega
  · simp [hrest] at h

private lemma list_prod_embedAuxSite_weight {R : Type*} [CommRing R] {n : ℕ}
    (l : List (Fin n)) (α β : Fin n → R) :
    ∀ {a' a : Fin 2} {s' s : Fin n → Fin 2},
      (l.map fun i ↦ embedAuxSite n i (fiveVertexR (α i) (β i))).prod (a', s') (a, s) ≠ 0 →
        a'.val + (finsetOfState s').card = a.val + (finsetOfState s).card := by
  induction l with
  | nil =>
    intro a' a s' s h
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq, ne_eq] at h
    split_ifs at h with h'
    · rcases h' with ⟨rfl, rfl⟩; rfl
    · exact absurd rfl h
  | cons i tail ih =>
    intro a' a s' s h
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type] at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨s'', -, hs''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    have h1 := embedAuxSite_fiveVertexR_weight i (left_ne_zero_of_mul hs'')
    have h2 := ih (right_ne_zero_of_mul hs'')
    omega

/-- `fiveVertexMonodromy` preserves total spin weight `a.val + (finsetOfState s).card`. -/
theorem fiveVertexMonodromy_weight {R : Type*} [CommRing R] {n : ℕ} (α β : Fin n → R)
    {a' a : Fin 2} {s' s : Fin n → Fin 2}
    (h : fiveVertexMonodromy n α β (a', s') (a, s) ≠ 0) :
    a'.val + (finsetOfState s').card = a.val + (finsetOfState s).card :=
  list_prod_embedAuxSite_weight (List.finRange n) α β h

/-- `kMonodromyMatrix` preserves total spin weight `a.val + (finsetOfState s).card`. -/
theorem kMonodromyMatrix_weight {K : Type*} [Field K] {n : ℕ} (x : K) (u : Fin n → K)
    {a' a : Fin 2} {s' s : Fin n → Fin 2}
    (h : kMonodromyMatrix n x u (a', s') (a, s) ≠ 0) :
    a'.val + (finsetOfState s').card = a.val + (finsetOfState s).card := by
  rw [kMonodromyMatrix_eq_fiveVertexMonodromy] at h; exact fiveVertexMonodromy_weight _ _ h

/-- `twistedTransferMatrix n z x u` preserves spin weight. -/
theorem twistedTransferMatrix_preservesSpinWeight {K : Type*} [Field K] (n : ℕ) (z x : K)
    (u : Fin n → K) : PreservesSpinWeight (twistedTransferMatrix n z x u) := by
  intro s' s hne; rw [twistedTransferMatrix_apply] at hne
  by_cases hA : kMonodromyMatrix n x u (0, s') (0, s) = 0
  · rw [hA, mul_zero, zero_add] at hne
    simpa only [Fin.val_one, Nat.add_left_cancel_iff] using kMonodromyMatrix_weight x u hne
  · simpa only [Fin.val_zero, zero_add] using kMonodromyMatrix_weight x u hA

/-- Off-weight entries of `twistedTransferMatrix` vanish. -/
theorem twistedTransferMatrix_eq_zero_of_weight_ne {K : Type*} [Field K] {n : ℕ} (z x : K)
    (u : Fin n → K) {s' s : Fin n → Fin 2}
    (hne : (finsetOfState s').card ≠ (finsetOfState s).card) :
    twistedTransferMatrix n z x u s' s = 0 :=
  not_not.mp fun h ↦ hne (twistedTransferMatrix_preservesSpinWeight n z x u s' s h)

/-- Restriction of a spin-space matrix on `Fin n → Fin 2` to the weight-`k` subspace indexed
by `BoxDiagram k (n - k)` via `subsetState`. -/
def restrictWeight {R : Type*} (k n : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) :
    Matrix (BoxDiagram k (n - k)) (BoxDiagram k (n - k)) R :=
  M.submatrix (subsetState hk) (subsetState hk)

/-- Unfolds `restrictWeight`. -/
theorem restrictWeight_def {R : Type*} (k n : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) :
    restrictWeight k n hk M = M.submatrix (subsetState hk) (subsetState hk) := (rfl)

/-- Entry formula for `restrictWeight`. -/
@[simp] theorem restrictWeight_apply {R : Type*} (k n : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) (η lam : BoxDiagram k (n - k)) :
    restrictWeight k n hk M η lam = M (subsetState hk η) (subsetState hk lam) := (rfl)

/-- Every `subsetState hk lam` has spin weight `k`. -/
@[simp] theorem card_finsetOfState_subsetState {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) :
    (finsetOfState (subsetState hk lam)).card = k := by
  rw [subsetState_def, finsetOfState_stateOfFinset, card_subsetFinset]

/-- `subsetState hk` is injective on `BoxDiagram k (n - k)`. -/
theorem subsetState_injective {k n : ℕ} (hk : k ≤ n) :
    Function.Injective (subsetState (k := k) (n := n) hk) := fun _ _ h ↦
  subsetFinset_injective hk (by
    simpa only [subsetState_def, finsetOfState_stateOfFinset] using congrArg finsetOfState h)

/-- Every spin configuration of weight `k` arises from a unique `BoxDiagram k (n - k)`. -/
theorem exists_subsetState_of_card_finsetOfState {k n : ℕ} (hk : k ≤ n)
    {s : Fin n → Fin 2} (hs : (finsetOfState s).card = k) :
    ∃ lam : BoxDiagram k (n - k), subsetState hk lam = s := by
  refine ⟨(boxDiagramEquivPowersetCard hk).symm ⟨finsetOfState s, Set.powersetCard.mem_iff.mpr hs⟩,
    ?_⟩
  rw [subsetState_def, subsetFinset_boxDiagramEquivPowersetCard_symm, stateOfFinset_finsetOfState]

/-- Restricting the identity matrix gives the identity matrix on `BoxDiagram k (n - k)`. -/
@[simp] theorem restrictWeight_one {R : Type*} [Zero R] [One R] (k n : ℕ) (hk : k ≤ n) :
    restrictWeight k n hk (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) = 1 := by
  ext η lam; simp only [restrictWeight_apply, Matrix.one_apply]
  by_cases h : η = lam
  · subst h; simp
  · simp [h, show subsetState hk η ≠ subsetState hk lam from
      fun h' ↦ h (subsetState_injective hk h')]

/-- `restrictWeight` commutes with entrywise matrix mapping. -/
theorem restrictWeight_map {R S : Type*} (k n : ℕ) (hk : k ≤ n) (f : R → S)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R) :
    restrictWeight k n hk (M.map f) = (restrictWeight k n hk M).map f := (rfl)

/-- When the left factor preserves spin weight, `restrictWeight` preserves matrix multiplication. -/
theorem restrictWeight_mul_of_preservesSpinWeight {R : Type*} [Semiring R] {k n : ℕ}
    (hk : k ≤ n) {M₁ M₂ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R} (hM₁ : PreservesSpinWeight M₁) :
    restrictWeight k n hk (M₁ * M₂) = restrictWeight k n hk M₁ * restrictWeight k n hk M₂ := by
  ext η lam; simp only [restrictWeight_apply, Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin 2))
      (fun s ↦ (finsetOfState s).card = k)]
  have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 2 ↦ ¬ (finsetOfState s).card = k),
      M₁ (subsetState hk η) s * M₂ s (subsetState hk lam) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      have hne : (finsetOfState (subsetState hk η)).card ≠ (finsetOfState s).card := by
        rw [card_finsetOfState_subsetState]; exact Ne.symm (Finset.mem_filter.mp hs).2
      rw [not_not.mp fun h0 ↦ hne (hM₁ _ _ h0), zero_mul]
  rw [hzero, add_zero]
  exact (Finset.sum_bij (fun μ _ ↦ subsetState hk μ)
    (fun μ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_finsetOfState_subsetState hk μ⟩)
    (fun _ _ _ _ h ↦ subsetState_injective hk h) (fun s hs ↦ by
      obtain ⟨μ, hμ⟩ := exists_subsetState_of_card_finsetOfState hk (Finset.mem_filter.mp hs).2
      exact ⟨μ, Finset.mem_univ μ, hμ⟩) (fun _ _ ↦ rfl)).symm

/-- Weight-`k` restriction respects products of `twistedTransferMatrix`. -/
theorem restrictWeight_twistedTransferMatrix_mul {K : Type*} [Field K] (k n : ℕ) (hk : k ≤ n)
    (z x y : K) (u : Fin n → K) :
    restrictWeight k n hk (twistedTransferMatrix n z x u * twistedTransferMatrix n z y u) =
      restrictWeight k n hk (twistedTransferMatrix n z x u) *
        restrictWeight k n hk (twistedTransferMatrix n z y u) :=
  restrictWeight_mul_of_preservesSpinWeight hk (twistedTransferMatrix_preservesSpinWeight n z x u)

/-- Weight-`k` restriction preserves commutativity `[T_k(x), T_k(y)] = 0` for `x, y ≠ 0`. -/
theorem restrictWeight_twistedTransferMatrix_comm {K : Type*} [Field K] (k n : ℕ) (hk : k ≤ n)
    (z x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (u : Fin n → K) :
    restrictWeight k n hk (twistedTransferMatrix n z x u) *
        restrictWeight k n hk (twistedTransferMatrix n z y u) =
      restrictWeight k n hk (twistedTransferMatrix n z y u) *
        restrictWeight k n hk (twistedTransferMatrix n z x u) := by
  rw [← restrictWeight_twistedTransferMatrix_mul, ← restrictWeight_twistedTransferMatrix_mul,
    twistedTransferMatrix_comm n z x y hx hy u]

/-! ### Polynomial representation, degree bound, and leading coefficients -/

private lemma map_embedAuxSite {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (n : ℕ) (i : Fin n)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    f.mapMatrix (embedAuxSite n i M) = embedAuxSite n i (f.mapMatrix M) := by
  ext p q; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, embedAuxSite_apply]
  split_ifs <;> simp

private lemma map_fiveVertexMonodromy {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (α β : Fin n → R) :
    f.mapMatrix (fiveVertexMonodromy n α β) = fiveVertexMonodromy n (f ∘ α) (f ∘ β) := by
  rw [fiveVertexMonodromy_def, fiveVertexMonodromy_def]
  induction List.finRange n with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    congr 1; rw [map_embedAuxSite]; congr 1; ext ⟨a', s'⟩ ⟨a, s⟩
    fin_cases a' <;> fin_cases s' <;> fin_cases a <;> fin_cases s <;> simp [fiveVertexR_apply]

/-- Polynomial-valued $n$-site XXZ monodromy matrix with inverse-weight coefficients `c`. -/
noncomputable def kMonodromyPoly {K : Type*} [CommRing K] (n : ℕ) (c : Fin n → K) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) K[X] :=
  fiveVertexMonodromy n (fun i ↦ Polynomial.C (c i) * Polynomial.X)
    (fun i ↦ 1 - Polynomial.C (c i) * Polynomial.X)

/-- Unfolds `kMonodromyPoly`. -/
theorem kMonodromyPoly_def {K : Type*} [CommRing K] (n : ℕ) (c : Fin n → K) :
    kMonodromyPoly n c = fiveVertexMonodromy n (fun i ↦ Polynomial.C (c i) * Polynomial.X)
      (fun i ↦ 1 - Polynomial.C (c i) * Polynomial.X) := (rfl)

/-- Polynomial-valued twisted transfer matrix $T(X) = z A(X) + D(X)$ in `K[X]`. -/
noncomputable def twistedTransferPoly {K : Type*} [Field K] (n : ℕ) (z : K) (u : ℕ → K) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) K[X] :=
  Matrix.of fun s' s ↦
    Polynomial.C z * kMonodromyPoly n (fun i ↦ (u i.val)⁻¹) (0, s') (0, s) +
      kMonodromyPoly n (fun i ↦ (u i.val)⁻¹) (1, s') (1, s)

/-- Entry formula for `twistedTransferPoly`. -/
@[simp] theorem twistedTransferPoly_apply {K : Type*} [Field K] (n : ℕ) (z : K) (u : ℕ → K)
    (s' s : Fin n → Fin 2) :
    twistedTransferPoly n z u s' s =
      Polynomial.C z * kMonodromyPoly n (fun i ↦ (u i.val)⁻¹) (0, s') (0, s) +
        kMonodromyPoly n (fun i ↦ (u i.val)⁻¹) (1, s') (1, s) := (rfl)

/-- `twistedTransferPoly` preserves spin weight. -/
theorem twistedTransferPoly_preservesSpinWeight {K : Type*} [Field K] (n : ℕ) (z : K) (u : ℕ → K) :
    PreservesSpinWeight (twistedTransferPoly n z u) := by
  intro s' s hne; rw [twistedTransferPoly_apply] at hne
  by_cases hA : kMonodromyPoly n (fun i ↦ (u i.val)⁻¹) (0, s') (0, s) = 0
  · rw [hA, mul_zero, zero_add] at hne
    simpa only [Fin.val_one, Nat.add_left_cancel_iff] using fiveVertexMonodromy_weight _ _ hne
  · simpa only [Fin.val_zero, zero_add] using fiveVertexMonodromy_weight _ _ hA

/-- Evaluating `twistedTransferPoly n z u` at `x : K` yields `twistedTransferMatrix`. -/
theorem twistedTransferPoly_eval {K : Type*} [Field K] (n : ℕ) (z x : K) (u : ℕ → K) :
    (twistedTransferPoly n z u).map (Polynomial.eval x) =
      twistedTransferMatrix n z x (fun j ↦ u j.val) := by
  have hev : (Polynomial.evalRingHom x).mapMatrix (kMonodromyPoly n (fun i ↦ (u i.val)⁻¹)) =
      kMonodromyMatrix n x (fun j ↦ u j.val) := by
    rw [kMonodromyPoly_def, map_fiveVertexMonodromy, kMonodromyMatrix_eq_fiveVertexMonodromy]
    congr 1 <;> funext i <;>
      simp only [Function.comp_def, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        div_eq_mul_inv] <;> ring
  ext s' s
  have h0 := congrFun (congrFun hev (0, s')) (0, s)
  have h1 := congrFun (congrFun hev (1, s')) (1, s)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h0 h1
  rw [Matrix.map_apply, twistedTransferPoly_apply, twistedTransferMatrix_apply,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, h0, h1]

/-- Evaluating the weight-`k` restriction of `twistedTransferPoly` at `x` yields the weight-`k`
restriction of `twistedTransferMatrix`. -/
theorem restrictWeight_twistedTransferPoly_eval {K : Type*} [Field K] (k n : ℕ) (hk : k ≤ n)
    (z x : K) (u : ℕ → K) :
    (restrictWeight k n hk (twistedTransferPoly n z u)).map (Polynomial.eval x) =
      restrictWeight k n hk (twistedTransferMatrix n z x (fun j ↦ u j.val)) := by
  rw [← restrictWeight_map, twistedTransferPoly_eval]

private lemma prod_embedAuxSite_succ_general {R : Type*} [CommRing R] {n : ℕ}
    (l : List (Fin n)) (M : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (b c : Fin 2) (s' s : Fin (n + 1) → Fin 2) :
    (l.map fun i ↦ embedAuxSite (n + 1) i.succ (M i)).prod (b, s') (c, s) =
      if s' 0 = s 0 then
        (l.map fun i ↦ embedAuxSite n i (M i)).prod (b, s' ∘ Fin.succ) (c, s ∘ Fin.succ)
      else 0 := by
  induction l generalizing b s' with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases h0 : s' 0 = s 0
    · simp [h0, show s' = s ↔ s' ∘ Fin.succ = s ∘ Fin.succ from
        ⟨fun h ↦ by rw [h], fun h ↦ funext (Fin.cases h0 (congrFun h))⟩]
    · simp [h0, show s' ≠ s from fun h ↦ h0 (congrFun h 0)]
  | cons i tail ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type,
      embedAuxSite_apply, ite_mul, zero_mul]
    by_cases h0 : s' 0 = s 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      refine Finset.sum_congr rfl fun b'' _ ↦ ?_
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)), Fintype.sum_prod_type]
      have hsplit : ∀ (x₀ : Fin 2) (x : Fin n → Fin 2),
          (∀ j : Fin (n + 1), j ≠ i.succ → s' j = Fin.cons (α := fun _ ↦ Fin 2) x₀ x j) ↔
            x₀ = s' 0 ∧ ∀ k : Fin n, k ≠ i → (s' ∘ Fin.succ) k = x k := fun x₀ x ↦
        ⟨fun h ↦ ⟨(h 0 (Fin.succ_ne_zero i).symm).symm,
          fun k hk ↦ h k.succ ((Fin.succ_injective n).ne hk)⟩,
          fun ⟨hx₀, hx⟩ ↦ Fin.cases (fun _ ↦ hx₀.symm)
            (fun k hk ↦ hx k (fun h ↦ hk (congrArg Fin.succ h)))⟩
      simp only [Fin.consEquiv_apply, hsplit, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Finset.sum_eq_single (s' 0)]
      · simp only [↓reduceIte, ih, Fin.cons_zero, h0, Function.comp_def, Fin.cons_succ]
      · intro x₀ _ hx₀; simp [hx₀]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      refine Finset.sum_eq_zero fun b'' _ ↦ Finset.sum_eq_zero fun s'' _ ↦ ?_
      split_ifs with h1 <;> [rw [ih]; simp]
      split_ifs with h2 <;> [exact absurd ((h1 0 (Fin.succ_ne_zero i).symm).trans h2) h0; simp]

private lemma fiveVertexMonodromy_succ {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin (n + 1) → R) (a' a : Fin 2) (s' s : Fin (n + 1) → Fin 2) :
    fiveVertexMonodromy (n + 1) α β (a', s') (a, s) =
      ∑ b : Fin 2, fiveVertexR (α 0) (β 0) (a', s' 0) (b, s 0) *
        fiveVertexMonodromy n (α ∘ Fin.succ) (β ∘ Fin.succ)
          (b, s' ∘ Fin.succ) (a, s ∘ Fin.succ) := by
  simp only [fiveVertexMonodromy_def, List.finRange_succ, List.map_cons, List.map_map,
    Function.comp_def, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [prod_embedAuxSite_succ_general]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero]
  have hrest : ∀ x : Fin n → Fin 2,
      (∀ j : Fin (n + 1), j ≠ 0 → s' j = Fin.cons (α := fun _ ↦ Fin 2) (s 0) x j) ↔
        s' ∘ Fin.succ = x :=
    fun x ↦ ⟨fun h ↦ funext fun k ↦ h k.succ (Fin.succ_ne_zero k),
      fun h j hj ↦ Fin.cases (fun h0 ↦ absurd rfl h0) (fun k _ ↦ congrFun h k) j hj⟩
  rw [Finset.sum_eq_single (s 0)]
  · simp only [↓reduceIte, embedAuxSite_apply, hrest, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, Function.comp_def]; rfl
  · intro x₀ _ hx₀; simp [hx₀]
  · intro h; exact absurd (Finset.mem_univ _) h

private def zeroCount {n : ℕ} (s : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun j ↦ s j = 0).card

private lemma zeroCount_eq_sub {n : ℕ} (s : Fin n → Fin 2) :
    zeroCount s = n - (finsetOfState s).card := by
  have h : (finsetOfState s).card + zeroCount s = n := by
    rw [finsetOfState_eq_filter, zeroCount, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    trans ∑ _ : Fin n, 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rcases fin2_cases (s j) with h | h <;> simp [h]
    · simp
  omega

private lemma zeroCount_succ {n : ℕ} (s : Fin (n + 1) → Fin 2) :
    zeroCount s = (if s 0 = 0 then 1 else 0) + zeroCount (s ∘ Fin.succ) := by
  rw [zeroCount, zeroCount, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; rfl

private lemma fiveVertexR_poly_natDegree_le_zero {K : Type*} [CommRing K] (c : K)
    (a' s' b : Fin 2) :
    (fiveVertexR (Polynomial.C c * Polynomial.X) (1 - Polynomial.C c * Polynomial.X)
      (a', s') (b, 1)).natDegree ≤ 0 := by
  rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;> simp [fiveVertexR_apply]

private lemma fiveVertexR_poly_natDegree_le_one {K : Type*} [CommRing K] (c : K)
    (a' s' b : Fin 2) :
    (fiveVertexR (Polynomial.C c * Polynomial.X) (1 - Polynomial.C c * Polynomial.X)
      (a', s') (b, 0)).natDegree ≤ 1 := by
  have hX : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have h1 : (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp only [Polynomial.natDegree_one, Nat.zero_le]) hX)
  rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;> simp [fiveVertexR_apply, h1, hX]

private lemma kMonodromyPoly_succ {K : Type*} [CommRing K] {n : ℕ} (c : Fin (n + 1) → K)
    (a' a : Fin 2) (s' s : Fin (n + 1) → Fin 2) :
    kMonodromyPoly (n + 1) c (a', s') (a, s) =
      ∑ b : Fin 2, fiveVertexR (Polynomial.C (c 0) * Polynomial.X)
          (1 - Polynomial.C (c 0) * Polynomial.X) (a', s' 0) (b, s 0) *
        kMonodromyPoly n (c ∘ Fin.succ) (b, s' ∘ Fin.succ) (a, s ∘ Fin.succ) := by
  simp only [kMonodromyPoly_def, fiveVertexMonodromy_succ]; rfl

private lemma natDegree_kMonodromyPoly_le {K : Type*} [CommRing K] (n : ℕ) (c : Fin n → K)
    (a' a : Fin 2) (s' s : Fin n → Fin 2) :
    (kMonodromyPoly n c (a', s') (a, s)).natDegree ≤ zeroCount s := by
  induction n generalizing a' a with
  | zero =>
    rw [kMonodromyPoly_def, fiveVertexMonodromy_def, List.finRange_zero, List.map_nil,
      List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
  | succ n ih =>
    rw [kMonodromyPoly_succ, Fin.sum_univ_two, zeroCount_succ]
    rcases fin2_cases (s 0) with hs0 | hs1
    · simp only [hs0, ↓reduceIte]
      exact (Polynomial.natDegree_add_le_of_le
        (Polynomial.natDegree_mul_le_of_le (fiveVertexR_poly_natDegree_le_one (c 0) a' (s' 0) 0)
          (ih (c ∘ Fin.succ) 0 a (s' ∘ Fin.succ) (s ∘ Fin.succ)))
        (Polynomial.natDegree_mul_le_of_le (fiveVertexR_poly_natDegree_le_one (c 0) a' (s' 0) 1)
          (ih (c ∘ Fin.succ) 1 a (s' ∘ Fin.succ) (s ∘ Fin.succ)))).trans_eq (max_self _)
    · simp only [hs1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add]
      simpa only [zero_add, max_self] using Polynomial.natDegree_add_le_of_le
        (Polynomial.natDegree_mul_le_of_le (fiveVertexR_poly_natDegree_le_zero (c 0) a' (s' 0) 0)
          (ih (c ∘ Fin.succ) 0 a (s' ∘ Fin.succ) (s ∘ Fin.succ)))
        (Polynomial.natDegree_mul_le_of_le (fiveVertexR_poly_natDegree_le_zero (c 0) a' (s' 0) 1)
          (ih (c ∘ Fin.succ) 1 a (s' ∘ Fin.succ) (s ∘ Fin.succ)))

private def leadWeight :
    ∀ (n : ℕ), Fin 2 → (Fin n → Fin 2) → Fin 2 → (Fin n → Fin 2) → ℤ
  | 0, a', _, a, _ => if a' = a then 1 else 0
  | n + 1, a', s', a, s =>
    if s 0 = 1 then if a' = 1 then leadWeight n (s' 0) (s' ∘ Fin.succ) a (s ∘ Fin.succ) else 0
    else if a' = 0 ∧ s' 0 = 1 then -leadWeight n 1 (s' ∘ Fin.succ) a (s ∘ Fin.succ)
    else if a' = 1 ∧ s' 0 = 0 then leadWeight n 1 (s' ∘ Fin.succ) a (s ∘ Fin.succ)
    else 0

private lemma coeff_kMonodromyPoly {K : Type*} [CommRing K] (n : ℕ) (c : Fin n → K)
    (a' a : Fin 2) (s' s : Fin n → Fin 2) :
    (kMonodromyPoly n c (a', s') (a, s)).coeff (zeroCount s) =
      (-1 : K) ^ zeroCount s * (∏ j ∈ Finset.univ.filter (fun j ↦ s j = 0), c j) *
        (leadWeight n a' s' a s : K) := by
  induction n generalizing a' a with
  | zero =>
    rw [kMonodromyPoly_def, fiveVertexMonodromy_def, List.finRange_zero, List.map_nil,
      List.prod_nil, Matrix.one_apply, zeroCount]
    have hs : s' = s := funext fun i ↦ Fin.elim0 i
    have hemp : (Finset.univ.filter (fun j : Fin 0 ↦ s j = 0)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.elim0 j
    simp only [Prod.mk.injEq, hs, and_true, leadWeight, hemp, Finset.card_empty, pow_zero,
      Finset.prod_empty]; split_ifs <;> simp
  | succ n ih =>
    have hprod_succ : (∏ j ∈ Finset.univ.filter (fun j ↦ s j = 0), c j) =
        (if s 0 = 0 then c 0 else 1) *
          ∏ j ∈ Finset.univ.filter (fun j ↦ (s ∘ Fin.succ) j = 0), c j.succ := by
      rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]; rfl
    rw [kMonodromyPoly_succ, Fin.sum_univ_two, Polynomial.coeff_add, zeroCount_succ, hprod_succ]
    rcases fin2_cases (s 0) with hs0 | hs1
    · simp only [hs0, ↓reduceIte]
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (fiveVertexR_poly_natDegree_le_one _ _ _ _)
          (natDegree_kMonodromyPoly_le n _ 0 a _ _),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (fiveVertexR_poly_natDegree_le_one _ _ _ _)
          (natDegree_kMonodromyPoly_le n _ 1 a _ _)]
      have hR0 : (fiveVertexR (Polynomial.C (c 0) * Polynomial.X)
          (1 - Polynomial.C (c 0) * Polynomial.X) (a', s' 0) (0, 0)).coeff 1 = 0 := by
        rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases (s' 0) with h | h <;>
          simp [h, fiveVertexR_apply, Polynomial.coeff_one]
      have hR1 : (fiveVertexR (Polynomial.C (c 0) * Polynomial.X)
          (1 - Polynomial.C (c 0) * Polynomial.X) (a', s' 0) (1, 0)).coeff 1 =
          if a' = 0 ∧ s' 0 = 1 then c 0 else if a' = 1 ∧ s' 0 = 0 then -c 0 else 0 := by
        rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases (s' 0) with h | h <;>
          simp [h, fiveVertexR_apply, Polynomial.coeff_one]
      rw [hR0, zero_mul, zero_add, hR1, ih _ 1 a, leadWeight]
      simp only [hs0, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, pow_add, pow_one]
      split_ifs <;> simp <;> ring
    · simp only [hs1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add, one_mul]
      rw [← Nat.zero_add (zeroCount (s ∘ Fin.succ)),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (fiveVertexR_poly_natDegree_le_zero _ _ _ _)
          (natDegree_kMonodromyPoly_le n _ 0 a _ _),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (fiveVertexR_poly_natDegree_le_zero _ _ _ _)
          (natDegree_kMonodromyPoly_le n _ 1 a _ _)]
      simp only [Nat.zero_add, ih _ 0 a, ih _ 1 a, leadWeight, hs1, ↓reduceIte]
      rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases (s' 0) with h | h <;>
        simp [h, fiveVertexR_apply]

/-! ### Closed-form leading weight and identification with `boxRookStrips` -/

private def auxOut {n : ℕ} (s s' : Fin n → Fin 2) (i : Fin n) : Fin 2 :=
  if s i = 1 ∨ s' i = 0 then 1 else 0

private def auxEnter {n : ℕ} (s s' : Fin n → Fin 2) (a : Fin 2) (i : Fin n) : Fin 2 :=
  if h : i.val + 1 < n then auxOut s s' ⟨i.val + 1, h⟩ else a

private def leadWeightClosed (n : ℕ) (a' : Fin 2) (s' : Fin n → Fin 2)
    (a : Fin 2) (s : Fin n → Fin 2) : ℤ :=
  if (a' = if h : 0 < n then auxOut s s' ⟨0, h⟩ else a) ∧
      ∀ i : Fin n, if s i = 1 then s' i = auxEnter s s' a i
        else auxEnter s s' a i = 1 then
    (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n ↦ s i = 0 ∧ s' i = 1).card
  else 0

private lemma auxEnter_succ {n : ℕ} (s s' : Fin (n + 1) → Fin 2) (a : Fin 2) (i : Fin n) :
    auxEnter s s' a i.succ = auxEnter (s ∘ Fin.succ) (s' ∘ Fin.succ) a i := by
  simp only [auxEnter, Fin.val_succ, Nat.add_lt_add_iff_right]
  split_ifs with h <;> rfl

private lemma leadWeight_eq_closed (n : ℕ) (a' : Fin 2) (s' : Fin n → Fin 2)
    (a : Fin 2) (s : Fin n → Fin 2) :
    leadWeight n a' s' a s = leadWeightClosed n a' s' a s := by
  induction n generalizing a' with
  | zero => simp [leadWeight, leadWeightClosed]
  | succ n ih =>
    rw [leadWeight, ih, ih]
    set E : Fin 2 := if h : 0 < n then auxOut (s ∘ Fin.succ) (s' ∘ Fin.succ) ⟨0, h⟩ else a
    set T : Prop := ∀ i : Fin n,
      if (s ∘ Fin.succ) i = 1 then (s' ∘ Fin.succ) i = auxEnter (s ∘ Fin.succ) (s' ∘ Fin.succ) a i
      else auxEnter (s ∘ Fin.succ) (s' ∘ Fin.succ) a i = 1
    set K₀ : ℕ :=
      (Finset.univ.filter fun i : Fin n ↦ (s ∘ Fin.succ) i = 0 ∧ (s' ∘ Fin.succ) i = 1).card
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ s i = 0 ∧ s' i = 1).card =
        (if s 0 = 0 ∧ s' 0 = 1 then 1 else 0) + K₀ := by
      rw [Finset.card_filter, Fin.sum_univ_succ]; dsimp only [K₀]; rw [Finset.card_filter]; rfl
    have henter0 : auxEnter s s' a 0 = E := by
      simp only [auxEnter, Fin.val_zero, zero_add, E]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    have hcond : ((a' = if h : 0 < n + 1 then auxOut s s' ⟨0, h⟩ else a) ∧
          ∀ i : Fin (n + 1), if s i = 1 then s' i = auxEnter s s' a i else auxEnter s s' a i = 1) ↔
        ((a' = auxOut s s' 0) ∧ (if s 0 = 1 then s' 0 = E else E = 1) ∧ T) := by
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Fin.forall_fin_succ, Fin.zero_eta, henter0,
        auxEnter_succ, T]; rfl
    have hrhs : leadWeightClosed (n + 1) a' s' a s =
        if (a' = auxOut s s' 0) ∧ (if s 0 = 1 then s' 0 = E else E = 1) ∧ T then
          (-1 : ℤ) ^ ((if s 0 = 0 ∧ s' 0 = 1 then 1 else 0) + K₀) else 0 := by
      rw [leadWeightClosed, hcard]; simp only [hcond]
    have hlhs1 : leadWeightClosed n 1 (s' ∘ Fin.succ) a (s ∘ Fin.succ) =
        if (E = 1 ∧ T) then (-1 : ℤ) ^ K₀ else 0 := by
      rw [leadWeightClosed]; simp only [E, T, K₀, eq_comm]
    rw [hrhs, hlhs1, show leadWeightClosed n (s' 0) (s' ∘ Fin.succ) a (s ∘ Fin.succ) =
      if (s' 0 = E ∧ T) then (-1 : ℤ) ^ K₀ else 0 from rfl]
    rcases fin2_cases (s 0) with hs0 | hs0
    · simp only [hs0, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, true_and]
      rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases (s' 0) with hsp0 | hsp0 <;>
        simp only [auxOut, hs0, hsp0, show (0 : Fin 2) ≠ 1 by decide,
          show (1 : Fin 2) ≠ 0 by decide, false_or, and_self, and_false, and_true,
          ↓reduceIte, zero_add, pow_add, pow_one] <;>
        first | (simp; done) | by_cases h : E = 1 ∧ T <;> simp [h]
    · simp only [hs0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, auxOut, true_or,
        false_and, zero_add]
      rcases fin2_cases a' with rfl | rfl
      · simp
      · by_cases h : s' 0 = E ∧ T <;> simp [h]

private lemma isRookStrip_iff_subsetEmb {k n : ℕ} (hk : k ≤ n) (η lam : BoxDiagram k (n - k)) :
    IsRookStrip η.1 lam.1 ↔
      (∀ m : Fin k, (subsetEmb hk lam m : ℕ) ≤ (subsetEmb hk η m : ℕ) ∧
        (subsetEmb hk η m : ℕ) ≤ (subsetEmb hk lam m : ℕ) + 1) ∧
      (∀ m : Fin k, (hm : m.val + 1 < k) →
        (subsetEmb hk η m : ℕ) < (subsetEmb hk lam ⟨m.val + 1, hm⟩ : ℕ)) := by
  rw [isRookStrip_iff]
  refine ⟨fun h ↦ ⟨fun m ↦ by
      rw [coe_subsetEmb_apply, coe_subsetEmb_apply]; have := h (k - 1 - m.val); omega,
    fun m hm ↦ by
      rw [coe_subsetEmb_apply, coe_subsetEmb_apply]; have h3 := (h (k - 1 - (m.val + 1))).2.2
      rw [show k - 1 - (m.val + 1) + 1 = k - 1 - m.val by omega] at h3; dsimp only; omega⟩, ?_⟩
  rintro ⟨h1, h2⟩ i; by_cases hik : i < k
  · have hm := h1 ⟨k - 1 - i, by omega⟩
    rw [coe_subsetEmb_apply, coe_subsetEmb_apply, show k - 1 - (k - 1 - i) = i by omega] at hm
    refine ⟨by omega, by omega, ?_⟩
    by_cases hi1 : i + 1 < k
    · have hm' := h2 ⟨k - 1 - (i + 1), by omega⟩ (by dsimp only; omega)
      rw [coe_subsetEmb_apply, coe_subsetEmb_apply,
        show k - 1 - (k - 1 - (i + 1)) = i + 1 by omega,
        show k - 1 - (k - 1 - (i + 1) + 1) = i by omega] at hm'
      dsimp only at hm'; omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (η.colLen_zero_le.trans (by omega))]
      exact Nat.zero_le _
  · have hle : k ≤ i := Nat.not_lt.mp hik
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans hle),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (η.colLen_zero_le.trans hle),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (η.colLen_zero_le.trans (by omega))]
    exact ⟨le_rfl, Nat.zero_le 1, le_rfl⟩

private lemma card_sdiff_subsetFinset_of_isRookStrip {k n : ℕ} (hk : k ≤ n)
    {η lam : BoxDiagram k (n - k)} (hrook : IsRookStrip η.1 lam.1) :
    (subsetFinset hk η \ subsetFinset hk lam).card = η.1.card - lam.1.card := by
  have ⟨h1, h2⟩ := (isRookStrip_iff_subsetEmb hk η lam).mp hrook
  have hsum_diff : ∑ m : Fin k, ((subsetEmb hk η m : ℕ) - (subsetEmb hk lam m : ℕ)) =
      (Finset.univ.filter fun m : Fin k ↦ subsetEmb hk η m ∉ subsetFinset hk lam).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hstep := h1 m
    by_cases hmem : subsetEmb hk η m ∈ subsetFinset hk lam
    · have heq : subsetEmb hk η m = subsetEmb hk lam m := by
        obtain ⟨m', hm'⟩ := (mem_subsetFinset_iff hk).mp hmem; by_contra hne
        have hm_ne : m ≠ m' := fun h1' ↦ hne (by rw [← hm', h1'])
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have hlt_val : m.val < m'.val := hlt; have hlt2 := h2 m (by omega)
          have hle2 : (subsetEmb hk lam ⟨m.val + 1, by omega⟩ : ℕ) ≤ (subsetEmb hk lam m' : ℕ) :=
            (subsetEmb hk lam).monotone (Fin.le_def.mpr (by dsimp only; omega))
          have hm_val := congrArg Fin.val hm'; omega
        · have hlt' : (subsetEmb hk lam m' : ℕ) < (subsetEmb hk lam m : ℕ) :=
            Fin.lt_def.mp ((subsetEmb hk lam).strictMono hgt)
          have hm_val := congrArg Fin.val hm'; omega
      simp [heq]
    · have hval_ne := Fin.val_ne_of_ne fun h : subsetEmb hk η m = subsetEmb hk lam m ↦
        hmem (by rw [h]; exact (mem_subsetFinset_iff hk).mpr ⟨m, rfl⟩)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]; omega
  have hcard_map :
      (Finset.univ.filter fun m : Fin k ↦ subsetEmb hk η m ∉ subsetFinset hk lam).card =
      (subsetFinset hk η \ subsetFinset hk lam).card :=
    Finset.card_bij (fun m _ ↦ subsetEmb hk η m)
      (fun m hm ↦ Finset.mem_sdiff.mpr ⟨(mem_subsetFinset_iff hk).mpr ⟨m, rfl⟩,
        (Finset.mem_filter.mp hm).2⟩) (fun _ _ _ _ h ↦ (subsetEmb hk η).injective h)
      (fun x hx ↦ by
        obtain ⟨m, hm⟩ := (mem_subsetFinset_iff hk).mp (Finset.mem_sdiff.mp hx).1
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [hm] using (Finset.mem_sdiff.mp hx).2⟩, hm⟩)
  have hcard_sub : ∑ m : Fin k, ((subsetEmb hk η m : ℕ) - (subsetEmb hk lam m : ℕ)) =
      η.1.card - lam.1.card := by
    have hterm : ∀ m : Fin k, ((subsetEmb hk η m : ℕ) - (subsetEmb hk lam m : ℕ)) =
        η.1.rowLen (k - 1 - m.val) - lam.1.rowLen (k - 1 - m.val) := fun m ↦ by
      rw [coe_subsetEmb_apply, coe_subsetEmb_apply]; omega
    have hrev : (∑ m : Fin k, (η.1.rowLen (k - 1 - m.val) - lam.1.rowLen (k - 1 - m.val))) =
        ∑ m : Fin k, (η.1.rowLen m.val - lam.1.rowLen m.val) :=
      Fintype.sum_equiv (Equiv.ofBijective (fun m : Fin k ↦ (⟨k - 1 - m.val, by omega⟩ : Fin k))
        ⟨fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
         fun b ↦ ⟨⟨k - 1 - b.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩) _ _ fun _ ↦ rfl
    simp_rw [hterm]; rw [hrev, YoungDiagram.card_eq_sum_range_rowLen η.1 η.colLen_zero_le,
      YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ η.1.rowLen i) k,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ lam.1.rowLen i) k]
    have hsum_add : (∑ m : Fin k, (η.1.rowLen m.val - lam.1.rowLen m.val)) +
        (∑ m : Fin k, lam.1.rowLen m.val) = ∑ m : Fin k, η.1.rowLen m.val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by have := (isRookStrip_iff.mp hrook m.val).1; omega
    omega
  rw [← hcard_map, ← hsum_diff, hcard_sub]

private lemma leadWeightClosed_one_subsetState {k n : ℕ} (hk : k ≤ n)
    (lam η : BoxDiagram k (n - k)) :
    leadWeightClosed n 1 (subsetState hk η) 1 (subsetState hk lam) =
      if η ∈ boxRookStrips k (n - k) lam then (-1 : ℤ) ^ (η.1.card - lam.1.card) else 0 := by
  set s := subsetState hk lam; set sp := subsetState hk η
  set R := subsetFinset hk lam; set R' := subsetFinset hk η
  have hs_iff : ∀ j : Fin n, s j = 1 ↔ j ∈ R := fun j ↦ by simp [s, R]
  have hsp_iff : ∀ j : Fin n, sp j = 1 ↔ j ∈ R' := fun j ↦ by simp [sp, R']
  have haux_one : ∀ j : Fin n, auxOut s sp j = 1 ↔ (j ∉ R → j ∉ R') := fun j ↦ by
    simp only [auxOut, hs_iff]; by_cases h1 : j ∈ R <;> by_cases h2 : j ∈ R' <;>
      simp [h1, h2, show sp j = 0 ↔ j ∉ R' by simp [sp, R']]
  have haux_zero : ∀ j : Fin n, auxOut s sp j = 0 ↔ j ∉ R ∧ j ∈ R' := fun j ↦ by
    simp only [auxOut, hs_iff]; by_cases h1 : j ∈ R <;> by_cases h2 : j ∈ R' <;>
      simp [h1, h2, show sp j = 0 ↔ j ∉ R' by simp [sp, R']]
  have hcond_iff : ((1 = if h : 0 < n then auxOut s sp ⟨0, h⟩ else 1) ∧
        ∀ i : Fin n, if s i = 1 then sp i = auxEnter s sp 1 i else auxEnter s sp 1 i = 1) ↔
      η ∈ boxRookStrips k (n - k) lam := by
    rw [mem_boxRookStrips_iff, isRookStrip_iff_subsetEmb hk]; constructor
    · rintro ⟨_, hi⟩
      have hi1 : ∀ m : Fin k, subsetEmb hk lam m ∉ R' →
          ∃ h : (subsetEmb hk lam m : ℕ) + 1 < n,
            ⟨(subsetEmb hk lam m : ℕ) + 1, h⟩ ∉ R ∧
            ⟨(subsetEmb hk lam m : ℕ) + 1, h⟩ ∈ R' := fun m hm ↦ by
        let i := subsetEmb hk lam m; have hi_not : i ∉ R' := hm; have hstep := hi i
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hs_iff i).mpr
          ((mem_subsetFinset_iff hk).mpr ⟨m, rfl⟩)) h),
          show sp i = 0 by simp [sp, R', hi_not]] at hstep
        by_cases hlt : i.val + 1 < n
        · simp only [auxEnter, hlt, ↓reduceDIte] at hstep; exact ⟨hlt, (haux_zero _).mp hstep.symm⟩
        · simp [auxEnter, hlt] at hstep
      let fVal : Fin k → ℕ := fun m ↦
        if subsetEmb hk lam m ∈ R' then (subsetEmb hk lam m : ℕ) else (subsetEmb hk lam m : ℕ) + 1
      let f : Fin k → Fin n := fun m ↦ ⟨fVal m, by
        dsimp only [fVal]; split_ifs with hmem
        exacts [(subsetEmb hk lam m).isLt, (hi1 m hmem).choose]⟩
      have hfMem : ∀ m : Fin k, f m ∈ R' := fun m ↦ by
        dsimp only [f, fVal]; split_ifs with hmem; exacts [hmem, (hi1 m hmem).choose_spec.2]
      have hfMono : StrictMono f := fun m₁ m₂ hm ↦ by
        rw [Fin.lt_def]; have hlt := (subsetEmb hk lam).strictMono hm
        dsimp only [f, fVal]; split_ifs with h1 h2 h2 <;> try omega
        by_contra hle; have hle' : (subsetEmb hk lam m₂ : ℕ) ≤ (subsetEmb hk lam m₁ : ℕ) + 1 := by
          omega
        exact (hi1 m₁ h1).choose_spec.1 ((Fin.ext (by dsimp only; omega) :
          ⟨(subsetEmb hk lam m₁ : ℕ) + 1, (hi1 m₁ h1).choose⟩ = subsetEmb hk lam m₂) ▸
            (mem_subsetFinset_iff hk).mpr ⟨m₂, rfl⟩)
      have hf_eq : OrderEmbedding.ofStrictMono f hfMono = subsetEmb hk η :=
        (Finset.orderEmbOfFin_unique' (card_subsetFinset hk η)
          (f := OrderEmbedding.ofStrictMono f hfMono) hfMem).trans
          (Finset.orderEmbOfFin_unique' (card_subsetFinset hk η)
            (f := subsetEmb hk η) (fun m ↦ (mem_subsetFinset_iff hk).mpr ⟨m, rfl⟩)).symm
      have hcoord : ∀ m : Fin k, (subsetEmb hk η m : ℕ) = fVal m := fun m ↦
        congrArg Fin.val (congrFun (congrArg DFunLike.coe hf_eq.symm) m)
      refine ⟨fun m ↦ by rw [hcoord m]; dsimp only [fVal]; split_ifs <;> omega, fun m hm ↦ ?_⟩
      rw [hcoord m]; dsimp only [fVal]; split_ifs with hmem
      · exact (subsetEmb hk lam).strictMono (Fin.lt_def.mpr (by dsimp only; omega))
      · have hlt_m := (subsetEmb hk lam).strictMono (a := m) (b := ⟨m.val + 1, hm⟩)
          (Fin.lt_def.mpr (Nat.lt_succ_self m.val))
        have hne : (⟨(subsetEmb hk lam m : ℕ) + 1, (hi1 m hmem).choose⟩ : Fin n) ≠
            subsetEmb hk lam ⟨m.val + 1, hm⟩ := fun heq ↦
          (hi1 m hmem).choose_spec.1 (heq ▸ (mem_subsetFinset_iff hk).mpr ⟨⟨m.val + 1, hm⟩, rfl⟩)
        have hne' := Fin.val_ne_of_ne hne; dsimp only at hne'; omega
    · rintro ⟨h1, h2⟩
      have hbwd : ∀ j : Fin n, j ∈ R' → j ∉ R → ∃ h : 0 < j.val,
          ⟨j.val - 1, by omega⟩ ∈ R ∧ ⟨j.val - 1, by omega⟩ ∉ R' := fun j hjR' hjR ↦ by
        obtain ⟨m, hm⟩ := (mem_subsetFinset_iff hk).mp hjR'; have hstep := h1 m
        have hne : subsetEmb hk lam m ≠ j :=
          fun h ↦ hjR (h ▸ (mem_subsetFinset_iff hk).mpr ⟨m, rfl⟩)
        have hval : (subsetEmb hk lam m : ℕ) + 1 = j.val := by
          have := congrArg Fin.val hm; have := Fin.val_ne_of_ne hne; omega
        refine ⟨by omega, (mem_subsetFinset_iff hk).mpr ⟨m, Fin.ext (by dsimp; omega)⟩,
          fun hmem ↦ ?_⟩
        obtain ⟨m', hm'⟩ := (mem_subsetFinset_iff hk).mp hmem
        have hm'_lt : m' < m := (subsetEmb hk η).strictMono.lt_iff_lt.mp
          (Fin.lt_def.mpr (by rw [hm', hm]; dsimp only; omega))
        have hlt2 := h2 m' (by omega)
        have hle2 : (subsetEmb hk lam ⟨m'.val + 1, by omega⟩ : ℕ) ≤ (subsetEmb hk lam m : ℕ) :=
          (subsetEmb hk lam).monotone (Fin.le_def.mpr (by dsimp only; omega))
        have hval1 := congrArg Fin.val hm'; dsimp only at hval1; omega
      refine ⟨?_, fun i ↦ ?_⟩
      · by_cases hpos : 0 < n
        · simp only [hpos, ↓reduceDIte]; symm; rw [haux_one]; intro h0R h0R'
          obtain ⟨h, -⟩ := hbwd ⟨0, hpos⟩ h0R' h0R; dsimp only at h; omega
        · simp [hpos]
      · by_cases hiR : i ∈ R
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hs_iff i).mpr hiR) h)]
          obtain ⟨m, hm⟩ := (mem_subsetFinset_iff hk).mp hiR; have hstep := h1 m
          by_cases hiR' : i ∈ R'
          · rw [(hsp_iff i).mpr hiR']; by_cases hlt : i.val + 1 < n
            · simp only [auxEnter, hlt, ↓reduceDIte]; symm; rw [haux_one]; intro hnotR hmem'
              obtain ⟨_, _, hnot'⟩ := hbwd ⟨i.val + 1, hlt⟩ hmem' hnotR
              exact hnot' (by simpa [show (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i by ext; simp]
                using hiR')
            · simp [auxEnter, hlt]
          · rw [show sp i = 0 by simp [sp, R', hiR']]
            have hne : subsetEmb hk η m ≠ i :=
              fun h ↦ hiR' (h ▸ (mem_subsetFinset_iff hk).mpr ⟨m, rfl⟩)
            have hval : (subsetEmb hk η m : ℕ) = i.val + 1 := by
              have := congrArg Fin.val hm; have := Fin.val_ne_of_ne hne; omega
            have hlt : i.val + 1 < n := hval ▸ (subsetEmb hk η m).isLt
            simp only [auxEnter, hlt, ↓reduceDIte]; symm; rw [haux_zero]
            refine ⟨fun hmem ↦ ?_, (mem_subsetFinset_iff hk).mpr ⟨m, Fin.ext hval⟩⟩
            obtain ⟨m', hm'⟩ := (mem_subsetFinset_iff hk).mp hmem
            have hm_lt : m < m' := (subsetEmb hk lam).strictMono.lt_iff_lt.mp
              (Fin.lt_def.mpr (by rw [hm, hm']; dsimp only; omega))
            have hlt2 := h2 m (by omega)
            have hle2 : (subsetEmb hk lam ⟨m.val + 1, by omega⟩ : ℕ) ≤ (subsetEmb hk lam m' : ℕ) :=
              (subsetEmb hk lam).monotone (Fin.le_def.mpr (by dsimp only; omega))
            have hval1 := congrArg Fin.val hm'; dsimp only at hval1; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hs_iff i).mp h) hiR)]
          by_cases hlt : i.val + 1 < n
          · simp only [auxEnter, hlt, ↓reduceDIte]; rw [haux_one]; intro hnotR hmem'
            obtain ⟨_, hpR, _⟩ := hbwd ⟨i.val + 1, hlt⟩ hmem' hnotR
            exact hiR (by simpa [show (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i by ext; simp]
              using hpR)
          · simp [auxEnter, hlt]
  by_cases hcond : (1 = if h : 0 < n then auxOut s sp ⟨0, h⟩ else 1) ∧
      ∀ i : Fin n, if s i = 1 then sp i = auxEnter s sp 1 i else auxEnter s sp 1 i = 1
  · have hrook := hcond_iff.mp hcond
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ s i = 0 ∧ sp i = 1) = R' \ R := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        show s i = 0 ↔ i ∉ R by simp [s, R], hsp_iff, and_comm]
    rw [leadWeightClosed, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hrook h), hfilt,
      card_sdiff_subsetFinset_of_isRookStrip hk (mem_boxRookStrips_iff.mp hrook)]
  · rw [leadWeightClosed, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hcond_iff.mpr h) hcond)]

private lemma leadWeightClosed_zero_eq_neg_one {n : ℕ} (hn : 2 ≤ n)
    (s s' sp' : Fin n → Fin 2)
    (hs0 : s ⟨0, by omega⟩ = 0) (hs_last : s ⟨n - 1, by omega⟩ = 1)
    (hsp0 : s' ⟨0, by omega⟩ = 1) (hsp_last : s' ⟨n - 1, by omega⟩ = 0)
    (hsp'0 : sp' ⟨0, by omega⟩ = 0) (hsp'_last : sp' ⟨n - 1, by omega⟩ = 1)
    (hmid : ∀ i : Fin n, 0 < i.val → i.val < n - 1 → sp' i = s' i) :
    leadWeightClosed n 0 s' 0 s = -leadWeightClosed n 1 sp' 1 s := by
  have henter_eq : ∀ i : Fin n, i.val < n - 1 → auxEnter s s' 0 i = auxEnter s sp' 1 i :=
    fun i hi ↦ by
      have hlt : i.val + 1 < n := by omega
      simp only [auxEnter, hlt, ↓reduceDIte, auxOut]
      by_cases hlast : i.val + 1 = n - 1
      · rw [show (⟨i.val + 1, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext hlast, hs_last]; simp
      · simp [hmid ⟨i.val + 1, hlt⟩ (by dsimp only; omega) (by dsimp only; omega)]
  have hcond_iff : ((0 = if h : 0 < n then auxOut s s' ⟨0, h⟩ else 0) ∧
        ∀ i : Fin n, if s i = 1 then s' i = auxEnter s s' 0 i else auxEnter s s' 0 i = 1) ↔
      ((1 = if h : 0 < n then auxOut s sp' ⟨0, h⟩ else 1) ∧
        ∀ i : Fin n, if s i = 1 then sp' i = auxEnter s sp' 1 i else auxEnter s sp' 1 i = 1) := by
    have h0_l : (if h : 0 < n then auxOut s s' ⟨0, h⟩ else 0) = 0 := by
      simp [show 0 < n by omega, auxOut, hs0, hsp0]
    have h0_r : (if h : 0 < n then auxOut s sp' ⟨0, h⟩ else 1) = 1 := by
      simp [show 0 < n by omega, auxOut, hsp'0]
    rw [h0_l, h0_r]; simp only [true_and]; refine forall_congr' fun i ↦ ?_
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hs0,
        henter_eq ⟨0, by omega⟩ (by dsimp only; omega)]; simp
    · by_cases hilast : i.val = n - 1
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hilast, hs_last]
        simp [auxEnter, show ¬ (n - 1 + 1 < n) by omega, hsp_last, hsp'_last]
      · have hi_lt : i.val < n - 1 := by have := i.isLt; omega
        rw [henter_eq i hi_lt, hmid i (Nat.pos_of_ne_zero hi0) hi_lt]
  have hlast_lt : ∀ i : Fin n, s i = 0 → i.val < n - 1 := fun i hsi ↦ by
    have hlt := i.isLt; by_contra hge
    rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp only; omega), hs_last] at hsi
    exact absurd hsi (by decide)
  have hcard : (Finset.univ.filter fun i : Fin n ↦ s i = 0 ∧ s' i = 1).card =
      (Finset.univ.filter fun i : Fin n ↦ s i = 0 ∧ sp' i = 1).card + 1 := by
    have hi0 : (⟨0, by omega⟩ : Fin n) ∈
        Finset.univ.filter (fun i : Fin n ↦ s i = 0 ∧ s' i = 1) := by simp [hs0, hsp0]
    have hi0' : (⟨0, by omega⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ s i = 0 ∧ sp' i = 1) := by simp [hsp'0]
    rw [← Finset.card_erase_add_one hi0]; congr 1
    refine Finset.card_bij (fun i _ ↦ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ h) (fun i hi ↦ ?_)
    · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      obtain ⟨hsi, hspi⟩ := (Finset.mem_filter.mp hmem).2
      have hne0_val : 0 < i.val :=
        Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (by dsimp only; exact h))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hsi, (hmid i hne0_val (hlast_lt i hsi)) ▸ hspi⟩
    · obtain ⟨hsi, hsp'i⟩ := (Finset.mem_filter.mp hi).2
      have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0' (h ▸ hi)
      have hne0_val : 0 < i.val :=
        Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext (by dsimp only; exact h))
      refine ⟨i, Finset.mem_erase.mpr ⟨hne0, ?_⟩, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hsi, (hmid i hne0_val (hlast_lt i hsi)).symm ▸ hsp'i⟩
  by_cases h1 : (0 = if h : 0 < n then auxOut s s' ⟨0, h⟩ else 0) ∧
      ∀ i : Fin n, if s i = 1 then s' i = auxEnter s s' 0 i else auxEnter s s' 0 i = 1
  · have h2 := hcond_iff.mp h1
    rw [leadWeightClosed, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      leadWeightClosed, ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hcard, pow_succ]; ring
  · have h2 : ¬((1 = if h : 0 < n then auxOut s sp' ⟨0, h⟩ else 1) ∧
        ∀ i : Fin n, if s i = 1 then sp' i = auxEnter s sp' 1 i else auxEnter s sp' 1 i = 1) :=
      fun h ↦ h1 (hcond_iff.mpr h)
    rw [leadWeightClosed, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      leadWeightClosed, ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; ring

private lemma zero_mem_subsetFinset_iff {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (lam : BoxDiagram k (n - k)) :
    (⟨0, by omega⟩ : Fin n) ∈ subsetFinset hk lam ↔ lam.1.rowLen (k - 1) = 0 := by
  rw [mem_subsetFinset_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ by
      have hm_val := congrArg Fin.val hm; rw [coe_subsetEmb_apply] at hm_val
      dsimp only at hm_val
      have hm0 : m.val = 0 := by omega
      rw [hm0, Nat.sub_zero, add_zero] at hm_val; exact hm_val,
    fun h0 ↦ ⟨⟨0, hk1⟩, Fin.ext (by simp [coe_subsetEmb_apply, h0])⟩⟩

private lemma last_mem_subsetFinset_iff {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (lam : BoxDiagram k (n - k)) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ subsetFinset hk lam ↔ lam.1.rowLen 0 = n - k := by
  rw [mem_subsetFinset_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ by
      have hm_val := congrArg Fin.val hm; rw [coe_subsetEmb_apply] at hm_val
      dsimp only at hm_val
      have hle := lam.rowLen_le (k - 1 - m.val); have hmk : m.val = k - 1 := by omega
      rw [hmk, Nat.sub_self] at hm_val; omega,
    fun hlast ↦ ⟨⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩, Fin.ext (by
      rw [coe_subsetEmb_apply, show (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).val =
        k - 1 from rfl, Nat.sub_self, hlast]
      dsimp only; omega)⟩⟩

private lemma subsetFinset_qkStripFirstRowCol_eq {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {ν : BoxDiagram k (n - k)} (hν0 : ν.1.rowLen 0 = n - k) (hν_last : 1 ≤ ν.1.rowLen (k - 1)) :
    subsetFinset hkn.le (qkStripFirstRowCol ν) =
      insert ⟨0, by omega⟩ ((subsetFinset hkn.le ν).erase ⟨n - 1, by omega⟩) := by
  have hk : k ≤ n := hkn.le; ext x
  rw [mem_subsetFinset_iff, Finset.mem_insert, Finset.mem_erase, mem_subsetFinset_iff]
  constructor
  · rintro ⟨m, rfl⟩; by_cases hm0 : m.val = 0
    · left; ext; dsimp only; rw [coe_subsetEmb_apply, hm0, Nat.sub_zero, add_zero,
        val_qkStripFirstRowCol, rowLen_stripFirstRowCol,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (by omega)), Nat.zero_sub]
    · right; let m' : Fin k := ⟨m.val - 1, by omega⟩
      have heq : subsetEmb hk (qkStripFirstRowCol ν) m = subsetEmb hk ν m' := by
        ext; simp only [coe_subsetEmb_apply, val_qkStripFirstRowCol, rowLen_stripFirstRowCol, m']
        have hpos : 1 ≤ ν.1.rowLen (k - 1 - m.val + 1) :=
          hν_last.trans (ν.1.rowLen_anti _ _ (by omega))
        rw [show k - 1 - (m.val - 1) = k - 1 - m.val + 1 by omega]; omega
      rw [heq]; refine ⟨fun hlast ↦ ?_, ⟨m', rfl⟩⟩
      have hval : ν.1.rowLen (k - 1 - (m.val - 1)) + (m.val - 1) = n - 1 := by
        simpa [coe_subsetEmb_apply, m'] using congrArg Fin.val hlast
      have hle := ν.rowLen_le (k - 1 - (m.val - 1))
      have hmlt_k : m.val < k := m.isLt; omega
  · rintro (rfl | ⟨hne, m, rfl⟩)
    · refine ⟨⟨0, hk1⟩, Fin.ext ?_⟩
      dsimp only; rw [coe_subsetEmb_apply, Nat.sub_zero, add_zero, val_qkStripFirstRowCol,
        rowLen_stripFirstRowCol,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (by omega)), Nat.zero_sub]
    · have hmlt : m.val < k - 1 := by
        by_contra hge
        have hm_val : m.val = k - 1 := by omega
        have hmeq : m = ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ := Fin.ext hm_val
        exact hne (by
          rw [hmeq]; ext
          rw [coe_subsetEmb_apply, show (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).val =
            k - 1 from rfl, Nat.sub_self, hν0]
          dsimp only; omega)
      refine ⟨⟨m.val + 1, by omega⟩, Fin.ext ?_⟩
      simp only [coe_subsetEmb_apply, val_qkStripFirstRowCol, rowLen_stripFirstRowCol]
      have hpos : 1 ≤ ν.1.rowLen (k - 1 - m.val) := hν_last.trans (ν.1.rowLen_anti _ _ (by omega))
      rw [show k - 1 - (m.val + 1) + 1 = k - 1 - m.val by omega]; omega

private lemma leadWeightClosed_zero_subsetState {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (lam η : BoxDiagram k (n - k)) :
    leadWeightClosed n 0 (subsetState hkn.le η) 0 (subsetState hkn.le lam) =
      -∑ ν ∈ boxRookStrips k (n - k) lam,
        (-1 : ℤ) ^ (ν.1.card - lam.1.card) * (if η.1 = stripFirstRowCol ν.1 then 1 else 0) := by
  have hk : k ≤ n := hkn.le; have hpos : 0 < n := by omega
  by_cases hrow0 : lam.1.rowLen 0 < n - k
  · have hs_last : subsetState hk lam ⟨n - 1, by omega⟩ = 0 := by
      simp [(last_mem_subsetFinset_iff hk1 hk lam).not.mpr hrow0.ne]
    have hlead0 : leadWeightClosed n 0 (subsetState hk η) 0 (subsetState hk lam) = 0 := by
      rw [leadWeightClosed, ite_eq_right_iff.mpr fun h ↦ by
        have hi := h.2 ⟨n - 1, by omega⟩
        rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd (hs_last.symm.trans h1) (by decide))] at hi
        simp only [auxEnter, show ¬ (n - 1 + 1 < n) by omega, ↓reduceDIte] at hi
        exact absurd hi (by decide)]
    have hsum := sum_boxRookStrips_stripFirstRowCol_eq_zero_of_rowLen_lt (K := ℤ) (M := ℤ)
      hk1 lam hrow0 (fun μ ↦ if η.1 = μ.1 then (1 : ℤ) else 0)
    rw [hlead0, show (∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : ℤ) ^ (ν.1.card - lam.1.card) *
        (if η.1 = stripFirstRowCol ν.1 then 1 else 0)) = 0 by
      convert hsum using 2 with ν
      simp only [smul_eq_mul, val_qkStripFirstRowCol]
      by_cases heq : η.1 = stripFirstRowCol ν.1 <;> simp [heq], neg_zero]
  · have hrow0_eq : lam.1.rowLen 0 = n - k := le_antisymm (lam.rowLen_le 0) (not_lt.mp hrow0)
    by_cases hrow_last : lam.1.rowLen (k - 1) = 0
    · have hs0 : subsetState hk lam ⟨0, hpos⟩ = 1 := by
        simp [(zero_mem_subsetFinset_iff hk1 hk lam).mpr hrow_last]
      have hlead0 : leadWeightClosed n 0 (subsetState hk η) 0 (subsetState hk lam) = 0 := by
        rw [leadWeightClosed, ite_eq_right_iff.mpr fun h ↦ by
          have h1 := h.1
          simp only [hpos, ↓reduceDIte, auxOut, hs0, true_or, ↓reduceIte] at h1
          exact absurd h1 (by decide)]
      classical
      have hex : ∃ j, j < k ∧ lam.1.rowLen j = 0 :=
        ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one, hrow_last⟩
      let s₀ : ℕ := Nat.find hex; have hs₀_spec : s₀ < k ∧ lam.1.rowLen s₀ = 0 := Nat.find_spec hex
      have hs₀_pos : 1 ≤ s₀ := by
        by_contra h0; have hlen := hs₀_spec.2; rw [show s₀ = 0 by omega, hrow0_eq] at hlen; omega
      have hprev : ∀ (_ : 1 ≤ s₀), 0 + 1 ≤ lam.1.rowLen (s₀ - 1) := fun _ ↦ by
        by_contra hlt; exact Nat.find_min hex (show s₀ - 1 < s₀ by omega) ⟨by omega, by omega⟩
      have hsum := sum_boxRookStrips_involution (K := ℤ) (M := ℤ) lam hs₀_spec.1
        (show 0 + 1 ≤ n - k by omega) hs₀_spec.2 hprev
        (fun ν ↦ if η.1 = stripFirstRowCol ν.1 then (1 : ℤ) else 0) fun ν hν ↦ by
          congr 2; refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
          rw [rowLen_stripFirstRowCol, rowLen_stripFirstRowCol, rowLen_toggleRow]
          by_cases hik : i + 1 < k
          · simp only [hik, ↓reduceIte]; by_cases his : i + 1 = s₀
            · have hrook := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) s₀).2.1
              rw [hs₀_spec.2] at hrook; rw [his]; split_ifs <;> omega
            · simp [his]
          · simp only [hik, ↓reduceIte]; congr 1
            exact (YoungDiagram.rowLen_eq_zero_of_colLen_le
              (ν.colLen_zero_le.trans (by omega))).symm
      rw [hlead0, show (∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : ℤ) ^ (ν.1.card - lam.1.card) *
          (if η.1 = stripFirstRowCol ν.1 then 1 else 0)) = 0 by convert hsum using 2 with ν,
        neg_zero]
    · have hrow_last_pos : 1 ≤ lam.1.rowLen (k - 1) := Nat.pos_of_ne_zero hrow_last
      have hs0_not : (⟨0, hpos⟩ : Fin n) ∉ subsetFinset hk lam :=
        (zero_mem_subsetFinset_iff hk1 hk lam).not.mpr hrow_last
      have hs_last_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ subsetFinset hk lam :=
        (last_mem_subsetFinset_iff hk1 hk lam).mpr hrow0_eq
      have hn2 : 2 ≤ n := by
        by_contra hlt; exact hs0_not ((Fin.ext (by dsimp only; omega) :
          (⟨0, hpos⟩ : Fin n) = ⟨n - 1, by omega⟩) ▸ hs_last_mem)
      have hs0 : subsetState hk lam ⟨0, hpos⟩ = 0 := by simp [hs0_not]
      have hs_last : subsetState hk lam ⟨n - 1, by omega⟩ = 1 := by simp [hs_last_mem]
      by_cases hη : (⟨0, hpos⟩ : Fin n) ∈ subsetFinset hk η ∧
          (⟨n - 1, by omega⟩ : Fin n) ∉ subsetFinset hk η
      · have hsp0 : subsetState hk η ⟨0, hpos⟩ = 1 := by simp [hη.1]
        have hsp_last : subsetState hk η ⟨n - 1, by omega⟩ = 0 := by simp [hη.2]
        let R_ν : Finset (Fin n) := insert ⟨n - 1, by omega⟩ ((subsetFinset hk η).erase ⟨0, hpos⟩)
        have hR_card : R_ν.card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hη.2 (Finset.mem_erase.mp h).2),
            Finset.card_erase_of_mem hη.1, card_subsetFinset, Nat.sub_add_cancel hk1]
        let ν₀ : BoxDiagram k (n - k) :=
          (boxDiagramEquivPowersetCard hk).symm ⟨R_ν, Set.powersetCard.mem_iff.mpr hR_card⟩
        have hν₀_sub : subsetFinset hk ν₀ = R_ν :=
          subsetFinset_boxDiagramEquivPowersetCard_symm hk _
        have hiff : ∀ ν ∈ boxRookStrips k (n - k) lam, η.1 = stripFirstRowCol ν.1 ↔ ν = ν₀ :=
          fun ν hν ↦ by
            have hν0 : ν.1.rowLen 0 = n - k := le_antisymm (ν.rowLen_le 0)
              (by have := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) 0).1; omega)
            have hν_last : 1 ≤ ν.1.rowLen (k - 1) :=
              hrow_last_pos.trans (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) (k - 1)).1
            have h0_ν : (⟨0, hpos⟩ : Fin n) ∉ subsetFinset hk ν := by
              rw [zero_mem_subsetFinset_iff hk1 hk]; omega
            have hlast_ν : (⟨n - 1, by omega⟩ : Fin n) ∈ subsetFinset hk ν :=
              (last_mem_subsetFinset_iff hk1 hk ν).mpr hν0
            refine ⟨fun heq ↦ subsetFinset_injective hk ?_, ?_⟩
            · rw [hν₀_sub]
              have hsub_eq : subsetFinset hk (qkStripFirstRowCol ν) = subsetFinset hk η :=
                congrArg (subsetFinset hk) (Subtype.ext ((val_qkStripFirstRowCol ν).trans heq.symm))
              rw [subsetFinset_qkStripFirstRowCol_eq hk1 hkn hν0 hν_last] at hsub_eq
              have h0_erase : ((subsetFinset hk ν).erase ⟨n - 1, by omega⟩) =
                  (subsetFinset hk η).erase ⟨0, hpos⟩ := by
                rw [← hsub_eq, Finset.erase_insert]; exact fun h ↦ h0_ν (Finset.mem_erase.mp h).2
              dsimp only [R_ν]; rw [← h0_erase, Finset.insert_erase hlast_ν]
            · rintro rfl
              exact (congrArg Subtype.val (subsetFinset_injective hk (by
                rw [subsetFinset_qkStripFirstRowCol_eq hk1 hkn hν0 hν_last, hν₀_sub,
                  Finset.erase_insert (fun h ↦ hη.2 (Finset.mem_erase.mp h).2),
                  Finset.insert_erase hη.1]))).trans (val_qkStripFirstRowCol ν₀)
        have hsum_eq : (∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : ℤ) ^ (ν.1.card - lam.1.card) *
              (if η.1 = stripFirstRowCol ν.1 then 1 else 0)) =
            if ν₀ ∈ boxRookStrips k (n - k) lam then
              (-1 : ℤ) ^ (ν₀.1.card - lam.1.card) else 0 := by
          by_cases hν₀_mem : ν₀ ∈ boxRookStrips k (n - k) lam
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hν₀_mem h), Finset.sum_eq_single ν₀]
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff ν₀ hν₀_mem).mpr rfl) h), mul_one]
            · intro ν hν hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff ν hν).mp h) hne),
                mul_zero]
            · intro h; exact absurd hν₀_mem h
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hν₀_mem)]
            exact Finset.sum_eq_zero fun ν hν ↦ by
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff ν hν).mp h ▸ hν) hν₀_mem), mul_zero]
        rw [hsum_eq, ← leadWeightClosed_one_subsetState hk lam ν₀]
        refine leadWeightClosed_zero_eq_neg_one hn2 _ _ _ hs0 hs_last hsp0 hsp_last ?_ ?_ ?_
        · have hne : (⟨0, hpos⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          rw [show subsetState hk ν₀ ⟨0, hpos⟩ = 0 by simp [hν₀_sub, R_ν, hne]]
        · rw [show subsetState hk ν₀ ⟨n - 1, by omega⟩ = 1 by simp [hν₀_sub, R_ν]]
        · intro i hi0 hilast
          have hne0 : i ≠ ⟨0, hpos⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hnel : i ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp [subsetState_apply, hν₀_sub, R_ν, hne0, hnel]
      · have hlead0 : leadWeightClosed n 0 (subsetState hk η) 0 (subsetState hk lam) = 0 := by
          rw [not_and_or] at hη; rcases hη with h0 | hlast
          · rw [leadWeightClosed, ite_eq_right_iff.mpr fun h ↦ by
              have h1 := h.1; have hs_eta0 : subsetState hk η ⟨0, hpos⟩ = 0 := by simp [h0]
              simp only [hpos, ↓reduceDIte, auxOut, hs_eta0, or_true, ↓reduceIte] at h1
              exact absurd h1 (by decide)]
          · have hlast' : (⟨n - 1, by omega⟩ : Fin n) ∈ subsetFinset hk η := not_not.mp hlast
            rw [leadWeightClosed, ite_eq_right_iff.mpr fun h ↦ by
              have hi := h.2 ⟨n - 1, by omega⟩
              rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hs_last h1)] at hi
              simp only [auxEnter, show ¬ (n - 1 + 1 < n) by omega, ↓reduceDIte,
                show subsetState hk η ⟨n - 1, by omega⟩ = 1 by simp [hlast']] at hi
              exact absurd hi (by decide)]
        rw [hlead0, Finset.sum_eq_zero fun ν hν ↦ by
          have hν0 : ν.1.rowLen 0 = n - k := le_antisymm (ν.rowLen_le 0)
            (by have := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) 0).1; omega)
          have hν_last : 1 ≤ ν.1.rowLen (k - 1) :=
            hrow_last_pos.trans (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) (k - 1)).1
          have hne : η.1 ≠ stripFirstRowCol ν.1 := fun heq ↦ by
            have hsub : η = qkStripFirstRowCol ν :=
              Subtype.ext (heq.trans (val_qkStripFirstRowCol ν).symm)
            have hne' : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, hpos⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            apply hη; rw [hsub, subsetFinset_qkStripFirstRowCol_eq hk1 hkn hν0 hν_last]
            exact ⟨by simp, by simp [hne']⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero], neg_zero]

/-! ### Exact $x^{n - k}$ coefficient theorem and `[T(y), M(z)] = 0` -/

/-- Every entry of the weight-`k` restriction of `twistedTransferPoly n z u` has degree in $x$
at most `n - k`. -/
theorem natDegree_restrictWeight_twistedTransferPoly_le {K : Type*} [Field K]
    (k n : ℕ) (hk : k ≤ n) (z : K) (u : ℕ → K) (η lam : BoxDiagram k (n - k)) :
    (restrictWeight k n hk (twistedTransferPoly n z u) η lam).natDegree ≤ n - k := by
  have hz : zeroCount (subsetState hk lam) = n - k := by
    rw [zeroCount_eq_sub, card_finsetOfState_subsetState]
  rw [restrictWeight_apply, twistedTransferPoly_apply, ← hz]
  exact (Polynomial.natDegree_add_le_of_le
    (le_trans (Polynomial.natDegree_C_mul_le z _) (natDegree_kMonodromyPoly_le n
      (fun i ↦ (u i.val)⁻¹) 0 0 (subsetState hk η) (subsetState hk lam)))
    (natDegree_kMonodromyPoly_le n (fun i ↦ (u i.val)⁻¹) 1 1 (subsetState hk η)
      (subsetState hk lam))).trans_eq (max_self _)

/-- **Exact $x^{n - k}$ coefficient theorem** (`maindraft.tex`, lines 141--146). -/
theorem coeff_restrictWeight_twistedTransferPoly {K : Type*} [Field K]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (u : ℕ → K) (hu : ∀ j : Fin n, u j.val ≠ 0) (z : K) :
    ((-1 : K) ^ (n - k) * ∏ j : Fin n, u j.val) •
        (restrictWeight k n hkn.le (twistedTransferPoly n z u)).map (fun p ↦ p.coeff (n - k)) =
      kQuantumMultMat k n hkn.le u z := by
  have hk : k ≤ n := hkn.le
  have hz : ∀ lam : BoxDiagram k (n - k), zeroCount (subsetState hk lam) = n - k := fun lam ↦ by
    rw [zeroCount_eq_sub, card_finsetOfState_subsetState]
  ext η lam
  rw [Matrix.smul_apply, Matrix.map_apply, restrictWeight_apply, twistedTransferPoly_apply,
    smul_eq_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ← hz lam, coeff_kMonodromyPoly,
    coeff_kMonodromyPoly, hz lam, leadWeight_eq_closed, leadWeight_eq_closed,
    leadWeightClosed_one_subsetState hk lam η, leadWeightClosed_zero_subsetState hk1 hkn lam η,
    ← qkMOperator_basisVec_apply, qkMOperator_basisVec, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  have hprod_u : (∏ j : Fin n, u j.val) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ subsetState hk lam j = 0), (u j.val)⁻¹) =
      ∏ i : Fin k, u (subsetEmb hk lam i : ℕ) := by
    have hfilt1 : subsetFinset hk lam =
        Finset.univ.filter (fun j : Fin n ↦ subsetState hk lam j ≠ 0) := by
      ext j; simp [subsetState_apply]
    have hfilt0 : (Finset.univ.filter (fun j : Fin n ↦ subsetState hk lam j = 0)) =
        Finset.univ.filter (fun j : Fin n ↦ ¬ subsetState hk lam j ≠ 0) := by ext j; simp
    have hinv : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ subsetState hk lam j = 0), u j.val) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ subsetState hk lam j = 0), (u j.val)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (hu j)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ subsetState hk lam j ≠
      0),
      ← hfilt1, ← hfilt0, mul_assoc, hinv, mul_one, subsetFinset_def, Finset.prod_map]; rfl
  have hprod : ((-1 : K) ^ (n - k) * ∏ j : Fin n, u j.val) * ((-1 : K) ^ (n - k) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ subsetState hk lam j = 0), (u j.val)⁻¹) =
      ∏ i : Fin k, u (subsetEmb hk lam i : ℕ) := by
    rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, hprod_u]
  have h1 : (∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : K) ^ (ν.1.card - lam.1.card) *
        basisVec ν η) = ((if η ∈ boxRookStrips k (n - k) lam then
        (-1 : ℤ) ^ (η.1.card - lam.1.card) else 0 : ℤ) : K) := by
    by_cases hmem : η ∈ boxRookStrips k (n - k) lam
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Finset.sum_eq_single η]
      · simp [basisVec_self]
      · intro ν _ hne; simp [basisVec_of_ne hne.symm]
      · intro h; exact absurd hmem h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), Int.cast_zero]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rw [basisVec_of_ne (fun h : η = ν ↦ hmem (by subst h; exact hν)), mul_zero]
  have h2 : (∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : K) ^ (ν.1.card - lam.1.card) *
        (z * basisVec (qkStripFirstRowCol ν) η)) =
      -(z * ((-∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : ℤ) ^ (ν.1.card - lam.1.card) *
        (if η.1 = stripFirstRowCol ν.1 then (1 : ℤ) else 0) : ℤ) : K)) := by
    push_cast; rw [mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hiff : η = qkStripFirstRowCol ν ↔ η.1 = stripFirstRowCol ν.1 := by
      rw [Subtype.ext_iff, val_qkStripFirstRowCol]
    by_cases hstrip : η.1 = stripFirstRowCol ν.1
    · have hq : qkStripFirstRowCol ν = η := (hiff.mpr hstrip).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hstrip h), hq, basisVec_self]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hstrip),
        basisVec_of_ne (fun h ↦ hstrip (hiff.mp h))]; ring
  have hring : ∀ c s a b : K, c * (z * (s * b) + s * a) = (c * s) * (a + z * b) :=
    fun _ _ _ _ ↦ by ring
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [hring, hprod]; ring

/-- Inverted-scalar form of the $x^{n - k}$ coefficient theorem for $1 \le k < n$. -/
theorem coeff_restrictWeight_twistedTransferPoly_eq {K : Type*} [Field K]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (u : ℕ → K) (hu : ∀ j : Fin n, u j.val ≠ 0) (z : K) :
    (restrictWeight k n hkn.le (twistedTransferPoly n z u)).map (fun p ↦ p.coeff (n - k)) =
      ((-1 : K) ^ (n - k) * ∏ j : Fin n, u j.val)⁻¹ • kQuantumMultMat k n hkn.le u z := by
  have hne : ((-1 : K) ^ (n - k) * ∏ j : Fin n, u j.val) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hu j)
  rw [← coeff_restrictWeight_twistedTransferPoly k n hk1 hkn u hu z, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- Polynomial degree expansion of the weight-`k` transfer matrix. -/
theorem restrictWeight_twistedTransferMatrix_eq_sum {K : Type*} [Field K]
    (k n : ℕ) (hk : k ≤ n) (z x : K) (u : ℕ → K) :
    restrictWeight k n hk (twistedTransferMatrix n z x (fun j ↦ u j.val)) =
      ∑ d ∈ Finset.range (n - k + 1),
        x ^ d • ((restrictWeight k n hk (twistedTransferPoly n z u)).map (fun p ↦ p.coeff d)) := by
  ext η lam
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    ← restrictWeight_twistedTransferPoly_eval k n hk z x u]
  have hdeg := Nat.lt_succ_of_le (natDegree_restrictWeight_twistedTransferPoly_le k n hk z u η lam)
  conv_lhs =>
    rw [Polynomial.as_sum_range' _ (n - k + 1) hdeg, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]

/-! ### Vanishing spectral parameter `y = 0` and `[T(y), M(z)] = 0` -/

private lemma fiveVertexMonodromy_zero_one_zero_one {K : Type*} [CommRing K] (n : ℕ)
    (s' s : Fin n → Fin 2) :
    fiveVertexMonodromy n (fun _ : Fin n ↦ (0 : K)) (fun _ ↦ 1) (0, s') (1, s) = 0 := by
  induction n with
  | zero => simp [fiveVertexMonodromy_def]
  | succ n ih =>
    have h0 : fiveVertexR (0 : K) 1 (0, s' 0) (1, s 0) = 0 := by
      rcases fin2_cases (s' 0) with h1 | h1 <;>
        rcases fin2_cases (s 0) with h2 | h2 <;> simp [h1, h2]
    rw [fiveVertexMonodromy_succ, Fin.sum_univ_two, h0, zero_mul,
      show ((fun _ : Fin (n + 1) ↦ (0 : K)) ∘ Fin.succ) = fun _ ↦ 0 from rfl,
      show ((fun _ : Fin (n + 1) ↦ (1 : K)) ∘ Fin.succ) = fun _ ↦ 1 from rfl,
      ih (s' ∘ Fin.succ) (s ∘ Fin.succ), mul_zero, add_zero]

private lemma fiveVertexMonodromy_zero_one_one_one {K : Type*} [CommRing K] (n : ℕ)
    (s' s : Fin n → Fin 2) :
    fiveVertexMonodromy n (fun _ : Fin n ↦ (0 : K)) (fun _ ↦ 1) (1, s') (1, s) =
      if s' = s then 1 else 0 := by
  induction n with
  | zero => have hs : s' = s := funext fun i ↦ Fin.elim0 i; subst hs; simp [fiveVertexMonodromy_def]
  | succ n ih =>
    have h1 : fiveVertexR (0 : K) 1 (1, s' 0) (1, s 0) = if s' 0 = s 0 then 1 else 0 := by
      rcases fin2_cases (s' 0) with h1 | h1 <;>
        rcases fin2_cases (s 0) with h2 | h2 <;> simp [h1, h2]
    rw [fiveVertexMonodromy_succ, Fin.sum_univ_two,
      show ((fun _ : Fin (n + 1) ↦ (0 : K)) ∘ Fin.succ) = fun _ ↦ 0 from rfl,
      show ((fun _ : Fin (n + 1) ↦ (1 : K)) ∘ Fin.succ) = fun _ ↦ 1 from rfl,
      fiveVertexMonodromy_zero_one_zero_one, ih (s' ∘ Fin.succ) (s ∘ Fin.succ), h1, mul_zero,
      zero_add]
    by_cases h0 : s' 0 = s 0
    · by_cases ht : s' ∘ Fin.succ = s ∘ Fin.succ
      · simp [funext (Fin.cases h0 (congrFun ht))]
      · simp [ht, show s' ≠ s from fun h ↦ ht (congrArg (· ∘ Fin.succ) h)]
    · simp [h0, show s' ≠ s from fun h ↦ h0 (congrFun h 0)]

private lemma fiveVertexMonodromy_zero_one_zero_zero {K : Type*} [CommRing K] (n : ℕ)
    (s' s : Fin n → Fin 2) :
    fiveVertexMonodromy n (fun _ : Fin n ↦ (0 : K)) (fun _ ↦ 1) (0, s') (0, s) =
      if (∀ j, s' j = 0) ∧ (∀ j, s j = 0) then 1 else 0 := by
  induction n with
  | zero => have hs : s' = s := funext fun i ↦ Fin.elim0 i; subst hs; simp [fiveVertexMonodromy_def]
  | succ n ih =>
    have h1 : fiveVertexR (0 : K) 1 (0, s' 0) (1, s 0) = 0 := by
      rcases fin2_cases (s' 0) with h1 | h1 <;>
        rcases fin2_cases (s 0) with h2 | h2 <;> simp [h1, h2]
    have h0 : fiveVertexR (0 : K) 1 (0, s' 0) (0, s 0) = if s' 0 = 0 ∧ s 0 = 0 then 1 else 0 := by
      rcases fin2_cases (s' 0) with h1 | h1 <;>
        rcases fin2_cases (s 0) with h2 | h2 <;> simp [h1, h2]
    rw [fiveVertexMonodromy_succ, Fin.sum_univ_two, h1, zero_mul, add_zero, h0,
      show ((fun _ : Fin (n + 1) ↦ (0 : K)) ∘ Fin.succ) = fun _ ↦ 0 from rfl,
      show ((fun _ : Fin (n + 1) ↦ (1 : K)) ∘ Fin.succ) = fun _ ↦ 1 from rfl,
      ih (s' ∘ Fin.succ) (s ∘ Fin.succ)]
    simp only [Fin.forall_fin_succ]
    by_cases hA : s' 0 = 0 ∧ s 0 = 0
    · simp [hA]
    · simp [hA]; tauto

/-- At `x = 0` and `1 ≤ k`, the weight-`k` transfer matrix is the identity. -/
theorem restrictWeight_twistedTransferMatrix_zero {K : Type*} [Field K] (k n : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (z : K) (u : Fin n → K) :
    restrictWeight k n hk (twistedTransferMatrix n z 0 u) = 1 := by
  ext η lam
  rw [restrictWeight_apply, twistedTransferMatrix_apply, kMonodromyMatrix_eq_fiveVertexMonodromy,
    show (fun i : Fin n ↦ (0 : K) / u i) = fun _ ↦ 0 by funext i; simp,
    show (fun i : Fin n ↦ 1 - (0 : K) / u i) = fun _ ↦ 1 by funext i; simp,
    fiveVertexMonodromy_zero_one_zero_zero, fiveVertexMonodromy_zero_one_one_one]
  have hnot : ¬ ∀ j : Fin n, subsetState hk lam j = 0 := fun hall ↦ by
    have hcard : (finsetOfState (subsetState hk lam)).card = 0 := by
      rw [card_finsetOfState_eq_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j]; rfl
    rw [card_finsetOfState_subsetState] at hcard; omega
  simp only [hnot, and_false, ↓reduceIte, mul_zero, zero_add, Matrix.one_apply]
  by_cases h : η = lam
  · subst h; simp
  · simp [h, show subsetState hk η ≠ subsetState hk lam from
      fun h' ↦ h (subsetState_injective hk h')]

private lemma twistedTransferPoly_comm_eval_C {K : Type*} [Field K] (n : ℕ) (z y : K)
    (hy : y ≠ 0) (u : ℕ → K) :
    twistedTransferPoly n z u * (twistedTransferMatrix n z y (fun j ↦ u j.val)).map Polynomial.C =
      (twistedTransferMatrix n z y (fun j ↦ u j.val)).map Polynomial.C *
        twistedTransferPoly n z u := by
  let ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let φ : K →+* RatFunc K := ι.comp Polynomial.C
  have hX_ne : ι Polynomial.X ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hy_ne : φ y ≠ 0 := by simpa only [map_zero] using φ.injective.ne hy
  have hpoly : ι.mapMatrix (twistedTransferPoly n z u) =
      twistedTransferMatrix n (φ z) (ι Polynomial.X) (fun j ↦ φ (u j.val)) := by
    have hL : ι.mapMatrix (kMonodromyPoly n (fun i ↦ (u i.val)⁻¹)) =
        kMonodromyMatrix n (ι Polynomial.X) (fun j ↦ φ (u j.val)) := by
      rw [kMonodromyPoly_def, map_fiveVertexMonodromy, kMonodromyMatrix_eq_fiveVertexMonodromy]
      congr 1 <;> funext i <;>
        simp only [Function.comp_def, map_sub, map_one, map_mul, div_eq_mul_inv] <;>
        rw [show ι (Polynomial.C (u i.val)⁻¹) = φ (u i.val)⁻¹ from rfl, map_inv₀ φ] <;> ring
    ext s' s
    have h0 := congrFun (congrFun hL (0, s')) (0, s); have h1 :=
      congrFun (congrFun hL (1, s')) (1, s)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h0 h1
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, twistedTransferPoly_apply,
      twistedTransferMatrix_apply, map_add, map_mul, show ι (Polynomial.C z) = φ z from rfl, h0, h1]
  have hconst : ι.mapMatrix ((twistedTransferMatrix n z y (fun j ↦ u j.val)).map Polynomial.C) =
      twistedTransferMatrix n (φ z) (φ y) (fun j ↦ φ (u j.val)) := by
    have hL : φ.mapMatrix (kMonodromyMatrix n y (fun j ↦ u j.val)) =
        kMonodromyMatrix n (φ y) (fun j ↦ φ (u j.val)) := by
      rw [kMonodromyMatrix_eq_fiveVertexMonodromy, kMonodromyMatrix_eq_fiveVertexMonodromy,
        map_fiveVertexMonodromy]
      congr 1 <;> funext i <;> simp [map_div₀]
    ext s' s
    have h0 := congrFun (congrFun hL (0, s')) (0, s); have h1 :=
      congrFun (congrFun hL (1, s')) (1, s)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h0 h1
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, twistedTransferMatrix_apply,
      twistedTransferMatrix_apply, show ι (Polynomial.C _) = φ _ from rfl, map_add, map_mul, h0, h1]
  have hcomm := twistedTransferMatrix_comm n (φ z) (ι Polynomial.X) (φ y) hX_ne hy_ne
    (fun j ↦ φ (u j.val))
  rw [← hpoly, ← hconst, ← map_mul ι.mapMatrix, ← map_mul ι.mapMatrix] at hcomm
  refine Matrix.ext fun s' s ↦ RatFunc.algebraMap_injective K (congrFun (congrFun hcomm s') s)

private lemma matrix_mul_comm_of_subsingleton {R α : Type*} [CommSemiring R] [Fintype α]
    [Subsingleton α] (A B : Matrix α α R) : A * B = B * A := by
  ext η lam; rw [Subsingleton.elim η lam, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [Subsingleton.elim μ lam, mul_comm]

/-- **Introduction theorem (`maindraft.tex`, lines 141--146)**. -/
theorem restrictWeight_twistedTransferMatrix_comm_kQuantumMultMat {K : Type*} [Field K]
    (k n : ℕ) (hk : k ≤ n) (u : ℕ → K) (hu : ∀ j : Fin n, u j.val ≠ 0) (z y : K) :
    restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) *
        kQuantumMultMat k n hk u z =
      kQuantumMultMat k n hk u z *
        restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : Subsingleton (BoxDiagram 0 (n - 0)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [BoxDiagram.card_boxDiagram]; simp)
    exact matrix_mul_comm_of_subsingleton _ _
  · rcases hk.eq_or_lt with rfl | hkn
    · have : Subsingleton (BoxDiagram k (k - k)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [BoxDiagram.card_boxDiagram]; simp)
      exact matrix_mul_comm_of_subsingleton _ _
    · by_cases hy : y = 0
      · subst hy; rw [restrictWeight_twistedTransferMatrix_zero k n hk1 hk z (fun j ↦ u j.val),
          Matrix.one_mul, Matrix.mul_one]
      · have hcomm_poly :=
          congrArg (restrictWeight k n hk) (twistedTransferPoly_comm_eval_C n z y hy u)
        rw [restrictWeight_mul_of_preservesSpinWeight hk
            (twistedTransferPoly_preservesSpinWeight n z u),
          restrictWeight_mul_of_preservesSpinWeight hk (fun s' s h ↦
            twistedTransferMatrix_preservesSpinWeight n z y (fun j ↦ u j.val) s' s fun h0 ↦
              h (by rw [Matrix.map_apply, h0, map_zero])),
          restrictWeight_map] at hcomm_poly
        have hcomm_coeff :
            (restrictWeight k n hk (twistedTransferPoly n z u)).map (fun p ↦ p.coeff (n - k)) *
              restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) =
            restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) *
              (restrictWeight k n hk (twistedTransferPoly n z u)).map
                (fun p ↦ p.coeff (n - k)) := by
          ext η lam
          have h := congrArg (fun p : K[X] ↦ p.coeff (n - k))
            (congrFun (congrFun hcomm_poly η) lam)
          have hsum_coeff : ∀ (f : BoxDiagram k (n - k) → K[X]),
              (∑ x : BoxDiagram k (n - k), f x).coeff (n - k) =
                ∑ x : BoxDiagram k (n - k), (f x).coeff (n - k) :=
            fun f ↦ map_sum (Polynomial.lcoeff K (n - k)) f Finset.univ
          simp only [Matrix.mul_apply, Matrix.map_apply, hsum_coeff, Polynomial.coeff_mul_C,
            Polynomial.coeff_C_mul] at h
          simpa only [Matrix.mul_apply, Matrix.map_apply] using h
        have hscaled := congrArg (((-1 : K) ^ (n - k) * ∏ j : Fin n, u j.val) • ·) hcomm_coeff
        rw [← Matrix.smul_mul, ← Matrix.mul_smul,
          coeff_restrictWeight_twistedTransferPoly k n hk1 hkn u hu z] at hscaled
        exact hscaled.symm

/-- Operator-level commutativity `[T(y), M(z)] = 0` on Schubert basis vectors `basisVec lam`. -/
theorem restrictWeight_twistedTransferMatrix_comm_qkMOperator {K : Type*} [Field K]
    (k n : ℕ) (hk : k ≤ n) (u : ℕ → K) (hu : ∀ j : Fin n, u j.val ≠ 0) (z y : K)
    (lam : BoxDiagram k (n - k)) :
    (restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val))).mulVec
        (qkMOperator k n hk u z (basisVec lam)) =
      ∑ μ : BoxDiagram k (n - k),
        restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) μ lam •
          qkMOperator k n hk u z (basisVec μ) := by
  have h := congrFun (congrArg (fun M ↦ M.mulVec (basisVec (R := K) lam))
    (restrictWeight_twistedTransferMatrix_comm_kQuantumMultMat k n hk u hu z y))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kQuantumMultMat_mulVec_basisVec] at h
  rw [funext h, kQuantumMultMat_mulVec_eq_sum_qkMOperator_basisVec]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hentry : (restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) *ᵥ
      basisVec (R := K) lam) μ =
      restrictWeight k n hk (twistedTransferMatrix n z y (fun j ↦ u j.val)) μ lam := by
    classical
    simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single lam]
    · simp [basisVec_self]
    · intro x _ hx; simp [basisVec_of_ne hx]
    · intro hx; exact absurd (Finset.mem_univ lam) hx
  rw [hentry]

/-! ### Unconditional joint-hypothesis witness on `Gr(2, 4)` -/

private lemma twistedTransferMatrix_gr24_diag_00 {K : Type*} [Field K] (y : K) (u : Fin 4 → K) :
    twistedTransferMatrix 4 11 y u (subsetState (by omega : 2 ≤ 4) gr24Part00)
        (subsetState (by omega : 2 ≤ 4) gr24Part00) = (1 - y / u 2) * (1 - y / u 3) := by
  let s := subsetState (by omega : 2 ≤ 4) gr24Part00
  have hs0 : s 0 = 1 := by simp [s, subsetState_apply, subsetFinset_gr24Part00]
  have hs1 : s 1 = 1 := by simp [s, subsetState_apply, subsetFinset_gr24Part00]
  have hs2 : s 2 = 0 := by simp [s, subsetState_apply, subsetFinset_gr24Part00]
  have hs3 : s 3 = 0 := by simp [s, subsetState_apply, subsetFinset_gr24Part00]
  rw [twistedTransferMatrix_apply, kMonodromyMatrix_eq_fiveVertexMonodromy]
  have hA : fiveVertexMonodromy 4 (fun i ↦ y / u i) (fun i ↦ 1 - y / u i) (0, s) (0, s) = 0 := by
    rw [fiveVertexMonodromy_succ, Fin.sum_univ_two]; simp [hs0]
  have hD : fiveVertexMonodromy 4 (fun i ↦ y / u i) (fun i ↦ 1 - y / u i) (1, s) (1, s) =
      (1 - y / u 2) * (1 - y / u 3) := by
    have hsucc2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
    simp only [fiveVertexMonodromy_succ, Fin.sum_univ_two, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2, hs0, hs1, hs2, hs3, fiveVertexR_apply,
      zero_mul, one_mul, zero_add, add_zero, fiveVertexMonodromy_def, List.finRange_zero,
      List.map_nil, List.prod_nil, Matrix.one_apply, ↓reduceIte, mul_one, mul_zero]
  rw [hA, hD]; ring

private lemma twistedTransferMatrix_gr24_diag_22 {K : Type*} [Field K] (y : K) (u : Fin 4 → K) :
    twistedTransferMatrix 4 11 y u (subsetState (by omega : 2 ≤ 4) gr24Part22)
        (subsetState (by omega : 2 ≤ 4) gr24Part22) = (1 - y / u 0) * (1 - y / u 1) := by
  let s := subsetState (by omega : 2 ≤ 4) gr24Part22
  have hs0 : s 0 = 0 := by simp [s, subsetState_apply, subsetFinset_gr24Part22]
  have hs1 : s 1 = 0 := by simp [s, subsetState_apply, subsetFinset_gr24Part22]
  have hs2 : s 2 = 1 := by simp [s, subsetState_apply, subsetFinset_gr24Part22]
  have hs3 : s 3 = 1 := by simp [s, subsetState_apply, subsetFinset_gr24Part22]
  rw [twistedTransferMatrix_apply, kMonodromyMatrix_eq_fiveVertexMonodromy]
  have hA : fiveVertexMonodromy 4 (fun i ↦ y / u i) (fun i ↦ 1 - y / u i) (0, s) (0, s) = 0 := by
    simp only [fiveVertexMonodromy_succ, Fin.sum_univ_two, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs0, hs1, hs2, fiveVertexR_apply, zero_mul,
      one_mul, add_zero]
  have hD : fiveVertexMonodromy 4 (fun i ↦ y / u i) (fun i ↦ 1 - y / u i) (1, s) (1, s) =
      (1 - y / u 0) * (1 - y / u 1) := by
    have hsucc2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
    simp only [fiveVertexMonodromy_succ, Fin.sum_univ_two, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2, hs0, hs1, hs2, hs3, fiveVertexR_apply,
      zero_mul, zero_add, fiveVertexMonodromy_def, List.finRange_zero, List.map_nil, List.prod_nil,
      Matrix.one_apply, ↓reduceIte, mul_one, mul_zero]
  rw [hA, hD]; ring

/-- Unconditional non-degenerate joint-hypothesis witness on $\mathrm{Gr}(2, 4)$ over $\mathbb{C}$
with `u l = (l + 2 : ℂ)`, `z = 11`, and `y = 13`. -/
theorem exists_transferQuantumK_gr24_witness :
    ∃ (u : ℕ → ℂ) (z y : ℂ), (∀ j : Fin 4, u j.val ≠ 0) ∧ z ≠ 0 ∧ y ≠ 0 ∧
      (∀ η lam : BoxDiagram 2 (4 - 2),
        (restrictWeight 2 4 (by omega) (twistedTransferPoly 4 z u) η lam).natDegree ≤ 2) ∧
      ((-1 : ℂ) ^ (4 - 2) * ∏ j : Fin 4, u j.val) •
        (restrictWeight 2 4 (by omega) (twistedTransferPoly 4 z u)).map (fun p ↦ p.coeff 2) =
          kQuantumMultMat 2 4 (by omega) u z ∧
      restrictWeight 2 4 (by omega) (twistedTransferMatrix 4 z y (fun j ↦ u j.val)) *
          kQuantumMultMat 2 4 (by omega) u z =
        kQuantumMultMat 2 4 (by omega) u z *
          restrictWeight 2 4 (by omega) (twistedTransferMatrix 4 z y (fun j ↦ u j.val)) ∧
      kQuantumMultMat 2 4 (by omega) u z gr24Part10 gr24Part00 ≠ 0 ∧
      kQuantumMultMat 2 4 (by omega) u z gr24Part10 gr24Part22 ≠ 0 ∧
      restrictWeight 2 4 (by omega) (twistedTransferMatrix 4 z y (fun j ↦ u j.val))
          gr24Part00 gr24Part00 ≠
        restrictWeight 2 4 (by omega) (twistedTransferMatrix 4 z y (fun j ↦ u j.val))
          gr24Part22 gr24Part22 := by
  let u : ℕ → ℂ := fun l ↦ ((l + 2 : ℕ) : ℂ)
  let z : ℂ := 11; let y : ℂ := 13
  have hu : ∀ j : Fin 4, u j.val ≠ 0 := fun j ↦ Nat.cast_ne_zero.mpr (by omega)
  refine ⟨u, z, y, hu, by norm_num [z], by norm_num [y],
    natDegree_restrictWeight_twistedTransferPoly_le 2 4 (by omega) z u,
    coeff_restrictWeight_twistedTransferPoly 2 4 (by omega) (by omega) u hu z,
    restrictWeight_twistedTransferMatrix_comm_kQuantumMultMat 2 4 (by omega) u hu z y, ?_, ?_, ?_⟩
  · rw [← qkMOperator_basisVec_apply, qkMOperator_gr24_00]
    have hne0 : gr24Part10 ≠ gr24Part00 := fun h ↦ by
      simpa [subsetFinset_gr24Part10, subsetFinset_gr24Part00] using
        congrArg (fun d ↦ (2 : Fin 4) ∈ subsetFinset (by omega : 2 ≤ 4) d) h
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, basisVec_self, basisVec_of_ne hne0]
    dsimp [u]; norm_num
  · rw [← qkMOperator_basisVec_apply, qkMOperator_gr24_22]
    have hne2 : gr24Part10 ≠ gr24Part22 := fun h ↦ by
      simpa [subsetFinset_gr24Part10, subsetFinset_gr24Part22] using
        congrArg (fun d ↦ (0 : Fin 4) ∈ subsetFinset (by omega : 2 ≤ 4) d) h
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, basisVec_self, basisVec_of_ne hne2]
    dsimp [u, z]; norm_num
  · rw [restrictWeight_apply, restrictWeight_apply, twistedTransferMatrix_gr24_diag_00,
      twistedTransferMatrix_gr24_diag_22]
    dsimp [u, y]; norm_num

end Papers.arxiv_2510_21653
