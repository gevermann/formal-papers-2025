module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02442.Defs
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Reducing Multi-Variable Boolean Sums to Two Variables

Formalization of Section 4 (`boolean_sum.tex:901-1019`) and Lemma 5 (`lem:two_vars`,
`boolean_sum.tex:313-315`) of Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, and
Amir Yehudayoff, *The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`).

## Main results

* `Papers.arxiv_2502_02442.iterBoolSum_pair_mul_eqSumFilter`: Observation 9
  (`boolean_sum.tex:911-920`), replacing a Boolean sum `Σ_S f` over `m` variables by `m`
  two-variable Boolean sums `Σ_{x_1, y_1} ... Σ_{x_m, y_m} (g(y) * f)`.
* `Papers.arxiv_2502_02442.det_eqIndicatorMatrixDet`: Observation 10
  (`boolean_sum.tex:926-993`), the explicit `2m × 2m` matrix `A` with entries in
  `{y_1, ..., y_m, 0, 1, -1}` (each `y_i` appearing once) satisfying
  `det(A) = ∏ y_i + ∏ (1 - y_i)`.
* `Papers.arxiv_2502_02442.perm_eqIndicatorMatrixPerm`: Section 4 Remark
  (`boolean_sum.tex:995-1004`), the corresponding `2m × 2m` permanent matrix satisfying
  `perm(A_perm) = ∏ y_i + ∏ (1 - y_i)`.
* `Papers.arxiv_2502_02442.sufficientBoolSumVars_two_detFamily`,
  `Papers.arxiv_2502_02442.sufficientBoolSumVars_two_permFamily`: Lemma 5 (`lem:two_vars`),
  two variable instances suffice for Boolean sums of `det` and `perm` over any nontrivial
  commutative ring.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib.Circuits.Arithmetic MvPolynomial Matrix Finset

/-! ### Observation 9: Filtering `2^m` Boolean assignments down to all-0 and all-1 -/

section Obs9

/-- The equality-indicator polynomial `g(y) = (∏ i, y_i) + (∏ i, (1 - y_i))` from Observation 9
(`boolean_sum.tex:914`). -/
noncomputable def eqSumFilterPoly (K : Type*) [CommRing K] {σ : Type*} {m : ℕ} (y : Fin m → σ) :
    MvPolynomial σ K :=
  (∏ i : Fin m, X (y i)) + (∏ i : Fin m, (1 - X (y i)))

/-- Expansion of `eqSumFilterPoly` as a sum of two products. -/
theorem eqSumFilterPoly_eq (K : Type*) [CommRing K] {σ : Type*} {m : ℕ} (y : Fin m → σ) :
    eqSumFilterPoly K y = (∏ i : Fin m, X (y i)) + (∏ i : Fin m, (1 - X (y i))) := by
  rfl

variable {K : Type*} [CommRing K] {σ : Type*}

/-- Two substitutions agreeing on every variable in `P.vars` produce the same projection of `P`. -/
private theorem projection_congr_vars {τ : Type*} {ρ₁ ρ₂ : σ → τ ⊕ K} {P : MvPolynomial σ K}
    (h : ∀ i ∈ P.vars, ρ₁ i = ρ₂ i) :
    projection ρ₁ P = projection ρ₂ P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [projection, projection, aeval_monomial, aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hmem : i ∈ P.vars := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def]
    exact Multiset.mem_of_le (Finset.le_sup (f := fun s => s.toMultiset) hd)
      ((Finsupp.mem_toMultiset d i).2 hi)
  dsimp only
  rw [h i hmem]

/-- **Observation 9 (`boolean_sum.tex:911-920`)**: for `S = {x_1, ..., x_m}` and fresh variables
`y_1, ..., y_m` not occurring in `f`,
`Σ_{{x_1, y_1}} ... Σ_{{x_m, y_m}} (g(y) * f) = Σ_S f`. -/
theorem iterBoolSum_pair_mul_eqSumFilter [DecidableEq σ] {m : ℕ}
    (x y : Fin m → σ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (f : MvPolynomial σ K) (hyf : ∀ i, y i ∉ f.vars) :
    iterBoolSum (List.ofFn fun i : Fin m => ({x i, y i} : Finset σ))
        (eqSumFilterPoly K y * f) =
      boolSumOn (Finset.univ.image x) f := by
  classical
  cases m with
  | zero =>
    have himg : (Finset.univ.image x : Finset σ) = ∅ := by simp
    rw [List.ofFn_zero, iterBoolSum_nil, himg, boolSumOn_empty, eqSumFilterPoly]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, map_ofNat]
    ring
  | succ m =>
    let pairs : List (Finset σ) := List.ofFn fun i : Fin (m + 1) => ({x i, y i} : Finset σ)
    have hdisj : pairs.Pairwise Disjoint := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [pairs, List.getElem_ofFn, Finset.disjoint_left, mem_insert, mem_singleton]
      have hne : (⟨i, by simpa [pairs] using hi⟩ : Fin (m + 1)) ≠
          ⟨j, by simpa [pairs] using hj⟩ := by
        intro h; exact absurd (congrArg Fin.val h) (Nat.ne_of_lt hij)
      rintro v (rfl | rfl) (h | h)
      · exact hne (hx h)
      · exact hxy _ _ h
      · exact hxy _ _ h.symm
      · exact hne (hy h)
    rw [iterBoolSum_eq_sum_bool pairs hdisj]
    let eLen : Fin pairs.length ≃ Fin (m + 1) := finCongr (List.length_ofFn ..)
    let eB : (Fin (m + 1) → Bool) ≃ (Fin pairs.length → Bool) :=
      Equiv.arrowCongr eLen.symm (Equiv.refl Bool)
    rw [← eB.sum_comp]
    let bTrue : Fin (m + 1) → Bool := fun _ => true
    let bFalse : Fin (m + 1) → Bool := fun _ => false
    have hTF : bTrue ≠ bFalse := fun h => by
      have := congrFun h 0
      simp [bTrue, bFalse] at this
    have hfilter (b : Fin (m + 1) → Bool) :
        projection (multiSubstConst pairs (eB b)) (eqSumFilterPoly K y) =
          (if b = bTrue then 1 else 0) + (if b = bFalse then 1 else 0) := by
      simp only [eqSumFilterPoly, map_add, map_prod, map_sub, map_one, projection_X]
      have hy_val (i : Fin (m + 1)) :
          multiSubstConst (K := K) pairs (eB b) (y i) = Sum.inr (bif b i then 1 else 0) := by
        have hmem : y i ∈ pairs[eLen.symm i] := by
          simp only [pairs, Fin.getElem_fin, List.getElem_ofFn, eLen, finCongr_symm,
            finCongr_apply, Fin.val_cast, Fin.eta, mem_insert, mem_singleton, or_true]
        rw [multiSubstConst_eq_inr hdisj _ (eLen.symm i) hmem]
        simp [eB, Equiv.arrowCongr]
      simp_rw [hy_val, Sum.elim_inr]
      congr 1
      · by_cases hb : b = bTrue
        · subst hb
          simp only [bTrue, Bool.cond_true, map_one, Finset.prod_const_one, ↓reduceIte]
        · rw [ite_eq_right_iff.2 fun h => absurd h hb]
          have hex : ∃ i : Fin (m + 1), b i = false := by
            by_contra hall
            push Not at hall
            apply hb
            funext i
            cases hbi : b i
            · exact absurd hbi (hall i)
            · rfl
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
      · by_cases hb : b = bFalse
        · subst hb
          simp only [bFalse, Bool.cond_false, map_zero, sub_zero, Finset.prod_const_one, ↓reduceIte]
        · rw [ite_eq_right_iff.2 fun h => absurd h hb]
          have hex : ∃ i : Fin (m + 1), b i = true := by
            by_contra hall
            push Not at hall
            apply hb
            funext i
            cases hbi : b i
            · rfl
            · exact absurd hbi (hall i)
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    have hterm (b : Fin (m + 1) → Bool) :
        projection (multiSubstConst pairs (eB b)) (eqSumFilterPoly K y * f) =
          ((if b = bTrue then 1 else 0) + (if b = bFalse then 1 else 0)) *
            projection (multiSubstConst pairs (eB b)) f := by
      rw [map_mul, hfilter b]
    simp_rw [hterm]
    have hcollapse :
        (∑ b : Fin (m + 1) → Bool,
            ((if b = bTrue then 1 else 0) + (if b = bFalse then 1 else 0)) *
              projection (multiSubstConst pairs (eB b)) f) =
          projection (multiSubstConst pairs (eB bFalse)) f +
          projection (multiSubstConst pairs (eB bTrue)) f := by
      rw [← Finset.sum_subset (s₁ := ({bFalse, bTrue} : Finset (Fin (m + 1) → Bool)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair hTF.symm]
        simp [hTF, hTF.symm]
      · intro b _ hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
    rw [hcollapse, boolSumOn_eq]
    have hconst (c : Bool) :
        projection (multiSubstConst pairs (eB (fun _ => c))) f =
          projection (substSetConst (Finset.univ.image x) (bif c then 1 else 0)) f := by
      refine projection_congr_vars fun v hv => ?_
      by_cases hvx : v ∈ Finset.univ.image x
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvx
        have hmem : x i ∈ pairs[eLen.symm i] := by
          simp only [pairs, Fin.getElem_fin, List.getElem_ofFn, eLen, finCongr_symm,
            finCongr_apply, Fin.val_cast, Fin.eta, mem_insert, mem_singleton, true_or]
        rw [multiSubstConst_eq_inr hdisj _ (eLen.symm i) hmem, substSetConst_apply_mem hvx]
        simp [eB, Equiv.arrowCongr]
      · have hnot : ∀ j : Fin pairs.length, v ∉ pairs[j] := by
          intro j hj
          simp only [pairs, Fin.getElem_fin, List.getElem_ofFn, mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact hvx (Finset.mem_image.2 ⟨⟨j.1, by simpa [pairs] using j.2⟩, mem_univ _, rfl⟩)
          · exact hyf ⟨j.1, by simpa [pairs] using j.2⟩ hv
        rw [multiSubstConst_eq_inl _ hnot, substSetConst_apply_notMem hvx]
    simpa [bFalse, bTrue] using congrArg₂ (· + ·) (hconst false) (hconst true)

end Obs9

/-! ### Observation 10 and Remark: Explicit `2m × 2m` `det` and `perm` matrices for `g(y)` -/

section Obs10

variable {R : Type*} [CommRing R]

/-- The cyclic predecessor map on `Fin (m + 1)`. -/
private def prevFin (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) :=
  if h : j.1 = 0 then ⟨m, by omega⟩ else ⟨j.1 - 1, by omega⟩

private theorem prevFin_apply_zero (m : ℕ) :
    prevFin m ⟨0, by omega⟩ = ⟨m, by omega⟩ := by
  simp [prevFin]

private theorem prevFin_apply_pos (m : ℕ) (j : Fin (m + 1)) (hj : 0 < j.1) :
    prevFin m j = ⟨j.1 - 1, by omega⟩ := by
  simp [prevFin, show j.1 ≠ 0 by omega]

/-- The `(m + 1)`-cycle permutation on `Fin (m + 1) × Fin 2` moving `(j, 0) ↦ (prevFin m j, 0)`
and fixing `(j, 1)`. -/
private def cycPerm (m : ℕ) : Equiv.Perm (Fin (m + 1) × Fin 2) where
  toFun p := if p.2 = 0 then (prevFin m p.1, 0) else p
  invFun p :=
    if p.2 = 0 then (if h : p.1.1 = m then ⟨0, by omega⟩ else ⟨p.1.1 + 1, by omega⟩, 0)
    else p
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, t⟩
    fin_cases t
    · dsimp only
      have h02 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      rw [h02]
      simp only [↓reduceIte]
      by_cases h0 : j = 0
      · subst h0; simp [prevFin]
      · simp only [prevFin, h0, ↓reduceDIte]
        have hne : j - 1 ≠ m := by omega
        simp only [hne, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · dsimp only
      have h12 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [h12]
      simp
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, t⟩
    fin_cases t
    · dsimp only
      have h02 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      rw [h02]
      simp only [↓reduceIte]
      by_cases hm : j = m
      · subst hm; simp [prevFin]
      · simp only [hm, ↓reduceDIte, prevFin]
        have hne : j + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp)) rfl
    · dsimp only
      have h12 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [h12]
      simp

/-- Product of `k` adjacent swaps `swap ((0,0),(1,0)) ... swap ((k-1,0),(k,0))`, giving `cycPerm m`
at `k = m` with sign `(-1)^m`. -/
private def cycSwapProd (m : ℕ) : (k : ℕ) → k ≤ m → Equiv.Perm (Fin (m + 1) × Fin 2)
  | 0, _ => 1
  | k + 1, hk =>
    Equiv.swap (⟨k, by omega⟩, (0 : Fin 2)) (⟨k + 1, by omega⟩, (0 : Fin 2)) *
      cycSwapProd m k (by omega)

private theorem cycSwapProd_apply (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ m) (p : Fin (m + 1) × Fin 2),
    cycSwapProd m k hk p =
      if p.2 = 0 then
        if p.1.1 = 0 then (⟨k, by omega⟩, 0)
        else if p.1.1 ≤ k then (⟨p.1.1 - 1, by omega⟩, 0)
        else p
      else p := by
  intro k hk
  induction k with
  | zero =>
    intro ⟨⟨j, hj⟩, t⟩
    fin_cases t
    · simp only [cycSwapProd, Equiv.Perm.one_apply, Fin.isValue]
      by_cases h0 : j = 0
      · subst h0; simp
      · simp [h0]
    · simp [cycSwapProd]
  | succ k ih =>
    intro ⟨⟨j, hj⟩, t⟩
    dsimp only [cycSwapProd]
    rw [Equiv.Perm.mul_apply, ih (by omega)]
    fin_cases t
    · change (Equiv.swap _ _) (if (0 : Fin 2) = 0 then _ else _) = if (0 : Fin 2) = 0 then _ else _
      simp only [↓reduceIte]
      by_cases h0 : j = 0
      · simp [h0]
      · by_cases hlek : j ≤ k
        · have hle' : j ≤ k + 1 := by omega
          have hne1 : ((⟨j - 1, by omega⟩ : Fin (m + 1)), (0 : Fin 2)) ≠ (⟨k, by omega⟩, 0) := by
            intro h
            have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
          have hne2 :
              ((⟨j - 1, by omega⟩ : Fin (m + 1)), (0 : Fin 2)) ≠ (⟨k + 1, by omega⟩, 0) := by
            intro h
            have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
          simp [h0, hlek, hle', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hjk : j = k + 1
          · subst hjk
            simp [show ¬(k + 1 ≤ k) by omega]
          · have hne1 : ((⟨j, hj⟩ : Fin (m + 1)), (0 : Fin 2)) ≠ (⟨k, by omega⟩, 0) := by
              intro h
              have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
            have hne2 : ((⟨j, hj⟩ : Fin (m + 1)), (0 : Fin 2)) ≠ (⟨k + 1, by omega⟩, 0) := by
              intro h
              have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
            simp [h0, hlek, show ¬(j ≤ k + 1) by omega, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · change (Equiv.swap _ _) (if (1 : Fin 2) = 0 then _ else _) = if (1 : Fin 2) = 0 then _ else _
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private theorem cycPerm_eq_cycSwapProd (m : ℕ) : cycPerm m = cycSwapProd m m le_rfl := by
  apply Equiv.ext
  rintro ⟨⟨j, hj⟩, t⟩
  rw [cycSwapProd_apply]
  fin_cases t
  · dsimp only [cycPerm]
    have h02 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [h02]
    simp only [↓reduceIte, prevFin]
    by_cases h0 : j = 0
    · simp [h0]
    · simp [h0, show j ≤ m by omega]
  · simp [cycPerm]

private theorem sign_cycPerm (m : ℕ) : Equiv.Perm.sign (cycPerm m) = (-1 : ℤˣ) ^ m := by
  rw [cycPerm_eq_cycSwapProd]
  suffices ∀ (k : ℕ) (hk : k ≤ m), Equiv.Perm.sign (cycSwapProd m k hk) = (-1 : ℤˣ) ^ k from
    this m le_rfl
  intro k hk
  induction k with
  | zero => simp [cycSwapProd]
  | succ k ih =>
    have hne : ((⟨k, by omega⟩ : Fin (m + 1)), (0 : Fin 2)) ≠ (⟨k + 1, by omega⟩, 0) := by
      intro h; have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
    rw [cycSwapProd, map_mul, Equiv.Perm.sign_swap hne, ih (by omega), pow_succ, mul_comm]

/-- Block-diagonal permutation on `Fin (m + 1) × Fin 2` that swaps `(i, 0) ↔ (i, 1)` when `b i` is
true and fixes block `i` otherwise. -/
private def blockPerm {m : ℕ} (b : Fin (m + 1) → Bool) : Equiv.Perm (Fin (m + 1) × Fin 2) where
  toFun p := (p.1, if b p.1 then 1 - p.2 else p.2)
  invFun p := (p.1, if b p.1 then 1 - p.2 else p.2)
  left_inv p := by
    rcases p with ⟨i, t⟩
    by_cases h : b i = true <;> fin_cases t <;> simp [h]
  right_inv p := by
    rcases p with ⟨i, t⟩
    by_cases h : b i = true <;> fin_cases t <;> simp [h]

private def blockSwapProd {m : ℕ} (b : Fin (m + 1) → Bool) :
    (k : ℕ) → k ≤ m + 1 → Equiv.Perm (Fin (m + 1) × Fin 2)
  | 0, _ => 1
  | k + 1, hk =>
    (if b ⟨k, by omega⟩ then Equiv.swap (⟨k, by omega⟩, (0 : Fin 2)) (⟨k, by omega⟩, 1) else 1) *
      blockSwapProd b k (by omega)

private theorem blockSwapProd_apply {m : ℕ} (b : Fin (m + 1) → Bool) :
    ∀ (k : ℕ) (hk : k ≤ m + 1) (p : Fin (m + 1) × Fin 2),
      blockSwapProd b k hk p =
        if p.1.1 < k then (p.1, if b p.1 then 1 - p.2 else p.2) else p := by
  intro k hk
  induction k with
  | zero => intro p; simp [blockSwapProd]
  | succ k ih =>
    intro ⟨⟨j, hj⟩, t⟩
    dsimp only [blockSwapProd]
    rw [Equiv.Perm.mul_apply, ih (by omega)]
    by_cases hlt : j < k
    · have hlt' : j < k + 1 := by omega
      have hne0 : ∀ t' : Fin 2, ((⟨j, hj⟩ : Fin (m + 1)), t') ≠ (⟨k, by omega⟩, 0) := fun _ h => by
        have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
      have hne1 : ∀ t' : Fin 2, ((⟨j, hj⟩ : Fin (m + 1)), t') ≠ (⟨k, by omega⟩, 1) := fun _ h => by
        have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
      simp only [hlt, hlt', ↓reduceIte]
      by_cases hbk : b ⟨k, by omega⟩ = true
      · simp only [hbk, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne (hne0 _) (hne1 _)
      · simp [hbk]
    · by_cases hjk : j = k
      · subst hjk
        simp only [hlt, Nat.lt_succ_self, ↓reduceIte]
        by_cases hbk : b ⟨j, hj⟩ = true
        · fin_cases t <;> simp [hbk]
        · simp [hbk]
      · have hnot : ¬(j < k + 1) := by omega
        have hne0 : ((⟨j, hj⟩ : Fin (m + 1)), t) ≠ (⟨k, by omega⟩, 0) := fun h => by
          have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
        have hne1 : ((⟨j, hj⟩ : Fin (m + 1)), t) ≠ (⟨k, by omega⟩, 1) := fun h => by
          have := congrArg (fun q : Fin (m + 1) × Fin 2 => q.1.1) h; dsimp at this; omega
        simp only [hlt, hnot, ↓reduceIte]
        by_cases hbk : b ⟨k, by omega⟩ = true
        · simp only [hbk, ↓reduceIte]
          exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
        · simp [hbk]

private theorem sign_blockPerm {m : ℕ} (b : Fin (m + 1) → Bool) :
    Equiv.Perm.sign (blockPerm b) = ∏ i : Fin (m + 1), if b i then (-1 : ℤˣ) else 1 := by
  have heq : blockPerm b = blockSwapProd b (m + 1) le_rfl := by
    apply Equiv.ext
    rintro ⟨⟨j, hj⟩, t⟩
    rw [blockSwapProd_apply]
    simp [blockPerm, hj]
  rw [heq]
  suffices h : ∀ (k : ℕ) (hk : k ≤ m + 1),
      Equiv.Perm.sign (blockSwapProd b k hk) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k),
          if b i then (-1 : ℤˣ) else 1 by
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) => i.1 < m + 1) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.2
    rw [h (m + 1) le_rfl, hfilt]
  intro k hk
  induction k with
  | zero => simp [blockSwapProd]
  | succ k ih =>
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k) := by
      ext ⟨j, hj⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, by omega⟩ : Fin (m + 1)) ∉
        Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k) := by simp
    rw [hfilt, Finset.prod_insert hnot, blockSwapProd, map_mul, ih (by omega)]
    congr 1
    split_ifs
    · exact Equiv.Perm.sign_swap (by simp)
    · simp

/-- Support dichotomy for the cycle-and-block matrices (`m ≥ 1`): any permutation supported on
columns `(j, 1) ↦ {(j, 0), (j, 1)}` and `(j, 0) ↦ {(j, 0), (j, 1), (prevFin m j, 0)}` is either
`cycPerm m` or `blockPerm b` for a unique `b : Fin (m + 1) → Bool`. -/
private theorem perm_support_dichotomy {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1) × Fin 2))
    (h1 : ∀ j : Fin (m + 1), σ (j, 1) = (j, 0) ∨ σ (j, 1) = (j, 1))
    (h0 : ∀ j : Fin (m + 1),
      σ (j, 0) = (j, 0) ∨ σ (j, 0) = (j, 1) ∨ σ (j, 0) = (prevFin m j, 0)) :
    σ = cycPerm m ∨ ∃ b : Fin (m + 1) → Bool, σ = blockPerm b := by
  have hprev_ne (j : Fin (m + 1)) : prevFin m j ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [prevFin] at hv
    split_ifs at hv with h0
    · dsimp at hv; omega
    · dsimp at hv; omega
  by_cases hcyc : ∃ j₀ : Fin (m + 1), σ (j₀, 0) = (prevFin m j₀, 0)
  · left
    obtain ⟨j₀, hj₀⟩ := hcyc
    have hstep (j : Fin (m + 1)) (h : σ (j, 0) = (prevFin m j, 0)) :
        σ (prevFin m j, 1) = (prevFin m j, 1) ∧
          σ (prevFin m j, 0) = (prevFin m (prevFin m j), 0) := by
      have h1' : σ (prevFin m j, 1) = (prevFin m j, 1) := by
        rcases h1 (prevFin m j) with hbad | hok
        · exfalso
          have := σ.injective (hbad.trans h.symm)
          simp at this
        · exact hok
      refine ⟨h1', ?_⟩
      rcases h0 (prevFin m j) with hbad1 | hbad2 | hok
      · exfalso
        have := σ.injective (hbad1.trans h.symm)
        exact hprev_ne j (congrArg Prod.fst this)
      · exfalso
        have := σ.injective (hbad2.trans h1'.symm)
        simp at this
      · exact hok
    have hiter : ∀ k : ℕ, σ ((prevFin m)^[k] j₀, 0) = (prevFin m ((prevFin m)^[k] j₀), 0) := by
      intro k
      induction k with
      | zero => simpa using hj₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ ih).2
    have hval_iter : ∀ k : ℕ, ((prevFin m)^[k] j₀).1 =
        (j₀.1 + (m + 1) - k % (m + 1)) % (m + 1) := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero_apply, Nat.zero_mod, Nat.sub_zero,
          Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        simp only [prevFin]
        have hklt : k % (m + 1) < m + 1 := Nat.mod_lt k (Nat.succ_pos m)
        have hstepMod : (k + 1) % (m + 1) =
            if k % (m + 1) + 1 = m + 1 then 0 else k % (m + 1) + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
          split_ifs with heq
          · rw [heq, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        have hrem1 : (j₀.1 + (m + 1) - k % (m + 1)) % (m + 1) =
            if k % (m + 1) ≤ j₀.1 then j₀.1 - k % (m + 1)
            else j₀.1 + (m + 1) - k % (m + 1) := by
          split_ifs with hle
          · have : j₀.1 + (m + 1) - k % (m + 1) = (j₀.1 - k % (m + 1)) + (m + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j₀.2; omega)]
          · exact Nat.mod_eq_of_lt (by have := j₀.2; omega)
        have hrem2 : (j₀.1 + (m + 1) - (k + 1) % (m + 1)) % (m + 1) =
            if (k + 1) % (m + 1) ≤ j₀.1 then j₀.1 - (k + 1) % (m + 1)
            else j₀.1 + (m + 1) - (k + 1) % (m + 1) := by
          have hk1lt : (k + 1) % (m + 1) < m + 1 := Nat.mod_lt (k + 1) (Nat.succ_pos m)
          split_ifs with hle
          · have : j₀.1 + (m + 1) - (k + 1) % (m + 1) =
                (j₀.1 - (k + 1) % (m + 1)) + (m + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j₀.2; omega)]
          · exact Nat.mod_eq_of_lt (by have := j₀.2; omega)
        rw [hrem2, hstepMod]
        split_ifs at hrem1 ih ⊢ <;> dsimp only at * <;> have := j₀.2 <;> omega
    have hall0 : ∀ j : Fin (m + 1), σ (j, 0) = (prevFin m j, 0) := by
      intro j
      let k : ℕ := (j₀.1 + (m + 1) - j.1) % (m + 1)
      have hk_eq : (prevFin m)^[k] j₀ = j := by
        ext
        rw [hval_iter k]
        have hklt : k < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        rw [Nat.mod_eq_of_lt hklt]
        have hk_val : k = if j.1 ≤ j₀.1 then j₀.1 - j.1 else j₀.1 + (m + 1) - j.1 := by
          dsimp only [k]
          split_ifs with hle
          · have : j₀.1 + (m + 1) - j.1 = (j₀.1 - j.1) + (m + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j₀.2; omega)]
          · exact Nat.mod_eq_of_lt (by have := j₀.2; omega)
        rw [hk_val]
        split_ifs with hle
        · have : j₀.1 + (m + 1) - (j₀.1 - j.1) = j.1 + (m + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have : j₀.1 + (m + 1) - (j₀.1 + (m + 1) - j.1) = j.1 := by have := j.2; omega
          rw [this, Nat.mod_eq_of_lt j.2]
      rw [← hk_eq]
      exact hiter k
    have hall1 : ∀ j : Fin (m + 1), σ (j, 1) = (j, 1) := by
      intro j
      let j' : Fin (m + 1) := if h : j.1 = m then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hj' : prevFin m j' = j := by
        ext
        simp only [prevFin, j']
        split_ifs <;> dsimp at * <;> omega
      rw [← hj']
      exact (hstep j' (hall0 j')).1
    apply Equiv.ext
    rintro ⟨j, t⟩
    fin_cases t
    · simp [cycPerm, hall0 j]
    · simp [cycPerm, hall1 j]
  · right
    push Not at hcyc
    let b : Fin (m + 1) → Bool := fun j => decide (σ (j, 0) = (j, 1))
    refine ⟨b, ?_⟩
    apply Equiv.ext
    rintro ⟨j, t⟩
    have h0j : σ (j, 0) = (j, 0) ∨ σ (j, 0) = (j, 1) := by
      rcases h0 j with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · exact absurd hc (hcyc j)
    fin_cases t
    · rcases h0j with ha | hb
      · simp [blockPerm, b, ha]
      · simp [blockPerm, b, hb]
    · rcases h0j with ha | hb
      · rcases h1 j with h1a | h1b
        · exfalso; have := σ.injective (h1a.trans ha.symm); simp at this
        · simp [blockPerm, b, ha, h1b]
      · rcases h1 j with h1a | h1b
        · simp [blockPerm, b, hb, h1a]
        · exfalso; have := σ.injective (h1b.trans hb.symm); simp at this

/-- The `2(m + 1) × 2(m + 1)` determinant matrix `A` from Observation 10
(`boolean_sum.tex:926-993`), indexed by `Fin (m + 1) × Fin 2`. -/
def eqIndicatorMatrixDet (m : ℕ) (y : Fin (m + 1) → R) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R :=
  if m = 0 then
    Matrix.of fun p q =>
      match p.2, q.2 with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => y p.1
  else
    Matrix.of fun p q =>
      if p.1 = q.1 then
        match p.2, q.2 with
        | 0, 0 => -1
        | 0, 1 => 1
        | 1, 0 => -1
        | 1, 1 => y p.1
      else if p.2 = 0 ∧ q.2 = 0 ∧ p.1 = prevFin m q.1 then
        if q.1.1 = 0 then 1 else -1
      else 0

/-- The `2(m + 1) × 2(m + 1)` permanent matrix from Section 4 Remark (`boolean_sum.tex:995-1004`),
indexed by `Fin (m + 1) × Fin 2`. -/
def eqIndicatorMatrixPerm (m : ℕ) (y : Fin (m + 1) → R) :
    Matrix (Fin (m + 1) × Fin 2) (Fin (m + 1) × Fin 2) R :=
  if m = 0 then
    Matrix.of fun p q =>
      match p.2, q.2 with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => y p.1
  else
    Matrix.of fun p q =>
      if p.1 = q.1 then
        match p.2, q.2 with
        | 0, 0 => -1
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => y p.1
      else if p.2 = 0 ∧ q.2 = 0 ∧ p.1 = prevFin m q.1 then 1
      else 0

/-- **Observation 10 (`boolean_sum.tex:926-993`)**:
`det(eqIndicatorMatrixDet m y) = (∏ i, y i) + (∏ i, (1 - y i))`. -/
theorem det_eqIndicatorMatrixDet (m : ℕ) (y : Fin (m + 1) → R) :
    (eqIndicatorMatrixDet m y).det = (∏ i : Fin (m + 1), y i) + (∏ i : Fin (m + 1), (1 - y i)) := by
  classical
  cases m with
  | zero =>
    let e : Fin 2 ≃ Fin 1 × Fin 2 :=
      { toFun := fun t => (0, t)
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨i, t⟩ => by fin_cases i; rfl }
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp [eqIndicatorMatrixDet, e]
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hprev_ne (j : Fin (m + 2)) : prevFin (m + 1) j ≠ j := by
      intro h; have hv := congrArg Fin.val h; simp only [prevFin] at hv
      split_ifs at hv <;> dsimp at hv <;> omega
    let A := eqIndicatorMatrixDet (m + 1) y
    let S : Finset (Equiv.Perm (Fin (m + 2) × Fin 2)) :=
      insert (cycPerm (m + 1)) (univ.image (blockPerm (m := m + 1)))
    have hcyc_not : cycPerm (m + 1) ∉ univ.image (blockPerm (m := m + 1)) := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro b hb
      have h0 := Equiv.congr_fun hb (⟨0, by omega⟩, 0)
      have hv := congrArg (fun p : Fin (m + 2) × Fin 2 => p.1.1) h0
      simp [cycPerm, blockPerm, prevFin] at hv
    have hblock_inj : Function.Injective (blockPerm (m := m + 1)) := by
      intro b₁ b₂ h
      funext i
      have hi := Equiv.congr_fun h (i, 0)
      have hv := congrArg Prod.snd hi
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [blockPerm, hb1, hb2] at hv ⊢
    rw [Matrix.det_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_insert hcyc_not, Finset.sum_image (fun _ _ _ _ h => hblock_inj h)]
      congr 1
      · -- Cycle term: `sign (cycPerm (m + 1)) • ∏ p, A (cycPerm (m + 1) p) p = ∏ i, y i`
        rw [sign_cycPerm (m + 1), Fintype.prod_prod_type]
        have hpair :
            (∏ j : Fin (m + 2), ∏ t : Fin 2, A (cycPerm (m + 1) (j, t)) (j, t)) =
              ∏ j : Fin (m + 2), (if j.1 = 0 then (1 : R) else -1) * y j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fin.prod_univ_two]
          simp only [A, eqIndicatorMatrixDet, Nat.succ_ne_zero, ↓reduceIte, Matrix.of_apply,
            cycPerm, Equiv.coe_fn_mk, hprev_ne j, Fin.isValue, one_ne_zero, and_self]
        rw [hpair, Finset.prod_mul_distrib]
        have hsigns :
            (∏ j : Fin (m + 2), if j.1 = 0 then (1 : R) else -1) = (-1 : R) ^ (m + 1) := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ (0 : Fin (m + 2)))]
          have hrest : (∏ j ∈ univ.erase (0 : Fin (m + 2)), if j.1 = 0 then (1 : R) else -1) =
              ∏ _j ∈ univ.erase (0 : Fin (m + 2)), (-1 : R) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j.1 ≠ 0 := fun h => ne_of_mem_erase hj (Fin.ext h)
            simp [hne]
          rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          simp
        rw [hsigns, Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg,
          Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow]
        simp
      · -- Block terms: `∑ b, sign (blockPerm b) • ∏ p, A (blockPerm b p) p = ∏ i, (1 - y i)`
        have hblk :
            (∑ b : Fin (m + 2) → Bool,
              Equiv.Perm.sign (blockPerm b) • ∏ p : Fin (m + 2) × Fin 2, A (blockPerm b p) p) =
              ∑ b : Fin (m + 2) → Bool, ∏ i : Fin (m + 2), if b i then (1 : R) else -y i := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sign_blockPerm, Fintype.prod_prod_type, Units.smul_def, zsmul_eq_mul]
          have hcoe : (↑(∏ i : Fin (m + 2), if b i then (-1 : ℤˣ) else 1) : ℤ) =
              ∏ i : Fin (m + 2), (↑(if b i then (-1 : ℤˣ) else 1) : ℤ) :=
            map_prod (Units.coeHom ℤ) _ _
          rw [hcoe, Int.cast_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fin.prod_univ_two]
          cases hbi : b i <;> simp [A, eqIndicatorMatrixDet, blockPerm, hbi]
        rw [hblk,
          ← Fintype.prod_sum (fun (i : Fin (m + 2)) (c : Bool) => if c then (1 : R) else -y i)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool]
        simp [sub_eq_add_neg]
    · intro σ _ hnot
      suffices ∏ p : Fin (m + 2) × Fin 2, A (σ p) p = 0 by rw [this, smul_zero]
      by_contra hne
      have hnz : ∀ p : Fin (m + 2) × Fin 2, A (σ p) p ≠ 0 := fun p hp =>
        hne (Finset.prod_eq_zero (mem_univ p) hp)
      have h1 : ∀ j : Fin (m + 2), σ (j, 1) = (j, 0) ∨ σ (j, 1) = (j, 1) := by
        intro j
        have h := hnz (j, 1)
        rcases hσ : σ (j, 1) with ⟨r, t⟩
        rw [hσ] at h
        by_cases hr : r = j
        · subst hr; fin_cases t <;> simp
        · exfalso; apply h; simp [A, eqIndicatorMatrixDet, hr]
      have h0 : ∀ j : Fin (m + 2),
          σ (j, 0) = (j, 0) ∨ σ (j, 0) = (j, 1) ∨ σ (j, 0) = (prevFin (m + 1) j, 0) := by
        intro j
        have h := hnz (j, 0)
        rcases hσ : σ (j, 0) with ⟨r, t⟩
        rw [hσ] at h
        by_cases hr : r = j
        · subst hr; fin_cases t <;> simp
        · right; right
          by_cases ht : t = 0 ∧ r = prevFin (m + 1) j
          · exact Prod.ext ht.2 ht.1
          · exfalso; apply h
            simp only [A, eqIndicatorMatrixDet, Nat.succ_ne_zero, ↓reduceIte, Matrix.of_apply, hr]
            rw [ite_eq_right_iff.2 fun hc => absurd ⟨hc.1, hc.2.2⟩ ht]
      rcases perm_support_dichotomy hm σ h1 h0 with rfl | ⟨b, rfl⟩
      · exact hnot (mem_insert_self _ _)
      · exact hnot (mem_insert_of_mem (mem_image.2 ⟨b, mem_univ _, rfl⟩))

/-- **Section 4 Remark (`boolean_sum.tex:995-1004`)**:
`perm(eqIndicatorMatrixPerm m y) = (∏ i, y i) + (∏ i, (1 - y i))`. -/
theorem perm_eqIndicatorMatrixPerm (m : ℕ) (y : Fin (m + 1) → R) :
    (eqIndicatorMatrixPerm m y).permanent =
      (∏ i : Fin (m + 1), y i) + (∏ i : Fin (m + 1), (1 - y i)) := by
  classical
  cases m with
  | zero =>
    let e : Fin 2 ≃ Fin 1 × Fin 2 :=
      { toFun := fun t => (0, t)
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨i, t⟩ => by fin_cases i; rfl }
    rw [← Matrix.permanent_submatrix_equiv e]
    have h2 (M : Matrix (Fin 2) (Fin 2) R) : M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
      change ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, M (σ i) i = _
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
        ext σ; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        rcases h0 : σ 0 with ⟨v0, hv0⟩; rcases h1 : σ 1 with ⟨v1, hv1⟩
        have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
        rw [h0, h1] at hne
        interval_cases v0 <;> interval_cases v1
        · exact absurd rfl hne
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; ext i; fin_cases i <;> simp [h0, h1]
        · exact absurd rfl hne
      have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
        have := Equiv.congr_fun h 0; simp at this
      rw [huniv, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
      simp
    rw [h2]
    simp [eqIndicatorMatrixPerm, e]
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hprev_ne (j : Fin (m + 2)) : prevFin (m + 1) j ≠ j := by
      intro h; have hv := congrArg Fin.val h; simp only [prevFin] at hv
      split_ifs at hv <;> dsimp at hv <;> omega
    let A := eqIndicatorMatrixPerm (m + 1) y
    let S : Finset (Equiv.Perm (Fin (m + 2) × Fin 2)) :=
      insert (cycPerm (m + 1)) (univ.image (blockPerm (m := m + 1)))
    have hcyc_not : cycPerm (m + 1) ∉ univ.image (blockPerm (m := m + 1)) := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro b hb
      have h0 := Equiv.congr_fun hb (⟨0, by omega⟩, 0)
      have hv := congrArg (fun p : Fin (m + 2) × Fin 2 => p.1.1) h0
      simp [cycPerm, blockPerm, prevFin] at hv
    have hblock_inj : Function.Injective (blockPerm (m := m + 1)) := by
      intro b₁ b₂ h
      funext i
      have hi := Equiv.congr_fun h (i, 0)
      have hv := congrArg Prod.snd hi
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [blockPerm, hb1, hb2] at hv ⊢
    change ∑ σ : Equiv.Perm (Fin (m + 2) × Fin 2), ∏ p, A (σ p) p = _
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_insert hcyc_not, Finset.sum_image (fun _ _ _ _ h => hblock_inj h)]
      congr 1
      · rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_two]
        simp [A, eqIndicatorMatrixPerm, cycPerm, hprev_ne j]
      · have hblk (b : Fin (m + 2) → Bool) :
            (∏ p : Fin (m + 2) × Fin 2, A (blockPerm b p) p) =
              ∏ i : Fin (m + 2), if b i then (1 : R) else -y i := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fin.prod_univ_two]
          cases hbi : b i <;> simp [A, eqIndicatorMatrixPerm, blockPerm, hbi]
        simp_rw [hblk]
        rw [← Fintype.prod_sum (fun (i : Fin (m + 2)) (c : Bool) => if c then (1 : R) else -y i)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool]
        simp [sub_eq_add_neg]
    · intro σ _ hnot
      by_contra hne
      have hnz : ∀ p : Fin (m + 2) × Fin 2, A (σ p) p ≠ 0 := fun p hp =>
        hne (Finset.prod_eq_zero (mem_univ p) hp)
      have h1 : ∀ j : Fin (m + 2), σ (j, 1) = (j, 0) ∨ σ (j, 1) = (j, 1) := by
        intro j
        have h := hnz (j, 1)
        rcases hσ : σ (j, 1) with ⟨r, t⟩
        rw [hσ] at h
        by_cases hr : r = j
        · subst hr; fin_cases t <;> simp
        · exfalso; apply h; simp [A, eqIndicatorMatrixPerm, hr]
      have h0 : ∀ j : Fin (m + 2),
          σ (j, 0) = (j, 0) ∨ σ (j, 0) = (j, 1) ∨ σ (j, 0) = (prevFin (m + 1) j, 0) := by
        intro j
        have h := hnz (j, 0)
        rcases hσ : σ (j, 0) with ⟨r, t⟩
        rw [hσ] at h
        by_cases hr : r = j
        · subst hr; fin_cases t <;> simp
        · right; right
          by_cases ht : t = 0 ∧ r = prevFin (m + 1) j
          · exact Prod.ext ht.2 ht.1
          · exfalso; apply h
            simp only [A, eqIndicatorMatrixPerm, Nat.succ_ne_zero, ↓reduceIte, Matrix.of_apply, hr]
            rw [ite_eq_right_iff.2 fun hc => absurd ⟨hc.1, hc.2.2⟩ ht]
      rcases perm_support_dichotomy hm σ h1 h0 with rfl | ⟨b, rfl⟩
      · exact hnot (mem_insert_self _ _)
      · exact hnot (mem_insert_of_mem (mem_image.2 ⟨b, mem_univ _, rfl⟩))

/-- Explicit entry formula for `eqIndicatorMatrixPerm m y` when `m ≠ 0`. -/
theorem eqIndicatorMatrixPerm_apply_of_ne_zero {m : ℕ} (hm : m ≠ 0) (y : Fin (m + 1) → R)
    (p q : Fin (m + 1) × Fin 2) :
    eqIndicatorMatrixPerm m y p q =
      if p.1 = q.1 then
        if p.2 = 0 ∧ q.2 = 0 then -1
        else if p.2 = 1 ∧ q.2 = 1 then y p.1
        else 1
      else if p.2 = 0 ∧ q.2 = 0 ∧ p.1.1 = (if q.1.1 = 0 then m else q.1.1 - 1) then 1
      else 0 := by
  simp only [eqIndicatorMatrixPerm, hm, ↓reduceIte, Matrix.of_apply]
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    dsimp at h1; subst h1
    fin_cases p2 <;> fin_cases q2 <;> simp
  · simp only [h1, ↓reduceIte, prevFin, Fin.ext_iff]
    split_ifs <;> simp_all

end Obs10

/-! ### Lemma 5 (`lem:two_vars`): Two variable instances suffice for `det` and `perm` -/

section Lemma5

variable {K : Type*} [CommRing K]

/-- Single-step reduction replacing `boolSumOn S (det_n)` (for `S : Finset (Fin (n * n))`) with
a projection of `iterBoolSum pairs (det_{n + Δ})` where `Δ = if S.card = 0 then 1 else 2 * S.card`,
`pairs.length = S.card`, every set in `pairs` has card `2`, and the substitution preserves every
existing variable in `Fin (n * n)` as a unique fresh entry. -/
private theorem step_det_or_perm (isDet : Bool) (n : ℕ) (S : Finset (Fin (n * n))) :
    ∃ (Δ : ℕ) (ρ : Fin ((n + Δ) * (n + Δ)) → Fin (n * n) ⊕ K)
      (Ts : List (Finset (Fin ((n + Δ) * (n + Δ))))),
      Δ ≤ 1 + 2 * S.card ∧ Ts.length = S.card ∧ Ts.Pairwise Disjoint ∧
      (∀ T ∈ Ts, T.card = 2) ∧
      (∀ k : Fin (n * n),
        ρ (finProdFinEquiv (Fin.castAdd Δ (finProdFinEquiv.symm k).1,
          Fin.castAdd Δ (finProdFinEquiv.symm k).2)) = Sum.inl k) ∧
      (∀ j : Fin ((n + Δ) * (n + Δ)),
        (∀ k : Fin (n * n), j ≠ finProdFinEquiv (Fin.castAdd Δ (finProdFinEquiv.symm k).1,
          Fin.castAdd Δ (finProdFinEquiv.symm k).2)) → ∃ c : K, ρ j = Sum.inr c) ∧
      (∀ T ∈ Ts, ∀ j ∈ T, ∀ k : Fin (n * n),
        j = finProdFinEquiv (Fin.castAdd Δ (finProdFinEquiv.symm k).1,
          Fin.castAdd Δ (finProdFinEquiv.symm k).2) → k ∈ S) ∧
      projection ρ (iterBoolSum Ts
        (if isDet then (genericMatrix K (n + Δ)).det else (genericMatrix K (n + Δ)).permanent)) =
      boolSumOn S (if isDet then (genericMatrix K n).det else (genericMatrix K n).permanent) := by
  classical
  by_cases hS0 : S.card = 0
  · -- Empty set `S = ∅`: append a `1 × 1` block `[2]` so `det/perm(diag(X, [2])) = 2 * det/perm(X)`
    have hSe : S = ∅ := Finset.card_eq_zero.1 hS0
    subst hSe
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let ρ : Fin ((n + 1) * (n + 1)) → Fin (n * n) ⊕ K := fun j =>
      match e.symm (finProdFinEquiv.symm j).1, e.symm (finProdFinEquiv.symm j).2 with
      | Sum.inl r, Sum.inl c => Sum.inl (finProdFinEquiv (r, c))
      | Sum.inr _, Sum.inr _ => Sum.inr 2
      | _, _ => Sum.inr 0
    refine ⟨1, ρ, [], by simp, by simp, List.Pairwise.nil, by simp, ?_, ?_, by simp, ?_⟩
    · intro k
      simp only [ρ, e, Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_castAdd,
        Prod.mk.eta, Equiv.apply_symm_apply]
    · intro j hj
      dsimp only [ρ]
      cases hr : e.symm (finProdFinEquiv.symm j).1 with
      | inl r =>
        cases hc : e.symm (finProdFinEquiv.symm j).2 with
        | inl c =>
          exfalso
          apply hj (finProdFinEquiv (r, c))
          have hr' : (finProdFinEquiv.symm j).1 = Fin.castAdd 1 r := by
            have := congrArg e hr; simpa [e] using this
          have hc' : (finProdFinEquiv.symm j).2 = Fin.castAdd 1 c := by
            have := congrArg e hc; simpa [e] using this
          apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact Prod.ext hr' hc'
        | inr _ => exact ⟨0, rfl⟩
      | inr _ =>
        cases hc : e.symm (finProdFinEquiv.symm j).2 with
        | inl _ => exact ⟨0, rfl⟩
        | inr _ => exact ⟨2, rfl⟩
    · simp only [iterBoolSum_nil, boolSumOn_empty]
      have hblk : ((genericMatrix K (n + 1)).map (projection ρ)).submatrix e e =
          Matrix.fromBlocks (genericMatrix K n) 0 0
            (Matrix.of fun (_ _ : Fin 1) => (C (2 : K) : MvPolynomial (Fin (n * n)) K)) := by
        ext x y
        rcases x with r | i <;> rcases y with c | j
        · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
            projection_X, ρ, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Sum.elim_inl]
        · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
            projection_X, ρ, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            Sum.elim_inr, map_zero]
        · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
            projection_X, ρ, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            Sum.elim_inr, map_zero]
        · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
            projection_X, ρ, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Sum.elim_inr]
      cases isDet
      · simp only [Bool.false_eq_true, ↓reduceIte, AlgHom.map_permanent]
        rw [← Matrix.permanent_submatrix_equiv_equiv e e, hblk,
          Matrix.permanent_fromBlocks_zero₂₁,
          Matrix.permanent_unique (Matrix.of fun (_ _ : Fin 1) =>
            (C (2 : K) : MvPolynomial (Fin (n * n)) K))]
        simp [mul_comm]
      · simp only [↓reduceIte, AlgHom.map_det]
        rw [← Matrix.det_submatrix_equiv_self e]
        have heq : ((projection ρ).mapMatrix (genericMatrix K (n + 1))).submatrix e e =
            ((genericMatrix K (n + 1)).map (projection ρ)).submatrix e e := rfl
        rw [heq, hblk, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_unique (Matrix.of fun (_ _ : Fin 1) =>
            (C (2 : K) : MvPolynomial (Fin (n * n)) K))]
        simp [mul_comm]
  · -- Nonempty set `S` with `S.card = m + 1`: append the `2(m+1) × 2(m+1)` indicator matrix `A`
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hS0
    let Δ := 2 * S.card
    have hΔ : Δ = (m + 1) * 2 := by dsimp [Δ]; omega
    let eA : Fin (m + 1) × Fin 2 ≃ Fin Δ := finProdFinEquiv.trans (finCongr hΔ.symm)
    let e : Fin n ⊕ (Fin (m + 1) × Fin 2) ≃ Fin (n + Δ) :=
      (Equiv.sumCongr (Equiv.refl (Fin n)) eA).trans finSumFinEquiv
    let xEquiv : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hm])).symm
    let xFun : Fin (m + 1) → Fin (n * n) := fun i => (xEquiv i).1
    have hx_inj : Function.Injective xFun := fun i j h => xEquiv.injective (Subtype.ext h)
    have hx_img : Finset.univ.image xFun = S := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (xEquiv i).2
      · intro hv; exact ⟨xEquiv.symm ⟨v, hv⟩, by simp [xFun]⟩
    let embed : Fin (n * n) → Fin ((n + Δ) * (n + Δ)) := fun k =>
      let rc := finProdFinEquiv.symm k
      finProdFinEquiv (Fin.castAdd Δ rc.1, Fin.castAdd Δ rc.2)
    let xEmb : Fin (m + 1) → Fin ((n + Δ) * (n + Δ)) := fun i => embed (xFun i)
    let yEmb : Fin (m + 1) → Fin ((n + Δ) * (n + Δ)) := fun i =>
      finProdFinEquiv (e (Sum.inr (i, 1)), e (Sum.inr (i, 1)))
    have hembed_inj : Function.Injective embed := by
      intro k₁ k₂ h
      have h' := finProdFinEquiv.injective h
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (Fin.castAdd_injective n Δ (congrArg Prod.fst h'))
        (Fin.castAdd_injective n Δ (congrArg Prod.snd h'))
    have hxEmb_inj : Function.Injective xEmb := hembed_inj.comp hx_inj
    have hyEmb_inj : Function.Injective yEmb := fun i j h => by
      have h' := finProdFinEquiv.injective h
      have h'' := e.injective (congrArg Prod.fst h')
      exact congrArg Prod.fst (Sum.inr.inj h'')
    have hxyEmb : ∀ i j, xEmb i ≠ yEmb j := fun i j h => by
      have h' : (Fin.castAdd Δ (finProdFinEquiv.symm (xFun i)).1).1 = (e (Sum.inr (j, 1))).1 :=
        congrArg (fun p => p.1.1) (finProdFinEquiv.injective h)
      have hlt : (Fin.castAdd Δ (finProdFinEquiv.symm (xFun i)).1).1 < n :=
        (finProdFinEquiv.symm (xFun i)).1.isLt
      have hge : n ≤ (e (Sum.inr (j, 1))).1 := by simp [e]
      omega
    -- Constant entries of the `2(m+1) × 2(m+1)` matrix `A` (except `(i,1),(i,1)` is `yEmb i`).
    let aConst (p q : Fin (m + 1) × Fin 2) : K :=
      if isDet then eqIndicatorMatrixDet m (fun _ => 0) p q
      else eqIndicatorMatrixPerm m (fun _ => 0) p q
    let ρ : Fin ((n + Δ) * (n + Δ)) → Fin (n * n) ⊕ K := fun j =>
      match e.symm (finProdFinEquiv.symm j).1, e.symm (finProdFinEquiv.symm j).2 with
      | Sum.inl r, Sum.inl c => Sum.inl (finProdFinEquiv (r, c))
      | Sum.inr p, Sum.inr q =>
        if p = q ∧ p.2 = 1 then Sum.inr 0 else Sum.inr (aConst p q)
      | _, _ => Sum.inr 0
    let Ts : List (Finset (Fin ((n + Δ) * (n + Δ)))) :=
      List.ofFn fun i : Fin (m + 1) => ({xEmb i, yEmb i} : Finset (Fin ((n + Δ) * (n + Δ))))
    have hTs_disj : Ts.Pairwise Disjoint := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [Ts, List.getElem_ofFn, Finset.disjoint_left, mem_insert, mem_singleton]
      have hne : (⟨i, by simpa [Ts] using hi⟩ : Fin (m + 1)) ≠
          ⟨j, by simpa [Ts] using hj⟩ := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hij)
      rintro v (rfl | rfl) (h | h)
      · exact hne (hxEmb_inj h)
      · exact hxyEmb _ _ h
      · exact hxyEmb _ _ h.symm
      · exact hne (hyEmb_inj h)
    refine ⟨Δ, ρ, Ts, by dsimp [Δ]; omega, by simp [Ts, hm], hTs_disj, ?_, ?_, ?_, ?_, ?_⟩
    · intro T hT
      simp only [Ts, List.mem_ofFn] at hT
      obtain ⟨i, rfl⟩ := hT
      exact Finset.card_pair (hxyEmb i i)
    · intro k
      have he1 : e.symm (Fin.castAdd Δ (finProdFinEquiv.symm k).1) =
          Sum.inl (finProdFinEquiv.symm k).1 := by
        apply e.injective; simp [e]
      have he2 : e.symm (Fin.castAdd Δ (finProdFinEquiv.symm k).2) =
          Sum.inl (finProdFinEquiv.symm k).2 := by
        apply e.injective; simp [e]
      simp only [ρ, Equiv.symm_apply_apply, he1, he2, Prod.mk.eta, Equiv.apply_symm_apply]
    · intro j hj
      dsimp only [ρ]
      cases hr : e.symm (finProdFinEquiv.symm j).1 with
      | inl r =>
        cases hc : e.symm (finProdFinEquiv.symm j).2 with
        | inl c =>
          exfalso
          apply hj (finProdFinEquiv (r, c))
          have hr' : (finProdFinEquiv.symm j).1 = Fin.castAdd Δ r := by
            have := congrArg e hr; simpa [e] using this
          have hc' : (finProdFinEquiv.symm j).2 = Fin.castAdd Δ c := by
            have := congrArg e hc; simpa [e] using this
          apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact Prod.ext hr' hc'
        | inr _ => exact ⟨0, rfl⟩
      | inr p =>
        cases hc : e.symm (finProdFinEquiv.symm j).2 with
        | inl _ => exact ⟨0, rfl⟩
        | inr q =>
          dsimp only
          split_ifs <;> exact ⟨_, rfl⟩
    · intro T hT j hj k hjk
      simp only [Ts, List.mem_ofFn] at hT
      obtain ⟨i, rfl⟩ := hT
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · have hk : k = xFun i := hembed_inj hjk.symm
        rw [hk]; exact (xEquiv i).2
      · exfalso
        have h' : (e (Sum.inr (i, 1))).1 = (Fin.castAdd Δ (finProdFinEquiv.symm k).1).1 :=
          congrArg (fun p => p.1.1) (finProdFinEquiv.injective hjk)
        have hlt : (Fin.castAdd Δ (finProdFinEquiv.symm k).1).1 < n :=
          (finProdFinEquiv.symm k).1.isLt
        have hge : n ≤ (e (Sum.inr (i, 1))).1 := by simp [e]
        omega
    · -- Prove `projection ρ (iterBoolSum Ts M_big) = boolSumOn S M_small` via Obs. 9 & 10.
      -- `ρKeep` preserves `embed` variables and `yEmb i`, fixing all other entries to `diag(X, A)`.
      let ρKeep : Fin ((n + Δ) * (n + Δ)) → Fin ((n + Δ) * (n + Δ)) ⊕ K := fun j =>
        match e.symm (finProdFinEquiv.symm j).1, e.symm (finProdFinEquiv.symm j).2 with
        | Sum.inl _, Sum.inl _ => Sum.inl j
        | Sum.inr p, Sum.inr q =>
          if p = q ∧ p.2 = 1 then Sum.inl j else Sum.inr (aConst p q)
        | _, _ => Sum.inr 0
      -- Step A: insert `projection ρKeep` inside `projection ρ ∘ iterBoolSum Ts`.
      have hcomm (P : MvPolynomial (Fin ((n + Δ) * (n + Δ))) K) :
          projection ρ (iterBoolSum Ts P) =
            projection ρ (iterBoolSum Ts (projection ρKeep P)) := by
        rw [iterBoolSum_eq_sum_bool Ts hTs_disj, iterBoolSum_eq_sum_bool Ts hTs_disj,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [projection_projection, projection_projection, projection_projection]
        congr 2
        funext j
        by_cases hj : ∃ idx : Fin Ts.length, j ∈ Ts[idx]
        · obtain ⟨idx, hidx⟩ := hj
          have hmem_idx : j ∈ Ts[idx] := hidx
          simp only [Ts, Fin.getElem_fin, List.getElem_ofFn, mem_insert, mem_singleton] at hidx
          have hkeep_j : ρKeep j = Sum.inl j := by
            rcases hidx with rfl | rfl
            · have he_cast (r : Fin n) : e.symm (Fin.castAdd Δ r) = Sum.inl r := by
                apply e.injective; simp [e]
              simp only [ρKeep, xEmb, embed, Equiv.symm_apply_apply, he_cast]
            · simp only [ρKeep, yEmb, Equiv.symm_apply_apply, and_self, ↓reduceIte]
          rw [hkeep_j, Sum.elim_inl]
        · push Not at hj
          rw [multiSubstConst_eq_inl b hj, Sum.elim_inl]
          dsimp only [ρKeep, ρ]
          cases hr : e.symm (finProdFinEquiv.symm j).1 with
          | inl r =>
            cases hc : e.symm (finProdFinEquiv.symm j).2 with
            | inl c =>
              simp only [Sum.elim_inl, multiSubstConst_eq_inl b hj]
              rw [hr, hc]
            | inr _ => simp
          | inr p =>
            cases hc : e.symm (finProdFinEquiv.symm j).2 with
            | inl _ => simp
            | inr q =>
              by_cases hpq : p = q ∧ p.2 = 1
              · exfalso
                obtain ⟨rfl, hp2⟩ := hpq
                have hp_eq : p = (p.1, 1) := Prod.ext rfl hp2
                have hj_eq : j = yEmb p.1 := by
                  apply finProdFinEquiv.symm.injective
                  dsimp only [yEmb]
                  rw [Equiv.symm_apply_apply]
                  apply Prod.ext
                  · have h1 := congrArg e hr
                    rw [Equiv.apply_symm_apply, hp_eq] at h1
                    exact h1
                  · have h2 := congrArg e hc
                    rw [Equiv.apply_symm_apply, hp_eq] at h2
                    exact h2
                let idx0 : Fin Ts.length := ⟨p.1.1, by simpa [Ts] using p.1.2⟩
                have hidx_mem : j ∈ Ts[idx0] := by
                  simp only [Ts, Fin.getElem_fin, List.getElem_ofFn, idx0, Fin.eta,
                    mem_insert, mem_singleton, hj_eq, or_true]
                exact hj idx0 hidx_mem
              · simp [hpq]
      rw [hcomm]
      -- Step B: `projection ρKeep M_big = eqSumFilterPoly K yEmb * rename embed M_small`
      have hM_big :
          projection ρKeep
            (if isDet then (genericMatrix K (n + Δ)).det else (genericMatrix K (n + Δ)).permanent) =
          eqSumFilterPoly K yEmb *
            rename embed
              (if isDet then (genericMatrix K n).det else (genericMatrix K n).permanent) := by
        have hblk : ((genericMatrix K (n + Δ)).map (projection ρKeep)).submatrix e e =
            Matrix.fromBlocks
              ((genericMatrix K n).map (rename embed)) 0 0
              (if isDet then eqIndicatorMatrixDet m (fun i => X (yEmb i))
               else eqIndicatorMatrixPerm m (fun i => X (yEmb i))) := by
          ext x y
          rcases x with r | p <;> rcases y with c | q
          · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
              projection_X, ρKeep, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, rename_X,
              embed]
            simp [e]
          · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
              projection_X, ρKeep, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply, Sum.elim_inr, map_zero]
          · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
              projection_X, ρKeep, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply, Sum.elim_inr, map_zero]
          · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
              projection_X, ρKeep, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
            by_cases hpq : p = q ∧ p.2 = 1
            · obtain ⟨rfl, hp2⟩ := hpq
              have hp_eq : p = (p.1, 1) := Prod.ext rfl hp2
              simp only [hp2, and_self, ↓reduceIte, Sum.elim_inl, yEmb]
              cases isDet <;> cases m <;>
                simp [eqIndicatorMatrixDet, eqIndicatorMatrixPerm, hp2, ← hp_eq]
            · simp only [hpq, ↓reduceIte, Sum.elim_inr, aConst]
              cases isDet
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases m with
                | zero =>
                  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
                  fin_cases p1; fin_cases q1; fin_cases p2 <;> fin_cases q2 <;>
                    simp [eqIndicatorMatrixPerm] at hpq ⊢
                | succ m =>
                  simp only [eqIndicatorMatrixPerm, Nat.succ_ne_zero, ↓reduceIte, Matrix.of_apply]
                  by_cases h1 : p.1 = q.1
                  · simp only [h1, ↓reduceIte]
                    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
                    dsimp at h1; subst h1
                    fin_cases p2 <;> fin_cases q2 <;> simp at hpq ⊢
                  · simp only [h1, ↓reduceIte]
                    split_ifs <;> simp
              · simp only [↓reduceIte]
                cases m with
                | zero =>
                  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
                  fin_cases p1; fin_cases q1; fin_cases p2 <;> fin_cases q2 <;>
                    simp [eqIndicatorMatrixDet] at hpq ⊢
                | succ m =>
                  simp only [eqIndicatorMatrixDet, Nat.succ_ne_zero, ↓reduceIte, Matrix.of_apply]
                  by_cases h1 : p.1 = q.1
                  · simp only [h1, ↓reduceIte]
                    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
                    dsimp at h1; subst h1
                    fin_cases p2 <;> fin_cases q2 <;> simp at hpq ⊢
                  · simp only [h1, ↓reduceIte]
                    split_ifs <;> simp
        cases isDet
        · simp only [Bool.false_eq_true, ↓reduceIte, AlgHom.map_permanent]
          rw [← Matrix.permanent_submatrix_equiv_equiv e e, hblk,
            Matrix.permanent_fromBlocks_zero₂₁]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [perm_eqIndicatorMatrixPerm]
          exact mul_comm _ _
        · simp only [↓reduceIte, AlgHom.map_det]
          rw [← Matrix.det_submatrix_equiv_self e]
          have heq : ((projection ρKeep).mapMatrix (genericMatrix K (n + Δ))).submatrix e e =
              ((genericMatrix K (n + Δ)).map (projection ρKeep)).submatrix e e := rfl
          rw [heq, hblk, Matrix.det_fromBlocks_zero₂₁]
          simp only [↓reduceIte]
          rw [det_eqIndicatorMatrixDet]
          change ((genericMatrix K n).map (rename embed)).det * eqSumFilterPoly K yEmb =
            eqSumFilterPoly K yEmb * ((rename embed).mapMatrix (genericMatrix K n)).det
          exact mul_comm _ _
      rw [hM_big]
      -- Step C: Apply Observation 9 (`iterBoolSum_pair_mul_eqSumFilter`) and project via `ρ`!
      have hy_not_vars : ∀ i : Fin (m + 1),
          yEmb i ∉ (rename embed (if isDet then (genericMatrix K n).det
            else (genericMatrix K n).permanent)).vars := by
        intro i hi
        have hsub := MvPolynomial.vars_rename embed
          (if isDet then (genericMatrix K n).det else (genericMatrix K n).permanent)
        have hmem := Finset.mem_image.1 (hsub hi)
        obtain ⟨k, -, hki⟩ := hmem
        have h' : (Fin.castAdd Δ (finProdFinEquiv.symm k).1).1 = (e (Sum.inr (i, 1))).1 :=
          congrArg (fun p => p.1.1) (finProdFinEquiv.injective hki)
        have hlt : (Fin.castAdd Δ (finProdFinEquiv.symm k).1).1 < n :=
          (finProdFinEquiv.symm k).1.isLt
        have hge : n ≤ (e (Sum.inr (i, 1))).1 := by simp [e]
        omega
      rw [iterBoolSum_pair_mul_eqSumFilter xEmb yEmb hxEmb_inj hyEmb_inj hxyEmb _ hy_not_vars]
      -- Finally `projection ρ (boolSumOn (univ.image xEmb) (rename embed P)) = boolSumOn S P`!
      have hproj_ren (P : MvPolynomial (Fin (n * n)) K) :
          projection ρ (boolSumOn (Finset.univ.image xEmb) (rename embed P)) = boolSumOn S P := by
        have hbranch (b : K) :
            projection ρ (projection (substSetConst (Finset.univ.image xEmb) b) (rename embed P)) =
              projection (substSetConst S b) P := by
          rw [projection_projection, projection, aeval_rename, projection]
          congr 1
          refine algHom_ext fun k => ?_
          simp only [Function.comp_apply, aeval_X]
          have hρ_emb : ρ (embed k) = Sum.inl k := by
            have he1 : e.symm (Fin.castAdd Δ (finProdFinEquiv.symm k).1) =
                Sum.inl (finProdFinEquiv.symm k).1 := by apply e.injective; simp [e]
            have he2 : e.symm (Fin.castAdd Δ (finProdFinEquiv.symm k).2) =
                Sum.inl (finProdFinEquiv.symm k).2 := by apply e.injective; simp [e]
            simp only [ρ, embed, Equiv.symm_apply_apply, he1, he2, Prod.mk.eta,
              Equiv.apply_symm_apply]
          by_cases hk : k ∈ S
          · have hk_emb : embed k ∈ Finset.univ.image xEmb := by
              rw [← hx_img] at hk
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
              exact Finset.mem_image.2 ⟨i, mem_univ _, rfl⟩
            simp [substSetConst_apply_mem hk_emb, substSetConst_apply_mem hk]
          · have hk_emb : embed k ∉ Finset.univ.image xEmb := by
              intro h
              obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
              have := hembed_inj hi
              rw [← this] at hk
              exact hk ((xEquiv i).2)
            simp [substSetConst_apply_notMem hk_emb, substSetConst_apply_notMem hk, hρ_emb]
        rw [boolSumOn_eq, boolSumOn_eq, map_add, hbranch 0, hbranch 1]
      exact hproj_ren _

/-- Commuting a single Boolean sum `boolSumOn S` past an iterated Boolean sum over sets disjoint
from `S`. -/
private theorem boolSumOn_iterBoolSum_comm {σ : Type*} (S : Finset σ)
    (Ss : List (Finset σ)) (hS : ∀ T ∈ Ss, Disjoint S T) (P : MvPolynomial σ K) :
    boolSumOn S (iterBoolSum Ss P) = iterBoolSum Ss (boolSumOn S P) := by
  induction Ss with
  | nil => simp
  | cons T Ss ih =>
    simp only [iterBoolSum_cons]
    rw [boolSumOn_comm (hS T List.mem_cons_self),
      ih (fun U hU => hS U (List.mem_cons_of_mem T hU))]

/-- Sum of cardinalities of pairwise disjoint finsets is bounded by `Fintype.card α`. -/
private theorem sum_card_le_card_univ {α : Type*} [Fintype α] :
    ∀ (Ss : List (Finset α)), Ss.Pairwise Disjoint →
      (Ss.map Finset.card).sum ≤ Fintype.card α := by
  classical
  intro Ss hSs
  suffices h : (Ss.foldr (· ∪ · : Finset α → Finset α → Finset α) ∅).card =
      (Ss.map Finset.card).sum by
    rw [← h]
    exact Finset.card_le_univ _
  induction Ss with
  | nil => simp
  | cons S Ss ih =>
    have hcons := List.pairwise_cons.1 hSs
    have hdisj : Disjoint S (Ss.foldr (· ∪ · : Finset α → Finset α → Finset α) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxS hxU
      have hmem : ∀ (Ls : List (Finset α)),
          x ∈ Ls.foldr (· ∪ · : Finset α → Finset α → Finset α) ∅ → ∃ U ∈ Ls, x ∈ U := by
        intro Ls
        induction Ls with
        | nil => simp
        | cons A As ihA =>
          simp only [List.foldr_cons, Finset.mem_union]
          rintro (hA | hAs)
          · exact ⟨A, List.mem_cons_self, hA⟩
          · obtain ⟨U, hU, hxU'⟩ := ihA hAs
            exact ⟨U, List.mem_cons_of_mem A hU, hxU'⟩
      obtain ⟨U, hU, hxU'⟩ := hmem Ss hxU
      exact Finset.disjoint_left.1 (hcons.1 U hU) hxS hxU'
    rw [List.foldr_cons, List.map_cons, List.sum_cons,
      Finset.card_union_of_disjoint hdisj, ih hcons.2]

/-- Accumulator-based inductive reduction of an arbitrary list `Ss` of Boolean sums (together with
already-reduced size-2 sets `Acc`) to pairwise disjoint size-2 Boolean sums of `det` or `perm`. -/
private theorem reduce_iterBoolSum_to_two_aux [IsDomain K] (isDet : Bool) :
    ∀ (len : ℕ) {n : ℕ} (Ss : List (Finset (Fin (n * n)))) (Acc : List (Finset (Fin (n * n)))),
      Ss.length = len → (Ss ++ Acc).Pairwise Disjoint → (∀ T ∈ Acc, T.card = 2) →
      ∃ (m : ℕ) (Ts : List (Finset (Fin (m * m)))),
        m ≤ n + Ss.length + 2 * (Ss.map Finset.card).sum ∧
        Ts.length ≤ Acc.length + (Ss.map Finset.card).sum ∧
        Ts.Pairwise Disjoint ∧ (∀ T ∈ Ts, T.card = 2) ∧
        IsScaledProjection
          (iterBoolSum (Ss ++ Acc)
            (if isDet then (genericMatrix K n).det else (genericMatrix K n).permanent))
          (iterBoolSum Ts
            (if isDet then (genericMatrix K m).det else (genericMatrix K m).permanent)) := by
  intro len
  induction len with
  | zero =>
    intro n Ss Acc hlen hAll hAcc
    cases Ss with
    | nil => exact ⟨n, Acc, by simp, by simp, hAll, hAcc, IsScaledProjection.refl _⟩
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro n Ss Acc hlen hAll hAcc
    cases Ss with
    | nil => simp at hlen
    | cons S Ss =>
    rw [List.cons_append] at hAll
    have hcons := List.pairwise_cons.1 hAll
    obtain ⟨Δ, ρ₁, Ts₁, hΔ_le, hlen₁, hdisj₁, hcard₁, hρ₁_emb, hρ₁_other, hTs₁_sub, heq₁⟩ :=
      step_det_or_perm (K := K) isDet n S
    let embed : Fin (n * n) → Fin ((n + Δ) * (n + Δ)) := fun k =>
      finProdFinEquiv (Fin.castAdd Δ (finProdFinEquiv.symm k).1,
        Fin.castAdd Δ (finProdFinEquiv.symm k).2)
    have hembed_inj : Function.Injective embed := fun k₁ k₂ h => by
      have h' := finProdFinEquiv.injective h
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (Fin.castAdd_injective n Δ (congrArg Prod.fst h'))
        (Fin.castAdd_injective n Δ (congrArg Prod.snd h'))
    have hpre_eq (U : Finset (Fin (n * n))) : preimageVarSet ρ₁ U = U.image embed := by
      ext j
      rw [mem_preimageVarSet, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, hρj⟩
        by_cases hj : ∃ k', j = embed k'
        · obtain ⟨k', rfl⟩ := hj
          have hkk : k' = k := Sum.inl.inj ((hρ₁_emb k').symm.trans hρj)
          exact ⟨k, hk, hkk ▸ rfl⟩
        · push Not at hj
          obtain ⟨c, hc⟩ := hρ₁_other j hj
          simp [hc] at hρj
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, hρ₁_emb k⟩
    let Ss' : List (Finset (Fin ((n + Δ) * (n + Δ)))) := Ss.map (preimageVarSet ρ₁)
    let Acc' : List (Finset (Fin ((n + Δ) * (n + Δ)))) := Acc.map (preimageVarSet ρ₁) ++ Ts₁
    have hAll' : (Ss' ++ Acc').Pairwise Disjoint := by
      have hrewrite : Ss' ++ Acc' = (Ss ++ Acc).map (preimageVarSet ρ₁) ++ Ts₁ := by
        simp [Ss', Acc', List.map_append, List.append_assoc]
      rw [hrewrite, List.pairwise_append]
      refine ⟨pairwise_disjoint_map_preimageVarSet ρ₁ hcons.2, hdisj₁, ?_⟩
      intro U hU T hT
      obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hU
      rw [hpre_eq V, Finset.disjoint_left]
      intro j hjV hjT
      obtain ⟨k, hkV, rfl⟩ := Finset.mem_image.1 hjV
      have hkS : k ∈ S := hTs₁_sub T hT (embed k) hjT k rfl
      exact Finset.disjoint_left.1 (hcons.1 V hV) hkS hkV
    have hAcc' : ∀ T ∈ Acc', T.card = 2 := by
      intro T hT
      simp only [Acc', List.mem_append, List.mem_map] at hT
      rcases hT with ⟨V, hV, rfl⟩ | hT
      · rw [hpre_eq V, Finset.card_image_of_injective _ hembed_inj]
        exact hAcc V hV
      · exact hcard₁ T hT
    have hlen' : Ss'.length = len := by
      simp only [Ss', List.length_map]
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨m, Ts, hm, hlen₂, hdisj, hcard, hproj₂⟩ :=
      ih (n := n + Δ) Ss' Acc' hlen' hAll' hAcc'
    have hSs'_card : (Ss'.map Finset.card).sum = (Ss.map Finset.card).sum := by
      simp only [Ss', List.map_map]
      congr 1
      refine List.map_congr_left fun U _ => ?_
      simp only [Function.comp_apply, hpre_eq U, Finset.card_image_of_injective _ hembed_inj]
    have hproj₁ :
        IsScaledProjection
          (iterBoolSum ((S :: Ss) ++ Acc)
            (if isDet then (genericMatrix K n).det else (genericMatrix K n).permanent))
          (iterBoolSum (Ss' ++ Acc')
            (if isDet then (genericMatrix K (n + Δ)).det
              else (genericMatrix K (n + Δ)).permanent)) := by
      refine ⟨1, ρ₁, one_ne_zero, ?_⟩
      rw [map_one, one_mul, List.cons_append, iterBoolSum_cons,
        boolSumOn_iterBoolSum_comm S (Ss ++ Acc) hcons.1, ← heq₁, iterBoolSum_projection,
        ← iterBoolSum_append]
      congr 2
      simp [Ss', Acc', List.map_append, List.append_assoc]
    refine ⟨m, Ts, ?_, ?_, hdisj, hcard, hproj₁.trans hproj₂⟩
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      simp only [Ss', List.length_map] at hm
      rw [hSs'_card] at hm
      omega
    · simp only [List.map_cons, List.sum_cons]
      simp only [Acc', List.length_append, List.length_map, hlen₁] at hlen₂
      rw [hSs'_card] at hlen₂
      omega

/-- **Lemma 5 (determinant part, `lem:two_vars`, `boolean_sum.tex:314-316, 916-993`)**:
two variable instances are sufficient for Boolean sums of the determinant family over any
integral domain. -/
theorem sufficientBoolSumVars_two_detFamily [IsDomain K] :
    SufficientBoolSumVars 2 (detFamily K) := by
  refine ⟨fun x => x ^ 2, fun x => x + 2 * x ^ 2, by fun_prop, by fun_prop, ?_⟩
  intro i Ss hSs
  dsimp only [detFamily] at Ss hSs ⊢
  obtain ⟨m, Ts, hm, hlen, hdisj, hcard, hproj⟩ :=
    reduce_iterBoolSum_to_two_aux (K := K) true Ss.length Ss [] rfl
      (by rw [List.append_nil]; exact hSs) (by simp)
  have hsum_le : (Ss.map Finset.card).sum ≤ i * i := by
    simpa [Fintype.card_fin] using sum_card_le_card_univ Ss hSs
  have hproj' :
      IsScaledProjection (iterBoolSum Ss (genericMatrix K i).det)
        (iterBoolSum Ts (genericMatrix K m).det) := by
    simpa using hproj
  refine ⟨m, Ts, ?_, ?_, hdisj, hcard, hproj'⟩
  · calc m ≤ i + Ss.length + 2 * (Ss.map Finset.card).sum := hm
      _ ≤ i + Ss.length + 2 * (i * i) := by omega
      _ ≤ (i + Ss.length) + 2 * (i + Ss.length) ^ 2 := by nlinarith
  · simp only [List.length_nil, zero_add] at hlen
    calc Ts.length ≤ (Ss.map Finset.card).sum := hlen
      _ ≤ i * i := hsum_le
      _ ≤ (i + Ss.length) ^ 2 := by nlinarith

/-- **Lemma 5 (permanent part, `lem:two_vars`, `boolean_sum.tex:314-316, 995-1004`)**:
two variable instances are sufficient for Boolean sums of the permanent family over any
integral domain. -/
theorem sufficientBoolSumVars_two_permFamily [IsDomain K] :
    SufficientBoolSumVars 2 (permFamily K) := by
  refine ⟨fun x => x ^ 2, fun x => x + 2 * x ^ 2, by fun_prop, by fun_prop, ?_⟩
  intro i Ss hSs
  dsimp only [permFamily] at Ss hSs ⊢
  obtain ⟨m, Ts, hm, hlen, hdisj, hcard, hproj⟩ :=
    reduce_iterBoolSum_to_two_aux (K := K) false Ss.length Ss [] rfl
      (by rw [List.append_nil]; exact hSs) (by simp)
  have hsum_le : (Ss.map Finset.card).sum ≤ i * i := by
    simpa [Fintype.card_fin] using sum_card_le_card_univ Ss hSs
  have hproj' :
      IsScaledProjection (iterBoolSum Ss (genericMatrix K i).permanent)
        (iterBoolSum Ts (genericMatrix K m).permanent) := by
    simpa using hproj
  refine ⟨m, Ts, ?_, ?_, hdisj, hcard, hproj'⟩
  · calc m ≤ i + Ss.length + 2 * (Ss.map Finset.card).sum := hm
      _ ≤ i + Ss.length + 2 * (i * i) := by omega
      _ ≤ (i + Ss.length) + 2 * (i + Ss.length) ^ 2 := by nlinarith
  · simp only [List.length_nil, zero_add] at hlen
    calc Ts.length ≤ (Ss.map Finset.card).sum := hlen
      _ ≤ i * i := hsum_le
      _ ≤ (i + Ss.length) ^ 2 := by nlinarith

end Lemma5

end Papers.arxiv_2502_02442
