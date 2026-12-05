module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2510_20398.FourFermiSparseCollapse

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Fast Sparse Evaluator for Transverse Four-Fermi Partition Polynomials

Defines the remaining computable contraction passes over residual free coordinates (`countRemove`,
`reinsertN`, `tdTermLoop`, `dropNat`, `applyTdPair`, `applyTdPairsList`), univariate integer
extraction (`buildUniPoly`, `toUniPoly`), and the top-level evaluator `evalZPolyFast`, together
with its full soundness theorem `reducedDiffOp_pfaffian_eq_evalZPolyFast`.

## Main declarations

* `countRemove`, `replicateCons`, `reinsertN`, `tdTermLoop`, `dropNat`, `pairOccurs`,
  `applyTdPair`, `applyTdPairsList`, `prependZeros`, `buildUniPoly`, `toUniPoly`, `evalZPolyFast`.
* `fast_2_3`, `fast_2_4`, `fast_3_3`, `fast_3_4`.
* `applyTdPair_spec`, `applyTdPairsList_spec`, `toUniPoly_spec`,
  `reducedDiffOp_pfaffian_eq_evalZPolyFast`.
-/

public section

namespace Papers.arxiv_2510_20398

section SparseEval

/-- Remove all occurrences of `x` from a nondecreasing `List ℕ`, returning `(count, rest)`. -/
@[expose] def countRemove (x : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | y :: ys =>
    if y < x then
      let (c, r) := countRemove x ys
      (c, y :: r)
    else if y == x then
      let (c, r) := countRemove x ys
      (c + 1, r)
    else (0, y :: ys)

/-- Prepend `k` copies of `x` to `l`. -/
@[expose] def replicateCons (x : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => x :: replicateCons x k l

/-- Insert `k` copies of `x` into a nondecreasing `List ℕ`. -/
@[expose] def reinsertN (x k : ℕ) : List ℕ → List ℕ
  | [] => replicateCons x k []
  | y :: ys =>
    if x ≤ y then replicateCons x k (y :: ys)
    else y :: reinsertN x k ys

/-- Enumerate Gaussian contractions of `(X_{offLim+i})^u * (X_{offLim+j})^v * rest` down to `k`. -/
@[expose] def tdTermLoop (i j u v : ℕ) (rest : List ℕ) (yDeg : ℕ) (c : ℤ) :
    ℕ → List ((ℕ × List ℕ) × ℤ)
  | 0 => [((yDeg, reinsertN i u (reinsertN j v rest)), c)]
  | k + 1 =>
    let ds := reinsertN i (u - (k + 1)) (reinsertN j (v - (k + 1)) rest)
    ((yDeg + (k + 1), ds), c * tdCoeff u v (k + 1)) ::
      tdTermLoop i j u v rest yDeg c k

/-- Delete all occurrences of `x` from `List ℕ`. -/
@[expose] def dropNat (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if y == x then dropNat x ys else y :: dropNat x ys

/-- Check whether variable `x` appears in any pair of `pairs`. -/
@[expose] def pairOccurs (x : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: rest => a == x || b == x || pairOccurs x rest

/-- Apply `expDiffOp ((-2 * c) • (pderiv (offLim + i) ∘ pderiv (offLim + j)))` and optional
dead-variable setting `X_{offLim + i} = 1` / `X_{offLim + j} = 1` to sparse `(yDeg, ds)` terms. -/
@[expose] def applyTdPair (i j : ℕ) (dropI dropJ : Bool)
    (P : List ((ℕ × List ℕ) × ℤ)) : List ((ℕ × List ℕ) × ℤ) :=
  let rows := P.map fun ((yDeg, ds), c) ↦
    let (u, r1) := countRemove i ds
    let (v, r2) := countRemove j r1
    let row := (tdTermLoop i j u v r2 yDeg c (Nat.min u v)).reverse
    if !dropI && !dropJ then row
    else row.map fun ((yd, d), coef) ↦
      let d1 := if dropI then dropNat i d else d
      let d2 := if dropJ then dropNat j d1 else d1
      ((yd, d2), coef)
  mergeSortPolyBy cmpYDs rows

/-- Iteratively contract all upper-triangular free-variable pairs. -/
@[expose] def applyTdPairsList :
    List (ℕ × ℕ) → List ((ℕ × List ℕ) × ℤ) → List ((ℕ × List ℕ) × ℤ)
  | [], P => P
  | (i, j) :: rest, P =>
    let dropI := !(pairOccurs i rest)
    let dropJ := !(pairOccurs j rest)
    applyTdPairsList rest (applyTdPair i j dropI dropJ P)

/-- Prepend `k` zero coefficients to a coefficient list. -/
@[expose] def prependZeros : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k + 1, l => 0 :: prependZeros k l

/-- Materialize sorted `(deg, c)` pairs into a dense coefficient list starting from `cur`. -/
@[expose] def buildUniPoly : ℕ → List (ℕ × ℤ) → List ℤ
  | _, [] => []
  | cur, (deg, c) :: rest =>
    prependZeros (deg - cur) (c :: buildUniPoly (max cur deg + 1) rest)

/-- Collapse residual free variables `X_{offLim + ·} ↦ 1` and extract dense integer
coefficients of `c`. -/
@[expose] def toUniPoly (P : List ((ℕ × List ℕ) × ℤ)) : List ℤ :=
  let rows := P.filterMap fun ((yDeg, _), c) ↦ if c == 0 then none else some [(yDeg, c)]
  buildUniPoly 0 (mergeSortPolyBy natCmp rows)

/-- Fast integer polynomial coefficient evaluator for `Z_⊥(p, m, c)`. -/
@[expose] def evalZPolyFast (p m : ℕ) : List ℤ :=
  let pairs := pairsNat p
  let toffs := toffNat p
  let twoNp := 2 * pairs.length
  let offLim := twoNp + toffs.length
  let pf := pfSkewPoly p
  let collapsed :=
    if m == 0 then [((0, []), 1)]
    else
      let m1 := m / 2
      let m2 := m - m1
      let P := sPow pf m1
      let Q := if m1 == m2 then P else sPow pf m2
      let Q' := if (m * p * (p + 1) / 2) % 2 == 0 then Q else negPoly Q
      let bP := groupBySig (fun t ↦ monSig twoNp offLim t.1) P
      let bQ := groupBySig (fun t ↦ negSig (monSig twoNp offLim t.1)) Q'
      collapseMulBuckets twoNp offLim bP bQ
  let afterTd := applyTdPairsList pairs collapsed
  toUniPoly afterTd

/-- Definitional unfolding of `applyTdPair`. -/
theorem applyTdPair_def (i j : ℕ) (dropI dropJ : Bool)
    (P : List ((ℕ × List ℕ) × ℤ)) :
    applyTdPair i j dropI dropJ P =
      let rows := P.map fun ((yDeg, ds), c) ↦
        let (u, r1) := countRemove i ds
        let (v, r2) := countRemove j r1
        let row := (tdTermLoop i j u v r2 yDeg c (Nat.min u v)).reverse
        if !dropI && !dropJ then row
        else row.map fun ((yd, d), coef) ↦
          let d1 := if dropI then dropNat i d else d
          let d2 := if dropJ then dropNat j d1 else d1
          ((yd, d2), coef)
      mergeSortPolyBy cmpYDs rows := by rfl

/-- Base case of `applyTdPairsList`. -/
theorem applyTdPairsList_nil (P : List ((ℕ × List ℕ) × ℤ)) :
    applyTdPairsList [] P = P := by rfl

/-- Inductive step of `applyTdPairsList`. -/
theorem applyTdPairsList_cons (i j : ℕ) (rest : List (ℕ × ℕ))
    (P : List ((ℕ × List ℕ) × ℤ)) :
    applyTdPairsList ((i, j) :: rest) P =
      applyTdPairsList rest (applyTdPair i j (!(pairOccurs i rest)) (!(pairOccurs j rest)) P) := by
  rfl

/-- Definitional unfolding of `toUniPoly`. -/
theorem toUniPoly_def (P : List ((ℕ × List ℕ) × ℤ)) :
    toUniPoly P =
      let rows := P.filterMap fun ((yDeg, _), c) ↦ if c == 0 then none else some [(yDeg, c)]
      buildUniPoly 0 (mergeSortPolyBy natCmp rows) := by rfl

/-- Definitional unfolding of `evalZPolyFast`. -/
theorem evalZPolyFast_def (p m : ℕ) :
    evalZPolyFast p m =
      let pairs := pairsNat p
      let toffs := toffNat p
      let twoNp := 2 * pairs.length
      let offLim := twoNp + toffs.length
      let pf := pfSkewPoly p
      let collapsed :=
        if m == 0 then [((0, []), 1)]
        else
          let m1 := m / 2
          let m2 := m - m1
          let P := sPow pf m1
          let Q := if m1 == m2 then P else sPow pf m2
          let Q' := if (m * p * (p + 1) / 2) % 2 == 0 then Q else negPoly Q
          let bP := groupBySig (fun t ↦ monSig twoNp offLim t.1) P
          let bQ := groupBySig (fun t ↦ negSig (monSig twoNp offLim t.1)) Q'
          collapseMulBuckets twoNp offLim bP bQ
      let afterTd := applyTdPairsList pairs collapsed
      toUniPoly afterTd := by rfl

/-- Exact sparse polynomial evaluation for `(p, m) = (2, 3)`. -/
theorem fast_2_3 : evalZPolyFast 2 3 = [1, -12, 60] := by decide +kernel

/-- Exact sparse polynomial evaluation for `(p, m) = (2, 4)`. -/
theorem fast_2_4 : evalZPolyFast 2 4 = [1, -24, 216, -480, 720] := by decide +kernel

/-- Exact sparse polynomial evaluation for `(p, m) = (3, 3)`. -/
theorem fast_3_3 : evalZPolyFast 3 3 = [1, -36, 468, -1920, 1440] := by decide +kernel

/-- Exact sparse polynomial evaluation for `(p, m) = (3, 4)`. -/
theorem fast_3_4 :
    evalZPolyFast 3 4 = [1, -72, 1944, -22752, 110160, -172800, 69120] := by decide +kernel

end SparseEval

section Soundness

noncomputable section

private lemma countRemove_mem (x : ℕ) :
    ∀ {ds : List ℕ} {z : ℕ}, z ∈ (countRemove x ds).2 → z ∈ ds
  | [], _, hz => by simp [countRemove] at hz
  | y :: ys, z, hz => by
    dsimp only [countRemove] at hz
    split_ifs at hz
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (countRemove_mem x hmem)
    · exact List.mem_cons_of_mem _ (countRemove_mem x hz)
    · exact hz

private lemma countRemove_spec {R : Type*} [CommRing R] (offLim x : ℕ) :
    ∀ {ds : List ℕ}, ds.Pairwise (· ≤ ·) →
      (countRemove x ds).2.Pairwise (· ≤ ·) ∧
        (countRemove x ds).2.length + (countRemove x ds).1 = ds.length ∧
        x ∉ (countRemove x ds).2 ∧
        (monToMvR (ds.map (offLim + ·)) : MvPolynomial ℕ R) =
          MvPolynomial.X (offLim + x) ^ (countRemove x ds).1 *
            monToMvR ((countRemove x ds).2.map (offLim + ·))
  | [], _ => by simp [countRemove]
  | y :: ys, hds => by
    have hpw := (List.pairwise_cons.mp hds).2
    have hle := (List.pairwise_cons.mp hds).1
    have ih := countRemove_spec (R := R) offLim x hpw
    dsimp only [countRemove]
    by_cases hyx : y < x
    · rw [ite_eq_left hyx]; dsimp only
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ hle z (countRemove_mem x hz), ih.1⟩,
        by simp only [List.length_cons]; omega, fun hmem ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hmem with h0 | h0
        · omega
        · exact ih.2.2.1 h0
      · rw [List.map_cons, List.map_cons, monToMvR_cons, monToMvR_cons, ih.2.2.2]; ring
    · rw [ite_eq_right hyx]
      by_cases heq : y = x
      · subst heq; rw [ite_eq_left (beq_self_eq_true y)]; dsimp only
        refine ⟨ih.1, by simp only [List.length_cons]; omega, ih.2.2.1, ?_⟩
        rw [List.map_cons, monToMvR_cons, ih.2.2.2, pow_succ']; ring
      · have hgt : x < y := by omega
        rw [ite_eq_right (by simp [heq])]; dsimp only
        refine ⟨hds, by omega, fun hmem ↦ ?_, by simp⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · omega
        · have := hle x hmem'; omega

private lemma replicateCons_mem (x : ℕ) :
    ∀ (k : ℕ) (l : List ℕ) {z : ℕ}, z ∈ replicateCons x k l → z = x ∨ z ∈ l
  | 0, _, _, hz => Or.inr hz
  | k + 1, l, z, hz => by
    dsimp only [replicateCons] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Or.inl rfl
    · exact replicateCons_mem x k l hz'

private lemma replicateCons_sorted {x : ℕ} :
    ∀ (k : ℕ) {l : List ℕ}, l.Pairwise (· ≤ ·) → (∀ z ∈ l, x ≤ z) →
      (replicateCons x k l).Pairwise (· ≤ ·)
  | 0, _, hl, _ => hl
  | k + 1, l, hl, hle => by
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, replicateCons_sorted k hl hle⟩
    rcases replicateCons_mem x k l hz with rfl | hzm
    · exact le_rfl
    · exact hle z hzm

private lemma replicateCons_length (x : ℕ) :
    ∀ (k : ℕ) (l : List ℕ), (replicateCons x k l).length = k + l.length
  | 0, l => by simp [replicateCons]
  | k + 1, l => by
    dsimp only [replicateCons]; simp only [List.length_cons, replicateCons_length x k l]; omega

private lemma monToMvR_replicateCons {R : Type*} [CommRing R] (offLim x : ℕ) :
    ∀ (k : ℕ) (l : List ℕ),
      (monToMvR ((replicateCons x k l).map (offLim + ·)) : MvPolynomial ℕ R) =
        MvPolynomial.X (offLim + x) ^ k * monToMvR (l.map (offLim + ·))
  | 0, l => by simp [replicateCons]
  | k + 1, l => by
    rw [replicateCons, List.map_cons, monToMvR_cons, monToMvR_replicateCons offLim x k l,
      pow_succ']; ring

private lemma reinsertN_mem (x : ℕ) :
    ∀ (k : ℕ) (l : List ℕ) {z : ℕ}, z ∈ reinsertN x k l → z = x ∨ z ∈ l
  | k, [], z, hz => replicateCons_mem x k [] hz
  | k, y :: ys, z, hz => by
    dsimp only [reinsertN] at hz
    split_ifs at hz
    · exact replicateCons_mem x k (y :: ys) hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases reinsertN_mem x k ys hz' with rfl | hzs
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hzs)

private lemma reinsertN_sorted (x : ℕ) :
    ∀ (k : ℕ) {l : List ℕ}, l.Pairwise (· ≤ ·) → (reinsertN x k l).Pairwise (· ≤ ·)
  | k, [], _ => replicateCons_sorted k List.Pairwise.nil (fun _ h ↦ by simp at h)
  | k, y :: ys, hl => by
    dsimp only [reinsertN]
    by_cases hxy : x ≤ y
    · rw [ite_eq_left hxy]
      refine replicateCons_sorted k hl fun z hz ↦ ?_
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy ((List.pairwise_cons.mp hl).1 z hz')
    · rw [ite_eq_right hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_,
        reinsertN_sorted x k (List.pairwise_cons.mp hl).2⟩
      rcases reinsertN_mem x k ys hz with rfl | hzs
      · omega
      · exact (List.pairwise_cons.mp hl).1 z hzs

private lemma reinsertN_length (x : ℕ) :
    ∀ (k : ℕ) (l : List ℕ), (reinsertN x k l).length = k + l.length
  | k, [] => by simp [reinsertN, replicateCons_length]
  | k, y :: ys => by
    dsimp only [reinsertN]; split_ifs
    · exact replicateCons_length x k (y :: ys)
    · simp only [List.length_cons, reinsertN_length x k ys]; omega

private lemma monToMvR_reinsertN {R : Type*} [CommRing R] (offLim x : ℕ) :
    ∀ (k : ℕ) (l : List ℕ),
      (monToMvR ((reinsertN x k l).map (offLim + ·)) : MvPolynomial ℕ R) =
        MvPolynomial.X (offLim + x) ^ k * monToMvR (l.map (offLim + ·))
  | k, [] => by simp [reinsertN, monToMvR_replicateCons]
  | k, y :: ys => by
    dsimp only [reinsertN]; split_ifs
    · exact monToMvR_replicateCons offLim x k (y :: ys)
    · rw [List.map_cons, List.map_cons, monToMvR_cons, monToMvR_cons,
        monToMvR_reinsertN offLim x k ys]
      ring

private lemma dropNat_mem (x : ℕ) :
    ∀ {l : List ℕ} {z : ℕ}, z ∈ dropNat x l → z ∈ l
  | [], _, hz => by simp [dropNat] at hz
  | y :: ys, z, hz => by
    dsimp only [dropNat] at hz; split_ifs at hz
    · exact List.mem_cons_of_mem _ (dropNat_mem x hz)
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (dropNat_mem x hz')

private lemma dropNat_sorted (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (dropNat x l).Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | y :: ys, hl => by
    dsimp only [dropNat]; split_ifs
    · exact dropNat_sorted x (List.pairwise_cons.mp hl).2
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ (List.pairwise_cons.mp hl).1 z (dropNat_mem x hz),
        dropNat_sorted x (List.pairwise_cons.mp hl).2⟩

private lemma dropNat_length_le (x : ℕ) :
    ∀ (l : List ℕ), (dropNat x l).length ≤ l.length
  | [] => by simp [dropNat]
  | y :: ys => by
    dsimp only [dropNat]; split_ifs
    · exact Nat.le_succ_of_le (dropNat_length_le x ys)
    · simp only [List.length_cons]; exact Nat.succ_le_succ (dropNat_length_le x ys)

private lemma evalOneAt_monToMvR_map {R : Type*} [CommRing R] (offLim x : ℕ) :
    ∀ l : List ℕ,
      evalOneAt (offLim + x) (monToMvR (l.map (offLim + ·)) : MvPolynomial ℕ R) =
        monToMvR ((dropNat x l).map (offLim + ·))
  | [] => by simp [dropNat]
  | y :: ys => by
    dsimp only [dropNat]; rw [List.map_cons, monToMvR_cons, map_mul, evalOneAt_X]
    by_cases hyx : y = x
    · subst hyx; simp [evalOneAt_monToMvR_map offLim y ys]
    · have hneq : offLim + y ≠ offLim + x := by omega
      rw [ite_eq_right hneq, ite_eq_right (by simp [hyx]),
        List.map_cons, monToMvR_cons, evalOneAt_monToMvR_map offLim x ys]

private lemma tdTermLoop_inv (i j u v : ℕ) (rest : List ℕ) (yDeg : ℕ) (c : ℤ)
    (hrest : rest.Pairwise (· ≤ ·)) :
    ∀ k ≤ Nat.min u v, ∀ t ∈ tdTermLoop i j u v rest yDeg c k,
      t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ u + v + rest.length
  | 0, _, t, ht => by
    simp only [tdTermLoop, List.mem_singleton] at ht; rw [ht]
    exact ⟨reinsertN_sorted i u (reinsertN_sorted j v hrest),
      by rw [reinsertN_length, reinsertN_length]; omega⟩
  | k + 1, hk, t, ht => by
    simp only [tdTermLoop, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · refine ⟨reinsertN_sorted i (u - (k + 1)) (reinsertN_sorted j (v - (k + 1)) hrest), ?_⟩
      rw [reinsertN_length, reinsertN_length]; omega
    · exact tdTermLoop_inv i j u v rest yDeg c hrest k (by omega) t ht'

private lemma evalList_reverse {α A : Type*} [CommRing A] (ev : α → A) :
    ∀ l : List (α × ℤ), evalList ev l.reverse = evalList ev l
  | [] => rfl
  | x :: xs => by
    rw [List.reverse_cons, evalList_append, evalList_reverse ev xs, evalList_cons, evalList_cons,
      evalList_nil, add_zero, add_comm]

private lemma tdTermLoop_eval {R : Type*} [CommRing R] (offLim i j u v : ℕ) (rest : List ℕ)
    (yDeg : ℕ) (c' : ℤ) (c : R) :
    ∀ k : ℕ,
      (ydsToMvR offLim c (tdTermLoop i j u v rest yDeg c' k) : MvPolynomial ℕ R) =
        ∑ m ∈ Finset.range (k + 1),
          (c' : MvPolynomial ℕ R) * MvPolynomial.C (c ^ yDeg) *
            ((tdCoeff u v m : MvPolynomial ℕ R) * MvPolynomial.C (c ^ m) *
              (MvPolynomial.X (offLim + i) ^ (u - m) *
                MvPolynomial.X (offLim + j) ^ (v - m) *
                monToMvR (rest.map (offLim + ·))))
  | 0 => by
    rw [tdTermLoop, ydsToMvR_def, evalList_cons, evalList_nil, add_zero, Finset.sum_range_one]
    rw [monToMvR_reinsertN, monToMvR_reinsertN]
    have htd : (tdCoeff u v 0 : MvPolynomial ℕ R) = 1 := by
      simp [tdCoeff_def]
    simp [htd]; ring
  | k + 1 => by
    rw [tdTermLoop, ydsToMvR_def, evalList_cons, ← ydsToMvR_def,
      tdTermLoop_eval offLim i j u v rest yDeg c' c k]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [add_comm]
    congr 1
    rw [monToMvR_reinsertN, monToMvR_reinsertN, Int.cast_mul, pow_add, map_mul]
    ring

private lemma ydsToMvR_evalOneAt {R : Type*} [CommRing R] (offLim x : ℕ) (c : R) :
    ∀ L : List ((ℕ × List ℕ) × ℤ),
      evalOneAt (offLim + x) (ydsToMvR offLim c L) =
        ydsToMvR offLim c (L.map fun ((yd, d), coef) ↦ ((yd, dropNat x d), coef))
  | [] => by simp [ydsToMvR_def]
  | ((yd, d), coef) :: L => by
    have hC1 : evalOneAt (offLim + x) (coef : MvPolynomial ℕ R) = coef := by
      rw [evalOneAt_def, ← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R),
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_intCast]
    have hC2 : evalOneAt (offLim + x) (MvPolynomial.C (c ^ yd)) = MvPolynomial.C (c ^ yd) := by
      rw [evalOneAt_def, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [List.map_cons, ydsToMvR_def, evalList_cons, map_add, map_mul, map_mul]
    dsimp only
    rw [hC1, hC2, evalOneAt_monToMvR_map, ← ydsToMvR_def, ydsToMvR_evalOneAt offLim x c L]
    conv_rhs => rw [ydsToMvR_def, evalList_cons, ← ydsToMvR_def]

/-- Invariance of sortedness and length bound under `applyTdPair`. -/
theorem applyTdPair_inv (i j N : ℕ) (dropI dropJ : Bool) (P : List ((ℕ × List ℕ) × ℤ))
    (hP : ∀ t ∈ P, t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N) :
    ∀ t ∈ applyTdPair i j dropI dropJ P, t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N := by
  rw [applyTdPair_def]
  refine mergeSortPolyBy_forall cmpYDs (fun k ↦ k.2.Pairwise (· ≤ ·) ∧ k.2.length ≤ N) _
    fun row hrow ↦ ?_
  rcases List.mem_map.mp hrow with ⟨⟨⟨yDeg, ds⟩, c⟩, hmem, rfl⟩
  have hds := hP ((yDeg, ds), c) hmem
  dsimp only at hds ⊢
  have hs1 := countRemove_spec (R := ℤ) 0 i hds.1
  have hs2 := countRemove_spec (R := ℤ) 0 j hs1.1
  have hrow_inv : ∀ t ∈ (tdTermLoop i j (countRemove i ds).1 (countRemove j (countRemove i ds).2).1
      (countRemove j (countRemove i ds).2).2 yDeg c
      (Nat.min (countRemove i ds).1 (countRemove j (countRemove i ds).2).1)).reverse,
      t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N := by
    intro t ht; rw [List.mem_reverse] at ht
    have hti := tdTermLoop_inv i j (countRemove i ds).1
      (countRemove j (countRemove i ds).2).1 (countRemove j (countRemove i ds).2).2 yDeg c
      hs2.1 _ le_rfl t ht
    exact ⟨hti.1, by omega⟩
  have dropNat_inv : ∀ (b : Bool) (x : ℕ) {l : List ℕ},
      l.Pairwise (· ≤ ·) ∧ l.length ≤ N →
      (if b then dropNat x l else l).Pairwise (· ≤ ·) ∧
        (if b then dropNat x l else l).length ≤ N := fun b x l hl ↦ by
    cases b
    · exact hl
    · exact ⟨dropNat_sorted x hl.1, le_trans (dropNat_length_le x l) hl.2⟩
  by_cases hboth : (!dropI && !dropJ) = true
  · rw [ite_eq_left hboth]; exact hrow_inv
  · rw [ite_eq_right hboth]
    intro t ht; rcases List.mem_map.mp ht with ⟨⟨⟨yd, d⟩, coef⟩, hd, rfl⟩
    exact dropNat_inv dropJ j (dropNat_inv dropI i (hrow_inv ((yd, d), coef) hd))

/-- Exact soundness of a single free-pair contraction pass `applyTdPair`. -/
theorem applyTdPair_spec {R : Type*} [CommRing R] [Algebra ℚ R] (p N i j : ℕ) (hij : i ≠ j)
    (dropI dropJ : Bool) (c : R) (P : List ((ℕ × List ℕ) × ℤ))
    (hP : ∀ t ∈ P, t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N) :
    let offLim := 2 * (pairsNat p).length + (toffNat p).length
    let D := (-2 * c) • ((MvPolynomial.pderiv (offLim + i)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (offLim + j)).toLinearMap)
    let base := expDiffOp D N (ydsToMvR offLim c P)
    let step1 := if dropI then evalOneAt (offLim + i) base else base
    let step2 := if dropJ then evalOneAt (offLim + j) step1 else step1
    ydsToMvR offLim c (applyTdPair i j dropI dropJ P) = step2 := by
  intro offLim D base step1 step2
  have hsingle : ∀ (yDeg : ℕ) (ds : List ℕ) (coef : ℤ),
      ds.Pairwise (· ≤ ·) → ds.length ≤ N →
      let (u, r1) := countRemove i ds
      let (v, r2) := countRemove j r1
      expDiffOp D N (ydsToMvR offLim c [((yDeg, ds), coef)]) =
        ydsToMvR offLim c (tdTermLoop i j u v r2 yDeg coef (Nat.min u v)).reverse := by
    intro yDeg ds coef hds hlen
    dsimp only
    set u := (countRemove i ds).1
    set r1 := (countRemove i ds).2
    set v := (countRemove j r1).1
    set r2 := (countRemove j r1).2
    have hs1 := countRemove_spec (R := R) offLim i hds
    have hs2 := countRemove_spec (R := R) offLim j hs1.1
    have hi_not : (offLim + i) ∉ r2.map (offLim + ·) := by
      simp only [List.mem_map]; rintro ⟨z, hz, heq⟩
      have hzi : z = i := by omega
      subst hzi; exact hs1.2.2.1 (countRemove_mem j hz)
    have hj_not : (offLim + j) ∉ r2.map (offLim + ·) := by
      simp only [List.mem_map]; rintro ⟨z, hz, heq⟩
      have hzj : z = j := by omega
      subst hzj; exact hs2.2.2.1 hz
    let restPoly : MvPolynomial ℕ R :=
      (coef : MvPolynomial ℕ R) * MvPolynomial.C (c ^ yDeg) * monToMvR (r2.map (offLim + ·))
    have hp_i : MvPolynomial.pderiv (offLim + i) restPoly = 0 := by
      dsimp only [restPoly]
      rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), ← map_mul,
        MvPolynomial.pderiv_C_mul, pderiv_monToMvR_eq_zero _ _ hi_not, mul_zero]
    have hp_j : MvPolynomial.pderiv (offLim + j) restPoly = 0 := by
      dsimp only [restPoly]
      rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), ← map_mul,
        MvPolynomial.pderiv_C_mul, pderiv_monToMvR_eq_zero _ _ hj_not, mul_zero]
    have hmon : (ydsToMvR offLim c [((yDeg, ds), coef)] : MvPolynomial ℕ R) =
        MvPolynomial.X (offLim + i) ^ u * MvPolynomial.X (offLim + j) ^ v * restPoly := by
      rw [ydsToMvR_def, evalList_cons, evalList_nil, add_zero]
      dsimp only [restPoly]
      rw [hs1.2.2.2, hs2.2.2.2]; ring
    have hminN : Nat.min u v ≤ N := by
      have hu : u ≤ ds.length := by omega
      exact le_trans (Nat.min_le_left u v) (le_trans hu hlen)
    have hpair := expDiffOp_pair c (offLim + i) (offLim + j) (by omega) u v N hminN
      restPoly hp_i hp_j
    dsimp only at hpair
    rw [hmon, hpair, ydsToMvR_def, evalList_reverse, ← ydsToMvR_def,
      tdTermLoop_eval offLim i j u v r2 yDeg coef c]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [restPoly]; ring
  have hnodrop : ydsToMvR offLim c (applyTdPair i j false false P) = base := by
    rw [applyTdPair_def, ydsToMvR_def,
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    dsimp only [base]; clear step1 step2 base
    induction P with
    | nil => simp [ydsToMvR_def, expDiffOp_zero_poly]
    | cons kv P ih =>
      rcases kv with ⟨⟨yDeg, ds⟩, coef⟩
      have hkv := hP _ (List.mem_cons_self ..)
      have ih' := ih fun t ht ↦ hP t (List.mem_cons_of_mem _ ht)
      rw [List.map_cons, List.map_cons, List.sum_cons, ← ydsToMvR_def]
      dsimp only
      rw [← hsingle yDeg ds coef hkv.1 hkv.2, ih', ← expDiffOp_sum]
      congr 1
      rw [ydsToMvR_def, ydsToMvR_def, ydsToMvR_def, evalList_cons, evalList_cons, evalList_nil,
        add_zero]
  have hsum_drop1 : ∀ (k : ℕ) (f : ((ℕ × List ℕ) × ℤ) → List ((ℕ × List ℕ) × ℤ))
      (Ls : List ((ℕ × List ℕ) × ℤ)),
      (Ls.map fun x ↦ ydsToMvR offLim c ((f x).map fun ((yd, d), coef) ↦
        ((yd, dropNat k d), coef))).sum =
      evalOneAt (offLim + k) (Ls.map fun x ↦ ydsToMvR offLim c (f x)).sum := fun k f Ls ↦ by
    induction Ls with
    | nil => simp
    | cons x Ls ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add,
        ydsToMvR_evalOneAt offLim k c (f x), ih]
  dsimp only [step2, step1]
  rw [← hnodrop]
  let rowOf : ((ℕ × List ℕ) × ℤ) → List ((ℕ × List ℕ) × ℤ) := fun ((yDeg, ds), coef) ↦
    let (u, r1) := countRemove i ds
    let (v, r2) := countRemove j r1
    (tdTermLoop i j u v r2 yDeg coef (Nat.min u v)).reverse
  cases dropI <;> cases dropJ
  · rfl
  · rw [applyTdPair_def, applyTdPair_def, ydsToMvR_def, ydsToMvR_def,
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h),
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)]
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    simp_rw [← ydsToMvR_def]
    exact hsum_drop1 j rowOf P
  · rw [applyTdPair_def, applyTdPair_def, ydsToMvR_def, ydsToMvR_def,
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h),
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)]
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    simp_rw [← ydsToMvR_def]
    exact hsum_drop1 i rowOf P
  · rw [applyTdPair_def, applyTdPair_def, ydsToMvR_def, ydsToMvR_def,
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h),
      evalList_mergeSortPolyBy cmpYDs (fun a b h ↦ (cmpYDs_eq_iff a b).mp h)]
    simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    rw [List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    simp_rw [← ydsToMvR_def]
    rw [← hsum_drop1 i rowOf P,
      ← hsum_drop1 j (fun x ↦ (rowOf x).map fun ((yd, d), coef) ↦ ((yd, dropNat i d), coef)) P]
    congr 2; funext x; rw [List.map_map]; rfl

/-- Sum of second-order partial-derivative operators over a list of free variable pairs. -/
noncomputable def pairListOp {R : Type*} [CommRing R] (offLim : ℕ) (c : R)
    (pairs : List (ℕ × ℕ)) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  (-2 * c) • (pairs.map fun ij ↦
    (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum

/-- Definitional unfolding of `pairListOp`. -/
theorem pairListOp_def {R : Type*} [CommRing R] (offLim : ℕ) (c : R)
    (pairs : List (ℕ × ℕ)) :
    pairListOp offLim c pairs =
      (-2 * c) • (pairs.map fun ij ↦
        (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum := by rfl

private lemma pairListOp_comm_evalOneAt {R : Type*} [CommRing R] (offLim : ℕ) (c : R)
    (x : ℕ) :
    ∀ (pairs : List (ℕ × ℕ)) (_ : !(pairOccurs x pairs) = true) (Q : MvPolynomial ℕ R),
      pairListOp offLim c pairs (evalOneAt (offLim + x) Q) =
        evalOneAt (offLim + x) (pairListOp offLim c pairs Q)
  | [], _, Q => by simp [pairListOp]
  | (a, b) :: rest, hx, Q => by
    cases hax : a == x <;> cases hbx : b == x
    · simp only [pairOccurs, hax, hbx, Bool.false_or] at hx
      have hax' : a ≠ x := fun h ↦ by simp [h] at hax
      have hbx' : b ≠ x := fun h ↦ by simp [h] at hbx
      have ha : offLim + a ≠ offLim + x := by omega
      have hb : offLim + b ≠ offLim + x := by omega
      have ih := pairListOp_comm_evalOneAt offLim c x rest hx Q
      dsimp only [pairListOp] at ih ⊢
      rw [List.map_cons, List.sum_cons, smul_add, LinearMap.add_apply, LinearMap.add_apply,
        map_add, ih]
      congr 1
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
      change (-2 * c) • MvPolynomial.pderiv (offLim + a)
          (MvPolynomial.pderiv (offLim + b) (evalOneAt (offLim + x) Q)) =
        (-2 * c) • evalOneAt (offLim + x)
          (MvPolynomial.pderiv (offLim + a) (MvPolynomial.pderiv (offLim + b) Q))
      rw [evalOneAt_pderiv_comm hb, evalOneAt_pderiv_comm ha]
    · simp [pairOccurs, hax, hbx] at hx
    · simp [pairOccurs, hax, hbx] at hx
    · simp [pairOccurs, hax, hbx] at hx

private lemma dropsDegTwo_pairListOp {R : Type*} [CommRing R] (offLim : ℕ) (c : R)
    (pairs : List (ℕ × ℕ)) : DropsDegTwo (pairListOp offLim c pairs) := by
  rw [pairListOp]
  exact dropsDegTwo_smul _ (dropsDegTwo_listSum _ fun D hD ↦ by
    simp only [List.mem_map] at hD; rcases hD with ⟨ij, _, rfl⟩; exact dropsDegTwo_pderiv_comp _ _)

private lemma ydsToMvR_totalDegree_le {R : Type*} [CommRing R] (offLim N : ℕ) (c : R)
    (P : List ((ℕ × List ℕ) × ℤ)) (hP : ∀ t ∈ P, t.1.2.length ≤ N) :
    (ydsToMvR offLim c P : MvPolynomial ℕ R).totalDegree ≤ N := by
  induction P with
  | nil => simp [ydsToMvR_def]
  | cons kv P ih =>
    rcases kv with ⟨⟨yDeg, ds⟩, coef⟩
    rw [ydsToMvR_def, evalList_cons, ← ydsToMvR_def]
    dsimp only
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R), ← mul_assoc, ← map_mul]
      have hC : (MvPolynomial.C ((coef : R) * c ^ yDeg) : MvPolynomial ℕ R).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hmon : (monToMvR (ds.map (offLim + ·)) : MvPolynomial ℕ R).totalDegree ≤ N :=
        (monToMvR_totalDegree_le _).trans
          (by rw [List.length_map]; exact hP _ (List.mem_cons_self ..))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC, zero_add]; exact hmon)
    · exact ih fun t ht ↦ hP t (List.mem_cons_of_mem _ ht)

private lemma pderiv_comp_sum_comm {R : Type*} [CommRing R] (offLim i j : ℕ) :
    ∀ rest : List (ℕ × ℕ),
      ((MvPolynomial.pderiv (offLim + i)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (offLim + j)).toLinearMap) ∘ₗ
        (rest.map fun ij ↦
          (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap :
            List (MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)).sum =
      (rest.map fun ij ↦
          (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap :
            List (MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)).sum ∘ₗ
        ((MvPolynomial.pderiv (offLim + i)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (offLim + j)).toLinearMap)
  | [] => by simp
  | ab :: rest => by
    rw [List.map_cons, List.sum_cons, LinearMap.comp_add, LinearMap.add_comp,
      pderiv_comp_sum_comm offLim i j rest, pderiv_comp_comm]

/-- Exact soundness of `applyTdPairsList` under evaluation at `reducedEvalFree p`. -/
theorem applyTdPairsList_spec {R : Type*} [CommRing R] [Algebra ℚ R] (p N : ℕ) (c : R) :
    ∀ (pairs : List (ℕ × ℕ)), (∀ ij ∈ pairs, ij.1 ≠ ij.2) →
      ∀ (P : List ((ℕ × List ℕ) × ℤ)), (∀ t ∈ P, t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ N) →
      let offLim := 2 * (pairsNat p).length + (toffNat p).length
      (expDiffOp (pairListOp offLim c pairs) N (ydsToMvR offLim c P)).eval (reducedEvalFree p) =
        (ydsToMvR offLim c (applyTdPairsList pairs P)).eval (reducedEvalFree p)
  | [], _, P, _ => by
    intro offLim; simp [applyTdPairsList_nil, pairListOp, expDiffOp_zero_op]
  | (i, j) :: rest, hnd, P, hP => by
    intro offLim
    have hij : i ≠ j := hnd (i, j) (List.mem_cons_self ..)
    have hnd_rest : ∀ ij ∈ rest, ij.1 ≠ ij.2 := fun ij hij' ↦ hnd ij (List.mem_cons_of_mem _ hij')
    let dropI := !(pairOccurs i rest)
    let dropJ := !(pairOccurs j rest)
    let D_head : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
      (-2 * c) • ((MvPolynomial.pderiv (offLim + i)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (offLim + j)).toLinearMap)
    let D_rest : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R := pairListOp offLim c rest
    have hD_eq : pairListOp offLim c ((i, j) :: rest) = D_head + D_rest := by
      dsimp only [pairListOp, D_head, D_rest]; rw [List.map_cons, List.sum_cons, smul_add]
    have hcomm : D_head ∘ₗ D_rest = D_rest ∘ₗ D_head := by
      dsimp only [D_head, D_rest, pairListOp]
      rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.comp_smul,
        smul_comm (-2 * c) (-2 * c)]
      congr 2
      exact pderiv_comp_sum_comm offLim i j rest
    have hdeg : (ydsToMvR offLim c P : MvPolynomial ℕ R).totalDegree ≤ 2 * N + 1 :=
      (ydsToMvR_totalDegree_le offLim N c P fun t ht ↦ (hP t ht).2).trans (by omega)
    rw [hD_eq, add_comm D_head D_rest, expDiffOp_add (dropsDegTwo_pairListOp offLim c rest)
      (dropsDegTwo_smul _ (dropsDegTwo_pderiv_comp _ _)) hcomm.symm hdeg]
    have hdropI_comm : ∀ Q : MvPolynomial ℕ R,
        (expDiffOp D_rest N (if dropI then evalOneAt (offLim + i) Q else Q)).eval
          (reducedEvalFree p) =
        (expDiffOp D_rest N Q).eval (reducedEvalFree p) := fun Q ↦ by
      by_cases hdi : dropI = true
      · rw [ite_eq_left hdi,
          ← evalOneAt_comm_expDiffOp D_rest (fun P' ↦ pairListOp_comm_evalOneAt offLim c i rest
            hdi P') Q,
          eval_reducedEvalFree_evalOneAt p (offLim + i) (by omega)]
      · rw [ite_eq_right hdi]
    have hdropJ_comm : ∀ Q : MvPolynomial ℕ R,
        (expDiffOp D_rest N (if dropJ then evalOneAt (offLim + j) Q else Q)).eval
          (reducedEvalFree p) =
        (expDiffOp D_rest N Q).eval (reducedEvalFree p) := fun Q ↦ by
      by_cases hdj : dropJ = true
      · rw [ite_eq_left hdj,
          ← evalOneAt_comm_expDiffOp D_rest (fun P' ↦ pairListOp_comm_evalOneAt offLim c j rest
            hdj P') Q,
          eval_reducedEvalFree_evalOneAt p (offLim + j) (by omega)]
      · rw [ite_eq_right hdj]
    have hpair := applyTdPair_spec (R := R) p N i j hij dropI dropJ c P hP
    change ydsToMvR offLim c (applyTdPair i j dropI dropJ P) =
      if dropJ then evalOneAt (offLim + j)
        (if dropI then evalOneAt (offLim + i) (expDiffOp D_head N (ydsToMvR offLim c P))
          else expDiffOp D_head N (ydsToMvR offLim c P))
      else (if dropI then evalOneAt (offLim + i) (expDiffOp D_head N (ydsToMvR offLim c P))
        else expDiffOp D_head N (ydsToMvR offLim c P)) at hpair
    rw [← hdropI_comm (expDiffOp D_head N (ydsToMvR offLim c P)),
      ← hdropJ_comm (if dropI then evalOneAt (offLim + i) (expDiffOp D_head N (ydsToMvR offLim c P))
        else expDiffOp D_head N (ydsToMvR offLim c P)),
      ← hpair]
    rw [applyTdPairsList_cons]
    exact applyTdPairsList_spec p N c rest hnd_rest (applyTdPair i j dropI dropJ P)
      (applyTdPair_inv i j N dropI dropJ P hP)

private lemma evalIntPoly_prependZeros {R : Type*} [CommRing R] (c : R) :
    ∀ (k : ℕ) (l : List ℤ), evalIntPoly c (prependZeros k l) = c ^ k * evalIntPoly c l
  | 0, l => by simp [prependZeros]
  | k + 1, l => by
    rw [prependZeros, evalIntPoly_cons, Int.cast_zero, zero_add,
      evalIntPoly_prependZeros c k l, pow_succ']; ring

private lemma evalIntPoly_buildUniPoly {R : Type*} [CommRing R] (c : R) :
    ∀ (cur : ℕ) (L : List (ℕ × ℤ)),
      L.Pairwise (fun a b ↦ a.1 < b.1) → (∀ x ∈ L, cur ≤ x.1) →
      c ^ cur * evalIntPoly c (buildUniPoly cur L) = evalList (fun d : ℕ ↦ c ^ d) L
  | _, [], _, _ => by simp [buildUniPoly]
  | cur, (deg, cf) :: rest, hpw, hcur => by
    have hdeg_ge : cur ≤ deg := hcur (deg, cf) (List.mem_cons_self ..)
    have hmax : max cur deg + 1 = deg + 1 := by omega
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hcur' : ∀ x ∈ rest, deg + 1 ≤ x.1 := fun x hx ↦
      Nat.succ_le_of_lt ((List.pairwise_cons.mp hpw).1 x hx)
    have ih := evalIntPoly_buildUniPoly c (deg + 1) rest hpw' hcur'
    rw [buildUniPoly, hmax, evalIntPoly_prependZeros, evalIntPoly_cons, mul_add, mul_add,
      ← mul_assoc, ← pow_add, show cur + (deg - cur) = deg by omega,
      show c ^ cur * (c ^ (deg - cur) * (c * evalIntPoly c (buildUniPoly (deg + 1) rest))) =
        c ^ (deg + 1) * evalIntPoly c (buildUniPoly (deg + 1) rest) by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, show cur + (deg - cur) = deg by omega,
          pow_succ']; ring,
      ih, evalList_cons]
    ring

/-- Soundness of univariate coefficient extraction `toUniPoly`. -/
theorem toUniPoly_spec {R : Type*} [CommRing R] (p : ℕ) (c : R)
    (P : List ((ℕ × List ℕ) × ℤ)) :
    let offLim := 2 * (pairsNat p).length + (toffNat p).length
    (ydsToMvR offLim c P).eval (reducedEvalFree p) = evalIntPoly c (toUniPoly P) := by
  intro offLim
  let rows := P.filterMap fun ((yDeg, _), cf) ↦ if cf == 0 then none else some [(yDeg, cf)]
  have hpw : (mergeSortPolyBy natCmp rows).Pairwise (fun a b ↦ a.1 < b.1) := by
    have hp0 := mergeSortPolyBy_pairwise natCmp (fun a b h ↦ (natCmp_eq_iff a b).mp h)
      natCmp_lt_gt natCmp_lt_trans rows fun row hrow ↦ by
      rw [List.mem_filterMap] at hrow
      rcases hrow with ⟨⟨⟨yDeg, _⟩, cf⟩, _, hres⟩
      dsimp only at hres
      by_cases hc : cf = 0
      · simp [hc] at hres
      · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hres
        rw [← hres]; exact List.pairwise_singleton _ _
    refine hp0.imp fun {a b} hab ↦ ?_
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact h
    · have : natCmp a.1 b.1 = .eq := (natCmp_eq_iff _ _).mpr h
      rw [hab] at this; cases this
    · have hdef : natCmp b.1 a.1 =
          if b.1 < a.1 then .lt else if a.1 < b.1 then .gt else .eq := rfl
      have hblt : natCmp b.1 a.1 = .lt := by rw [hdef, ite_eq_left h]
      have hgt : natCmp a.1 b.1 = .gt := (natCmp_lt_gt b.1 a.1).mp hblt
      rw [hab] at hgt; cases hgt
  have huni := evalIntPoly_buildUniPoly c 0 (mergeSortPolyBy natCmp rows) hpw
    (fun _ _ ↦ Nat.zero_le _)
  rw [pow_zero, one_mul] at huni
  rw [toUniPoly_def]; dsimp only; rw [huni]
  rw [evalList_mergeSortPolyBy natCmp (fun a b h ↦ (natCmp_eq_iff a b).mp h)]
  have hmon_one : ∀ d : List ℕ,
      (monToMvR (d.map (offLim + ·)) : MvPolynomial ℕ R).eval (reducedEvalFree p) = 1 := by
    intro d; induction d with
    | nil => simp
    | cons a as ih =>
      have hred : reducedEvalFree (R := R) p (offLim + a) = 1 := by
        rw [reducedEvalFree_def]; dsimp only; exact ite_eq_right (by omega)
      rw [List.map_cons, monToMvR_cons, MvPolynomial.eval_mul, MvPolynomial.eval_X, hred, ih,
        one_mul]
  clear huni hpw
  induction P with
  | nil => simp [rows, ydsToMvR_def]
  | cons kv P ih =>
    rcases kv with ⟨⟨yDeg, ds⟩, cf⟩
    rw [ydsToMvR_def, evalList_cons, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_mul, ← map_intCast (MvPolynomial.C : R →+* MvPolynomial ℕ R),
      MvPolynomial.eval_C, MvPolynomial.eval_C,
      hmon_one ds, mul_one, ← ydsToMvR_def, ih]
    dsimp only [rows, List.filterMap_cons]
    by_cases hcf : cf = 0
    · subst hcf; simp
    · have hbeq : (cf == 0) = false := beq_false_of_ne hcf
      simp [hbeq]

/-- Full soundness of `evalZPolyFast` against `expDiffOp (reducedDiffOp p c) (p * m)` on the
reduced Pfaffian power. -/
theorem reducedDiffOp_pfaffian_eq_evalZPolyFast {R : Type*} [CommRing R] [Algebra ℚ R]
    (p m : ℕ) (c : R) :
    (expDiffOp (reducedDiffOp p c) (p * m)
      ((-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) *
        (isAlternating_reducedSkewMat p R).pfaffian ^ m)).eval (reducedEvalFree p) =
      evalIntPoly c (evalZPolyFast p m) := by
  set pairs := pairsNat p
  set toffs := toffNat p
  set twoNp := 2 * pairs.length
  set offLim := twoNp + toffs.length
  set pf := pfSkewPoly p
  have hpairs_ne : ∀ ij ∈ pairs, ij.1 ≠ ij.2 := fun ij hij ↦
    ne_of_lt (mem_pairsNat.mp hij).2.2
  cases m with
  | zero =>
    have h1 : (expDiffOp (reducedDiffOp p c) (p * 0)
        ((-1 : MvPolynomial ℕ R) ^ (0 * p * (p + 1) / 2) *
          (isAlternating_reducedSkewMat p R).pfaffian ^ 0)).eval (reducedEvalFree p) = 1 := by
      simp [expDiffOp_def]
    have h2 : (expDiffOp (pairListOp offLim c pairs) 0 (ydsToMvR offLim c [((0, []), 1)])).eval
        (reducedEvalFree p) = 1 := by
      simp [expDiffOp_def, ydsToMvR_def]
    change _ = evalIntPoly c (toUniPoly (applyTdPairsList pairs [((0, []), 1)]))
    rw [h1, ← toUniPoly_spec p c (applyTdPairsList pairs [((0, []), 1)]),
      ← applyTdPairsList_spec p 0 c pairs hpairs_ne [((0, []), 1)] (fun t ht ↦ by
        simp only [List.mem_singleton] at ht; subst ht; exact ⟨List.Pairwise.nil, by simp⟩),
      h2]
  | succ k =>
    let m : ℕ := k + 1
    set m1 := m / 2
    set m2 := m - m1
    set P := sPow pf m1
    set Q := if m1 == m2 then P else sPow pf m2
    set Q' := if (m * p * (p + 1) / 2) % 2 == 0 then Q else negPoly Q
    set bP := groupBySig (fun t ↦ monSig twoNp offLim t.1) P
    set bQ := groupBySig (fun t ↦ negSig (monSig twoNp offLim t.1)) Q'
    set collapsed := collapseMulBuckets twoNp offLim bP bQ
    change _ = evalIntPoly c (toUniPoly (applyTdPairsList pairs collapsed))
    have hm12 : m1 + m2 = m := Nat.add_sub_cancel' (Nat.div_le_self m 2)
    have hQ_eq : Q = sPow pf m2 := by
      dsimp only [Q]; split_ifs with h12
      · dsimp only [P]; rw [show m1 = m2 by simpa using h12]
      · rfl
    have hP_inv : ∀ t ∈ P, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ m1 * p := fun t ht ↦
      ⟨sPow_sorted (pfSkewPoly_sorted p) m1 t ht,
        le_of_eq (sPow_len (pfSkewPoly_len p) m1 t ht)⟩
    have hQ_inv : ∀ t ∈ Q', t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ m2 * p := fun t ht ↦ by
      dsimp only [Q'] at ht; split_ifs at ht
      · rw [hQ_eq] at ht
        exact ⟨sPow_sorted (pfSkewPoly_sorted p) m2 t ht,
          le_of_eq (sPow_len (pfSkewPoly_len p) m2 t ht)⟩
      · rw [hQ_eq] at ht
        exact ⟨negPoly_sorted (sPow_sorted (pfSkewPoly_sorted p) m2) t ht,
          le_of_eq (negPoly_len (sPow_len (pfSkewPoly_len p) m2) t ht)⟩
    have hps_inv : ∀ b ∈ bP, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ m1 * p ∧
        monSig twoNp offLim t.1 = b.1 := fun b hb t ht ↦
      ⟨(hP_inv t (groupBySig_mem _ P b hb t ht)).1,
        (hP_inv t (groupBySig_mem _ P b hb t ht)).2,
        groupBySig_key _ P b hb t ht⟩
    have hqs_inv : ∀ b ∈ bQ, ∀ t ∈ b.2, t.1.Pairwise (· ≤ ·) ∧ t.1.length ≤ m2 * p ∧
        negSig (monSig twoNp offLim t.1) = b.1 := fun b hb t ht ↦
      ⟨(hQ_inv t (groupBySig_mem _ Q' b hb t ht)).1,
        (hQ_inv t (groupBySig_mem _ Q' b hb t ht)).2,
        groupBySig_key _ Q' b hb t ht⟩
    have hcol_inv : ∀ t ∈ collapsed, t.1.2.Pairwise (· ≤ ·) ∧ t.1.2.length ≤ p * m := fun t ht ↦ by
      have hci := collapseMulBuckets_inv pairs.length offLim (m1 * p) (m2 * p) (by omega)
        (fun b hb t' ht' ↦ ⟨(hps_inv b hb t' ht').1, (hps_inv b hb t' ht').2.1⟩)
        (fun b hb t' ht' ↦ ⟨(hqs_inv b hb t' ht').1, (hqs_inv b hb t' ht').2.1⟩) t ht
      exact ⟨hci.1, le_trans hci.2 (by rw [← add_mul, hm12, Nat.mul_comm])⟩
    rw [← toUniPoly_spec p c (applyTdPairsList pairs collapsed),
      ← applyTdPairsList_spec p (p * m) c pairs hpairs_ne collapsed hcol_inv]
    have hcol_sound := collapseMulBuckets_sound (R := R) p (m1 * p) (m2 * p) (p * m)
      (by rw [← add_mul, hm12, Nat.mul_comm]) c bP bQ
      (groupBySig_pairwise _ P) (groupBySig_pairwise _ Q') hps_inv hqs_inv
    dsimp only at hcol_sound
    change ydsToMvR offLim c collapsed = _ at hcol_sound
    rw [hcol_sound, polyToMvR_groupBySig, polyToMvR_groupBySig]
    have hPQ_eq : (polyToMvR P : MvPolynomial ℕ R) * polyToMvR Q' =
        (-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) *
          (isAlternating_reducedSkewMat p R).pfaffian ^ m := by
      rw [← polyToMvR_pfSkewPoly p R]
      have hP_mv : (polyToMvR P : MvPolynomial ℕ R) = polyToMvR pf ^ m1 := polyToMvR_sPow pf m1
      have hQ_mv : (polyToMvR Q : MvPolynomial ℕ R) = polyToMvR pf ^ m2 := by
        rw [hQ_eq]; exact polyToMvR_sPow pf m2
      have hQ'_mv : (polyToMvR Q' : MvPolynomial ℕ R) =
          (-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) * polyToMvR pf ^ m2 := by
        dsimp only [Q']; split_ifs with hev
        · have hmod : (m * p * (p + 1) / 2) % 2 = 0 := by simpa using hev
          have hpow : (-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) = 1 := by
            rw [← Nat.div_add_mod (m * p * (p + 1) / 2) 2, hmod, add_zero, pow_mul]; norm_num
          rw [hQ_mv, hpow, one_mul]
        · have hmod : (m * p * (p + 1) / 2) % 2 = 1 := by simp at hev; omega
          have hpow : (-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) = -1 := by
            rw [← Nat.div_add_mod (m * p * (p + 1) / 2) 2, hmod, pow_add, pow_mul]; norm_num
          rw [polyToMvR_negPoly, hQ_mv, hpow]; ring
      rw [hP_mv, hQ'_mv, show (-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) *
          polyToMvR pf ^ m2 = polyToMvR pf ^ m2 * (-1) ^ (m * p * (p + 1) / 2) by ring]
      rw [← mul_assoc, ← pow_add, hm12]; ring
    rw [hPQ_eq]
    have hfree_eq : pairListOp (R := R) offLim c pairs = freeDiffOp p c := by
      rw [pairListOp, freeDiffOp_def]
    have hfree_comm : ∀ P' : MvPolynomial ℕ R,
        freeDiffOp p c (evalZeroLt offLim P') = evalZeroLt offLim (freeDiffOp p c P') := fun P' ↦ by
      rw [freeDiffOp_def]; dsimp only
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
      congr 1
      have hlist_comm : ∀ ls : List (ℕ × ℕ),
          (ls.map fun ij ↦ (MvPolynomial.pderiv (R := R) (offLim + ij.1)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum (evalZeroLt offLim P') =
          evalZeroLt offLim ((ls.map fun ij ↦
            (MvPolynomial.pderiv (R := R) (offLim + ij.1)).toLinearMap ∘ₗ
              (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum P') := fun ls ↦ by
        induction ls with
        | nil => simp
        | cons ij ls ihls =>
          simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ihls]
          congr 1; simp only [LinearMap.comp_apply]
          change MvPolynomial.pderiv (offLim + ij.1)
              (MvPolynomial.pderiv (offLim + ij.2) (evalZeroLt offLim P')) =
            evalZeroLt offLim (MvPolynomial.pderiv (offLim + ij.1)
              (MvPolynomial.pderiv (offLim + ij.2) P'))
          rw [evalZeroLt_pderiv_comm (by omega : offLim ≤ offLim + ij.2),
            evalZeroLt_pderiv_comm (by omega : offLim ≤ offLim + ij.1)]
      exact hlist_comm pairs
    rw [hfree_eq, ← evalZeroLt_comm_expDiffOp (freeDiffOp p c) hfree_comm,
      eval_reducedEvalFree_evalZeroLt p offLim le_rfl]
    have hdeg_main : ((-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) *
        (isAlternating_reducedSkewMat p R).pfaffian ^ m).totalDegree ≤ 2 * (p * m) + 1 := by
      have hpow : ((-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2)).totalDegree = 0 := by
        rw [show (-1 : MvPolynomial ℕ R) ^ (m * p * (p + 1) / 2) =
          MvPolynomial.C ((-1 : R) ^ (m * p * (p + 1) / 2)) by simp]
        exact MvPolynomial.totalDegree_C _
      have hpf : (isAlternating_reducedSkewMat p R).pfaffian.totalDegree ≤ p :=
        pfaffian_totalDegree_le p _ _ (reducedSkewMat_totalDegree_le p R)
      have hpm := (totalDegree_pow_le _ m).trans (Nat.mul_le_mul_left m hpf)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hpow, zero_add]; nlinarith)
    rw [← expDiffOp_add (dropsDegTwo_freeDiffOp p c)
        (dropsDegTwo_add (dropsDegTwo_pairsDiffOp p c) (dropsDegTwo_toffsDiffOp p c))
        (pairs_toffs_comm_free p c).symm hdeg_main,
      add_comm (freeDiffOp p c) (pairsDiffOp p c + toffsDiffOp p c), ← reducedDiffOp_eq_split p c]

end

end Soundness

end Papers.arxiv_2510_20398
