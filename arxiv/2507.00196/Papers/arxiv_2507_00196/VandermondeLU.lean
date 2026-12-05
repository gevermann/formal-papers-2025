module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Melvin Kallmayer, Leo
   Wennmann, "A Simple Algorithm for Trimmed Multipoint Evaluation", arXiv:2507.00196,
   https://arxiv.org/abs/2507.00196. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2507_00196.FieldQuery
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Vandermonde LU and Inverse UL Decompositions in `FreeM (FieldQuery F)`

Executable straight-line Gaussian elimination without pivoting (`luDecompProg`) and
forward/backward triangular inversion (`invLowerUnitriProg`, `invUpperTriProg`) in the
unit-cost field-operation model `FreeM (FieldQuery F)`.

For any Vandermonde matrix $V = V(z_0, \dots, z_d)$ with pairwise distinct nodes
$z_i \in \mathbb F$:

* Every leading principal submatrix of $V$ is itself a Vandermonde matrix on a prefix of the
  nodes and therefore has nonzero determinant (`Matrix.det_vandermonde_ne_zero_iff`).
* `vandermondeLUProg` computes $V = L \cdot U$ with $L$ lower unitriangular and $U$ upper
  triangular with nonzero diagonal, performing no division by zero and at most
  `4 * (d + 1) ^ 3` field operations (`algo:TrimmedEval:LU`, `main.tex:318,411`).
* `vandermondeInvULProg` computes $V^{-1} = U \cdot L$ with $U = U_0^{-1}$ upper triangular
  and $L = L_0^{-1}$ lower unitriangular (so $V \cdot U = L^{-1}$), performing no division by
  zero and at most `11 * (d + 1) ^ 3` field operations (`algo:TrimmedInt:LU`, `main.tex:477,555`).
-/

public section

namespace Papers.arxiv_2507_00196

universe u

open Cslib Matrix

/-! ### Vandermonde matrix construction -/

/-- Compute `[cur, cur * x, ..., cur * x ^ (m - 1)]` as a `Fin m → F` vector using at most
`m` multiplication queries. -/
@[expose] def rowPowersProg {F : Type u} (x : F) :
    (m : ℕ) → F → FreeM (FieldQuery F) (Fin m → F)
  | 0, _ => pure Fin.elim0
  | 1, cur => pure fun _ ↦ cur
  | m + 2, cur => do
    let next ← FieldQuery.doMul cur x
    let rest ← rowPowersProg x (m + 1) next
    return Fin.cons cur rest

theorem eval_rowPowersProg {F : Type u} [CommSemiring F] [Sub F] [Div F] (x : F) :
    ∀ (m : ℕ) (cur : F),
      (rowPowersProg x m cur).eval FieldQuery.honest = fun j : Fin m ↦ cur * x ^ (j : ℕ)
  | 0, _ => funext fun j ↦ j.elim0
  | 1, cur => funext fun j ↦ by
    simp [rowPowersProg]
  | m + 2, cur => by
    simp only [rowPowersProg, FreeM.eval_bind, FieldQuery.eval_doMul, FreeM.eval_pure,
      eval_rowPowersProg x (m + 1)]
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp only [Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc]

theorem countQueries_rowPowersProg_le {F : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (x : F) :
    ∀ (m : ℕ) (cur : F), (rowPowersProg x m cur).countQueries oracle ≤ m
  | 0, _ => by simp [rowPowersProg]
  | 1, _ => by simp [rowPowersProg]
  | m + 2, cur => by
    have ih := countQueries_rowPowersProg_le oracle x (m + 1) (oracle (.mul cur x))
    simp only [rowPowersProg, FreeM.countQueries_bind, FieldQuery.countQueries_doMul,
      FreeM.eval_lift, FreeM.countQueries_pure, add_zero]
    omega

theorem noDivZero_rowPowersProg {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (x : F) :
    ∀ (m : ℕ) (cur : F), NoDivZero oracle (rowPowersProg x m cur)
  | 0, _ => noDivZero_pure oracle _
  | 1, _ => noDivZero_pure oracle _
  | m + 2, cur =>
    noDivZero_bind oracle (noDivZero_doMul oracle cur x) <|
      noDivZero_bind oracle (noDivZero_rowPowersProg oracle x (m + 1) _) <|
        noDivZero_pure oracle _

/-- Construct the Vandermonde matrix $V(z_0, \dots, z_d) \in F^{(d+1)\times(d+1)}$ in
`FreeM (FieldQuery F)` using at most `(d + 1) ^ 2` field multiplications. -/
@[expose] def vandermondeProg {F : Type u} [One F] (d : ℕ) (z : Fin (d + 1) → F) :
    FreeM (FieldQuery F) (Matrix (Fin (d + 1)) (Fin (d + 1)) F) :=
  Matrix.of <$> tabulateFin (d + 1) fun i ↦ rowPowersProg (z i) (d + 1) 1

theorem eval_vandermondeProg {F : Type u} [CommRing F] [Div F]
    (d : ℕ) (z : Fin (d + 1) → F) :
    (vandermondeProg d z).eval FieldQuery.honest = Matrix.vandermonde z := by
  ext i j
  simp only [vandermondeProg, FreeM.eval_map, eval_tabulateFin, eval_rowPowersProg,
    Matrix.of_apply, one_mul, Matrix.vandermonde_apply]

theorem countQueries_vandermondeProg_le {F : Type u} [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (d : ℕ) (z : Fin (d + 1) → F) :
    (vandermondeProg d z).countQueries oracle ≤ (d + 1) ^ 2 := by
  simp only [vandermondeProg, FreeM.countQueries_map, countQueries_tabulateFin]
  calc ∑ i : Fin (d + 1), (rowPowersProg (z i) (d + 1) 1).countQueries oracle
      ≤ ∑ _i : Fin (d + 1), (d + 1) := Finset.sum_le_sum fun i _ ↦
        countQueries_rowPowersProg_le oracle (z i) (d + 1) 1
    _ = (d + 1) ^ 2 := by simp [sq]

theorem noDivZero_vandermondeProg {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (d : ℕ) (z : Fin (d + 1) → F) :
    NoDivZero oracle (vandermondeProg d z) :=
  noDivZero_map oracle _ <| noDivZero_tabulateFin oracle (d + 1) _ fun i ↦
    noDivZero_rowPowersProg oracle (z i) (d + 1) 1

/-! ### Straight-line Gaussian elimination without pivoting (`LU` decomposition) -/

/-- One elimination step at column `k` of straight-line Doolittle Gaussian elimination. -/
@[expose] def luStepProg {F : Type u} [Zero F] (m : ℕ)
    (st : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F) (k : Fin m) :
    FreeM (FieldQuery F) (Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F) := do
  let L := st.1
  let U := st.2
  let piv := U k k
  let mult ← tabulateFin m fun i ↦
    if k < i then FieldQuery.doDiv (U i k) piv else pure 0
  let U' ← Matrix.of <$> tabulateFin m fun i ↦ tabulateFin m fun j ↦
    if k < i ∧ k < j then do
      let prod ← FieldQuery.doMul (mult i) (U k j)
      FieldQuery.doSub (U i j) prod
    else if k < i ∧ j = k then
      pure 0
    else
      pure (U i j)
  let L' : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦
    if k < i ∧ j = k then mult i else L i j
  return (L', U')

/-- Straight-line Gaussian elimination without pivoting computing `(L, U)` with `L * U = A`. -/
@[expose] def luDecompProg {F : Type u} [Zero F] [One F] (m : ℕ)
    (A : Matrix (Fin m) (Fin m) F) :
    FreeM (FieldQuery F) (Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F) :=
  foldlMList (luStepProg m) (List.finRange m) (1, A)

private theorem countQueries_luStepProg_le {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ)
    (st : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F) (k : Fin m) :
    (luStepProg m st k).countQueries oracle ≤ 3 * m ^ 2 := by
  simp only [luStepProg, FreeM.countQueries_bind, FreeM.countQueries_map,
    FreeM.countQueries_pure, countQueries_tabulateFin, add_zero]
  have h1 : ∑ i : Fin m,
      (if k < i then FieldQuery.doDiv (st.2 i k) (st.2 k k) else pure 0).countQueries oracle ≤
        m := by
    calc ∑ i : Fin m,
          (if k < i then FieldQuery.doDiv (st.2 i k) (st.2 k k) else pure 0).countQueries oracle
        ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ by
          split_ifs <;> simp
      _ = m := by simp
  have h2 : ∑ i : Fin m, ∑ j : Fin m,
      (if k < i ∧ k < j then do
        let prod ← FieldQuery.doMul
          ((tabulateFin m fun i ↦
            if k < i then FieldQuery.doDiv (st.2 i k) (st.2 k k) else pure 0).eval oracle i)
          (st.2 k j)
        FieldQuery.doSub (st.2 i j) prod
      else if k < i ∧ j = k then pure 0
      else pure (st.2 i j)).countQueries oracle ≤ 2 * m ^ 2 := by
    calc _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs <;> simp
      _ = 2 * m ^ 2 := by simp [sq]; ring
  have hm : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  omega

theorem countQueries_luDecompProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ) (A : Matrix (Fin m) (Fin m) F) :
    (luDecompProg m A).countQueries oracle ≤ 3 * m ^ 3 := by
  have h := countQueries_foldlMList_le oracle (luStepProg m) (3 * m ^ 2)
    (fun st k ↦ countQueries_luStepProg_le oracle m st k) (List.finRange m) (1, A)
  rw [List.length_finRange] at h
  calc (luDecompProg m A).countQueries oracle
      ≤ m * (3 * m ^ 2) := h
    _ = 3 * m ^ 3 := by ring

/-- Loop invariant for straight-line Gaussian elimination after columns `0, …, r - 1`. -/
private structure LUInv {F : Type u} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (r : ℕ)
    (L U : Matrix (Fin m) (Fin m) F) : Prop where
  prod_eq : L * U = A
  L_lower : L.IsLowerTriangular
  L_diag : ∀ i, L i i = 1
  L_tail : ∀ i j : Fin m, r ≤ (j : ℕ) → j < i → L i j = 0
  U_prefix : ∀ i j : Fin m, (j : ℕ) < r → j < i → U i j = 0

/-- All leading principal minors of `A` are nonzero. -/
def HasNonzeroLeadingMinors {F : Type u} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ k : Fin m,
    (A.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
      (Fin.castLE (Nat.succ_le_of_lt k.isLt))).det ≠ 0

private theorem submatrix_mul_of_isLowerTriangular {F : Type u} [CommRing F] {m r : ℕ}
    (hr : r ≤ m) {L U : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular) :
    (L * U).submatrix (Fin.castLE hr) (Fin.castLE hr) =
      L.submatrix (Fin.castLE hr) (Fin.castLE hr) *
        U.submatrix (Fin.castLE hr) (Fin.castLE hr) := by
  ext a b
  simp only [submatrix_apply, Matrix.mul_apply]
  have hzero : ∀ t : Fin m, ¬(t : ℕ) < r → L (Fin.castLE hr a) t * U t (Fin.castLE hr b) = 0 := by
    intro t ht
    have hlt : Fin.castLE hr a < t := by
      change (a : ℕ) < (t : ℕ)
      omega
    have hL0 : L (Fin.castLE hr a) t = 0 := hL hlt
    rw [hL0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩))]
  · rw [Finset.sum_map]
    rfl
  · intro t _ ht
    apply hzero t
    intro hlt
    apply ht
    rw [Finset.mem_map]
    exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem LUInv.pivot_ne_zero {F : Type u} [Field F] {m : ℕ}
    {A L U : Matrix (Fin m) (Fin m) F} {k : Fin m}
    (hmin : HasNonzeroLeadingMinors A) (hinv : LUInv A k.val L U) :
    U k k ≠ 0 := by
  let e : Fin (k.val + 1) → Fin m := Fin.castLE (Nat.succ_le_of_lt k.isLt)
  have hsub : A.submatrix e e = L.submatrix e e * U.submatrix e e := by
    rw [← hinv.prod_eq]
    exact submatrix_mul_of_isLowerTriangular (Nat.succ_le_of_lt k.isLt) hinv.L_lower
  have hLsub : (L.submatrix e e).IsLowerTriangular := fun i j hij ↦
    hinv.L_lower (show e i < e j from hij)
  have hUsub : (U.submatrix e e).IsUpperTriangular := fun i j hij ↦ by
    have hjlt : (j : ℕ) < k.val := by
      have hi : (i : ℕ) ≤ k.val := Nat.lt_succ_iff.mp i.isLt
      have hji : (j : ℕ) < (i : ℕ) := hij
      omega
    exact hinv.U_prefix (e i) (e j) hjlt hij
  have hdet : (A.submatrix e e).det = ∏ i : Fin (k.val + 1), U (e i) (e i) := by
    rw [hsub, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hLsub,
      Matrix.det_of_isUpperTriangular hUsub]
    have hL1 : ∏ i : Fin (k.val + 1), (L.submatrix e e) i i = 1 :=
      Finset.prod_eq_one fun i _ ↦ hinv.L_diag (e i)
    rw [hL1, one_mul]
    rfl
  have hne : ∏ i : Fin (k.val + 1), U (e i) (e i) ≠ 0 := hdet ▸ hmin k
  have hk_eq : e (Fin.last k.val) = k := Fin.ext rfl
  rw [← hk_eq]
  intro h0
  apply hne
  exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last k.val)) h0

private theorem noDivZero_luStepProg {F : Type u} [Field F] {m : ℕ}
    {st : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F} {k : Fin m}
    (hpiv : st.2 k k ≠ 0) :
    NoDivZero FieldQuery.honest (luStepProg m st k) := by
  refine noDivZero_bind FieldQuery.honest
    (noDivZero_tabulateFin FieldQuery.honest m _ fun i ↦ ?_) ?_
  · split_ifs
    · exact noDivZero_doDiv FieldQuery.honest hpiv
    · exact noDivZero_pure FieldQuery.honest _
  · refine noDivZero_bind FieldQuery.honest
      (noDivZero_map FieldQuery.honest _ <|
        noDivZero_tabulateFin FieldQuery.honest m _ fun i ↦
          noDivZero_tabulateFin FieldQuery.honest m _ fun j ↦ ?_)
      (noDivZero_pure FieldQuery.honest _)
    split_ifs
    · exact noDivZero_bind FieldQuery.honest (noDivZero_doMul FieldQuery.honest _ _)
        (noDivZero_doSub FieldQuery.honest _ _)
    · exact noDivZero_pure FieldQuery.honest _
    · exact noDivZero_pure FieldQuery.honest _

private theorem luStepProg_preserves {F : Type u} [Field F] {m : ℕ}
    {A L U : Matrix (Fin m) (Fin m) F} {k : Fin m}
    (hmin : HasNonzeroLeadingMinors A) (hinv : LUInv A k.val L U) :
    let res := (luStepProg m (L, U) k).eval FieldQuery.honest
    LUInv A (k.val + 1) res.1 res.2 := by
  have hpiv : U k k ≠ 0 := hinv.pivot_ne_zero hmin
  let mult : Fin m → F := fun i ↦ if k < i then U i k / U k k else 0
  let L' : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦
    if k < i ∧ j = k then mult i else L i j
  let U' : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦
    if k < i ∧ k < j then U i j - mult i * U k j
    else if k < i ∧ j = k then 0
    else U i j
  have heval : (luStepProg m (L, U) k).eval FieldQuery.honest = (L', U') := by
    have hmult :
        (tabulateFin m fun i ↦
          if k < i then FieldQuery.doDiv (U i k) (U k k) else pure 0).eval FieldQuery.honest =
            mult := by
      rw [eval_tabulateFin]
      funext i
      dsimp only [mult]
      split_ifs <;> simp
    simp only [luStepProg, FreeM.eval_bind, FreeM.eval_map, FreeM.eval_pure, hmult]
    refine Prod.ext rfl ?_
    ext i j
    simp only [eval_tabulateFin, Matrix.of_apply, U']
    split_ifs <;> simp
  rw [heval]
  -- Elementary matrices `E`, `Fmat` with `Fmat * E = 1`, `L' = L * Fmat`, `U' = E * U`.
  let E : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦
    (1 : Matrix (Fin m) (Fin m) F) i j - if k < i ∧ j = k then mult i else 0
  let Fmat : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦
    (1 : Matrix (Fin m) (Fin m) F) i j + if k < i ∧ j = k then mult i else 0
  have hFE : Fmat * E = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∑ r : Fin m, Fmat i r * E r j =
        (1 : Matrix (Fin m) (Fin m) F) i j +
          (if k < i ∧ j = k then mult i else 0) -
          (if k < i ∧ j = k then mult i else 0) := by
      have hterm : ∀ r : Fin m, Fmat i r * E r j =
          ((1 : Matrix (Fin m) (Fin m) F) i r * (1 : Matrix (Fin m) (Fin m) F) r j +
            (if k < i ∧ r = k then mult i else 0) * (1 : Matrix (Fin m) (Fin m) F) r j) -
          (1 : Matrix (Fin m) (Fin m) F) i r * (if k < r ∧ j = k then mult r else 0) := by
        intro r
        simp only [Fmat, E, Matrix.of_apply]
        have hcross : (if k < i ∧ r = k then mult i else 0) *
            (if k < r ∧ j = k then mult r else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.2 ▸ h2.1) (lt_irrefl k)
          · simp
          · simp
          · simp
        rw [add_mul, mul_sub, mul_sub, hcross, sub_zero]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ r : Fin m, (1 : Matrix (Fin m) (Fin m) F) i r *
          (1 : Matrix (Fin m) (Fin m) F) r j = (1 : Matrix (Fin m) (Fin m) F) i j := by
        simpa [Matrix.mul_apply] using congrFun₂ (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) F)) i j
      have h2 : ∑ r : Fin m, (if k < i ∧ r = k then mult i else 0) *
          (1 : Matrix (Fin m) (Fin m) F) r j = if k < i ∧ j = k then mult i else 0 := by
        rw [Finset.sum_eq_single j]
        · simp [Matrix.one_apply_eq]
        · intro r _ hrj
          simp [Matrix.one_apply_ne hrj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h3 : ∑ r : Fin m, (1 : Matrix (Fin m) (Fin m) F) i r *
          (if k < r ∧ j = k then mult r else 0) = if k < i ∧ j = k then mult i else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply_eq]
        · intro r _ hri
          simp [Matrix.one_apply_ne hri.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1, h2, h3]
    rw [hsum, add_sub_cancel_right]
  have hL'eq : L' = L * Fmat := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [L', Fmat, Matrix.of_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ r : Fin m, L i r * (1 : Matrix (Fin m) (Fin m) F) r j = L i j := by
      simpa [Matrix.mul_apply] using congrFun₂ (Matrix.mul_one L) i j
    rw [h1]
    by_cases hj : j = k
    · rcases hj with rfl
      by_cases hi : j < i
      · rw [ite_eq_left ⟨hi, rfl⟩, hinv.L_tail i j le_rfl hi, zero_add]
        rw [Finset.sum_eq_single i]
        · simp [hi, hinv.L_diag]
        · intro r _ hri
          by_cases hkr : j < r
          · rw [ite_eq_left ⟨hkr, rfl⟩]
            rcases lt_or_gt_of_ne hri with hri' | hir
            · rw [hinv.L_tail i r (Nat.le_of_lt hkr) hri', zero_mul]
            · rw [hinv.L_lower hir, zero_mul]
          · rw [ite_eq_right (fun h ↦ hkr h.1), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right (fun h ↦ hi h.1)]
        suffices h0 : ∑ r : Fin m, L i r * (if j < r ∧ j = j then mult r else 0) = 0 by
          rw [h0, add_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hkr : j < r
        · have hir : i < r := lt_of_le_of_lt (not_lt.mp hi) hkr
          rw [hinv.L_lower hir, zero_mul]
        · rw [ite_eq_right (fun h ↦ hkr h.1), mul_zero]
    · rw [ite_eq_right (fun h ↦ hj h.2)]
      simp [hj]
  have hU'eq : U' = E * U := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [E, Matrix.of_apply, sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ r : Fin m, (1 : Matrix (Fin m) (Fin m) F) i r * U r j = U i j := by
      simpa [Matrix.mul_apply] using congrFun₂ (Matrix.one_mul U) i j
    have h2 : ∑ r : Fin m, (if k < i ∧ r = k then mult i else 0) * U r j =
        if k < i then mult i * U k j else 0 := by
      rw [Finset.sum_eq_single k]
      · by_cases hi : k < i <;> simp [hi]
      · intro r _ hrk
        simp [hrk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [h1, h2]
    simp only [U', Matrix.of_apply]
    by_cases hi : k < i
    · rw [ite_eq_left hi]
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [ite_eq_right (fun h ↦ (lt_asymm hjk) h.2), ite_eq_right (fun h ↦ (ne_of_lt hjk) h.2)]
        have hUk : U k j = 0 := hinv.U_prefix k j hjk hjk
        rw [hUk, mul_zero, sub_zero]
      · rw [ite_eq_right (by rintro ⟨_, h2⟩; exact lt_irrefl j h2), ite_eq_left ⟨hi, rfl⟩]
        simp only [mult, ite_eq_left hi]
        rw [div_mul_cancel₀ _ hpiv, sub_self]
      · rw [ite_eq_left ⟨hi, hkj⟩]
    · rw [ite_eq_right hi, sub_zero, ite_eq_right (fun h ↦ hi h.1), ite_eq_right (fun h ↦ hi h.1)]
  refine
    { prod_eq := by
        rw [hL'eq, hU'eq, Matrix.mul_assoc, ← Matrix.mul_assoc Fmat, hFE, Matrix.one_mul,
          hinv.prod_eq]
      L_lower := fun i j hij ↦ by
        simp only [L', Matrix.of_apply]
        have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
        rw [ite_eq_right (by rintro ⟨h1, rfl⟩; exact lt_asymm hij' h1)]
        exact hinv.L_lower hij
      L_diag := fun i ↦ by
        simp only [L', Matrix.of_apply]
        rw [ite_eq_right (by rintro ⟨h1, rfl⟩; exact lt_irrefl i h1)]
        exact hinv.L_diag i
      L_tail := fun i j hj hij ↦ by
        simp only [L', Matrix.of_apply]
        have hne : j ≠ k := fun h ↦ by subst h; omega
        rw [ite_eq_right (fun h ↦ hne h.2)]
        exact hinv.L_tail i j (Nat.le_of_succ_le hj) hij
      U_prefix := fun i j hj hij ↦ by
        simp only [U', Matrix.of_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · have hne : ¬k < j := fun h ↦ by
            have : (k : ℕ) < (j : ℕ) := h
            omega
          have hneq : j ≠ k := fun h ↦ by subst h; omega
          rw [ite_eq_right (fun h ↦ hne h.2), ite_eq_right (fun h ↦ hneq h.2)]
          exact hinv.U_prefix i j hjlt hij
        · have hjk : j = k := Fin.ext hjeq
          subst hjk
          rw [ite_eq_right (fun h ↦ lt_irrefl j h.2), ite_eq_left ⟨hij, rfl⟩] }

private theorem luDecomp_prefix {F : Type u} [Field F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hmin : HasNonzeroLeadingMinors A) :
    ∀ (r : ℕ), r ≤ m →
      let prog := foldlMList (luStepProg m) ((List.finRange m).take r) (1, A)
      LUInv A r (prog.eval FieldQuery.honest).1 (prog.eval FieldQuery.honest).2 ∧
        NoDivZero FieldQuery.honest prog
  | 0, _ => by
    refine ⟨⟨Matrix.one_mul A, ?_, fun i ↦ Matrix.one_apply_eq i,
      fun i j _ hij ↦ Matrix.one_apply_ne (ne_of_gt hij), fun _ _ hj _ ↦ by omega⟩,
      noDivZero_pure FieldQuery.honest _⟩
    intro i j hij
    exact Matrix.one_apply_ne (ne_of_lt hij)
  | r + 1, hr => by
    have hprev := luDecomp_prefix hmin r (Nat.le_of_succ_le hr)
    set k : Fin m := ⟨r, hr⟩
    have htake : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [k] := by
      have hlen : r < (List.finRange m).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [k]
    have hprog :
        foldlMList (luStepProg m) ((List.finRange m).take (r + 1)) (1, A) =
          foldlMList (luStepProg m) ((List.finRange m).take r) (1, A) >>=
            fun s ↦ luStepProg m s k := by
      rw [htake, foldlMList_append]
      congr 1
      funext s
      exact foldlMList_singleton (luStepProg m) k s
    rw [hprog]
    refine ⟨?_, ?_⟩
    · rw [FreeM.eval_bind]
      exact luStepProg_preserves (k := k) hmin hprev.1
    · refine noDivZero_bind FieldQuery.honest hprev.2 ?_
      exact noDivZero_luStepProg (hprev.1.pivot_ne_zero (k := k) hmin)

/-- **Correctness of straight-line Gaussian elimination (`luDecompProg`)**: for any matrix `A`
with nonzero leading principal minors, `luDecompProg` produces `(L, U)` with `L` lower
unitriangular, `U` upper triangular with nonzero diagonal entries, `L * U = A`, and performs
no division by zero. -/
theorem eval_luDecompProg {F : Type u} [Field F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hmin : HasNonzeroLeadingMinors A) :
    let res := (luDecompProg m A).eval FieldQuery.honest
    res.1.IsLowerTriangular ∧
      (∀ i, res.1 i i = 1) ∧
      res.2.IsUpperTriangular ∧
      (∀ i, res.2 i i ≠ 0) ∧
      res.1 * res.2 = A ∧
      NoDivZero FieldQuery.honest (luDecompProg m A) := by
  have hfull := luDecomp_prefix hmin m le_rfl
  have htake : (List.finRange m).take m = List.finRange m := by
    rw [List.take_of_length_le (by simp)]
  rw [htake] at hfull
  obtain ⟨hinv, hndz⟩ := hfull
  set L := ((luDecompProg m A).eval FieldQuery.honest).1
  set U := ((luDecompProg m A).eval FieldQuery.honest).2
  have hUupper : U.IsUpperTriangular :=
    fun i j hij ↦ hinv.U_prefix i j j.isLt hij
  refine ⟨hinv.L_lower, hinv.L_diag, hUupper, fun i ↦ ?_, hinv.prod_eq, hndz⟩
  let e : Fin (i.val + 1) → Fin m := Fin.castLE (Nat.succ_le_of_lt i.isLt)
  have hsub : A.submatrix e e = L.submatrix e e * U.submatrix e e := by
    have hprod : L * U = A := hinv.prod_eq
    rw [← hprod]
    exact submatrix_mul_of_isLowerTriangular (Nat.succ_le_of_lt i.isLt) hinv.L_lower
  have hLsub : (L.submatrix e e).IsLowerTriangular :=
    fun a b hab ↦ hinv.L_lower (show e a < e b from hab)
  have hUsub : (U.submatrix e e).IsUpperTriangular :=
    fun a b hab ↦ hUupper (show e b < e a from hab)
  have hdet : (A.submatrix e e).det = ∏ a : Fin (i.val + 1), U (e a) (e a) := by
    rw [hsub, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hLsub,
      Matrix.det_of_isUpperTriangular hUsub]
    have hL1 : ∏ a : Fin (i.val + 1), (L.submatrix e e) a a = 1 :=
      Finset.prod_eq_one fun a _ ↦ hinv.L_diag (e a)
    rw [hL1, one_mul]
    rfl
  intro h0
  apply hmin i
  rw [hdet]
  have he : e (Fin.last i.val) = i := Fin.ext rfl
  exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last i.val)) (by rw [he]; exact h0)

/-- Every leading principal minor of a Vandermonde matrix on distinct nodes is nonzero. -/
theorem hasNonzeroLeadingMinors_vandermonde {F : Type u} [Field F] {m : ℕ}
    {z : Fin m → F} (hz : Function.Injective z) :
    HasNonzeroLeadingMinors (Matrix.vandermonde z) := by
  intro k
  have hsub :
      (Matrix.vandermonde z).submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
        (Fin.castLE (Nat.succ_le_of_lt k.isLt)) =
        Matrix.vandermonde (z ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt)) := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [hsub, Matrix.det_vandermonde_ne_zero_iff]
  exact hz.comp (Fin.castLE_injective _)

/-- Compute the LU decomposition $V(z_0, \dots, z_d) = L \cdot U$ of a Vandermonde matrix
directly from the grid nodes `z` (`algo:TrimmedEval:LU`, `main.tex:318`). -/
@[expose] def vandermondeLUProg {F : Type u} [Zero F] [One F] (d : ℕ) (z : Fin (d + 1) → F) :
    FreeM (FieldQuery F)
      (Matrix (Fin (d + 1)) (Fin (d + 1)) F × Matrix (Fin (d + 1)) (Fin (d + 1)) F) := do
  let V ← vandermondeProg d z
  luDecompProg (d + 1) V

theorem eval_vandermondeLUProg {F : Type u} [Field F] {d : ℕ} {z : Fin (d + 1) → F}
    (hz : Function.Injective z) :
    let res := (vandermondeLUProg d z).eval FieldQuery.honest
    res.1.IsLowerTriangular ∧
      (∀ i, res.1 i i = 1) ∧
      res.2.IsUpperTriangular ∧
      (∀ i, res.2 i i ≠ 0) ∧
      res.1 * res.2 = Matrix.vandermonde z ∧
      NoDivZero FieldQuery.honest (vandermondeLUProg d z) := by
  have hlu := eval_luDecompProg (hasNonzeroLeadingMinors_vandermonde hz)
  have hv : (vandermondeProg d z).eval FieldQuery.honest = Matrix.vandermonde z :=
    eval_vandermondeProg d z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [vandermondeLUProg, hv] using hlu.1
  · simpa [vandermondeLUProg, hv] using hlu.2.1
  · simpa [vandermondeLUProg, hv] using hlu.2.2.1
  · simpa [vandermondeLUProg, hv] using hlu.2.2.2.1
  · simpa [vandermondeLUProg, hv] using hlu.2.2.2.2.1
  · refine noDivZero_bind FieldQuery.honest (noDivZero_vandermondeProg FieldQuery.honest d z) ?_
    rw [hv]
    exact hlu.2.2.2.2.2

theorem countQueries_vandermondeLUProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (d : ℕ) (z : Fin (d + 1) → F) :
    (vandermondeLUProg d z).countQueries oracle ≤ 4 * (d + 1) ^ 3 := by
  simp only [vandermondeLUProg, FreeM.countQueries_bind]
  have h1 := countQueries_vandermondeProg_le oracle d z
  have h2 := countQueries_luDecompProg_le oracle (d + 1) ((vandermondeProg d z).eval oracle)
  have hsq : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := by
    calc (d + 1) ^ 2 = (d + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (d + 1) ^ 2 * (d + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos d)
      _ = (d + 1) ^ 3 := by ring
  omega

/-! ### Straight-line triangular matrix inversion (forward & backward substitution) -/

/-- Forward-substitution step updating entry `r` of column `c` when inverting a lower
unitriangular matrix `L₀`. -/
@[expose] def invLowerStepProg {F : Type u} [Zero F] [One F] (m : ℕ)
    (L₀ : Matrix (Fin m) (Fin m) F) (c : Fin m) (x : Fin m → F) (r : Fin m) :
    FreeM (FieldQuery F) (Fin m → F) :=
  if r < c then
    pure x
  else if r = c then
    pure fun i ↦ if i = r then 1 else x i
  else do
    let s ← dotFilterProg m (fun j ↦ decide (j < r)) (fun j ↦ L₀ r j) x
    let val ← FieldQuery.doSub 0 s
    return fun i ↦ if i = r then val else x i

/-- Invert a lower unitriangular matrix `L₀` by column-wise forward substitution
(zero divisions). -/
@[expose] def invLowerUnitriProg {F : Type u} [Zero F] [One F] (m : ℕ)
    (L₀ : Matrix (Fin m) (Fin m) F) :
    FreeM (FieldQuery F) (Matrix (Fin m) (Fin m) F) := do
  let cols ← tabulateFin m fun c ↦
    foldlMList (invLowerStepProg m L₀ c) (List.finRange m) (fun _ ↦ 0)
  return Matrix.of fun r c ↦ cols c r

private theorem countQueries_invLowerStepProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ)
    (L₀ : Matrix (Fin m) (Fin m) F) (c : Fin m) (x : Fin m → F) (r : Fin m) :
    (invLowerStepProg m L₀ c x r).countQueries oracle ≤ 2 * m + 1 := by
  dsimp only [invLowerStepProg]
  split_ifs
  · simp
  · simp
  · simp only [FreeM.countQueries_bind, FieldQuery.countQueries_doSub,
      FreeM.countQueries_pure, add_zero]
    have h := countQueries_dotFilterProg_le oracle m (fun j ↦ decide (j < r)) (fun j ↦ L₀ r j) x
    omega

theorem countQueries_invLowerUnitriProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ)
    (L₀ : Matrix (Fin m) (Fin m) F) :
    (invLowerUnitriProg m L₀).countQueries oracle ≤ 3 * m ^ 3 := by
  simp only [invLowerUnitriProg, FreeM.countQueries_bind, FreeM.countQueries_pure,
    countQueries_tabulateFin, add_zero]
  have hcol : ∀ c : Fin m,
      (foldlMList (invLowerStepProg m L₀ c) (List.finRange m) (fun _ ↦ 0)).countQueries oracle ≤
        m * (2 * m + 1) := fun c ↦ by
    have h := countQueries_foldlMList_le oracle (invLowerStepProg m L₀ c) (2 * m + 1)
      (fun x r ↦ countQueries_invLowerStepProg_le oracle m L₀ c x r) (List.finRange m) (fun _ ↦ 0)
    simpa [List.length_finRange] using h
  calc ∑ c : Fin m,
        (foldlMList (invLowerStepProg m L₀ c) (List.finRange m) (fun _ ↦ 0)).countQueries oracle
      ≤ ∑ _c : Fin m, m * (2 * m + 1) := Finset.sum_le_sum fun c _ ↦ hcol c
    _ = m * (m * (2 * m + 1)) := by simp
    _ ≤ 3 * m ^ 3 := by
        rcases m with _ | m
        · simp
        · calc (m + 1) * ((m + 1) * (2 * (m + 1) + 1))
              ≤ (m + 1) * ((m + 1) * (3 * (m + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
            _ = 3 * (m + 1) ^ 3 := by ring

theorem noDivZero_invLowerUnitriProg {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ)
    (L₀ : Matrix (Fin m) (Fin m) F) :
    NoDivZero oracle (invLowerUnitriProg m L₀) := by
  refine noDivZero_bind oracle (noDivZero_tabulateFin oracle m _ fun c ↦
    noDivZero_foldlMList oracle _ _ _ fun x r _ ↦ ?_) (noDivZero_pure oracle _)
  dsimp only [invLowerStepProg]
  split_ifs
  · exact noDivZero_pure oracle _
  · exact noDivZero_pure oracle _
  · exact noDivZero_bind oracle (noDivZero_dotFilterProg oracle m _ _ _) <|
      noDivZero_bind oracle (noDivZero_doSub oracle _ _) (noDivZero_pure oracle _)

private theorem invLowerCol_prefix {F : Type u} [Field F] {m : ℕ}
    {L₀ : Matrix (Fin m) (Fin m) F} (hL : L₀.IsLowerTriangular) (hdiag : ∀ i, L₀ i i = 1)
    (c : Fin m) :
    ∀ (t : ℕ), t ≤ m →
      let x := (foldlMList (invLowerStepProg m L₀ c) ((List.finRange m).take t)
        (fun _ ↦ 0)).eval FieldQuery.honest
      (∀ r : Fin m, (r : ℕ) < t → r < c → x r = 0) ∧
        (∀ r : Fin m, (r : ℕ) < t → r = c → x r = 1) ∧
        (∀ r : Fin m, (r : ℕ) < t → ∑ j : Fin m, L₀ r j * x j = if r = c then 1 else 0) ∧
        (∀ r : Fin m, t ≤ (r : ℕ) → x r = 0)
  | 0, _ => by
    refine ⟨fun _ hr ↦ by omega, fun _ hr ↦ by omega, fun _ hr ↦ by omega, fun _ _ ↦ rfl⟩
  | t + 1, ht => by
    have hprev := invLowerCol_prefix hL hdiag c t (Nat.le_of_succ_le ht)
    set k : Fin m := ⟨t, ht⟩
    set x := (foldlMList (invLowerStepProg m L₀ c) ((List.finRange m).take t)
      (fun _ ↦ 0)).eval FieldQuery.honest
    have htake : (List.finRange m).take (t + 1) = (List.finRange m).take t ++ [k] := by
      have hlen : t < (List.finRange m).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [k]
    have hstep :
        (foldlMList (invLowerStepProg m L₀ c) ((List.finRange m).take (t + 1))
          (fun _ ↦ 0)).eval FieldQuery.honest =
          (invLowerStepProg m L₀ c x k).eval FieldQuery.honest := by
      rw [htake, foldlMList_append, FreeM.eval_bind, foldlMList_singleton]
    rw [hstep]
    set x' := (invLowerStepProg m L₀ c x k).eval FieldQuery.honest
    have hagree : ∀ i : Fin m, i ≠ k → x' i = x i := by
      intro i hik
      simp only [x', invLowerStepProg]
      split_ifs <;> simp [hik]
    have hprev_sum : ∀ r : Fin m, (r : ℕ) < t →
        ∑ j : Fin m, L₀ r j * x' j = ∑ j : Fin m, L₀ r j * x j := by
      intro r hr
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have hrk : r < k := hr
        rw [hL hrk, zero_mul, zero_mul]
      · rw [hagree j hjk]
    have hk_eq : ∀ r : Fin m, (r : ℕ) < t + 1 → (r : ℕ) < t ∨ r = k := fun r hr ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Fin.ext h2)
    have hkval : (k : ℕ) = t := rfl
    refine ⟨fun r hr hrc ↦ ?_, fun r hr hrc ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases hk_eq r hr with hlt | rfl
      · rw [hagree r (fun h ↦ by have : (r : ℕ) = t := h ▸ hkval; omega)]
        exact hprev.1 r hlt hrc
      · simp only [x', invLowerStepProg, ite_eq_left hrc, FreeM.eval_pure]
        exact hprev.2.2.2 k (le_of_eq hkval.symm)
    · rcases hk_eq r hr with hlt | rfl
      · rw [hagree r (fun h ↦ by have : (r : ℕ) = t := h ▸ hkval; omega)]
        exact hprev.2.1 r hlt hrc
      · simp [x', invLowerStepProg, hrc]
    · rcases hk_eq r hr with hlt | rfl
      · rw [hprev_sum r hlt]
        exact hprev.2.2.1 r hlt
      · -- Row `r = k`: split off `j = k` from `j < k` (since `L₀ k j = 0` for `k < j`).
        have hsplit : ∑ j : Fin m, L₀ k j * x' j =
            x' k + ∑ j : Fin m, if j < k then L₀ k j * x j else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k, one_mul]
          congr 1
          rw [show Finset.univ.erase k = Finset.univ.filter (· ≠ k) by ext; simp,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [ite_eq_left hjk]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [ite_eq_left hlt, hagree j hjk]
            · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), hL hgt, zero_mul]
        rw [hsplit]
        rcases lt_trichotomy k c with hkc | hkc | hck
        · rw [ite_eq_right (ne_of_lt hkc)]
          have hxk : x' k = 0 := by
            simp only [x', invLowerStepProg, ite_eq_left hkc, FreeM.eval_pure]
            exact hprev.2.2.2 k (le_of_eq hkval.symm)
          rw [hxk, zero_add, Finset.sum_eq_zero]
          intro j _
          split_ifs with hjk
          · rw [hprev.1 j hjk (lt_trans hjk hkc), mul_zero]
          · rfl
        · rw [ite_eq_left hkc]
          have hxk : x' k = 1 := by simp [x', invLowerStepProg, hkc]
          rw [hxk]
          suffices h0 : ∑ j : Fin m, (if j < k then L₀ k j * x j else 0) = 0 by
            rw [h0, add_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hjk
          · rw [hprev.1 j hjk (hkc ▸ hjk), mul_zero]
          · rfl
        · rw [ite_eq_right (ne_of_gt hck)]
          have hxk : x' k = -(∑ j : Fin m, if j < k then L₀ k j * x j else 0) := by
            simp only [x', invLowerStepProg, ite_eq_right (not_lt.mpr (le_of_lt hck)),
              ite_eq_right (ne_of_gt hck), FreeM.eval_bind, eval_dotFilterProg,
              FieldQuery.eval_doSub, FreeM.eval_pure, ↓reduceIte, zero_sub]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by simp
          rw [hxk, neg_add_cancel]
    · rw [hagree r (fun h ↦ by have : (r : ℕ) = t := h ▸ hkval; omega)]
      exact hprev.2.2.2 r (Nat.le_of_succ_le hr)

/-- **Correctness of forward-substitution inversion (`invLowerUnitriProg`)**: for any lower
unitriangular matrix `L₀`, `invLowerUnitriProg` produces `L = L₀⁻¹`, which is lower
unitriangular and satisfies `L₀ * L = 1` and `L * L₀ = 1`. -/
theorem eval_invLowerUnitriProg {F : Type u} [Field F] {m : ℕ}
    {L₀ : Matrix (Fin m) (Fin m) F} (hL : L₀.IsLowerTriangular) (hdiag : ∀ i, L₀ i i = 1) :
    let L := (invLowerUnitriProg m L₀).eval FieldQuery.honest
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ L₀ * L = 1 ∧ L * L₀ = 1 := by
  have hcol : ∀ c : Fin m,
      let x := (foldlMList (invLowerStepProg m L₀ c) (List.finRange m)
        (fun _ ↦ 0)).eval FieldQuery.honest
      (∀ r : Fin m, r < c → x r = 0) ∧
        (x c = 1) ∧
        (∀ r : Fin m, ∑ j : Fin m, L₀ r j * x j = if r = c then 1 else 0) := by
    intro c
    have h := invLowerCol_prefix hL hdiag c m le_rfl
    have htake : (List.finRange m).take m = List.finRange m := by
      rw [List.take_of_length_le (by simp)]
    rw [htake] at h
    exact ⟨fun r hrc ↦ h.1 r r.isLt hrc, h.2.1 c c.isLt rfl, fun r ↦ h.2.2.1 r r.isLt⟩
  set L := (invLowerUnitriProg m L₀).eval FieldQuery.honest
  have hL_apply : ∀ r c : Fin m, L r c =
      (foldlMList (invLowerStepProg m L₀ c) (List.finRange m) (fun _ ↦ 0)).eval
        FieldQuery.honest r := fun r c ↦ by
    simp [L, invLowerUnitriProg, eval_tabulateFin]
  have hmul : L₀ * L = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hL_apply]
    exact (hcol c).2.2 r
  exact ⟨fun r c hrc ↦ by rw [hL_apply]; exact (hcol c).1 r hrc,
    fun i ↦ by rw [hL_apply]; exact (hcol i).2.1,
    hmul, mul_eq_one_comm.mp hmul⟩

/-- Backward-substitution step updating entry `r` of column `c` when inverting an upper
triangular matrix `U₀` with nonzero diagonal. -/
@[expose] def invUpperStepProg {F : Type u} [Zero F] [One F] (m : ℕ)
    (U₀ : Matrix (Fin m) (Fin m) F) (c : Fin m) (x : Fin m → F) (r : Fin m) :
    FreeM (FieldQuery F) (Fin m → F) :=
  if c < r then
    pure x
  else if r = c then do
    let val ← FieldQuery.doDiv 1 (U₀ r r)
    return fun i ↦ if i = r then val else x i
  else do
    let s ← dotFilterProg m (fun j ↦ decide (r < j)) (fun j ↦ U₀ r j) x
    let neg ← FieldQuery.doSub 0 s
    let val ← FieldQuery.doDiv neg (U₀ r r)
    return fun i ↦ if i = r then val else x i

/-- Invert an upper triangular matrix `U₀` (with nonzero diagonal) by column-wise backward
substitution. -/
@[expose] def invUpperTriProg {F : Type u} [Zero F] [One F] (m : ℕ)
    (U₀ : Matrix (Fin m) (Fin m) F) :
    FreeM (FieldQuery F) (Matrix (Fin m) (Fin m) F) := do
  let cols ← tabulateFin m fun c ↦
    foldlMList (invUpperStepProg m U₀ c) (List.finRange m).reverse (fun _ ↦ 0)
  return Matrix.of fun r c ↦ cols c r

private theorem countQueries_invUpperStepProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ)
    (U₀ : Matrix (Fin m) (Fin m) F) (c : Fin m) (x : Fin m → F) (r : Fin m) :
    (invUpperStepProg m U₀ c x r).countQueries oracle ≤ 2 * m + 2 := by
  dsimp only [invUpperStepProg]
  split_ifs
  · simp
  · simp
  · simp only [FreeM.countQueries_bind, FieldQuery.countQueries_doSub,
      FieldQuery.countQueries_doDiv, FreeM.countQueries_pure, add_zero]
    have h := countQueries_dotFilterProg_le oracle m (fun j ↦ decide (r < j)) (fun j ↦ U₀ r j) x
    omega

theorem countQueries_invUpperTriProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (m : ℕ)
    (U₀ : Matrix (Fin m) (Fin m) F) :
    (invUpperTriProg m U₀).countQueries oracle ≤ 4 * m ^ 3 := by
  simp only [invUpperTriProg, FreeM.countQueries_bind, FreeM.countQueries_pure,
    countQueries_tabulateFin, add_zero]
  have hcol : ∀ c : Fin m,
      (foldlMList (invUpperStepProg m U₀ c) (List.finRange m).reverse
        (fun _ ↦ 0)).countQueries oracle ≤ m * (2 * m + 2) := fun c ↦ by
    have h := countQueries_foldlMList_le oracle (invUpperStepProg m U₀ c) (2 * m + 2)
      (fun x r ↦ countQueries_invUpperStepProg_le oracle m U₀ c x r)
      (List.finRange m).reverse (fun _ ↦ 0)
    simpa [List.length_finRange] using h
  calc ∑ c : Fin m,
        (foldlMList (invUpperStepProg m U₀ c) (List.finRange m).reverse
          (fun _ ↦ 0)).countQueries oracle
      ≤ ∑ _c : Fin m, m * (2 * m + 2) := Finset.sum_le_sum fun c _ ↦ hcol c
    _ = m * (m * (2 * m + 2)) := by simp
    _ ≤ 4 * m ^ 3 := by
        rcases m with _ | m
        · simp
        · calc (m + 1) * ((m + 1) * (2 * (m + 1) + 2))
              ≤ (m + 1) * ((m + 1) * (4 * (m + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
            _ = 4 * (m + 1) ^ 3 := by ring

theorem noDivZero_invUpperTriProg {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) {m : ℕ}
    {U₀ : Matrix (Fin m) (Fin m) F} (hdiag : ∀ i, U₀ i i ≠ 0) :
    NoDivZero oracle (invUpperTriProg m U₀) := by
  refine noDivZero_bind oracle (noDivZero_tabulateFin oracle m _ fun c ↦
    noDivZero_foldlMList oracle _ _ _ fun x r _ ↦ ?_) (noDivZero_pure oracle _)
  dsimp only [invUpperStepProg]
  split_ifs
  · exact noDivZero_pure oracle _
  · exact noDivZero_bind oracle (noDivZero_doDiv oracle (hdiag r)) (noDivZero_pure oracle _)
  · exact noDivZero_bind oracle (noDivZero_dotFilterProg oracle m _ _ _) <|
      noDivZero_bind oracle (noDivZero_doSub oracle _ _) <|
        noDivZero_bind oracle (noDivZero_doDiv oracle (hdiag r)) (noDivZero_pure oracle _)

private theorem invUpperCol_prefix {F : Type u} [Field F] {m : ℕ}
    {U₀ : Matrix (Fin m) (Fin m) F} (hU : U₀.IsUpperTriangular) (hdiag : ∀ i, U₀ i i ≠ 0)
    (c : Fin m) :
    ∀ (t : ℕ), t ≤ m →
      let x := (foldlMList (invUpperStepProg m U₀ c) ((List.finRange m).reverse.take t)
        (fun _ ↦ 0)).eval FieldQuery.honest
      (∀ r : Fin m, m - t ≤ (r : ℕ) → c < r → x r = 0) ∧
        (∀ r : Fin m, m - t ≤ (r : ℕ) → ∑ j : Fin m, U₀ r j * x j = if r = c then 1 else 0) ∧
        (∀ r : Fin m, (r : ℕ) < m - t → x r = 0)
  | 0, _ => by
    refine ⟨fun r hr ↦ by omega, fun r hr ↦ by omega, fun _ _ ↦ rfl⟩
  | t + 1, ht => by
    have hprev := invUpperCol_prefix hU hdiag c t (Nat.le_of_succ_le ht)
    set k : Fin m := ⟨m - (t + 1), by omega⟩
    set x := (foldlMList (invUpperStepProg m U₀ c) ((List.finRange m).reverse.take t)
      (fun _ ↦ 0)).eval FieldQuery.honest
    have hget : (List.finRange m).reverse[t]'(by simp; omega) = k := by
      rw [List.getElem_reverse]
      simp only [List.length_finRange, List.getElem_finRange, Fin.ext_iff, Fin.val_cast, k]
      omega
    have htake : (List.finRange m).reverse.take (t + 1) =
        (List.finRange m).reverse.take t ++ [k] := by
      have hlen : t < (List.finRange m).reverse.length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen, hget]
    have hstep :
        (foldlMList (invUpperStepProg m U₀ c) ((List.finRange m).reverse.take (t + 1))
          (fun _ ↦ 0)).eval FieldQuery.honest =
          (invUpperStepProg m U₀ c x k).eval FieldQuery.honest := by
      rw [htake, foldlMList_append, FreeM.eval_bind, foldlMList_singleton]
    rw [hstep]
    set x' := (invUpperStepProg m U₀ c x k).eval FieldQuery.honest
    have hagree : ∀ i : Fin m, i ≠ k → x' i = x i := by
      intro i hik
      simp only [x', invUpperStepProg]
      split_ifs <;> simp [hik]
    have hprev_sum : ∀ r : Fin m, m - t ≤ (r : ℕ) →
        ∑ j : Fin m, U₀ r j * x' j = ∑ j : Fin m, U₀ r j * x j := by
      intro r hr
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have hkr : k < r := by
          change m - (t + 1) < (r : ℕ)
          omega
        rw [hU hkr, zero_mul, zero_mul]
      · rw [hagree j hjk]
    have hk_cases : ∀ r : Fin m, m - (t + 1) ≤ (r : ℕ) → m - t ≤ (r : ℕ) ∨ r = k := fun r hr ↦ by
      by_cases h : m - t ≤ (r : ℕ)
      · exact Or.inl h
      · exact Or.inr (Fin.ext (by change (r : ℕ) = m - (t + 1); omega))
    have hkval : (k : ℕ) = m - (t + 1) := rfl
    refine ⟨fun r hr hcr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases hk_cases r hr with hge | rfl
      · rw [hagree r (fun h ↦ by have : (r : ℕ) = m - (t + 1) := h ▸ hkval; omega)]
        exact hprev.1 r hge hcr
      · simp only [x', invUpperStepProg, ite_eq_left hcr, FreeM.eval_pure]
        exact hprev.2.2 k (by omega)
    · rcases hk_cases r hr with hge | rfl
      · rw [hprev_sum r hge]
        exact hprev.2.1 r hge
      · have hsplit : ∑ j : Fin m, U₀ k j * x' j =
            U₀ k k * x' k + ∑ j : Fin m, if k < j then U₀ k j * x j else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          congr 1
          rw [show Finset.univ.erase k = Finset.univ.filter (· ≠ k) by ext; simp,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [ite_eq_left hjk]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [ite_eq_right (not_lt.mpr (le_of_lt hlt)), hU hlt, zero_mul]
            · rw [ite_eq_left hgt, hagree j hjk]
        rw [hsplit]
        rcases lt_trichotomy c k with hck | hck | hkc
        · rw [ite_eq_right (ne_of_gt hck)]
          have hxk : x' k = 0 := by
            simp only [x', invUpperStepProg, ite_eq_left hck, FreeM.eval_pure]
            exact hprev.2.2 k (by omega)
          rw [hxk, mul_zero, zero_add, Finset.sum_eq_zero]
          intro j _
          split_ifs with hkj
          · have hjge : m - t ≤ (j : ℕ) := by
              have : (k : ℕ) < (j : ℕ) := hkj
              omega
            rw [hprev.1 j hjge (lt_trans hck hkj), mul_zero]
          · rfl
        · subst hck
          rw [ite_eq_left rfl]
          have hxk : x' k = 1 / U₀ k k := by
            simp [x', invUpperStepProg]
          rw [hxk, mul_one_div_cancel (hdiag k)]
          suffices h0 : ∑ j : Fin m, (if k < j then U₀ k j * x j else 0) = 0 by
            rw [h0, add_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hkj
          · have hjge : m - t ≤ (j : ℕ) := by
              have : (k : ℕ) < (j : ℕ) := hkj
              omega
            rw [hprev.1 j hjge hkj, mul_zero]
          · rfl
        · rw [ite_eq_right (ne_of_lt hkc)]
          have hxk : x' k = -(∑ j : Fin m, if k < j then U₀ k j * x j else 0) / U₀ k k := by
            simp only [x', invUpperStepProg, ite_eq_right (not_lt.mpr (le_of_lt hkc)),
              ite_eq_right (ne_of_lt hkc), FreeM.eval_bind, eval_dotFilterProg,
              FieldQuery.eval_doSub, FieldQuery.eval_doDiv, FreeM.eval_pure, ↓reduceIte, zero_sub]
            congr 2
            refine Finset.sum_congr rfl fun j _ ↦ by simp
          rw [hxk, mul_div_cancel₀ _ (hdiag k), neg_add_cancel]
    · rw [hagree r (fun h ↦ by have : (r : ℕ) = m - (t + 1) := h ▸ hkval; omega)]
      exact hprev.2.2 r (by omega)

/-- **Correctness of backward-substitution inversion (`invUpperTriProg`)**: for any upper
triangular matrix `U₀` with nonzero diagonal, `invUpperTriProg` produces `U = U₀⁻¹`, which is
upper triangular with nonzero diagonal and satisfies `U₀ * U = 1` and `U * U₀ = 1`. -/
theorem eval_invUpperTriProg {F : Type u} [Field F] {m : ℕ}
    {U₀ : Matrix (Fin m) (Fin m) F} (hU : U₀.IsUpperTriangular) (hdiag : ∀ i, U₀ i i ≠ 0) :
    let U := (invUpperTriProg m U₀).eval FieldQuery.honest
    U.IsUpperTriangular ∧ (∀ i, U i i ≠ 0) ∧ U₀ * U = 1 ∧ U * U₀ = 1 := by
  have hcol : ∀ c : Fin m,
      let x := (foldlMList (invUpperStepProg m U₀ c) (List.finRange m).reverse
        (fun _ ↦ 0)).eval FieldQuery.honest
      (∀ r : Fin m, c < r → x r = 0) ∧
        (∀ r : Fin m, ∑ j : Fin m, U₀ r j * x j = if r = c then 1 else 0) := by
    intro c
    have h := invUpperCol_prefix hU hdiag c m le_rfl
    have htake : (List.finRange m).reverse.take m = (List.finRange m).reverse := by
      rw [List.take_of_length_le (by simp)]
    rw [htake, Nat.sub_self] at h
    exact ⟨fun r hcr ↦ h.1 r (Nat.zero_le _) hcr, fun r ↦ h.2.1 r (Nat.zero_le _)⟩
  set U := (invUpperTriProg m U₀).eval FieldQuery.honest
  have hU_apply : ∀ r c : Fin m, U r c =
      (foldlMList (invUpperStepProg m U₀ c) (List.finRange m).reverse (fun _ ↦ 0)).eval
        FieldQuery.honest r := fun r c ↦ by
    simp [U, invUpperTriProg, eval_tabulateFin]
  have hU_upper : U.IsUpperTriangular := fun r c hcr ↦ by
    rw [hU_apply]
    exact (hcol c).1 r hcr
  have hmul : U₀ * U = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hU_apply]
    exact (hcol c).2 r
  have hU_diag : ∀ i, U i i ≠ 0 := by
    intro i h0
    have h1 := congrFun₂ hmul i i
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
    have hsum : ∑ j : Fin m, U₀ i j * U j i = U₀ i i * U i i := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hU hlt, zero_mul]
        · rw [hU_upper hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum, h0, mul_zero] at h1
    exact zero_ne_one h1
  exact ⟨hU_upper, hU_diag, hmul, mul_eq_one_comm.mp hmul⟩

/-! ### Vandermonde inverse `UL` decomposition -/

/-- Compute the UL decomposition $V(z_0, \dots, z_d)^{-1} = U \cdot L$ of the inverse
Vandermonde matrix by inverting the factors of $V = L_0 \cdot U_0$
(`algo:TrimmedInt:LU`, `main.tex:477`). -/
@[expose] def vandermondeInvULProg {F : Type u} [Zero F] [One F] (d : ℕ) (z : Fin (d + 1) → F) :
    FreeM (FieldQuery F)
      (Matrix (Fin (d + 1)) (Fin (d + 1)) F × Matrix (Fin (d + 1)) (Fin (d + 1)) F) := do
  let lu ← vandermondeLUProg d z
  let L ← invLowerUnitriProg (d + 1) lu.1
  let U ← invUpperTriProg (d + 1) lu.2
  return (U, L)

/-- **Correctness of `vandermondeInvULProg`** (`main.tex:554-555`): for distinct grid points `z`,
`vandermondeInvULProg` outputs `(U, L)` with `U` upper triangular, `L` lower unitriangular,
`V * (U * L) = 1`, `(U * L) * V = 1`, `V * U = L⁻¹`, `(L⁻¹).IsLowerTriangular`, and performs
no division by zero. -/
theorem eval_vandermondeInvULProg {F : Type u} [Field F] {d : ℕ} {z : Fin (d + 1) → F}
    (hz : Function.Injective z) :
    let res := (vandermondeInvULProg d z).eval FieldQuery.honest
    res.1.IsUpperTriangular ∧
      (∀ i, res.1 i i ≠ 0) ∧
      res.2.IsLowerTriangular ∧
      (∀ i, res.2 i i = 1) ∧
      Matrix.vandermonde z * (res.1 * res.2) = 1 ∧
      (res.1 * res.2) * Matrix.vandermonde z = 1 ∧
      (∃ Linv : Matrix (Fin (d + 1)) (Fin (d + 1)) F,
        Linv.IsLowerTriangular ∧ (∀ i, Linv i i = 1) ∧
          Linv * res.2 = 1 ∧ res.2 * Linv = 1 ∧
          Matrix.vandermonde z * res.1 = Linv) ∧
      NoDivZero FieldQuery.honest (vandermondeInvULProg d z) := by
  have hlu := eval_vandermondeLUProg hz
  set L₀ := ((vandermondeLUProg d z).eval FieldQuery.honest).1
  set U₀ := ((vandermondeLUProg d z).eval FieldQuery.honest).2
  have hLinv := eval_invLowerUnitriProg hlu.1 hlu.2.1
  have hUinv := eval_invUpperTriProg hlu.2.2.1 hlu.2.2.2.1
  set L := (invLowerUnitriProg (d + 1) L₀).eval FieldQuery.honest
  set U := (invUpperTriProg (d + 1) U₀).eval FieldQuery.honest
  have heval : (vandermondeInvULProg d z).eval FieldQuery.honest = (U, L) := by
    simp [vandermondeInvULProg, L₀, U₀, L, U]
  have hVU : Matrix.vandermonde z * U = L₀ := by
    rw [← hlu.2.2.2.2.1, Matrix.mul_assoc, hUinv.2.2.1, Matrix.mul_one]
  have hVUL : Matrix.vandermonde z * (U * L) = 1 := by
    rw [← Matrix.mul_assoc, hVU, hLinv.2.2.1]
  rw [heval]
  refine ⟨hUinv.1, hUinv.2.1, hLinv.1, hLinv.2.1, hVUL, mul_eq_one_comm.mp hVUL,
    ⟨L₀, hlu.1, hlu.2.1, hLinv.2.2.1, hLinv.2.2.2, hVU⟩, ?_⟩
  refine noDivZero_bind FieldQuery.honest hlu.2.2.2.2.2 ?_
  refine noDivZero_bind FieldQuery.honest (noDivZero_invLowerUnitriProg FieldQuery.honest _ _) ?_
  refine noDivZero_bind FieldQuery.honest
    (noDivZero_invUpperTriProg FieldQuery.honest hlu.2.2.2.1) ?_
  exact noDivZero_pure FieldQuery.honest _

theorem countQueries_vandermondeInvULProg_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (d : ℕ) (z : Fin (d + 1) → F) :
    (vandermondeInvULProg d z).countQueries oracle ≤ 11 * (d + 1) ^ 3 := by
  simp only [vandermondeInvULProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := countQueries_vandermondeLUProg_le oracle d z
  have h2 := countQueries_invLowerUnitriProg_le oracle (d + 1)
    ((vandermondeLUProg d z).eval oracle).1
  have h3 := countQueries_invUpperTriProg_le oracle (d + 1)
    ((vandermondeLUProg d z).eval oracle).2
  omega

end Papers.arxiv_2507_00196
