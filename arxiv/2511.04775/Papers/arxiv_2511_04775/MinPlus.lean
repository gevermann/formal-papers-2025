module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
import Papers.arxiv_2511_04775.RectMatMul
import CslibFrontier.Computability.Circuit.Arithmetic
import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Positivity

/-!
# Bounded-Entry and Column-Bounded-Difference $(\min, +)$ Matrix Products

Formalizes the deterministic $(\min, +)$-product algorithms of Section 2 of
Jin–Kirkpatrick–Stawarz–Williams (`arXiv:2511.04775`):

* **Lemma 2.5** (`lem:fastminplus`, `main.tex:342-344`, citing Shoshan–Zwick 1999):
  $(\min, +)$-product of an $n_1 \times n_2$ matrix $A$ and an $n_2 \times n_3$ matrix $B$ with
  entries in $\{0, 1, \dots, L, \infty\}$ in $\widetilde{O}((L + 1) \cdot \mathrm{MM}(n_1, n_2,
  n_3))$ time, implemented via polynomial evaluation at complex roots of unity, rectangular
  matrix multiplication, and discrete Fourier inversion.
* **Lemma 2.7** (`lem:minplus`, `main.tex:374-391`):
  $(\min, +)$-product of integer matrices $A \in \mathbb{Z}^{n_1 \times n_2}$ and
  $B \in \mathbb{Z}^{n_2 \times n_3}$ with row-bounded differences $|B[k, j] - B[k, j']| \le L$
  in $\widetilde{O}(L \cdot \mathrm{MM}(n_1, n_2, n_3))$ time via shifting by $\Delta_k =
  \min_j B[k, j]$, truncating rows of $A'$ at $m_i + L$, and reducing to Lemma 2.5.

## Main definitions

* `Papers.arxiv_2511_04775.rootOfUnity`: $M$-th complex root of unity $\exp(2\pi i k / M)$.
* `Papers.arxiv_2511_04775.polyEvalMulProg`: exact degree-$< M$ polynomial matrix product via
  $M$ complex rectangular matrix multiplications and inverse DFT.
* `Papers.arxiv_2511_04775.fastMinPlusProg`: deterministic algorithm for Lemma 2.5.
* `Papers.arxiv_2511_04775.boundedDiffMinPlusProg`: deterministic algorithm for Lemma 2.7.

## Main results

* `Papers.arxiv_2511_04775.sum_rootOfUnity_eq_ite`: discrete Fourier orthogonality over `ℂ`.
* `Papers.arxiv_2511_04775.lem_fastminplus`: exactness and $\widetilde{O}(L \cdot \mathrm{MM})$
  cost bound for Lemma 2.5 (`lem:fastminplus`).
* `Papers.arxiv_2511_04775.lem_minplus`: exactness and $\widetilde{O}(L \cdot \mathrm{MM})$
  cost bound for Lemma 2.7 (`lem:minplus`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Circuits Finset

/-! ### Reusable `MatrixProg` combinators and rectangular MM input-size bounds -/

section MatrixProgHelpers

/-- Sequentially execute a list of `MatrixProg` computations and collect their outputs. -/
@[expose] def runMatrixProgList {n₁ n₂ n₃ : ℕ} {α : Type} :
    List (MatrixProg n₁ n₂ n₃ α) → MatrixProg n₁ n₂ n₃ (List α)
  | [] => pure []
  | p :: ps => do
    let a ← p
    let as ← runMatrixProgList ps
    pure (a :: as)

theorem eval_runMatrixProgList {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    {α : Type} (ps : List (MatrixProg n₁ n₂ n₃ α)) :
    (runMatrixProgList ps).eval (matrixOracle A B) =
      ps.map (fun p => p.eval (matrixOracle A B)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [runMatrixProgList, FreeM.eval_bind, FreeM.eval_pure, List.map_cons, ih]

theorem cost_runMatrixProgList {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    {α : Type} (ps : List (MatrixProg n₁ n₂ n₃ α)) :
    (runMatrixProgList ps).cost (matrixOracle A B) matrixWeight =
      (ps.map (fun p => p.cost (matrixOracle A B) matrixWeight)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [runMatrixProgList, FreeM.cost_bind, FreeM.cost_pure, List.map_cons, List.sum_cons,
      ih, add_zero]

/-- Read all entries of the left `n₁ × n₂` matrix `A`. -/
@[expose] def readMatrixA (n₁ n₂ n₃ : ℕ) :
    MatrixProg n₁ n₂ n₃ (Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) := do
  let rows ← runMatrixProgList ((List.finRange n₁).map fun i =>
    runMatrixProgList ((List.finRange n₂).map fun k => FreeM.lift (.readA i k)))
  pure (Matrix.of fun i k => (rows.getD i.val []).getD k.val ⊤)

theorem eval_readMatrixA {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) :
    (readMatrixA n₁ n₂ n₃).eval (matrixOracle A B) = A := by
  simp only [readMatrixA, FreeM.eval_bind, FreeM.eval_pure, eval_runMatrixProgList, List.map_map]
  ext i k
  simp [List.getD_eq_getElem?_getD, eval_runMatrixProgList, FreeM.eval_lift, matrixOracle_readA]

theorem cost_readMatrixA {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) :
    (readMatrixA n₁ n₂ n₃).cost (matrixOracle A B) matrixWeight = n₁ * n₂ := by
  simp only [readMatrixA, FreeM.cost_bind, FreeM.cost_pure, cost_runMatrixProgList, List.map_map,
    add_zero]
  have hrow : ∀ i : Fin n₁,
      ((List.finRange n₂).map ((fun p => p.cost (matrixOracle A B) matrixWeight) ∘
        fun k => FreeM.lift (.readA i k))).sum = n₂ := fun i => by
    have hrep : (List.finRange n₂).map ((fun p => p.cost (matrixOracle A B) matrixWeight) ∘
        fun k => FreeM.lift (.readA i k)) = List.replicate n₂ 1 := by
      apply List.ext_getElem (by simp)
      intro j _ _; simp [FreeM.cost_lift, matrixWeight_readA]
    rw [hrep]; simp
  have houter : (List.finRange n₁).map ((fun p => p.cost (matrixOracle A B) matrixWeight) ∘
      fun i => runMatrixProgList ((List.finRange n₂).map fun k => FreeM.lift (.readA i k))) =
      List.replicate n₁ n₂ := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
      cost_runMatrixProgList, List.map_map, List.getElem_replicate]
    exact hrow ⟨i, by simpa using hi⟩
  rw [houter]; simp

/-- Read all entries of the right `n₂ × n₃` matrix `B`. -/
@[expose] def readMatrixB (n₁ n₂ n₃ : ℕ) :
    MatrixProg n₁ n₂ n₃ (Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) := do
  let rows ← runMatrixProgList ((List.finRange n₂).map fun k =>
    runMatrixProgList ((List.finRange n₃).map fun j => FreeM.lift (.readB k j)))
  pure (Matrix.of fun k j => (rows.getD k.val []).getD j.val ⊤)

theorem eval_readMatrixB {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) :
    (readMatrixB n₁ n₂ n₃).eval (matrixOracle A B) = B := by
  simp only [readMatrixB, FreeM.eval_bind, FreeM.eval_pure, eval_runMatrixProgList, List.map_map]
  ext k j
  simp [List.getD_eq_getElem?_getD, eval_runMatrixProgList, FreeM.eval_lift, matrixOracle_readB]

theorem cost_readMatrixB {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) :
    (readMatrixB n₁ n₂ n₃).cost (matrixOracle A B) matrixWeight = n₂ * n₃ := by
  simp only [readMatrixB, FreeM.cost_bind, FreeM.cost_pure, cost_runMatrixProgList, List.map_map,
    add_zero]
  have hrow : ∀ k : Fin n₂,
      ((List.finRange n₃).map ((fun p => p.cost (matrixOracle A B) matrixWeight) ∘
        fun j => FreeM.lift (.readB k j))).sum = n₃ := fun k => by
    have hrep : (List.finRange n₃).map ((fun p => p.cost (matrixOracle A B) matrixWeight) ∘
        fun j => FreeM.lift (.readB k j)) = List.replicate n₃ 1 := by
      apply List.ext_getElem (by simp)
      intro j _ _; simp [FreeM.cost_lift, matrixWeight_readB]
    rw [hrep]; simp
  have houter : (List.finRange n₂).map ((fun p => p.cost (matrixOracle A B) matrixWeight) ∘
      fun k => runMatrixProgList ((List.finRange n₃).map fun j => FreeM.lift (.readB k j))) =
      List.replicate n₂ n₃ := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
      cost_runMatrixProgList, List.map_map, List.getElem_replicate]
    exact hrow ⟨k, by simpa using hk⟩
  rw [houter]; simp

/-- Right-input lower bound: when `1 ≤ n₁` and `K` is nontrivial, every entry of the right matrix
lies in `C.inputSupport`, so `n₂ * n₃ ≤ n₁ * n₃ + rectMatMulSize K n₁ n₂ n₃`. -/
theorem right_mul_le_rectMatMulSize_add {K : Type*} [CommRing K] [Nontrivial K]
    {n₁ n₂ n₃ : ℕ} (h₁ : 1 ≤ n₁) :
    n₂ * n₃ ≤ n₁ * n₃ + rectMatMulSize K n₁ n₂ n₃ := by
  classical
  obtain ⟨C, hC, hCs⟩ := exists_circuit_rectMatMulSize (K := K) n₁ n₂ n₃
  have hcard : C.inputSupport.card ≤ n₁ * n₃ + C.size := by
    simpa using C.card_inputSupport_le_size C.fanInAtMost_two_arith
  have hsub : (Finset.univ : Finset (Fin (n₂ * n₃))).map (Fin.natAddEmb (n₁ * n₂)) ⊆
      C.inputSupport := by
    intro idx hidx
    rw [Finset.mem_map] at hidx
    obtain ⟨t, -, rfl⟩ := hidx
    by_contra hmem
    set j0 : Fin n₂ := (finProdFinEquiv.symm t).1
    set k0 : Fin n₃ := (finProdFinEquiv.symm t).2
    set i0 : Fin n₁ := ⟨0, h₁⟩
    let A : Matrix (Fin n₁) (Fin n₂) K := Matrix.of fun i j => if i = i0 ∧ j = j0 then 1 else 0
    let B0 : Matrix (Fin n₂) (Fin n₃) K := 0
    let B1 : Matrix (Fin n₂) (Fin n₃) K := Matrix.of fun j k => if j = j0 ∧ k = k0 then 1 else 0
    have hdep := C.dependsOn_eval (arithInterpretation K)
    have hagree : ∀ w ∈ (C.inputSupport : Set (Fin (n₁ * n₂ + n₂ * n₃))),
        rectMatrixInputs K A B0 w = rectMatrixInputs K A B1 w := by
      intro w hw
      have hwne : w ≠ Fin.natAddEmb (n₁ * n₂) t := fun heq => hmem (heq ▸ hw)
      revert hwne
      refine Fin.addCases (fun s _ => ?_) (fun s hwne => ?_) w
      · simp [rectMatrixInputs_eq_append, Fin.append_left]
      · have hst : s ≠ t := fun heq => hwne (by rw [heq]; rfl)
        have hpair : finProdFinEquiv.symm s ≠ (j0, k0) := fun heq =>
          hst (finProdFinEquiv.symm.injective (by simpa [j0, k0] using heq))
        simp only [rectMatrixInputs_eq_append, Fin.append_right, rectEntry_apply, B0, B1,
          Matrix.zero_apply, Matrix.of_apply]
        have hnot : ¬ ((finProdFinEquiv.symm s).1 = j0 ∧ (finProdFinEquiv.symm s).2 = k0) :=
          fun h => hpair (Prod.ext h.1 h.2)
        rw [ite_eq_right hnot]
    have heq := congrFun (hdep hagree) (finProdFinEquiv (i0, k0))
    rw [hC A B0, hC A B1] at heq
    have h0 : rectEntry K (A * B0) (finProdFinEquiv (i0, k0)) = 0 := by
      simp [rectEntry_apply, B0]
    have h1 : rectEntry K (A * B1) (finProdFinEquiv (i0, k0)) = 1 := by
      simp [rectEntry_apply, Matrix.mul_apply, A, B1]
    rw [h0, h1] at heq
    exact zero_ne_one heq
  have hle : n₂ * n₃ ≤ C.inputSupport.card := by
    calc n₂ * n₃ = ((Finset.univ : Finset (Fin (n₂ * n₃))).map (Fin.natAddEmb (n₁ * n₂))).card := by
          simp
      _ ≤ C.inputSupport.card := Finset.card_le_card hsub
  omega

/-- Combined input+output lower bound: for positive dimensions, `n₁ * n₂ + n₂ * n₃ + n₁ * n₃ ≤
5 * rectMatMulSize K n₁ n₂ n₃`. -/
theorem io_le_five_mul_rectMatMulSize {K : Type*} [CommRing K] [Nontrivial K]
    {n₁ n₂ n₃ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) (h₃ : 1 ≤ n₃) :
    n₁ * n₂ + n₂ * n₃ + n₁ * n₃ ≤ 5 * rectMatMulSize K n₁ n₂ n₃ := by
  have h13 := mul_le_rectMatMulSize (K := K) (n₁ := n₁) (n₃ := n₃) h₂
  have h12 := left_mul_le_rectMatMulSize_add (K := K) (n₁ := n₁) (n₂ := n₂) h₃
  have h23 := right_mul_le_rectMatMulSize_add (K := K) (n₂ := n₂) (n₃ := n₃) h₁
  omega

end MatrixProgHelpers

/-! ### Complex roots of unity and discrete Fourier orthogonality -/

section RootOfUnity

/-- The `k`-th power of the primitive `M`-th root of unity $\exp(2\pi i k / M)$. -/
@[expose] noncomputable def rootOfUnity (M : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))

theorem rootOfUnity_zero (M : ℕ) : rootOfUnity M 0 = 1 := by
  simp [rootOfUnity]

theorem rootOfUnity_add (M : ℕ) (a b : ℤ) :
    rootOfUnity M (a + b) = rootOfUnity M a * rootOfUnity M b := by
  simp only [rootOfUnity, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rootOfUnity_nat_mul (M : ℕ) (k : ℕ) (d : ℤ) :
    rootOfUnity M ((k : ℤ) * d) = (rootOfUnity M d) ^ k := by
  simp only [rootOfUnity, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Discrete Fourier orthogonality: for `1 ≤ M` and any `d : ℤ`,
`∑ k : Fin M, rootOfUnity M (k * d) = if M ∣ d then M else 0`. -/
theorem sum_rootOfUnity_eq_ite {M : ℕ} (hM : 1 ≤ M) (d : ℤ) :
    (∑ k : Fin M, rootOfUnity M ((k.val : ℤ) * d)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  simp_rw [rootOfUnity_nat_mul]
  set r : ℂ := rootOfUnity M d
  by_cases hdvd : (M : ℤ) ∣ d
  · rw [ite_eq_left hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hr1 : r = 1 := by
      dsimp only [r, rootOfUnity]
      have harg : (2 : ℂ) * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hr1]
  · rw [ite_eq_right hdvd]
    have hr_ne : r ≠ 1 := by
      intro hr1
      rw [show r = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at hr1
      obtain ⟨q, hq⟩ := hr1
      have hdiv : ((d : ℂ) / (M : ℂ)) = (q : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I) * ((d : ℂ) / (M : ℂ)) =
            (2 * Real.pi * Complex.I) * (q : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (M : ℂ))
              = 2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        exact mul_left_cancel₀ h2piI h1
      have hdq : (d : ℂ) = ((M : ℤ) * q : ℤ) := by
        push_cast
        exact (div_eq_iff hMc).mp hdiv |>.trans (mul_comm _ _)
      exact hdvd ⟨q, Int.cast_injective hdq⟩
    have hrM : r ^ M = 1 := by
      rw [← rootOfUnity_nat_mul, rootOfUnity]
      have harg : (2 : ℂ) * Real.pi * Complex.I * (((M : ℤ) * d : ℤ) : ℂ) / (M : ℂ) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hsum_range : (∑ k : Fin M, r ^ k.val) = ∑ k ∈ Finset.range M, r ^ k := by
      rw [Fin.sum_univ_eq_sum_range]
    rw [hsum_range]
    have hgeom := geom_sum_mul r M
    rw [hrM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

end RootOfUnity

/-! ### Univariate polynomial matrix product via DFT (`polyEvalMulProg`) -/

section PolyEvalMul

/-- Given optional nonnegative exponents `A : Fin m₁ → Fin m₂ → Option ℕ` and
`B : Fin m₂ → Fin m₃ → Option ℕ` and DFT length `M`, evaluate the product of the monomial matrices
$\sum_r x^{A[i,r] + B[r,j]}$ at all `M`-th roots of unity using `M` rectangular matrix
multiplications and invert the DFT to recover the exact degree-`t` coefficients. -/
noncomputable def polyEvalMulProg {n₁ n₂ n₃ : ℕ} (m₁ m₂ m₃ M : ℕ)
    (A : Fin m₁ → Fin m₂ → Option ℕ) (B : Fin m₂ → Fin m₃ → Option ℕ) :
    MatrixProg n₁ n₂ n₃ (Fin m₁ → Fin m₃ → Fin M → ℂ) := do
  let evals ← runMatrixProgList ((List.finRange M).map fun k =>
    let Ak : Matrix (Fin m₁) (Fin m₂) ℂ := Matrix.of fun i r =>
      match A i r with
      | none => 0
      | some a => rootOfUnity M ((k.val : ℤ) * (a : ℤ))
    let Bk : Matrix (Fin m₂) (Fin m₃) ℂ := Matrix.of fun r j =>
      match B r j with
      | none => 0
      | some b => rootOfUnity M ((k.val : ℤ) * (b : ℤ))
    FreeM.lift (.rectMatMul m₁ m₂ m₃ Ak Bk))
  MatrixProg.charge (M * (m₁ * m₂ + m₂ * m₃ + m₁ * m₃) * (Nat.log 2 (M + 2) + 1))
  pure fun i j t =>
    ((M : ℂ)⁻¹) * ∑ k : Fin M,
      (evals.getD k.val 0) i j * rootOfUnity M (-((k.val : ℤ) * (t.val : ℤ)))

/-- Exact coefficient recovery for `polyEvalMulProg` when all sums `a + b` are below `M`. -/
theorem eval_polyEvalMulProg {n₁ n₂ n₃ m₁ m₂ m₃ M : ℕ}
    (Atop : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (Btop : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (hM : 1 ≤ M) (A : Fin m₁ → Fin m₂ → Option ℕ) (B : Fin m₂ → Fin m₃ → Option ℕ)
    (hbound : ∀ i r j a b, A i r = some a → B r j = some b → a + b < M)
    (i : Fin m₁) (j : Fin m₃) (t : Fin M) :
    (polyEvalMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) m₁ m₂ m₃ M A B).eval
      (matrixOracle Atop Btop) i j t =
      ((Finset.univ.filter fun r : Fin m₂ =>
        (A i r).bind (fun a => (B r j).map (fun b => a + b)) = some t.val).card : ℂ) := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [polyEvalMulProg, FreeM.eval_bind, FreeM.eval_pure, eval_runMatrixProgList,
    List.map_map]
  have hget : ∀ k : Fin M,
      ((List.finRange M).map ((fun p => p.eval (matrixOracle Atop Btop)) ∘ fun k =>
        FreeM.lift (MatrixOp.rectMatMul m₁ m₂ m₃
          (Matrix.of fun i r => match A i r with
            | none => 0
            | some a => rootOfUnity M ((k.val : ℤ) * (a : ℤ)))
          (Matrix.of fun r j => match B r j with
            | none => 0
            | some b => rootOfUnity M ((k.val : ℤ) * (b : ℤ)))))).getD k.val 0 i j =
      ∑ r : Fin m₂,
        (match A i r with | none => 0 | some a => rootOfUnity M ((k.val : ℤ) * (a : ℤ))) *
        (match B r j with | none => 0 | some b => rootOfUnity M ((k.val : ℤ) * (b : ℤ))) := by
    intro k
    have hk : k.val < ((List.finRange M).map ((fun p => p.eval (matrixOracle Atop Btop)) ∘ fun k =>
        FreeM.lift (MatrixOp.rectMatMul m₁ m₂ m₃
          (Matrix.of fun i r => match A i r with
            | none => 0
            | some a => rootOfUnity M ((k.val : ℤ) * (a : ℤ)))
          (Matrix.of fun r j => match B r j with
            | none => 0
            | some b => rootOfUnity M ((k.val : ℤ) * (b : ℤ)))))).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp [FreeM.eval_lift, matrixOracle_rectMatMul, Matrix.mul_apply]
  simp_rw [hget, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases hA : A i r with
  | none =>
    simp
  | some a =>
    cases hB : B r j with
    | none =>
      simp
    | some b =>
      have hab : a + b < M := hbound i r j a b hA hB
      have hsum : (∑ k : Fin M,
          rootOfUnity M ((k.val : ℤ) * (a : ℤ)) * rootOfUnity M ((k.val : ℤ) * (b : ℤ)) *
            rootOfUnity M (-((k.val : ℤ) * (t.val : ℤ)))) =
          ∑ k : Fin M, rootOfUnity M ((k.val : ℤ) * (((a + b : ℕ) : ℤ) - (t.val : ℤ))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← rootOfUnity_add, ← rootOfUnity_add]
        congr 1; push_cast; ring
      rw [hsum, sum_rootOfUnity_eq_ite hM]
      have hdvd_iff : (M : ℤ) ∣ (((a + b : ℕ) : ℤ) - (t.val : ℤ)) ↔ a + b = t.val := by
        constructor
        · rintro ⟨q, hq⟩
          have habZ : ((a + b : ℕ) : ℤ) < M := by exact_mod_cast hab
          have htZ : (t.val : ℤ) < M := by exact_mod_cast t.isLt
          have hMZ : (1 : ℤ) ≤ M := by exact_mod_cast hM
          have hq0 : q = 0 := by nlinarith
          subst hq0; omega
        · intro heq; rw [heq, sub_self]; exact dvd_zero _
      by_cases heq : a + b = t.val
      · simp only [Option.bind_some, Option.map_some, Option.some.injEq]
        rw [ite_eq_left (hdvd_iff.mpr heq), ite_eq_left heq, inv_mul_cancel₀ hMc, Nat.cast_one]
      · simp only [Option.bind_some, Option.map_some, Option.some.injEq]
        rw [ite_eq_right (mt hdvd_iff.mp heq), ite_eq_right heq, mul_zero, Nat.cast_zero]

/-- Exact operation cost of `polyEvalMulProg`. -/
theorem cost_polyEvalMulProg {n₁ n₂ n₃ m₁ m₂ m₃ M : ℕ}
    (Atop : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (Btop : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (A : Fin m₁ → Fin m₂ → Option ℕ) (B : Fin m₂ → Fin m₃ → Option ℕ) :
    (polyEvalMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) m₁ m₂ m₃ M A B).cost
      (matrixOracle Atop Btop) matrixWeight =
      M * rectMatMulSize ℂ m₁ m₂ m₃ +
        M * (m₁ * m₂ + m₂ * m₃ + m₁ * m₃) * (Nat.log 2 (M + 2) + 1) := by
  simp only [polyEvalMulProg, FreeM.cost_bind, FreeM.cost_pure, cost_runMatrixProgList,
    cost_matrixCharge, List.map_map, add_zero]
  have hrep : (List.finRange M).map ((fun p => p.cost (matrixOracle Atop Btop) matrixWeight) ∘
      fun k => FreeM.lift (MatrixOp.rectMatMul m₁ m₂ m₃
        (Matrix.of fun i r => match A i r with
          | none => 0
          | some a => rootOfUnity M ((k.val : ℤ) * (a : ℤ)))
        (Matrix.of fun r j => match B r j with
          | none => 0
          | some b => rootOfUnity M ((k.val : ℤ) * (b : ℤ))))) =
      List.replicate M (rectMatMulSize ℂ m₁ m₂ m₃) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp [FreeM.cost_lift, matrixWeight_rectMatMul]
  rw [hrep]; simp

end PolyEvalMul

/-! ### Lemma 2.5 (`lem:fastminplus`): Bounded-entry $(\min, +)$-product -/

section FastMinPlus

/-- Convert a `WithTop ℤ` entry in `{0, ..., L, ⊤}` into `Option ℕ`. -/
private def toOptBounded (L : ℕ) (x : WithTop ℤ) : Option ℕ :=
  match x with
  | ⊤ => none
  | (a : ℤ) => if 0 ≤ a ∧ a ≤ L then some a.toNat else none

/-- Given polynomial coefficients `c : Fin M → ℂ`, return the minimum `t : Fin M` with `c t ≠ 0`
as `WithTop ℤ` (or `⊤` if all coefficients vanish). -/
private noncomputable def minNonzeroCoeff {M : ℕ} (c : Fin M → ℂ) : WithTop ℤ :=
  Finset.univ.inf fun t : Fin M => if c t ≠ 0 then ((t.val : ℤ) : WithTop ℤ) else ⊤

/-- Deterministic $(\min, +)$-product algorithm for matrices with entries in `{0, ..., L, ⊤}`
(`lem:fastminplus`, `main.tex:342-344`, Shoshan–Zwick 1999). -/
noncomputable def fastMinPlusProg (n₁ n₂ n₃ L : ℕ) :
    MatrixProg n₁ n₂ n₃ (Matrix (Fin n₁) (Fin n₃) (WithTop ℤ)) := do
  let A ← readMatrixA n₁ n₂ n₃
  let B ← readMatrixB n₁ n₂ n₃
  let M := 2 * L + 1
  let Aopt : Fin n₁ → Fin n₂ → Option ℕ := fun i k => toOptBounded L (A i k)
  let Bopt : Fin n₂ → Fin n₃ → Option ℕ := fun k j => toOptBounded L (B k j)
  let coeffs ← polyEvalMulProg n₁ n₂ n₃ M Aopt Bopt
  pure (Matrix.of fun i j => minNonzeroCoeff (coeffs i j))

/-- **Lemma 2.5** (`lem:fastminplus`, `main.tex:342-344`, citing Shoshan–Zwick 1999):
for positive dimensions `n₁, n₂, n₃` and integer bound `L`, given `A : Matrix (Fin n₁) (Fin n₂)
(WithTop ℤ)` and `B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)` whose finite entries lie in
`{0, 1, ..., L}`, `fastMinPlusProg n₁ n₂ n₃ L` computes `minPlusMulTop A B` exactly with cost at
most `10 * (2 * L + 1) * (Nat.log 2 (2 * L + 3) + 1) * rectMatMulSize ℂ n₁ n₂ n₃` (i.e.
$\widetilde{O}((L + 1) \cdot \mathrm{MM}(n_1, n_2, n_3))$). -/
theorem lem_fastminplus {n₁ n₂ n₃ L : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) (h₃ : 1 ≤ n₃)
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (hA : ∀ i k (a : ℤ), A i k = (a : WithTop ℤ) → 0 ≤ a ∧ a ≤ L)
    (hB : ∀ k j (b : ℤ), B k j = (b : WithTop ℤ) → 0 ≤ b ∧ b ≤ L) :
    (fastMinPlusProg n₁ n₂ n₃ L).eval (matrixOracle A B) = minPlusMulTop A B ∧
    (fastMinPlusProg n₁ n₂ n₃ L).cost (matrixOracle A B) matrixWeight ≤
      10 * (2 * L + 1) * (Nat.log 2 (2 * L + 3) + 1) * rectMatMulSize ℂ n₁ n₂ n₃ := by
  classical
  set M := 2 * L + 1
  set Aopt : Fin n₁ → Fin n₂ → Option ℕ := fun i k => toOptBounded L (A i k)
  set Bopt : Fin n₂ → Fin n₃ → Option ℕ := fun k j => toOptBounded L (B k j)
  have hAopt : ∀ i k a, Aopt i k = some a ↔ a ≤ L ∧ A i k = ((a : ℤ) : WithTop ℤ) := by
    intro i k a
    dsimp only [Aopt, toOptBounded]
    cases h : A i k with
    | top => simp
    | coe z =>
      dsimp only
      constructor
      · intro hs
        split_ifs at hs with hz
        have ha : z.toNat = a := Option.some.inj hs
        refine ⟨by omega, ?_⟩
        have hz_eq : (a : ℤ) = z := by omega
        rw [hz_eq]
      · rintro ⟨haL, hzeq⟩
        have hz : z = (a : ℤ) := WithTop.coe_eq_coe.mp hzeq
        subst hz
        rw [ite_eq_left (⟨Int.natCast_nonneg a, by exact_mod_cast haL⟩ : (0 : ℤ) ≤ a ∧ (a : ℤ) ≤ L)]
        simp
  have hBopt : ∀ k j b, Bopt k j = some b ↔ b ≤ L ∧ B k j = ((b : ℤ) : WithTop ℤ) := by
    intro k j b
    dsimp only [Bopt, toOptBounded]
    cases h : B k j with
    | top => simp
    | coe z =>
      dsimp only
      constructor
      · intro hs
        split_ifs at hs with hz
        have hb : z.toNat = b := Option.some.inj hs
        refine ⟨by omega, ?_⟩
        have hz_eq : (b : ℤ) = z := by omega
        rw [hz_eq]
      · rintro ⟨hbL, hzeq⟩
        have hz : z = (b : ℤ) := WithTop.coe_eq_coe.mp hzeq
        subst hz
        rw [ite_eq_left (⟨Int.natCast_nonneg b, by exact_mod_cast hbL⟩ : (0 : ℤ) ≤ b ∧ (b : ℤ) ≤ L)]
        simp
  have hbound : ∀ i r j a b, Aopt i r = some a → Bopt r j = some b → a + b < M := by
    intro i r j a b ha hb
    have haL := ((hAopt i r a).mp ha).1
    have hbL := ((hBopt r j b).mp hb).1
    omega
  constructor
  · simp only [fastMinPlusProg, FreeM.eval_bind, FreeM.eval_pure, eval_readMatrixA,
      eval_readMatrixB]
    ext i j
    simp only [Matrix.of_apply, minNonzeroCoeff, minPlusMulTop_apply]
    have hcoeff : ∀ t : Fin M,
        (polyEvalMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) n₁ n₂ n₃ M Aopt Bopt).eval
          (matrixOracle A B) i j t ≠ 0 ↔
        ∃ r : Fin n₂, A i r + B r j = ((t.val : ℤ) : WithTop ℤ) := by
      intro t
      rw [eval_polyEvalMulProg A B (by omega) Aopt Bopt hbound i j t]
      rw [Nat.cast_ne_zero, Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      constructor
      · intro hne
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        cases ha : Aopt i r with
        | none => simp [ha] at hr
        | some a =>
          cases hb : Bopt r j with
          | none => simp [ha, hb] at hr
          | some b =>
            simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at hr
            refine ⟨r, ?_⟩
            rw [((hAopt i r a).mp ha).2, ((hBopt r j b).mp hb).2]
            exact_mod_cast hr
      · rintro ⟨r, hr⟩
        cases hAir : A i r with
        | top => rw [hAir, WithTop.top_add] at hr; exact absurd hr WithTop.top_ne_coe
        | coe za =>
          cases hBrj : B r j with
          | top => rw [hAir, hBrj, WithTop.add_top] at hr; exact absurd hr WithTop.top_ne_coe
          | coe zb =>
            have hza := hA i r za hAir
            have hzb := hB r j zb hBrj
            rw [hAir, hBrj] at hr
            have hsumZ : za + zb = (t.val : ℤ) := WithTop.coe_eq_coe.mp hr
            refine Finset.nonempty_iff_ne_empty.mp ⟨r, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have ha' : Aopt i r = some za.toNat :=
              (hAopt i r za.toNat).mpr ⟨by omega, by rw [hAir]; congr 1; omega⟩
            have hb' : Bopt r j = some zb.toNat :=
              (hBopt r j zb.toNat).mpr ⟨by omega, by rw [hBrj]; congr 1; omega⟩
            simp only [ha', hb', Option.bind_some, Option.map_some, Option.some.injEq]
            omega
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro r _
      cases hAir : A i r with
      | top => simp
      | coe za =>
        cases hBrj : B r j with
        | top => simp
        | coe zb =>
          have hza := hA i r za hAir
          have hzb := hB r j zb hBrj
          let t : Fin M := ⟨za.toNat + zb.toNat, by omega⟩
          have hteq : A i r + B r j = ((t.val : ℤ) : WithTop ℤ) := by
            rw [hAir, hBrj]
            change ((za + zb : ℤ) : WithTop ℤ) = (((za.toNat + zb.toNat : ℕ) : ℤ) : WithTop ℤ)
            congr 1; omega
          have hne := (hcoeff t).mpr ⟨r, hteq⟩
          refine (Finset.inf_le (f := fun t : Fin M =>
            if (polyEvalMulProg n₁ n₂ n₃ M Aopt Bopt).eval (matrixOracle A B) i j t ≠ 0
            then ((t.val : ℤ) : WithTop ℤ) else ⊤) (Finset.mem_univ t)).trans ?_
          rw [ite_eq_left hne, ← hAir, ← hBrj, hteq]
    · rw [Finset.le_inf_iff]
      intro t _
      by_cases hne :
          (polyEvalMulProg n₁ n₂ n₃ M Aopt Bopt).eval (matrixOracle A B) i j t ≠ 0
      · rw [ite_eq_left hne]
        obtain ⟨r, hr⟩ := (hcoeff t).mp hne
        rw [← hr]
        exact Finset.inf_le (Finset.mem_univ r)
      · rw [ite_eq_right hne]
        exact le_top
  · simp only [fastMinPlusProg, FreeM.cost_bind, FreeM.cost_pure, cost_readMatrixA,
      cost_readMatrixB, eval_readMatrixA, eval_readMatrixB, cost_polyEvalMulProg, add_zero]
    have hio := io_le_five_mul_rectMatMulSize (K := ℂ) h₁ h₂ h₃
    set R := rectMatMulSize ℂ n₁ n₂ n₃
    set lg := Nat.log 2 (M + 2) + 1
    have hM1 : 1 ≤ M := by omega
    have hlg1 : 1 ≤ lg := by omega
    have hread : n₁ * n₂ + n₂ * n₃ ≤ 5 * R := by omega
    have hterm1 : M * R ≤ M * lg * R := by
      calc M * R = M * 1 * R := by ring
        _ ≤ M * lg * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left M hlg1)
    have hterm2 : M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg ≤ 5 * M * lg * R := by
      calc M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg
          ≤ M * (5 * R) * lg := Nat.mul_le_mul_right lg (Nat.mul_le_mul_left M hio)
        _ = 5 * M * lg * R := by ring
    have hterm3 : 5 * R ≤ 4 * M * lg * R := by
      have h14 : 5 ≤ 4 * (M * lg) := by
        -- Actually `M ≥ 1` and `lg ≥ 2` since `M + 2 ≥ 3`!
        have hlg2 : 2 ≤ lg := by
          have : 1 ≤ Nat.log 2 (M + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
          omega
        nlinarith
      calc 5 * R ≤ 4 * (M * lg) * R := Nat.mul_le_mul_right R h14
        _ = 4 * M * lg * R := by ring
    calc n₁ * n₂ + (n₂ * n₃ + (M * R + M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg))
        = (n₁ * n₂ + n₂ * n₃) + M * R + M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg := by ring
      _ ≤ 5 * R + M * lg * R + 5 * M * lg * R := by omega
      _ ≤ 4 * M * lg * R + M * lg * R + 5 * M * lg * R := by omega
      _ = 10 * M * lg * R := by ring

end FastMinPlus

/-! ### Lemma 2.7 (`lem:minplus`): Row-bounded-difference $(\min, +)$-product -/

section BoundedDiffMinPlus

/-- Deterministic $(\min, +)$-product algorithm for integer matrices `A ∈ ℤ^{n₁ × n₂}` and
`B ∈ ℤ^{n₂ × n₃}` whose rows of `B` have range at most `L` (`lem:minplus`,
`main.tex:374-391`). -/
noncomputable def boundedDiffMinPlusProg (n₁ n₂ n₃ L : ℕ) :
    MatrixProg n₁ n₂ n₃ (Matrix (Fin n₁) (Fin n₃) ℤ) := do
  let Atop ← readMatrixA n₁ n₂ n₃
  let Btop ← readMatrixB n₁ n₂ n₃
  if hpos : 1 ≤ n₂ ∧ 1 ≤ n₃ then
    let hne2 : (Finset.univ : Finset (Fin n₂)).Nonempty := ⟨⟨0, hpos.1⟩, Finset.mem_univ _⟩
    let hne3 : (Finset.univ : Finset (Fin n₃)).Nonempty := ⟨⟨0, hpos.2⟩, Finset.mem_univ _⟩
    let a : Fin n₁ → Fin n₂ → ℤ := fun i k =>
      match Atop i k with | ⊤ => 0 | (x : ℤ) => x
    let b : Fin n₂ → Fin n₃ → ℤ := fun k j =>
      match Btop k j with | ⊤ => 0 | (x : ℤ) => x
    let Δ : Fin n₂ → ℤ := fun k => Finset.univ.inf' hne3 (fun j => b k j)
    let B' : Fin n₂ → Fin n₃ → ℤ := fun k j => b k j - Δ k
    let A' : Fin n₁ → Fin n₂ → ℤ := fun i k => a i k + Δ k
    let m : Fin n₁ → ℤ := fun i => Finset.univ.inf' hne2 (fun k => A' i k)
    let A'' : Fin n₁ → Fin n₂ → Option ℕ := fun i k =>
      if A' i k ≤ m i + L then some (A' i k - m i).toNat else none
    let B'' : Fin n₂ → Fin n₃ → Option ℕ := fun k j => some (B' k j).toNat
    MatrixProg.charge (3 * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃))
    let coeffs ← polyEvalMulProg n₁ n₂ n₃ (2 * L + 1) A'' B''
    pure (Matrix.of fun i j =>
      match minNonzeroCoeff (coeffs i j) with
      | ⊤ => m i
      | (c : ℤ) => c + m i)
  else
    pure 0

/-- **Lemma 2.7** (`lem:minplus`, `main.tex:374-391`):
for positive dimensions `n₁, n₂, n₃` and `L ≥ 1`, given integer matrices
`A : Matrix (Fin n₁) (Fin n₂) ℤ` and `B : Matrix (Fin n₂) (Fin n₃) ℤ` satisfying
`|B k j - B k j'| ≤ L` for all `k, j, j'`, `boundedDiffMinPlusProg n₁ n₂ n₃ L` computes
`minPlusMulInt A B` exactly with cost at most
`16 * (2 * L + 1) * (Nat.log 2 (2 * L + 3) + 1) * rectMatMulSize ℂ n₁ n₂ n₃`
(i.e. $\widetilde{O}(L \cdot \mathrm{MM}(n_1, n_2, n_3))$). -/
theorem lem_minplus {n₁ n₂ n₃ L : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) (h₃ : 1 ≤ n₃)
    (A : Matrix (Fin n₁) (Fin n₂) ℤ) (B : Matrix (Fin n₂) (Fin n₃) ℤ)
    (hdiff : ∀ (k : Fin n₂) (j j' : Fin n₃), |B k j - B k j'| ≤ L) :
    have : Nonempty (Fin n₂) := ⟨⟨0, h₂⟩⟩
    (boundedDiffMinPlusProg n₁ n₂ n₃ L).eval
      (matrixOracle (A.map WithTop.some) (B.map WithTop.some)) = minPlusMulInt A B ∧
    (boundedDiffMinPlusProg n₁ n₂ n₃ L).cost
      (matrixOracle (A.map WithTop.some) (B.map WithTop.some)) matrixWeight ≤
      16 * (2 * L + 1) * (Nat.log 2 (2 * L + 3) + 1) * rectMatMulSize ℂ n₁ n₂ n₃ := by
  classical
  have : Nonempty (Fin n₂) := ⟨⟨0, h₂⟩⟩
  have : Nonempty (Fin n₃) := ⟨⟨0, h₃⟩⟩
  set Atop := A.map WithTop.some
  set Btop := B.map WithTop.some
  set M := 2 * L + 1
  set Δ : Fin n₂ → ℤ := fun k => Finset.univ.inf' Finset.univ_nonempty (fun j => B k j)
  set B' : Fin n₂ → Fin n₃ → ℤ := fun k j => B k j - Δ k
  set A' : Fin n₁ → Fin n₂ → ℤ := fun i k => A i k + Δ k
  set m : Fin n₁ → ℤ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun k => A' i k)
  set A'' : Fin n₁ → Fin n₂ → Option ℕ := fun i k =>
    if A' i k ≤ m i + L then some (A' i k - m i).toNat else none
  set B'' : Fin n₂ → Fin n₃ → Option ℕ := fun k j => some (B' k j).toNat
  have hB'_range : ∀ k j, 0 ≤ B' k j ∧ B' k j ≤ L := by
    intro k j
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => B k j)
    have hΔ_le : Δ k ≤ B k j := Finset.inf'_le (f := fun j => B k j) (Finset.mem_univ j)
    have hΔ_eq : Δ k = B k j0 := hj0
    have hd := hdiff k j j0
    rw [abs_le] at hd
    dsimp only [B']
    exact ⟨by omega, by omega⟩
  have hm_le : ∀ i k, m i ≤ A' i k := fun i k =>
    Finset.inf'_le (f := fun k => A' i k) (Finset.mem_univ k)
  have hbound : ∀ i r j a b, A'' i r = some a → B'' r j = some b → a + b < M := by
    intro i r j a b ha hb
    dsimp only [A'', B''] at ha hb
    split_ifs at ha with hle
    · have ha_eq : (A' i r - m i).toNat = a := Option.some.inj ha
      have hb_eq : (B' r j).toNat = b := Option.some.inj hb
      have hmi := hm_le i r
      have hBr := hB'_range r j
      omega
  have hpos : 1 ≤ n₂ ∧ 1 ≤ n₃ := ⟨h₂, h₃⟩
  constructor
  · simp only [boundedDiffMinPlusProg, FreeM.eval_bind, FreeM.eval_pure, eval_readMatrixA,
      eval_readMatrixB, dite_eq_left hpos]
    have ha_eq : ∀ i k, (match Atop i k with | ⊤ => 0 | (x : ℤ) => x) = A i k := fun _ _ => rfl
    have hb_eq : ∀ k j, (match Btop k j with | ⊤ => 0 | (x : ℤ) => x) = B k j := fun _ _ => rfl
    simp_rw [ha_eq, hb_eq]
    ext i j
    simp only [Matrix.of_apply]
    -- Show `minNonzeroCoeff` equals `minPlusMulInt A B i j - m i`.
    set c_true : ℤ := minPlusMulInt A B i j
    have hc_range : m i ≤ c_true ∧ c_true ≤ m i + L := by
      constructor
      · obtain ⟨k, hk⟩ := exists_minPlusMulInt_eq A B i j
        have h1 : A i k + B k j = A' i k + B' k j := by dsimp only [A', B']; ring
        have h2 := hm_le i k
        have h3 := (hB'_range k j).1
        omega
      · obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => A' i k)
        have hle := minPlusMulInt_le A B i k0 j
        have h1 : A i k0 + B k0 j = A' i k0 + B' k0 j := by dsimp only [A', B']; ring
        have h3 := (hB'_range k0 j).2
        have hm0 : m i = A' i k0 := hk0
        omega
    let t_star : Fin M := ⟨(c_true - m i).toNat, by omega⟩
    have hcoeff : ∀ t : Fin M,
        (polyEvalMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) n₁ n₂ n₃ M A'' B'').eval
          (matrixOracle Atop Btop) i j t ≠ 0 ↔
        ∃ r : Fin n₂, A' i r ≤ m i + L ∧ (A' i r - m i) + B' r j = (t.val : ℤ) := by
      intro t
      rw [eval_polyEvalMulProg Atop Btop (by omega) A'' B'' hbound i j t]
      rw [Nat.cast_ne_zero, Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      constructor
      · intro hne
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        cases ha : A'' i r with
        | none => simp [ha] at hr
        | some a =>
          cases hb : B'' r j with
          | none => simp [ha, hb] at hr
          | some b =>
            simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at hr
            dsimp only [A'', B''] at ha hb
            split_ifs at ha with hle
            have ha' := Option.some.inj ha
            have hb' := Option.some.inj hb
            have hmi := hm_le i r
            have hBr := hB'_range r j
            exact ⟨r, hle, by omega⟩
      · rintro ⟨r, hle, heq⟩
        refine Finset.nonempty_iff_ne_empty.mp ⟨r, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmi := hm_le i r
        have hBr := hB'_range r j
        have ha : A'' i r = some (A' i r - m i).toNat := by
          dsimp only [A'']; rw [ite_eq_left hle]
        have hb : B'' r j = some (B' r j).toNat := rfl
        simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq]
        omega
    have hmin_eq : minNonzeroCoeff
        ((polyEvalMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) n₁ n₂ n₃ M A'' B'').eval
          (matrixOracle Atop Btop) i j) = ((t_star.val : ℤ) : WithTop ℤ) := by
      apply le_antisymm
      · obtain ⟨r_w, hr_w⟩ := exists_minPlusMulInt_eq A B i j
        have hsum_w : A' i r_w + B' r_w j = c_true := by
          dsimp only [A', B', c_true]; linarith
        have hr_le : A' i r_w ≤ m i + L := by
          have := (hB'_range r_w j).1; omega
        have hne_star :
            (polyEvalMulProg n₁ n₂ n₃ M A'' B'').eval (matrixOracle Atop Btop) i j t_star ≠ 0 := by
          refine (hcoeff t_star).mpr ⟨r_w, hr_le, ?_⟩
          dsimp only [t_star]; omega
        refine (Finset.inf_le (f := fun t : Fin M =>
          if (polyEvalMulProg n₁ n₂ n₃ M A'' B'').eval (matrixOracle Atop Btop) i j t ≠ 0
          then ((t.val : ℤ) : WithTop ℤ) else ⊤) (Finset.mem_univ t_star)).trans ?_
        rw [ite_eq_left hne_star]
      · rw [minNonzeroCoeff, Finset.le_inf_iff]
        intro t _
        by_cases hne :
            (polyEvalMulProg n₁ n₂ n₃ M A'' B'').eval (matrixOracle Atop Btop) i j t ≠ 0
        · rw [ite_eq_left hne]
          obtain ⟨r, _, heq⟩ := (hcoeff t).mp hne
          have hle := minPlusMulInt_le A B i r j
          have h1 : A i r + B r j = A' i r + B' r j := by dsimp only [A', B']; ring
          have htle : (t_star.val : ℤ) ≤ (t.val : ℤ) := by
            dsimp only [t_star, c_true]; omega
          exact WithTop.coe_le_coe.mpr htle
        · rw [ite_eq_right hne]
          exact le_top
    rw [hmin_eq]
    change (t_star.val : ℤ) + m i = c_true
    dsimp only [t_star]
    omega
  · simp only [boundedDiffMinPlusProg, FreeM.cost_bind, FreeM.cost_pure, cost_readMatrixA,
      cost_readMatrixB, dite_eq_left hpos, cost_matrixCharge, cost_polyEvalMulProg, add_zero]
    have hio := io_le_five_mul_rectMatMulSize (K := ℂ) h₁ h₂ h₃
    set R := rectMatMulSize ℂ n₁ n₂ n₃
    set lg := Nat.log 2 (M + 2) + 1
    have hM1 : 1 ≤ M := by omega
    have hlg2 : 2 ≤ lg := by
      have : 1 ≤ Nat.log 2 (M + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    have hterm1 : M * R ≤ M * lg * R := by
      calc M * R = M * 1 * R := by ring
        _ ≤ M * lg * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left M (by omega))
    have hterm2 : M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg ≤ 5 * M * lg * R := by
      calc M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg
          ≤ M * (5 * R) * lg := Nat.mul_le_mul_right lg (Nat.mul_le_mul_left M hio)
        _ = 5 * M * lg * R := by ring
    have hterm3 : 20 * R ≤ 10 * M * lg * R := by
      have h20 : 20 ≤ 10 * (M * lg) := by nlinarith
      calc 20 * R ≤ 10 * (M * lg) * R := Nat.mul_le_mul_right R h20
        _ = 10 * M * lg * R := by ring
    calc n₁ * n₂ + (n₂ * n₃ + (3 * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) +
            (M * R + M * (n₁ * n₂ + n₂ * n₃ + n₁ * n₃) * lg)))
        ≤ (5 * R + 3 * (5 * R)) + M * lg * R + 5 * M * lg * R := by omega
      _ = 20 * R + M * lg * R + 5 * M * lg * R := by ring
      _ ≤ 10 * M * lg * R + M * lg * R + 5 * M * lg * R := by omega
      _ = 16 * M * lg * R := by ring

end BoundedDiffMinPlus

end Papers.arxiv_2511_04775
