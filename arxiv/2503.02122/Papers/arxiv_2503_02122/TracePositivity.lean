module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.NegativeCF

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of $q$-Traces in Determinant $1$ (Section 2.3)

Formalizes Lemma `\ref{lemma:positive_trace}` in Section 2.3 of `arXiv:2503.02122v2`
(`quantized_symmetriesv4.tex`), proving that for every nonempty list
$c_1, \dots, c_k \in \mathbb{Z}_{\ge 2}$, the quantized Hirzebruch–Jung transfer matrix
$M_q(c_1, \dots, c_k)$ has polynomial trace in $\mathbb{Z}[q]$ with nonnegative integer
coefficients and $q = 1$ specialization $\mathrm{Tr}(M(c_1, \dots, c_k)) \ge 2$ under standard
Lean axioms.

## Main declarations

* `PolyNonneg`, `polyNonneg_zero`, `polyNonneg_one`, `polyNonneg_X`, `polyNonneg_X_pow`,
  `polyNonneg_add`, `polyNonneg_mul`, `polyNonneg_polyQInt`.
* `toLaurent_polyQInt_int`, `eval_one_toLaurent`, `polyQInt_succ_left`.
* `hjQPolyStep`, `hjQPolyMatrix`, `map_toLaurent_hjQPolyStep`, `map_toLaurent_hjQPolyMatrix`.
* `classical_hjMatrix_trace_ge_two`, `hjQ_det_one_trace_positivity_aux`,
  `hjQ_det_one_trace_poly_pos`.

## Source correspondence

* Section 2.3, Lemma `\ref{lemma:positive_trace}` (lines 896–954: positivity of $q$-traces of
  determinant $1$) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial
open scoped Matrix

/-! ### 1. Nonnegative Polynomials and Polynomial $q$-Integers -/

/-- A polynomial `P : ℤ[X]` has nonnegative integer coefficients. -/
def PolyNonneg (P : ℤ[X]) : Prop :=
  ∀ i : ℕ, 0 ≤ P.coeff i

theorem polyNonneg_def (P : ℤ[X]) : PolyNonneg P ↔ ∀ i : ℕ, 0 ≤ P.coeff i := Iff.rfl

theorem polyNonneg_zero : PolyNonneg 0 := fun _ ↦ by simp

theorem polyNonneg_one : PolyNonneg 1 := fun i ↦ by
  rw [Polynomial.coeff_one]; split_ifs <;> omega

theorem polyNonneg_X_pow (n : ℕ) : PolyNonneg (X ^ n) := fun i ↦ by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> omega

theorem polyNonneg_X : PolyNonneg X := by
  simpa using polyNonneg_X_pow 1

theorem polyNonneg_add {P Q : ℤ[X]} (hP : PolyNonneg P) (hQ : PolyNonneg Q) :
    PolyNonneg (P + Q) := fun i ↦ by
  rw [Polynomial.coeff_add]; exact add_nonneg (hP i) (hQ i)

theorem polyNonneg_mul {P Q : ℤ[X]} (hP : PolyNonneg P) (hQ : PolyNonneg Q) :
    PolyNonneg (P * Q) := fun i ↦ by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP x.1) (hQ x.2)

theorem polyNonneg_polyQInt (n : ℕ) : PolyNonneg (QAnalogue.polyQInt ℤ n) := by
  induction n with
  | zero => simp [polyNonneg_zero]
  | succ m ih =>
    rw [QAnalogue.polyQInt_succ]
    exact polyNonneg_add ih (polyNonneg_X_pow m)

theorem toLaurent_polyQInt_int (n : ℕ) :
    Polynomial.toLaurent (QAnalogue.polyQInt ℤ n) = qIntLaurent (n : ℤ) := by
  rw [QAnalogue.polyQInt_def, qIntLaurent_def, qIntZ_natCast]
  simpa [val_qLaurentUnit] using QAnalogue.map_qInt Polynomial.toLaurent (X : ℤ[X]) n

theorem eval_one_toLaurent (P : ℤ[X]) :
    evalOneLaurent (Polynomial.toLaurent P) = P.eval 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [Polynomial.toLaurent_C_mul_T]

theorem polyQInt_succ_left {n : ℕ} (hn : 1 ≤ n) :
    QAnalogue.polyQInt ℤ n = 1 + X * QAnalogue.polyQInt ℤ (n - 1) := by
  rw [QAnalogue.polyQInt_def, QAnalogue.polyQInt_def]
  nth_rw 1 [show n = (n - 1) + 1 by omega]
  rw [QAnalogue.qInt_succ']

/-! ### 2. Polynomial Hirzebruch–Jung Transfer Matrices -/

/-- Polynomial Hirzebruch–Jung step matrix `[[[n]_X, -X^{n-1}], [1, 0]]` over `ℤ[X]` for
`n ≥ 1`. -/
noncomputable def hjQPolyStep (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => QAnalogue.polyQInt ℤ n
    | 0, 1 => -(X ^ (n - 1))
    | 1, 0 => 1
    | 1, 1 => 0

theorem hjQPolyStep_def (n : ℕ) :
    hjQPolyStep n = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => QAnalogue.polyQInt ℤ n
      | 0, 1 => -(X ^ (n - 1))
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

@[simp, grind =]
theorem hjQPolyStep_apply (n : ℕ) (i j : Fin 2) :
    hjQPolyStep n i j = match i, j with
      | 0, 0 => QAnalogue.polyQInt ℤ n
      | 0, 1 => -(X ^ (n - 1))
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

theorem map_toLaurent_hjQPolyStep {c : ℤ} (hc : 1 ≤ c) :
    (hjQPolyStep c.toNat).map Polynomial.toLaurent = hjQStep c := by
  have hc_nat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hc1 : ((c.toNat - 1 : ℕ) : ℤ) = c - 1 := by omega
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hjQPolyStep, hjQStep_apply, toLaurent_polyQInt_int, hc_nat]
  · simp [hjQPolyStep, hjQStep_apply, Polynomial.toLaurent_X_pow, hc1]
  · simp [hjQPolyStep, hjQStep_apply]
  · simp [hjQPolyStep, hjQStep_apply]

/-- Polynomial Hirzebruch–Jung transfer matrix over `ℤ[X]` for lists of integers `cᵢ ≥ 1`. -/
noncomputable def hjQPolyMatrix (cs : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  (cs.map fun c ↦ hjQPolyStep c.toNat).prod

theorem hjQPolyMatrix_def (cs : List ℤ) :
    hjQPolyMatrix cs = (cs.map fun c ↦ hjQPolyStep c.toNat).prod := by rfl

@[simp] theorem hjQPolyMatrix_nil : hjQPolyMatrix [] = 1 := by rfl

theorem hjQPolyMatrix_singleton (c : ℤ) :
    hjQPolyMatrix [c] = hjQPolyStep c.toNat := by simp [hjQPolyMatrix]

theorem hjQPolyMatrix_cons (c : ℤ) (cs : List ℤ) :
    hjQPolyMatrix (c :: cs) = hjQPolyStep c.toNat * hjQPolyMatrix cs := by simp [hjQPolyMatrix]

theorem hjQPolyMatrix_append (cs₁ cs₂ : List ℤ) :
    hjQPolyMatrix (cs₁ ++ cs₂) = hjQPolyMatrix cs₁ * hjQPolyMatrix cs₂ := by
  simp [hjQPolyMatrix, List.prod_append]

theorem map_toLaurent_hjQPolyMatrix {cs : List ℤ} (hcs : ∀ c ∈ cs, 1 ≤ c) :
    (hjQPolyMatrix cs).map Polynomial.toLaurent = hjQMatrix cs := by
  induction cs with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons c rest ih =>
    rw [hjQPolyMatrix_cons, hjQMatrix_cons, Matrix.map_mul,
      map_toLaurent_hjQPolyStep (hcs c List.mem_cons_self),
      ih (fun x hx ↦ hcs x (List.mem_cons_of_mem c hx))]

/-! ### 3. Positivity of $q$-Traces in Determinant $1$ -/

private lemma polyNonneg_hjQPolyMatrix_sub_col_zero {cs : List ℤ} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, 2 ≤ c) :
    PolyNonneg (hjQPolyMatrix cs 0 0) ∧
      PolyNonneg (hjQPolyMatrix cs 0 0 - hjQPolyMatrix cs 1 0) := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    have hc2 : 2 ≤ c := hcs c List.mem_cons_self
    have hn1 : 1 ≤ c.toNat := by omega
    have hn2 : 2 ≤ c.toNat := by omega
    have hXnn : PolyNonneg X := polyNonneg_X
    have hqn1 := polyQInt_succ_left hn1
    have hqn2 : QAnalogue.polyQInt ℤ (c.toNat - 1) =
        QAnalogue.polyQInt ℤ (c.toNat - 2) + X ^ (c.toNat - 2) := by
      simpa [show c.toNat - 2 + 1 = c.toNat - 1 by omega] using
        QAnalogue.polyQInt_succ ℤ (c.toNat - 2)
    have hXpow : X * X ^ (c.toNat - 2) = (X ^ (c.toNat - 1) : ℤ[X]) := by
      rw [← pow_succ', show c.toNat - 2 + 1 = c.toNat - 1 by omega]
    rcases eq_or_ne rest [] with rfl | hrest_ne
    · simp only [hjQPolyMatrix_singleton, Fin.isValue, hjQPolyStep_apply]
      refine ⟨polyNonneg_polyQInt c.toNat, ?_⟩
      have h1 : QAnalogue.polyQInt ℤ c.toNat - 1 = X * QAnalogue.polyQInt ℤ (c.toNat - 1) := by
        linear_combination hqn1
      rw [h1]
      exact polyNonneg_mul hXnn (polyNonneg_polyQInt (c.toNat - 1))
    · have hrest2 : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)
      obtain ⟨hA, hAC⟩ := ih hrest_ne hrest2
      have hsub : hjQPolyMatrix (c :: rest) 0 0 - hjQPolyMatrix (c :: rest) 1 0 =
          X * QAnalogue.polyQInt ℤ (c.toNat - 2) * hjQPolyMatrix rest 0 0 +
            X ^ (c.toNat - 1) * (hjQPolyMatrix rest 0 0 - hjQPolyMatrix rest 1 0) := by
        rw [hjQPolyMatrix_cons, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Fin.isValue, hjQPolyStep_apply]
        rw [hqn1, hqn2]
        linear_combination hXpow * hjQPolyMatrix rest 0 0
      have hsub_nn : PolyNonneg (hjQPolyMatrix (c :: rest) 0 0 -
          hjQPolyMatrix (c :: rest) 1 0) := by
        rw [hsub]
        exact polyNonneg_add
          (polyNonneg_mul (polyNonneg_mul hXnn (polyNonneg_polyQInt (c.toNat - 2))) hA)
          (polyNonneg_mul (polyNonneg_X_pow (c.toNat - 1)) hAC)
      have h10 : hjQPolyMatrix (c :: rest) 1 0 = hjQPolyMatrix rest 0 0 := by
        rw [hjQPolyMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp
      have h00_eq : hjQPolyMatrix (c :: rest) 0 0 =
          (hjQPolyMatrix (c :: rest) 0 0 - hjQPolyMatrix (c :: rest) 1 0) +
            hjQPolyMatrix rest 0 0 := by
        rw [h10]; ring
      exact ⟨h00_eq ▸ polyNonneg_add hsub_nn hA, hsub_nn⟩

/-- Inductive positivity invariants for `M_q(c₁, …, cₖ)` when all `cᵢ ≥ 2` (Appendix B): writing
`hjQPolyMatrix cs = [[A, B], [C, D]]`, the polynomials `A`, `-B`, `A + D`, `A + B`, and `A - C`
all have nonnegative integer coefficients. -/
theorem hjQ_det_one_trace_positivity_aux {cs : List ℤ} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, 2 ≤ c) :
    let M := hjQPolyMatrix cs
    PolyNonneg (M 0 0) ∧ PolyNonneg (-M 0 1) ∧ PolyNonneg (M 0 0 + M 1 1) ∧
      PolyNonneg (M 0 0 + M 0 1) ∧ PolyNonneg (M 0 0 - M 1 0) := by
  have hAC_all : ∀ {l : List ℤ}, l ≠ [] → (∀ x ∈ l, 2 ≤ x) →
      PolyNonneg (hjQPolyMatrix l 0 0 - hjQPolyMatrix l 1 0) :=
    fun hl1 hl2 ↦ (polyNonneg_hjQPolyMatrix_sub_col_zero hl1 hl2).2
  suffices hmain : PolyNonneg (hjQPolyMatrix cs 0 0) ∧ PolyNonneg (-hjQPolyMatrix cs 0 1) ∧
      PolyNonneg (hjQPolyMatrix cs 0 0 + hjQPolyMatrix cs 1 1) ∧
      PolyNonneg (hjQPolyMatrix cs 0 0 + hjQPolyMatrix cs 0 1) from
    ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, hAC_all hne hcs⟩
  induction cs using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton init c ih =>
    have hc2 : 2 ≤ c := hcs c (by simp)
    have hn1 : 1 ≤ c.toNat := by omega
    have hn2 : 2 ≤ c.toNat := by omega
    have hXnn : PolyNonneg X := polyNonneg_X
    have hqn1 := polyQInt_succ_left hn1
    have hqn2 : QAnalogue.polyQInt ℤ (c.toNat - 1) =
        QAnalogue.polyQInt ℤ (c.toNat - 2) + X ^ (c.toNat - 2) := by
      simpa [show c.toNat - 2 + 1 = c.toNat - 1 by omega] using
        QAnalogue.polyQInt_succ ℤ (c.toNat - 2)
    have hXpow : X * X ^ (c.toNat - 2) = (X ^ (c.toNat - 1) : ℤ[X]) := by
      rw [← pow_succ', show c.toNat - 2 + 1 = c.toNat - 1 by omega]
    rcases eq_or_ne init [] with rfl | hinit_ne
    · simp only [List.nil_append, hjQPolyMatrix_singleton, Fin.isValue, hjQPolyStep_apply]
      have hq_sub : QAnalogue.polyQInt ℤ c.toNat + -(X ^ (c.toNat - 1)) =
          QAnalogue.polyQInt ℤ (c.toNat - 1) := by
        have hs := QAnalogue.polyQInt_succ ℤ (c.toNat - 1)
        rw [show c.toNat - 1 + 1 = c.toNat by omega] at hs; linear_combination hs
      refine ⟨polyNonneg_polyQInt c.toNat, ?_, ?_, ?_⟩
      · simpa using polyNonneg_X_pow (c.toNat - 1)
      · simpa using polyNonneg_polyQInt c.toNat
      · rw [hq_sub]; exact polyNonneg_polyQInt (c.toNat - 1)
    · have hinit2 : ∀ x ∈ init, 2 ≤ x := fun x hx ↦ hcs x (by simp [hx])
      obtain ⟨hA, _, _, hAB⟩ := ih hinit_ne hinit2
      have hAC := hAC_all hinit_ne hinit2
      have hstep : hjQPolyMatrix (init ++ [c]) = hjQPolyMatrix init * hjQPolyStep c.toNat := by
        rw [hjQPolyMatrix_append, hjQPolyMatrix_singleton]
      have hA' : (hjQPolyMatrix init * hjQPolyStep c.toNat) 0 0 =
          X * QAnalogue.polyQInt ℤ (c.toNat - 1) * hjQPolyMatrix init 0 0 +
            (hjQPolyMatrix init 0 0 + hjQPolyMatrix init 0 1) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hjQPolyStep_apply]
        rw [hqn1]; ring
      have hmB' : -((hjQPolyMatrix init * hjQPolyStep c.toNat) 0 1) =
          X ^ (c.toNat - 1) * hjQPolyMatrix init 0 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hjQPolyStep_apply]; ring
      have hAD' : (hjQPolyMatrix init * hjQPolyStep c.toNat) 0 0 +
            (hjQPolyMatrix init * hjQPolyStep c.toNat) 1 1 =
          X * QAnalogue.polyQInt ℤ (c.toNat - 2) * hjQPolyMatrix init 0 0 +
            X ^ (c.toNat - 1) * (hjQPolyMatrix init 0 0 - hjQPolyMatrix init 1 0) +
            (hjQPolyMatrix init 0 0 + hjQPolyMatrix init 0 1) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hjQPolyStep_apply]
        rw [hqn1, hqn2]
        linear_combination hXpow * hjQPolyMatrix init 0 0
      have hAB' : (hjQPolyMatrix init * hjQPolyStep c.toNat) 0 0 +
            (hjQPolyMatrix init * hjQPolyStep c.toNat) 0 1 =
          X * QAnalogue.polyQInt ℤ (c.toNat - 2) * hjQPolyMatrix init 0 0 +
            (hjQPolyMatrix init 0 0 + hjQPolyMatrix init 0 1) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hjQPolyStep_apply]
        rw [hqn1, hqn2]
        linear_combination hXpow * hjQPolyMatrix init 0 0
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hA']
        exact polyNonneg_add (polyNonneg_mul
          (polyNonneg_mul hXnn (polyNonneg_polyQInt (c.toNat - 1))) hA) hAB
      · rw [hmB']
        exact polyNonneg_mul (polyNonneg_X_pow (c.toNat - 1)) hA
      · rw [hAD']
        exact polyNonneg_add (polyNonneg_add (polyNonneg_mul
          (polyNonneg_mul hXnn (polyNonneg_polyQInt (c.toNat - 2))) hA)
          (polyNonneg_mul (polyNonneg_X_pow (c.toNat - 1)) hAC)) hAB
      · rw [hAB']
        exact polyNonneg_add (polyNonneg_mul
          (polyNonneg_mul hXnn (polyNonneg_polyQInt (c.toNat - 2))) hA) hAB

theorem classical_hjMatrix_trace_ge_two {cs : List ℤ} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, 2 ≤ c) :
    2 ≤ (TauCeti.hjMatrix cs).trace := by
  induction cs using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton init c _ =>
    have hc : 2 ≤ c := hcs c (by simp)
    rcases eq_or_ne init [] with rfl | hinit_ne
    · simp [TauCeti.hjMatrix_singleton, Matrix.trace_fin_two]; omega
    · have hinit2 : ∀ x ∈ init, 2 ≤ x := fun x hx ↦ hcs x (by simp [hx])
      obtain ⟨a, s, has⟩ := List.exists_cons_of_ne_nil hinit_ne
      have hAC1 : 1 ≤ TauCeti.hjMatrix init 0 0 - TauCeti.hjMatrix init 1 0 := by
        rw [has, TauCeti.hjMatrix_zero_zero, TauCeti.hjMatrix_cons_one_zero]
        have := TauCeti.minusContinuant_lt_cons (hinit2 a (has ▸ List.mem_cons_self))
          (fun x hx ↦ hinit2 x (has ▸ List.mem_cons_of_mem a hx))
        omega
      have hiz : init.dropLast ++ [init.getLast hinit_ne] = init :=
        List.dropLast_append_getLast hinit_ne
      have hAB1 : 1 ≤ TauCeti.hjMatrix init 0 0 + TauCeti.hjMatrix init 0 1 := by
        nth_rw 2 [← hiz]
        rw [TauCeti.hjMatrix_zero_zero, TauCeti.hjMatrix_append_singleton_zero_one]
        set z := init.getLast hinit_ne
        have hrev : (init.dropLast ++ [z]).reverse = z :: init.dropLast.reverse := by simp
        have hlt := TauCeti.minusContinuant_lt_cons
          (hinit2 z (List.getLast_mem hinit_ne))
          (fun x hx ↦ hinit2 x (List.mem_of_mem_dropLast (List.mem_reverse.mp hx)))
        rw [← hrev, hiz, TauCeti.minusContinuant_reverse, TauCeti.minusContinuant_reverse] at hlt
        omega
      have hA2 : 2 ≤ TauCeti.hjMatrix init 0 0 := by
        rw [TauCeti.hjMatrix_zero_zero]
        have := TauCeti.length_add_one_le_minusContinuant hinit2
        have hlen : 1 ≤ init.length := List.length_pos_iff.mpr hinit_ne
        omega
      rw [TauCeti.hjMatrix_append, TauCeti.hjMatrix_singleton, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, TauCeti.hjStepMatrix_zero_zero,
        TauCeti.hjStepMatrix_zero_one, TauCeti.hjStepMatrix_one_zero,
        TauCeti.hjStepMatrix_one_one, mul_zero, add_zero]
      nlinarith

/-- Positivity of $q$-traces in determinant $1$ (Appendix B, Lemma lines 1720–1784): for every
nonempty list `cs` of integers `cᵢ ≥ 2`, `(hjQMatrix cs).trace` is the Laurent image of a nonzero
polynomial `P : ℤ[X]` (`P = hjQPolyMatrix cs 0 0 + hjQPolyMatrix cs 1 1`) whose coefficients are
all nonnegative integers and whose coefficient sum `P.eval 1 = Tr(M(cs))` is at least `2`. -/
theorem hjQ_det_one_trace_poly_pos {cs : List ℤ} (hne : cs ≠ []) (hcs : ∀ c ∈ cs, 2 ≤ c) :
    let P : ℤ[X] := hjQPolyMatrix cs 0 0 + hjQPolyMatrix cs 1 1
    (hjQMatrix cs).trace = Polynomial.toLaurent P ∧
      PolyNonneg P ∧ 2 ≤ P.eval 1 ∧ P ≠ 0 := by
  intro P
  have h1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by norm_num) (hcs c hc)
  have htr_laur : (hjQMatrix cs).trace = Polynomial.toLaurent P := by
    rw [← map_toLaurent_hjQPolyMatrix h1, Matrix.trace_fin_two]
    simp [P, map_add]
  have hnn : PolyNonneg P := (hjQ_det_one_trace_positivity_aux hne hcs).2.2.1
  have hev : P.eval 1 = (TauCeti.hjMatrix cs).trace := by
    rw [← eval_one_toLaurent, ← htr_laur, Matrix.trace_fin_two]
    have hm := map_evalOneLaurent_hjQMatrix cs
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hm
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hm
    simp only [Matrix.map_apply] at h00 h11
    rw [map_add, h00, h11, Matrix.trace_fin_two]
  have hge2 : 2 ≤ P.eval 1 := hev ▸ classical_hjMatrix_trace_ge_two hne hcs
  have hne0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.eval_zero] at hge2; omega
  exact ⟨htr_laur, hnn, hge2, hne0⟩

end Papers.arxiv_2503_02122
