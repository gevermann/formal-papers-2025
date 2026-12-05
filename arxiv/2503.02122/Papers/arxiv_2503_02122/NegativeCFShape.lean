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

public import Papers.arxiv_2503_02122.TracePositivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Left $q$-Rational Matrix Formula (`\ref{lemma:negative_trace}`, Section 2.3)

Formalizes Lemma `\ref{lemma:negative_trace}` of `arXiv:2503.02122v2`
(`quantized_symmetriesv4.tex`): for every rational number
$u/v = \llbracket c_1, \dots, c_k \rrbracket$ ($k \ge 2$, $c_i \ge 2$ for $i \ge 2$), the
determinant-$-1$ quantized matrix $N_q M_q(c_1, \dots, c_k)$ equals
$$q^{\min(0, c_1) - 1} \begin{pmatrix} U^\flat & -q^{c_k - 1} (U')^\flat \\
V^\flat & -q^{c_k - 1} (V')^\flat \end{pmatrix}$$
with coprime $(U^\flat, V^\flat)$ representing $[-u/v]^\flat$ and $(U'^\flat, V'^\flat)$
representing $[-u'/v']^\flat$, together with coefficient-sign bounds when $c_1 \ge 1$ under
standard Lean axioms.

## Main declarations

* `hjReflNegMat_mul_hjMatrix`: classical determinant-`-1` matrix formula `N * M(cs)`.
* `hjQFlatBasePoly`, `hjQFlatPoly`, `map_toLaurent_hjQFlatBasePoly`, `map_toLaurent_hjQFlatPoly`.
* `hjQFlatPoly_sign_of_one_le`: coefficient nonnegativity of `-U♭`, `V♭`, and constant term `1`.
* `hjQ_shape_matrix`: full statement of Lemma `\ref{lemma:negative_trace}`.
* `hjQ_shape_matrix_trace_nonpos`: polynomial trace factorization and nonpositivity when
  `1 ≤ c₁`, `rest ≠ []`, and `∀ c ∈ rest, 2 ≤ c`.
* `hjQ_shape_trace_div_t_pos`: `t`-factored polynomial trace positivity for `N_q M_q(c₁ :: rest)`.

## Source correspondence

* Section 2.3, Lemma `\ref{lemma:negative_trace}` (lines 965–999) of `arXiv:2503.02122v2`
  (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial OnePoint Polynomial
open scoped Matrix MatrixGroups OnePoint

/-! ### 1. Classical Matrix Formula and Flat Polynomial Lift -/

private lemma poly_eval_one_map_cast (P : ℤ[X]) :
    (P.map (Int.castRingHom ℚ)).eval 1 = ((P.eval 1 : ℤ) : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, hp, hq, Int.cast_add]
  | monomial n a =>
    simp [Polynomial.eval_monomial]

private lemma poly_ne_zero_of_eval_one {P : ℤ[X]} (hP : P.eval 1 ≠ 0) : P ≠ 0 :=
  fun h ↦ hP (by simp [h])

private lemma poly_map_ne_zero_of_eval_one {P : ℤ[X]} (hP : P.eval 1 ≠ 0) :
    P.map (Int.castRingHom ℚ) ≠ 0 := fun h ↦ by
  have hev := congrArg (Polynomial.eval (1 : ℚ)) h
  rw [poly_eval_one_map_cast, Polynomial.eval_zero] at hev
  exact hP (by exact_mod_cast hev)

private noncomputable def polyIntToRatFunc (P : ℤ[X]) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ))

private lemma polyIntToRatFunc_eq_laurentToRatFunc (P : ℤ[X]) :
    polyIntToRatFunc P = laurentToRatFunc (Polynomial.toLaurent P) :=
  (laurentToRatFunc_toLaurent P).symm

/-- Classical shape matrix identity (`\ref{shape_matrix}`): for `cs = c₁ :: rest` with
`rest ≠ []` and all tail entries `≥ 2`, `N * M(cs) = !![-u, u'; v, -v']` with `u/v = [[cs]]`,
`u'/v' = [[cs.dropLast]]`, `v > 0`, `v' > 0`, and coprime `(u, v)`, `(u', v')`. -/
theorem hjReflNegMat_mul_hjMatrix {c₁ : ℤ} {rest : List ℤ} (hrest_ne : rest ≠ [])
    (hrest2 : ∀ c ∈ rest, 2 ≤ c) :
    let cs := c₁ :: rest
    let u := TauCeti.minusContinuant cs
    let v := TauCeti.minusContinuant rest
    let u' := TauCeti.minusContinuant cs.dropLast
    let v' := TauCeti.minusContinuant cs.dropLast.tail
    hjReflNegMat * TauCeti.hjMatrix cs = !![-u, u'; v, -v'] ∧
      0 < v ∧ 0 < v' ∧ IsCoprime u v ∧ IsCoprime u' v' ∧
      (u : ℚ) / (v : ℚ) = TauCeti.hjFraction cs ∧
      (u' : ℚ) / (v' : ℚ) = TauCeti.hjFraction cs.dropLast := by
  intro cs u v u' v'
  have hdrop : (c₁ :: rest).dropLast ++ [rest.getLast hrest_ne] = c₁ :: rest := by
    rw [List.dropLast_cons_of_ne_nil hrest_ne, List.cons_append,
      List.dropLast_append_getLast hrest_ne]
  have h11 : TauCeti.hjMatrix cs 1 1 = -v' := by
    change TauCeti.hjMatrix (c₁ :: rest) 1 1 =
      -TauCeti.minusContinuant ((c₁ :: rest).dropLast.tail)
    rw [List.dropLast_cons_of_ne_nil hrest_ne, List.tail_cons]
    have hr := List.dropLast_append_getLast hrest_ne
    cases hinit : rest.dropLast with
    | nil =>
      rw [hinit, List.nil_append] at hr
      rw [← hr, TauCeti.hjMatrix_cons, TauCeti.hjMatrix_singleton, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp
    | cons b s =>
      have hrest_eq : rest = b :: s ++ [rest.getLast hrest_ne] := by
        rw [← hinit]; exact hr.symm
      rw [hrest_eq, TauCeti.hjMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
        TauCeti.hjMatrix_append_singleton_zero_one]
      simp
  have h01 : TauCeti.hjMatrix cs 0 1 = -u' := by
    change TauCeti.hjMatrix (c₁ :: rest) 0 1 = -TauCeti.minusContinuant (c₁ :: rest).dropLast
    nth_rw 1 [← hdrop]
    exact TauCeti.hjMatrix_append_singleton_zero_one _ _
  have h10 : TauCeti.hjMatrix cs 1 0 = v := TauCeti.hjMatrix_cons_one_zero c₁ rest
  have hmat : hjReflNegMat * TauCeti.hjMatrix cs = !![-u, u'; v, -v'] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h11, u]
  have hv : 0 < v := TauCeti.minusContinuant_pos hrest2
  have hv' : 0 < v' := by
    dsimp only [v', cs]
    rw [List.dropLast_cons_of_ne_nil hrest_ne, List.tail_cons]
    exact TauCeti.minusContinuant_pos (fun c hc ↦ hrest2 c (List.mem_of_mem_dropLast hc))
  have hcop : IsCoprime u v := TauCeti.isCoprime_minusContinuant_cons c₁ rest
  have hcop' : IsCoprime u' v' := by
    dsimp only [u', v', cs]
    rw [List.dropLast_cons_of_ne_nil hrest_ne, List.tail_cons]
    exact TauCeti.isCoprime_minusContinuant_cons c₁ rest.dropLast
  exact ⟨hmat, hv, hv', hcop, hcop', by simp [u, v, cs, TauCeti.hjFraction_def],
    by simp [u', v', cs, TauCeti.hjFraction_def]⟩

/-- Polynomial base matrix representing `T (1 - min 0 c) • (N_q * M_q(c))` in `ℤ[X]`. -/
noncomputable def hjQFlatBasePoly (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  if 0 ≤ c then
    !![-(X * QAnalogue.polyQInt ℤ c.toNat) + X - 1, X ^ c.toNat;
      X ^ (c.toNat + 1), -(X ^ (c.toNat + 1)) + X ^ c.toNat]
  else
    !![X * QAnalogue.polyQInt ℤ (-c).toNat + X ^ (1 - c).toNat - X ^ (-c).toNat, 1;
      X, -X + 1]

theorem hjQFlatBasePoly_def (c : ℤ) :
    hjQFlatBasePoly c =
      if 0 ≤ c then
        !![-(X * QAnalogue.polyQInt ℤ c.toNat) + X - 1, X ^ c.toNat;
          X ^ (c.toNat + 1), -(X ^ (c.toNat + 1)) + X ^ c.toNat]
      else
        !![X * QAnalogue.polyQInt ℤ (-c).toNat + X ^ (1 - c).toNat - X ^ (-c).toNat, 1;
          X, -X + 1] := by rfl

theorem map_toLaurent_hjQFlatBasePoly (c : ℤ) :
    (hjQFlatBasePoly c).map Polynomial.toLaurent =
      (T (1 - min 0 c) : ℤ[T;T⁻¹]) • (hjQNqMat * hjQStep c) := by
  have hsub : ∀ d : ℤ, (T 1 - 1 : ℤ[T;T⁻¹]) * qIntLaurent d + 1 = T d := fun d ↦ by
    rw [qIntLaurent_def]
    simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ_add_one qLaurentUnit d
  rw [hjQFlatBasePoly_def]
  split_ifs with hc
  · have hmin : 1 - min 0 c = 1 := by omega
    have hcn : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc
    have hcn1 : ((c.toNat + 1 : ℕ) : ℤ) = c + 1 := by omega
    rw [hmin]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, one_mul]
    · simp only [map_sub, map_add, map_neg, map_mul, map_one, Polynomial.toLaurent_X,
        toLaurent_polyQInt_int, hcn]
      have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
      linear_combination h1m1
    · rw [Polynomial.toLaurent_X_pow, hcn]
      have hT : (T 1 : ℤ[T;T⁻¹]) * T (c - 1) = T c := by rw [← T_add]; congr 1; omega
      linear_combination hT.symm
    · rw [Polynomial.toLaurent_X_pow, hcn1, hsub c, ← T_add]
      congr 1; omega
    · simp only [map_add, map_neg, Polynomial.toLaurent_X_pow, hcn, hcn1]
      have hT1 : (T 1 : ℤ[T;T⁻¹]) * T (c - 1) = T c := by rw [← T_add]; congr 1; omega
      have hT2 : (T 1 : ℤ[T;T⁻¹]) * T c = T (c + 1) := by rw [← T_add]; congr 1; omega
      linear_combination hT2 + (T 1 - 1) * hT1
  · have hcneg : c < 0 := lt_of_not_ge hc
    have hmin : 1 - min 0 c = 1 - c := by omega
    have hnc : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg (by omega)
    have hnc1 : ((1 - c).toNat : ℤ) = 1 - c := Int.toNat_of_nonneg (by omega)
    have hqneg : qIntLaurent c = -T c * qIntLaurent (-c) := by
      have h := qIntZ_neg qLaurentUnit (-c)
      rw [neg_neg, val_qLaurentUnit_zpow, ← qIntLaurent_def, ← qIntLaurent_def] at h
      rw [h]; ring
    rw [hmin]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, one_mul]
    · simp only [map_sub, map_add, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_X_pow,
        toLaurent_polyQInt_int, hnc, hnc1]
      have ha1 : (T (1 - c) : ℤ[T;T⁻¹]) * (T c * qIntLaurent (-c)) = T 1 * qIntLaurent (-c) := by
        rw [← mul_assoc, ← T_add, show 1 - c + c = 1 by omega]
      have ha2 : (T (1 - c) : ℤ[T;T⁻¹]) * T (-1) = T (-c) := by rw [← T_add]; congr 1; omega
      rw [hqneg, ← ha1, ← ha2]; ring
    · rw [map_one]
      have hT : (T (1 - c) : ℤ[T;T⁻¹]) * T (c - 1) = 1 := by
        rw [← T_add, show 1 - c + (c - 1) = 0 by omega, T_zero]
      linear_combination -hT
    · rw [Polynomial.toLaurent_X, hsub c, ← T_add, show 1 - c + c = 1 by omega]
    · simp only [map_add, map_neg, map_one, Polynomial.toLaurent_X]
      have hT : (T (1 - c) : ℤ[T;T⁻¹]) * T (c - 1) = 1 := by
        rw [← T_add, show 1 - c + (c - 1) = 0 by omega, T_zero]
      linear_combination (T 1 - 1) * hT

/-- Polynomial flat matrix `T (1 - min 0 c₁) • (N_q * M_q(cs))` over `ℤ[X]`. -/
noncomputable def hjQFlatPoly : List ℤ → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | c₁ :: rest => hjQFlatBasePoly c₁ * hjQPolyMatrix rest

theorem hjQFlatPoly_cons (c₁ : ℤ) (rest : List ℤ) :
    hjQFlatPoly (c₁ :: rest) = hjQFlatBasePoly c₁ * hjQPolyMatrix rest := by rfl

theorem map_toLaurent_hjQFlatPoly {c₁ : ℤ} {rest : List ℤ} (hrest : ∀ c ∈ rest, 1 ≤ c) :
    (hjQFlatPoly (c₁ :: rest)).map Polynomial.toLaurent =
      (T (1 - min 0 c₁) : ℤ[T;T⁻¹]) • (hjQNqMat * hjQMatrix (c₁ :: rest)) := by
  rw [hjQFlatPoly_cons, Matrix.map_mul, map_toLaurent_hjQFlatBasePoly,
    map_toLaurent_hjQPolyMatrix hrest, hjQMatrix_cons, ← Matrix.mul_assoc, Matrix.smul_mul]

private lemma smul_T_cancel_left {R : Type*} [CommRing R] (n : ℤ)
    (M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) :
    (T (-n) : R[T;T⁻¹]) • ((T n : R[T;T⁻¹]) • M) = M := by
  rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]

/-! ### 2. Coprimality, Column-Zero Evaluation, and Positivity Bounds -/

private lemma tLaurent_dvd_step0 (c : ℤ) :
    tLaurent ∣ (qIntLaurent c + T (c + 1) - T 1) := by
  have hcop : tLaurent - T 1 * (T 1 - 1) = 1 := by
    rw [tLaurent_def, mul_sub, mul_one, ← T_add]; ring
  have hq : (T 1 - 1) * qIntLaurent c = T c - 1 := by
    rw [qIntLaurent_def]
    simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit c
  have h1 : T 1 * T (c + 1) = (T (c + 2) : ℤ[T;T⁻¹]) := by rw [← T_add]; congr 1; omega
  have h2 : T 1 * T 1 = (T 2 : ℤ[T;T⁻¹]) := by rw [← T_add]; norm_num
  have hc2 : T c * T 2 = (T (c + 2) : ℤ[T;T⁻¹]) := by rw [← T_add]
  have hc1 : T c * T 1 = (T (c + 1) : ℤ[T;T⁻¹]) := by rw [← T_add]
  have hm : (T 1 - 1) * (qIntLaurent c + T (c + 1) - T 1) = tLaurent * (T c - 1) := by
    have hmul : (T 1 - 1 : ℤ[T;T⁻¹]) * (T (c + 1) - T 1) =
        (T (c + 2) - T (c + 1) - T 2 + T 1 : ℤ[T;T⁻¹]) := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, h1, h2]; ring
    calc (T 1 - 1 : ℤ[T;T⁻¹]) * (qIntLaurent c + T (c + 1) - T 1)
        = (T 1 - 1) * qIntLaurent c + (T 1 - 1) * (T (c + 1) - T 1) := by ring
      _ = (T c - 1) + (T (c + 2) - T (c + 1) - T 2 + T 1) := by rw [hq, hmul]
      _ = (T 2 - T 1 + 1) * (T c - 1) := by rw [← hc2, ← hc1]; ring
      _ = tLaurent * (T c - 1) := by rw [tLaurent_def]
  refine ⟨(qIntLaurent c + T (c + 1) - T 1) - T 1 * (T c - 1), ?_⟩
  calc qIntLaurent c + T (c + 1) - T 1
      = (qIntLaurent c + T (c + 1) - T 1) * (tLaurent - T 1 * (T 1 - 1)) := by rw [hcop, mul_one]
    _ = (qIntLaurent c + T (c + 1) - T 1) * tLaurent -
          T 1 * ((T 1 - 1) * (qIntLaurent c + T (c + 1) - T 1)) := by ring
    _ = tLaurent * ((qIntLaurent c + T (c + 1) - T 1) - T 1 * (T c - 1)) := by rw [hm]; ring

private lemma r0_r1_mod_tLaurent (cs : List ℤ) :
    ∃ (s₀ s₁ : ℤ) (m₀ m₁ : ℤ),
      (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧
      tLaurent ∣ (-hjQMatrix cs 0 0 + T 1 * hjQMatrix cs 1 0 - LaurentPolynomial.C s₀ * T m₀) ∧
      tLaurent ∣ (T 2 * hjQMatrix cs 0 0 + hjQMatrix cs 1 0 - LaurentPolynomial.C s₁ * T m₁) := by
  induction cs with
  | nil =>
    refine ⟨-1, 1, 0, 2, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
    · simp [T_zero]
    · simp
  | cons c rest ih =>
    obtain ⟨s₀, s₁, m₀, m₁, hs₀, hs₁, hd₀, hd₁⟩ := ih
    refine ⟨s₁, -s₀, (c - 1) + m₁, c + m₀, hs₁, ?_, ?_, ?_⟩
    · rcases hs₀ with rfl | rfl <;> simp
    · obtain ⟨k₁, hk₁⟩ := hd₁
      have hTc : T (c - 1) * T 2 = (T (c + 1) : ℤ[T;T⁻¹]) := by rw [← T_add]; congr 1; omega
      have hTm : T (c - 1) * T m₁ = (T ((c - 1) + m₁) : ℤ[T;T⁻¹]) := (T_add _ _).symm
      have h0 : -hjQMatrix (c :: rest) 0 0 + T 1 * hjQMatrix (c :: rest) 1 0 -
          LaurentPolynomial.C s₁ * T ((c - 1) + m₁) =
          -(hjQMatrix rest 0 0 * (qIntLaurent c + T (c + 1) - T 1)) +
            T (c - 1) * (T 2 * hjQMatrix rest 0 0 + hjQMatrix rest 1 0 -
              LaurentPolynomial.C s₁ * T m₁) := by
        rw [hjQMatrix_cons, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Fin.isValue, hjQStep_apply, one_mul, zero_mul, add_zero]
        rw [← hTm]
        calc -(qIntLaurent c * hjQMatrix rest 0 0 + -T (c - 1) * hjQMatrix rest 1 0) +
              T 1 * hjQMatrix rest 0 0 - LaurentPolynomial.C s₁ * (T (c - 1) * T m₁)
            = -(hjQMatrix rest 0 0 * (qIntLaurent c + T (c + 1) - T 1)) +
                hjQMatrix rest 0 0 * T (c + 1) + T (c - 1) * hjQMatrix rest 1 0 -
                T (c - 1) * (LaurentPolynomial.C s₁ * T m₁) := by ring
          _ = -(hjQMatrix rest 0 0 * (qIntLaurent c + T (c + 1) - T 1)) +
                T (c - 1) * (T 2 * hjQMatrix rest 0 0 + hjQMatrix rest 1 0 -
                  LaurentPolynomial.C s₁ * T m₁) := by rw [← hTc]; ring
      rw [h0]
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right (tLaurent_dvd_step0 c) _))
        (dvd_mul_of_dvd_right ⟨k₁, hk₁⟩ _)
    · obtain ⟨k₀, hk₀⟩ := hd₀
      have hq : (T 1 - 1) * qIntLaurent c = T c - 1 := by
        rw [qIntLaurent_def]
        simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit c
      have ht2q : T 2 * qIntLaurent c + 1 = tLaurent * qIntLaurent c + T c := by
        calc T 2 * qIntLaurent c + 1
            = (T 2 - (T 1 - 1)) * qIntLaurent c + (T 1 - 1) * qIntLaurent c + 1 := by ring
          _ = tLaurent * qIntLaurent c + T c := by rw [tLaurent_def, hq]; ring
      have ht21 : T 2 * T (c - 1) = (T c * T 1 : ℤ[T;T⁻¹]) := by
        rw [← T_add, ← T_add]; congr 1; omega
      have htc : T c * T m₀ = (T (c + m₀) : ℤ[T;T⁻¹]) := (T_add _ _).symm
      have h1 : T 2 * hjQMatrix (c :: rest) 0 0 + hjQMatrix (c :: rest) 1 0 -
          LaurentPolynomial.C (-s₀) * T (c + m₀) =
          tLaurent * (qIntLaurent c * hjQMatrix rest 0 0) -
            T c * (-hjQMatrix rest 0 0 + T 1 * hjQMatrix rest 1 0 -
              LaurentPolynomial.C s₀ * T m₀) := by
        rw [hjQMatrix_cons, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Fin.isValue, hjQStep_apply, one_mul, zero_mul, add_zero]
        rw [map_neg, ← htc]
        calc T 2 * (qIntLaurent c * hjQMatrix rest 0 0 + -T (c - 1) * hjQMatrix rest 1 0) +
              hjQMatrix rest 0 0 - -(LaurentPolynomial.C s₀) * (T c * T m₀)
            = (T 2 * qIntLaurent c + 1) * hjQMatrix rest 0 0 -
                (T 2 * T (c - 1)) * hjQMatrix rest 1 0 +
                T c * (LaurentPolynomial.C s₀ * T m₀) := by ring
          _ = (tLaurent * qIntLaurent c + T c) * hjQMatrix rest 0 0 -
                (T c * T 1) * hjQMatrix rest 1 0 + T c * (LaurentPolynomial.C s₀ * T m₀) := by
              rw [ht2q, ht21]
          _ = tLaurent * (qIntLaurent c * hjQMatrix rest 0 0) -
                T c * (-hjQMatrix rest 0 0 + T 1 * hjQMatrix rest 1 0 -
                  LaurentPolynomial.C s₀ * T m₀) := by ring
      rw [h1]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ⟨k₀, hk₀⟩ _)

private lemma isCoprime_poly_of_laurent_mod_t {P Q : ℤ[X]} (hQ : P.coeff 0 = 1 ∨ P.coeff 0 = -1)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {m : ℤ}
    (ht : tLaurent ∣ (Polynomial.toLaurent P - LaurentPolynomial.C s * T m))
    (hd : ∃ a : ℕ, ∃ A B : ℤ[X], A * P + B * Q = X ^ a * tPoly) :
    IsCoprime P Q := by
  have hXcop : IsCoprime P X := by
    have hP0 : Polynomial.C (P.coeff 0) + X * P.divX = P := by
      simpa [add_comm] using Polynomial.X_mul_divX_add P
    rcases hQ with h1 | h1
    · refine ⟨1, -P.divX, ?_⟩
      calc 1 * P + -P.divX * X = (Polynomial.C (P.coeff 0) + X * P.divX) - P.divX * X := by
            rw [one_mul, hP0]; ring
        _ = 1 := by rw [h1, map_one]; ring
    · refine ⟨-1, P.divX, ?_⟩
      calc -1 * P + P.divX * X = -(Polynomial.C (P.coeff 0) + X * P.divX) + P.divX * X := by
            rw [hP0]; ring
        _ = 1 := by rw [h1, map_neg, map_one]; ring
  have ht_cop_laur : IsCoprime (Polynomial.toLaurent P) tLaurent := by
    obtain ⟨k, hk⟩ := ht
    have hinv : LaurentPolynomial.C s * T (-m) * (LaurentPolynomial.C s * T m) =
        (1 : ℤ[T;T⁻¹]) := by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      calc LaurentPolynomial.C s * T (-m) * (LaurentPolynomial.C s * T m)
          = (LaurentPolynomial.C s * LaurentPolynomial.C s) * (T (-m) * T m) := by ring
        _ = LaurentPolynomial.C (s * s) * T (-m + m) := by rw [← map_mul, ← T_add]
        _ = 1 := by rw [hs2, map_one, neg_add_cancel, T_zero, mul_one]
    refine ⟨LaurentPolynomial.C s * T (-m), -(LaurentPolynomial.C s * T (-m) * k), ?_⟩
    linear_combination LaurentPolynomial.C s * T (-m) * hk + hinv
  have hcop_pow : ∀ a : ℕ, IsCoprime P (X ^ a) := fun a ↦ hXcop.pow_right
  have ht_cop : IsCoprime P tPoly := by
    obtain ⟨A, B, hAB⟩ := ht_cop_laur
    obtain ⟨ma, pa, hpa⟩ := A.exists_T_pow
    obtain ⟨mb, pb, hpb⟩ := B.exists_T_pow
    have hpoly : pa * X ^ mb * P + pb * X ^ ma * tPoly = X ^ (ma + mb) := by
      apply Polynomial.toLaurent_injective
      simp only [map_add, map_mul, map_pow, Polynomial.toLaurent_X, toLaurent_tPoly, T_pow,
        mul_one]
      have ha' : Polynomial.toLaurent pa = A * T (ma : ℤ) := by rw [← hpa]
      have hb' : Polynomial.toLaurent pb = B * T (mb : ℤ) := by rw [← hpb]
      have htm : (T (ma : ℤ) : ℤ[T;T⁻¹]) * T (mb : ℤ) = T ((ma + mb : ℕ) : ℤ) := by
        rw [← T_add, Nat.cast_add]
      rw [ha', hb']
      calc A * T (ma : ℤ) * T (mb : ℤ) * Polynomial.toLaurent P +
            B * T (mb : ℤ) * T (ma : ℤ) * tLaurent
          = T (ma : ℤ) * T (mb : ℤ) * (A * Polynomial.toLaurent P + B * tLaurent) := by ring
        _ = T ((ma + mb : ℕ) : ℤ) := by rw [hAB, mul_one, htm]
    obtain ⟨U, V, hUV⟩ := hcop_pow (ma + mb)
    refine ⟨U + V * (pa * X ^ mb), V * (pb * X ^ ma), ?_⟩
    calc (U + V * (pa * X ^ mb)) * P + V * (pb * X ^ ma) * tPoly
        = U * P + V * (pa * X ^ mb * P + pb * X ^ ma * tPoly) := by ring
      _ = 1 := by rw [hpoly, hUV]
  obtain ⟨a, A, B, hAB⟩ := hd
  obtain ⟨R, S, hRS⟩ := (hcop_pow a).mul_right ht_cop
  refine ⟨R + S * A, S * B, ?_⟩
  calc (R + S * A) * P + S * B * Q = R * P + S * (A * P + B * Q) := by ring
    _ = 1 := by rw [hAB, hRS]

private lemma hjQPolyMatrix_col_zero_eval_zero {l : List ℤ} (hl : ∀ c ∈ l, 2 ≤ c) :
    (hjQPolyMatrix l 0 0).eval 0 = 1 ∧ (l ≠ [] → (hjQPolyMatrix l 1 0).eval 0 = 1) := by
  induction l with
  | nil => simp
  | cons a s ih =>
    have ha : 2 ≤ a := hl a List.mem_cons_self
    have hs : ∀ c ∈ s, 2 ≤ c := fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
    have hpa : (QAnalogue.polyQInt ℤ a.toNat).eval 0 = 1 := by
      rw [polyQInt_succ_left (by omega)]; simp
    have hpow0 : (X ^ (a.toNat - 1) : ℤ[X]).eval 0 = 0 := by
      simp [zero_pow (show a.toNat - 1 ≠ 0 by omega)]
    rw [hjQPolyMatrix_cons]
    rcases eq_or_ne s [] with rfl | hsne
    · simp [hjQPolyStep_apply, hpa]
    · obtain ⟨ih0, _⟩ := ih hs
      refine ⟨?_, fun _ ↦ ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hjQPolyStep_apply, hpa, hpow0, ih0]
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hjQPolyStep_apply, ih0]

private lemma hjQFlatPoly_coeff_zero_ne {c₁ : ℤ} {rest : List ℤ} (hrest_ne : rest ≠ [])
    (hrest : ∀ c ∈ rest, 2 ≤ c) :
    (c₁ ≠ 0 → (hjQFlatPoly (c₁ :: rest) 0 0).coeff 0 = 1 ∨
      (hjQFlatPoly (c₁ :: rest) 0 0).coeff 0 = -1) ∧
    (c₁ = 0 → (hjQFlatPoly (c₁ :: rest) 1 0).coeff 0 = 1 ∨
      (hjQFlatPoly (c₁ :: rest) 1 0).coeff 0 = -1) := by
  obtain ⟨hP00, hP10⟩ := hjQPolyMatrix_col_zero_eval_zero hrest
  have hP10' := hP10 hrest_ne
  rw [hjQFlatPoly_cons]
  rcases lt_trichotomy c₁ 0 with hlt | rfl | hgt
  · have h1c : (-c₁).toNat ≠ 0 := by omega
    have h2c : (1 - c₁).toNat ≠ 0 := by omega
    have hnot : ¬ (0 ≤ c₁) := by omega
    refine ⟨fun _ ↦ Or.inl ?_, fun h0 ↦ absurd h0 hlt.ne⟩
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hP00, hP10']
    simp [hjQFlatBasePoly_def, hnot, zero_pow h1c, zero_pow h2c]
  · refine ⟨fun h0 ↦ absurd rfl h0, fun _ ↦ Or.inl ?_⟩
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hP00, hP10']
    simp [hjQFlatBasePoly_def]
  · have h1c : c₁.toNat ≠ 0 := by omega
    refine ⟨fun _ ↦ Or.inr ?_, fun h0 ↦ absurd h0 hgt.ne'⟩
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hP00, hP10']
    simp [hjQFlatBasePoly_def, hgt.le, zero_pow h1c]

private lemma isCoprime_hjQFlatPoly_col_zero {c₁ : ℤ} {rest : List ℤ} (hrest_ne : rest ≠ [])
    (hrest : ∀ c ∈ rest, 2 ≤ c) :
    IsCoprime (hjQFlatPoly (c₁ :: rest) 0 0) (hjQFlatPoly (c₁ :: rest) 1 0) := by
  have h1 : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ le_trans (by norm_num) (hrest c hc)
  obtain ⟨init, ck, hrest_eq⟩ : ∃ init ck, rest = init ++ [ck] :=
    ⟨rest.dropLast, rest.getLast hrest_ne, (List.dropLast_append_getLast hrest_ne).symm⟩
  have hinit1 : ∀ c ∈ init, 1 ≤ c := fun c hc ↦ h1 c (hrest_eq ▸ List.mem_append_left [ck] hc)
  have hck2 : 2 ≤ ck := hrest ck (hrest_eq ▸ by simp)
  have hflat_split : hjQFlatPoly (c₁ :: rest) =
      hjQFlatPoly (c₁ :: init) * hjQPolyStep ck.toNat := by
    rw [hjQFlatPoly_cons, hjQFlatPoly_cons, hrest_eq, hjQPolyMatrix_append,
      hjQPolyMatrix_singleton, Matrix.mul_assoc]
  have h01 : hjQFlatPoly (c₁ :: rest) 0 1 =
      -(X ^ (ck.toNat - 1)) * hjQFlatPoly (c₁ :: init) 0 0 := by
    rw [hflat_split, Matrix.mul_apply, Fin.sum_univ_two]; simp [mul_comm]
  have h11 : hjQFlatPoly (c₁ :: rest) 1 1 =
      -(X ^ (ck.toNat - 1)) * hjQFlatPoly (c₁ :: init) 1 0 := by
    rw [hflat_split, Matrix.mul_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hdet_laur : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest)).det =
      -T (1 - 2 * min 0 c₁ + hjQExpSum (c₁ :: rest)) * tLaurent := by
    have hdm : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest)).det =
        ((hjQFlatPoly (c₁ :: rest)).map Polynomial.toLaurent).det :=
      RingHom.map_det Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest))
    rw [hdm, map_toLaurent_hjQFlatPoly h1, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, det_hjQNqMat, det_hjQMatrix, sq, ← T_add,
      show (1 - min 0 c₁) + (1 - min 0 c₁) = 2 - 2 * min 0 c₁ by omega]
    calc T (2 - 2 * min 0 c₁) * (-T (-1) * tLaurent * T (hjQExpSum (c₁ :: rest)))
        = -(T (2 - 2 * min 0 c₁) * T (-1) * T (hjQExpSum (c₁ :: rest))) * tLaurent := by ring
      _ = -T (1 - 2 * min 0 c₁ + hjQExpSum (c₁ :: rest)) * tLaurent := by
        rw [← T_add, ← T_add]; congr 3; omega
  have hexp_sum : hjQExpSum (c₁ :: rest) = (c₁ - 1) + hjQExpSum init + (ck - 1) := by
    rw [hjQExpSum_cons, hrest_eq, hjQExpSum_append, hjQExpSum_cons, hjQExpSum_nil, add_zero]
    ring
  have hinit_nonneg : 0 ≤ hjQExpSum init := by
    clear hrest_eq hflat_split h01 h11 hdet_laur hexp_sum
    induction init with
    | nil => simp
    | cons a s ih =>
      have ha : 1 ≤ a := hinit1 a List.mem_cons_self
      have hs : 0 ≤ hjQExpSum s := ih (fun x hx ↦ hinit1 x (List.mem_cons_of_mem a hx))
      rw [hjQExpSum_cons]; omega
  set a_exp : ℤ := (c₁ - 2 * min 0 c₁) + hjQExpSum init
  have ha_nonneg : 0 ≤ a_exp := by dsimp [a_exp]; omega
  have hdet_eq : hjQFlatPoly (c₁ :: rest) 0 0 * hjQFlatPoly (c₁ :: init) 1 0 -
      hjQFlatPoly (c₁ :: rest) 1 0 * hjQFlatPoly (c₁ :: init) 0 0 = X ^ a_exp.toNat * tPoly := by
    have hck_nat : ((ck.toNat - 1 : ℕ) : ℤ) = ck - 1 := by omega
    have ha_nat : (a_exp.toNat : ℤ) = a_exp := Int.toNat_of_nonneg ha_nonneg
    apply Polynomial.toLaurent_injective
    have hdet2 : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest)).det =
        -T (ck - 1) * Polynomial.toLaurent
          (hjQFlatPoly (c₁ :: rest) 0 0 * hjQFlatPoly (c₁ :: init) 1 0 -
            hjQFlatPoly (c₁ :: rest) 1 0 * hjQFlatPoly (c₁ :: init) 0 0) := by
      rw [Matrix.det_fin_two, h01, h11]
      simp only [map_sub, map_mul, map_neg, Polynomial.toLaurent_X_pow, hck_nat]
      ring
    rw [hdet_laur, hexp_sum] at hdet2
    have heq_t : (T (1 - 2 * min 0 c₁ + (c₁ - 1 + hjQExpSum init + (ck - 1))) : ℤ[T;T⁻¹]) =
        T (ck - 1) * T a_exp := by rw [← T_add]; congr 1; dsimp [a_exp]; omega
    rw [heq_t] at hdet2
    have hneg_t : -T (ck - 1) * Polynomial.toLaurent
        (hjQFlatPoly (c₁ :: rest) 0 0 * hjQFlatPoly (c₁ :: init) 1 0 -
          hjQFlatPoly (c₁ :: rest) 1 0 * hjQFlatPoly (c₁ :: init) 0 0) =
        -T (ck - 1) * (T a_exp * tLaurent) := by linear_combination -hdet2
    have hcancel := mul_left_cancel₀
      (neg_ne_zero.mpr (LaurentPolynomial.isUnit_T (R := ℤ) (ck - 1)).ne_zero) hneg_t
    simpa [map_mul, map_pow, Polynomial.toLaurent_X, T_pow, ha_nat, toLaurent_tPoly] using hcancel
  obtain ⟨hc0, hcz⟩ := hjQFlatPoly_coeff_zero_ne hrest_ne hrest
  obtain ⟨s₀, s₁, m₀, m₁, hs₀, hs₁, hd₀, hd₁⟩ := r0_r1_mod_tLaurent (c₁ :: rest)
  have hlaur := map_toLaurent_hjQFlatPoly (c₁ := c₁) h1
  have h00_laur : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest) 0 0) =
      T (1 - min 0 c₁) *
        (-hjQMatrix (c₁ :: rest) 0 0 + (1 - T (-1)) * hjQMatrix (c₁ :: rest) 1 0) := by
    have h := congrFun₂ hlaur 0 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, hjQNqMat_apply] using h
  have h10_laur : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest) 1 0) =
      T (1 - min 0 c₁) *
        ((T 1 - 1) * hjQMatrix (c₁ :: rest) 0 0 + hjQMatrix (c₁ :: rest) 1 0) := by
    have h := congrFun₂ hlaur 1 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, hjQNqMat_apply] using h
  by_cases hc10 : c₁ = 0
  · refine (isCoprime_poly_of_laurent_mod_t (hcz hc10) hs₁ (m := (1 - min 0 c₁) + m₁) ?_
      ⟨a_exp.toNat, -hjQFlatPoly (c₁ :: init) 0 0, hjQFlatPoly (c₁ :: init) 1 0,
        by calc (-hjQFlatPoly (c₁ :: init) 0 0) * hjQFlatPoly (c₁ :: rest) 1 0 +
              hjQFlatPoly (c₁ :: init) 1 0 * hjQFlatPoly (c₁ :: rest) 0 0
            = hjQFlatPoly (c₁ :: rest) 0 0 * hjQFlatPoly (c₁ :: init) 1 0 -
                hjQFlatPoly (c₁ :: rest) 1 0 * hjQFlatPoly (c₁ :: init) 0 0 := by ring
          _ = X ^ a_exp.toNat * tPoly := hdet_eq⟩).symm
    obtain ⟨k₁, hk₁⟩ := hd₁
    have hdiv_step : (T 1 - 1) - T 2 = -tLaurent := by rw [tLaurent_def]; ring
    have hmod : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest) 1 0) -
        LaurentPolynomial.C s₁ * T ((1 - min 0 c₁) + m₁) =
        T (1 - min 0 c₁) * (T 2 * hjQMatrix (c₁ :: rest) 0 0 + hjQMatrix (c₁ :: rest) 1 0 -
          LaurentPolynomial.C s₁ * T m₁) +
          T (1 - min 0 c₁) * hjQMatrix (c₁ :: rest) 0 0 * ((T 1 - 1) - T 2) := by
      rw [h10_laur, T_add]; ring
    rw [hmod, hk₁, hdiv_step]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _)
  · refine isCoprime_poly_of_laurent_mod_t (hc0 hc10) hs₀ (m := (1 - min 0 c₁) + m₀) ?_
      ⟨a_exp.toNat, hjQFlatPoly (c₁ :: init) 1 0, -hjQFlatPoly (c₁ :: init) 0 0,
        by calc hjQFlatPoly (c₁ :: init) 1 0 * hjQFlatPoly (c₁ :: rest) 0 0 +
              (-hjQFlatPoly (c₁ :: init) 0 0) * hjQFlatPoly (c₁ :: rest) 1 0
            = hjQFlatPoly (c₁ :: rest) 0 0 * hjQFlatPoly (c₁ :: init) 1 0 -
                hjQFlatPoly (c₁ :: rest) 1 0 * hjQFlatPoly (c₁ :: init) 0 0 := by ring
          _ = X ^ a_exp.toNat * tPoly := hdet_eq⟩
    obtain ⟨k₀, hk₀⟩ := hd₀
    have hdiv_step : (1 - T (-1) : ℤ[T;T⁻¹]) - T 1 = -T (-1) * tLaurent := by
      have ht1 : T (-1) * T 2 = (T 1 : ℤ[T;T⁻¹]) := by rw [← T_add]; norm_num
      have ht2 : T (-1) * T 1 = (1 : ℤ[T;T⁻¹]) := by rw [← T_add]; simp
      rw [tLaurent_def]; linear_combination ht1 - ht2
    have hmod : Polynomial.toLaurent (hjQFlatPoly (c₁ :: rest) 0 0) -
        LaurentPolynomial.C s₀ * T ((1 - min 0 c₁) + m₀) =
        T (1 - min 0 c₁) * (-hjQMatrix (c₁ :: rest) 0 0 + T 1 * hjQMatrix (c₁ :: rest) 1 0 -
          LaurentPolynomial.C s₀ * T m₀) +
          T (1 - min 0 c₁) * hjQMatrix (c₁ :: rest) 1 0 * ((1 - T (-1)) - T 1) := by
      rw [h00_laur, T_add]; ring
    rw [hmod, hk₀, hdiv_step]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dvd_rfl _) _)

private lemma leftQRatVal_hjFraction_eq_div {cs : List ℤ} (hne : cs ≠ [])
    (htail : ∀ c ∈ cs.tail, 2 ≤ c) :
    (hjQFlatPoly cs 0 0).eval 1 = -TauCeti.minusContinuant cs ∧
      (hjQFlatPoly cs 1 0).eval 1 = TauCeti.minusContinuant cs.tail ∧
      0 < TauCeti.minusContinuant cs.tail ∧ hjQFlatPoly cs 1 0 ≠ 0 ∧
      leftQRatVal ((-TauCeti.hjFraction cs : ℚ) : OnePoint ℚ) =
        polyIntToRatFunc (hjQFlatPoly cs 0 0) / polyIntToRatFunc (hjQFlatPoly cs 1 0) := by
  obtain ⟨c₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.tail_cons] at htail ⊢
  have h1 : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ le_trans (by norm_num) (htail c hc)
  have hflat : (hjQFlatPoly (c₁ :: rest)).map Polynomial.toLaurent =
      (T (1 - min 0 c₁) : ℤ[T;T⁻¹]) • (hjQNqMat * hjQMatrix (c₁ :: rest)) :=
    map_toLaurent_hjQFlatPoly h1
  have heval1 := congrArg (Matrix.map · evalOneLaurent) hflat
  have hmap_comp : ((hjQFlatPoly (c₁ :: rest)).map Polynomial.toLaurent).map evalOneLaurent =
      (hjQFlatPoly (c₁ :: rest)).map (Polynomial.eval 1) := by
    ext i j; simp [eval_one_toLaurent]
  have hcl : ((T (1 - min 0 c₁) : ℤ[T;T⁻¹]) •
      (hjQNqMat * hjQMatrix (c₁ :: rest))).map evalOneLaurent =
      hjReflNegMat * TauCeti.hjMatrix (c₁ :: rest) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, evalOneLaurent_T,
      one_mul]
    rw [← map_evalOneLaurent_hjQNqMat, ← map_evalOneLaurent_hjQMatrix, ← Matrix.map_mul,
      Matrix.map_apply]
  rw [hmap_comp, hcl] at heval1
  have hu_eq :
      (hjQFlatPoly (c₁ :: rest) 0 0).eval 1 = -TauCeti.minusContinuant (c₁ :: rest) := by
    have h := congrFun₂ heval1 0 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.hjMatrix_zero_zero,
      TauCeti.hjMatrix_cons_one_zero] using h
  have hv_eq : (hjQFlatPoly (c₁ :: rest) 1 0).eval 1 = TauCeti.minusContinuant rest := by
    have h := congrFun₂ heval1 1 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.hjMatrix_zero_zero,
      TauCeti.hjMatrix_cons_one_zero] using h
  have hv_pos : 0 < TauCeti.minusContinuant rest := TauCeti.minusContinuant_pos htail
  have hV_ne : hjQFlatPoly (c₁ :: rest) 1 0 ≠ 0 := poly_ne_zero_of_eval_one (by omega)
  have hVq_ne : (hjQFlatPoly (c₁ :: rest) 1 0).map (Int.castRingHom ℚ) ≠ 0 :=
    poly_map_ne_zero_of_eval_one (by omega)
  have hV_alg : polyIntToRatFunc (hjQFlatPoly (c₁ :: rest) 1 0) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hVq_ne
  refine ⟨hu_eq, hv_eq, hv_pos, hV_ne, ?_⟩
  have hperm := pgl2qPerm_rightQRat_of_det_eq_neg_one
    (M := ModularGroup.pglN * hjPGL (c₁ :: rest)) (by simp) ∞
  have hcl_smul : ModularGroup.pgl2zToPGL2 ℚ (ModularGroup.pglN * hjPGL (c₁ :: rest)) •
      (∞ : OnePoint ℚ) = ((-TauCeti.hjFraction (c₁ :: rest) : ℚ) : OnePoint ℚ) := by
    rw [map_mul, mul_smul, hjPGL_smul_infty _ ((isNegCF_cons_iff).mpr htail),
      ModularGroup.pgl2zToPGL2_pglN_smul_coe]
  rw [rightQRat_infty, hcl_smul, ← coe_leftQRatVal, pgl2qPerm_smul,
    ← mk_matNq_mul_hjQMatrixGL, pglLambdaToRatFunc_mk, pglMk_smul, smul_infty_eq_ite] at hperm
  have hmat : hjQNqMat * hjQMatrix (c₁ :: rest) =
      (T (min 0 c₁ - 1) : ℤ[T;T⁻¹]) • (hjQFlatPoly (c₁ :: rest)).map Polynomial.toLaurent := by
    rw [hflat, smul_smul, ← T_add, show min 0 c₁ - 1 + (1 - min 0 c₁) = 0 by omega,
      T_zero, one_smul]
  have hcol0_entry : ∀ i : Fin 2,
      ((Matrix.GeneralLinearGroup.map toRatFunc (matNq * hjQMatrixGL (c₁ :: rest)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) i 0) =
      (RatFunc.X : RatFunc ℚ) ^ (min 0 c₁ - 1) *
        polyIntToRatFunc (hjQFlatPoly (c₁ :: rest) i 0) := fun i ↦ by
    have hi := congrFun₂ hmat i 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hi
    rw [Matrix.GeneralLinearGroup.map_apply, ← map_laurentToLambda_hjQNqMat_mul_hjQMatrix,
      Matrix.map_apply, hi]
    simp only [map_mul, toRatFunc_laurentToLambda, laurentToRatFunc_T,
      ← polyIntToRatFunc_eq_laurentToRatFunc]
  have hXpow_ne : (RatFunc.X : RatFunc ℚ) ^ (min 0 c₁ - 1) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  rw [hcol0_entry 0, hcol0_entry 1, ite_eq_right (mul_ne_zero hXpow_ne hV_alg),
    mul_div_mul_left _ _ hXpow_ne, OnePoint.coe_eq_coe] at hperm
  exact hperm.symm

private lemma hjQPolyMatrix_sub_X_mul_col_zero {cs : List ℤ} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, 2 ≤ c) :
    PolyNonneg (hjQPolyMatrix cs 0 0 - X * hjQPolyMatrix cs 1 0) := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    have hc2 : 2 ≤ c := hcs c List.mem_cons_self
    have hrest2 : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)
    have hq2 : QAnalogue.polyQInt ℤ c.toNat - X =
        1 + X ^ 2 * QAnalogue.polyQInt ℤ (c.toNat - 2) := by
      have hs1 := polyQInt_succ_left (n := c.toNat) (by omega)
      have hs2 := polyQInt_succ_left (n := c.toNat - 1) (by omega)
      rw [show c.toNat - 1 - 1 = c.toNat - 2 by omega] at hs2
      rw [hs1, hs2]; ring
    rw [hjQPolyMatrix_cons]
    rcases eq_or_ne rest [] with rfl | hrne
    · simp only [hjQPolyMatrix_nil, hjQPolyStep_apply, mul_one]
      rw [hq2]
      exact polyNonneg_add polyNonneg_one
        (polyNonneg_mul (polyNonneg_X_pow 2) (polyNonneg_polyQInt _))
    · have h00_step : (hjQPolyStep c.toNat * hjQPolyMatrix rest) 0 0 =
          QAnalogue.polyQInt ℤ c.toNat * hjQPolyMatrix rest 0 0 -
            X ^ (c.toNat - 1) * hjQPolyMatrix rest 1 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hjQPolyStep_apply]; ring
      have h10_step : (hjQPolyStep c.toNat * hjQPolyMatrix rest) 1 0 =
          hjQPolyMatrix rest 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hjQPolyStep_apply]
      rw [h00_step, h10_step]
      have hA := (hjQ_det_one_trace_positivity_aux hrne hrest2).1
      have hAC := (hjQ_det_one_trace_positivity_aux hrne hrest2).2.2.2.2
      by_cases hc2_eq : c = 2
      · subst hc2_eq
        have heq : QAnalogue.polyQInt ℤ (2 : ℤ).toNat * hjQPolyMatrix rest 0 0 -
            X ^ ((2 : ℤ).toNat - 1) * hjQPolyMatrix rest 1 0 - X * hjQPolyMatrix rest 0 0 =
            hjQPolyMatrix rest 0 0 - X * hjQPolyMatrix rest 1 0 := by
          have hq : QAnalogue.polyQInt ℤ 2 - X = 1 := by simpa using hq2
          calc QAnalogue.polyQInt ℤ 2 * hjQPolyMatrix rest 0 0 -
                X ^ 1 * hjQPolyMatrix rest 1 0 - X * hjQPolyMatrix rest 0 0
              = (QAnalogue.polyQInt ℤ 2 - X) * hjQPolyMatrix rest 0 0 -
                  X * hjQPolyMatrix rest 1 0 := by ring
            _ = _ := by rw [hq, one_mul]
        rw [heq]; exact ih hrne hrest2
      · have hc3 : 3 ≤ c := by omega
        have hs3 := QAnalogue.polyQInt_succ ℤ (c.toNat - 3)
        rw [show c.toNat - 3 + 1 = c.toNat - 2 by omega] at hs3
        have hq : QAnalogue.polyQInt ℤ c.toNat - X =
            1 + X ^ 2 * QAnalogue.polyQInt ℤ (c.toNat - 3) + X ^ (c.toNat - 1) := by
          rw [hq2, hs3]
          have hp : X ^ 2 * X ^ (c.toNat - 3) = (X ^ (c.toNat - 1) : ℤ[X]) := by
            rw [← pow_add, show 2 + (c.toNat - 3) = c.toNat - 1 by omega]
          linear_combination hp
        have heq : QAnalogue.polyQInt ℤ c.toNat * hjQPolyMatrix rest 0 0 -
            X ^ (c.toNat - 1) * hjQPolyMatrix rest 1 0 - X * hjQPolyMatrix rest 0 0 =
            (1 + X ^ 2 * QAnalogue.polyQInt ℤ (c.toNat - 3)) * hjQPolyMatrix rest 0 0 +
              X ^ (c.toNat - 1) * (hjQPolyMatrix rest 0 0 - hjQPolyMatrix rest 1 0) := by
          calc QAnalogue.polyQInt ℤ c.toNat * hjQPolyMatrix rest 0 0 -
                X ^ (c.toNat - 1) * hjQPolyMatrix rest 1 0 - X * hjQPolyMatrix rest 0 0
              = (QAnalogue.polyQInt ℤ c.toNat - X) * hjQPolyMatrix rest 0 0 -
                  X ^ (c.toNat - 1) * hjQPolyMatrix rest 1 0 := by ring
            _ = _ := by rw [hq]; ring
        rw [heq]
        exact polyNonneg_add
          (polyNonneg_mul (polyNonneg_add polyNonneg_one
            (polyNonneg_mul (polyNonneg_X_pow 2) (polyNonneg_polyQInt _))) hA)
          (polyNonneg_mul (polyNonneg_X_pow _) hAC)

private lemma hjQPolyMatrix_col_one_nonneg {cs : List ℤ} (hcs : ∀ c ∈ cs, 2 ≤ c) :
    PolyNonneg (hjQPolyMatrix cs 1 0) := by
  rcases cs with _ | ⟨a, s⟩
  · simp [polyNonneg_zero]
  · rw [hjQPolyMatrix_cons]
    have h10 : (hjQPolyStep a.toNat * hjQPolyMatrix s) 1 0 = hjQPolyMatrix s 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp
    rw [h10]
    rcases eq_or_ne s [] with rfl | hsne
    · simp [polyNonneg_one]
    · exact (hjQ_det_one_trace_positivity_aux hsne
        (fun x hx ↦ hcs x (List.mem_cons_of_mem a hx))).1

/-- Coefficient-sign bounds for `hjQFlatPoly (c₁ :: rest)` when `1 ≤ c₁`, `rest ≠ []`, and all
entries of `rest` are at least `2`: `-U♭` and `V♭` have nonnegative coefficients and
`(-U♭).coeff 0 = 1`. -/
theorem hjQFlatPoly_sign_of_one_le {c₁ : ℤ} (hc₁ : 1 ≤ c₁) {rest : List ℤ}
    (hrest_ne : rest ≠ []) (hrest : ∀ c ∈ rest, 2 ≤ c) :
    PolyNonneg (-hjQFlatPoly (c₁ :: rest) 0 0) ∧
      PolyNonneg (hjQFlatPoly (c₁ :: rest) 1 0) ∧
      (-hjQFlatPoly (c₁ :: rest) 0 0).coeff 0 = 1 := by
  have hA := (hjQ_det_one_trace_positivity_aux hrest_ne hrest).1
  have hAC := (hjQ_det_one_trace_positivity_aux hrest_ne hrest).2.2.2.2
  have hC := hjQPolyMatrix_col_one_nonneg hrest
  have hAqC := hjQPolyMatrix_sub_X_mul_col_zero hrest_ne hrest
  have hXnn : PolyNonneg X := polyNonneg_X
  have hc0_nonneg : 0 ≤ c₁ := by omega
  have h00_le : hjQFlatPoly (c₁ :: rest) 0 0 =
      -(X * QAnalogue.polyQInt ℤ c₁.toNat - X + 1) * hjQPolyMatrix rest 0 0 +
        X ^ c₁.toNat * hjQPolyMatrix rest 1 0 := by
    rw [hjQFlatPoly_cons, Matrix.mul_apply, Fin.sum_univ_two, hjQFlatBasePoly_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hc0_nonneg h]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have h10_le : hjQFlatPoly (c₁ :: rest) 1 0 =
      X ^ c₁.toNat * (X * (hjQPolyMatrix rest 0 0 - hjQPolyMatrix rest 1 0) +
        hjQPolyMatrix rest 1 0) := by
    rw [hjQFlatPoly_cons, Matrix.mul_apply, Fin.sum_univ_two, hjQFlatBasePoly_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hc0_nonneg h]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero]
    ring
  have hnegU : PolyNonneg (-hjQFlatPoly (c₁ :: rest) 0 0) := by
    rw [h00_le]
    by_cases hc1_eq : c₁ = 1
    · subst hc1_eq
      simp only [show (1 : ℤ).toNat = 1 by norm_num, pow_one, QAnalogue.polyQInt_one]
      have heq : -(-(X * 1 - X + 1) * hjQPolyMatrix rest 0 0 +
          X * hjQPolyMatrix rest 1 0) =
          hjQPolyMatrix rest 0 0 - X * hjQPolyMatrix rest 1 0 := by ring
      rw [heq]; exact hAqC
    · have hc2 : 2 ≤ c₁ := by omega
      have hs2 := QAnalogue.polyQInt_succ ℤ (c₁.toNat - 2)
      rw [show c₁.toNat - 2 + 1 = c₁.toNat - 1 by omega] at hs2
      have hq_eq : X * QAnalogue.polyQInt ℤ c₁.toNat - X + 1 =
          1 + X ^ 2 * QAnalogue.polyQInt ℤ (c₁.toNat - 2) + X ^ c₁.toNat := by
        rw [polyQInt_succ_left (by omega)]
        calc X * (1 + X * QAnalogue.polyQInt ℤ (c₁.toNat - 1)) - X + 1
            = 1 + X ^ 2 * QAnalogue.polyQInt ℤ (c₁.toNat - 1) := by ring
          _ = 1 + X ^ 2 * (QAnalogue.polyQInt ℤ (c₁.toNat - 2) + X ^ (c₁.toNat - 2)) := by
              rw [hs2]
          _ = 1 + X ^ 2 * QAnalogue.polyQInt ℤ (c₁.toNat - 2) + X ^ c₁.toNat := by
              have hp : X ^ 2 * X ^ (c₁.toNat - 2) = (X ^ c₁.toNat : ℤ[X]) := by
                rw [← pow_add, show 2 + (c₁.toNat - 2) = c₁.toNat by omega]
              linear_combination hp
      have heq : -(-(X * QAnalogue.polyQInt ℤ c₁.toNat - X + 1) * hjQPolyMatrix rest 0 0 +
          X ^ c₁.toNat * hjQPolyMatrix rest 1 0) =
          (1 + X ^ 2 * QAnalogue.polyQInt ℤ (c₁.toNat - 2)) * hjQPolyMatrix rest 0 0 +
            X ^ c₁.toNat * (hjQPolyMatrix rest 0 0 - hjQPolyMatrix rest 1 0) := by
        rw [hq_eq]; ring
      rw [heq]
      exact polyNonneg_add
        (polyNonneg_mul (polyNonneg_add polyNonneg_one
          (polyNonneg_mul (polyNonneg_X_pow 2) (polyNonneg_polyQInt _))) hA)
        (polyNonneg_mul (polyNonneg_X_pow _) hAC)
  have hV_nn : PolyNonneg (hjQFlatPoly (c₁ :: rest) 1 0) := by
    rw [h10_le]
    exact polyNonneg_mul (polyNonneg_X_pow _) (polyNonneg_add (polyNonneg_mul hXnn hAC) hC)
  have hc0 : (-hjQFlatPoly (c₁ :: rest) 0 0).coeff 0 = 1 := by
    obtain ⟨hP00, hP10⟩ := hjQPolyMatrix_col_zero_eval_zero hrest
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_neg, h00_le]
    have hq0 : (QAnalogue.polyQInt ℤ c₁.toNat).eval 0 = 1 := by
      rw [polyQInt_succ_left (by omega)]; simp
    simp [hP00, hP10 hrest_ne, zero_pow (show c₁.toNat ≠ 0 by omega)]
  exact ⟨hnegU, hV_nn, hc0⟩

/-! ### 3. Left $q$-Rational Matrix Formula (`\ref{shape_matrix}`) and Trace Sign -/

/-- Left $q$-rational matrix formula (`\ref{shape_matrix}`, Section 2.3): for `cs = c₁ :: rest`
with `rest ≠ []` (`rest = init ++ [ck]`) and all entries of `rest` at least `2`,
`N_q M_q(cs) = q^{min(0, c₁) - 1} [[U♭, -q^{ck - 1} Up♭], [V♭, -q^{ck - 1} Vp♭]]`,
where `(U♭, V♭)` are coprime in `ℤ[X]` representing `[-u/v]^♭` and `(Up♭, Vp♭)` represent
`[-u'/v']^♭` in `ℚ(q)` with `U♭(1) = -u`, `V♭(1) = v`, `Up♭(1) = -u'`, `Vp♭(1) = v'`. -/
theorem hjQ_shape_matrix {c₁ : ℤ} {rest : List ℤ} (hrest_ne : rest ≠ [])
    (hrest2 : ∀ c ∈ rest, 2 ≤ c) :
    let cs := c₁ :: rest
    let ck := rest.getLast hrest_ne
    let Uf := hjQFlatPoly cs 0 0
    let Vf := hjQFlatPoly cs 1 0
    let Upf := hjQFlatPoly cs.dropLast 0 0
    let Vpf := hjQFlatPoly cs.dropLast 1 0
    let u := TauCeti.minusContinuant cs
    let v := TauCeti.minusContinuant rest
    let u' := TauCeti.minusContinuant cs.dropLast
    let v' := TauCeti.minusContinuant cs.dropLast.tail
    hjQNqMat * hjQMatrix cs =
        (T (min 0 c₁ - 1) : ℤ[T;T⁻¹]) •
          !![Polynomial.toLaurent Uf, -T (ck - 1) * Polynomial.toLaurent Upf;
            Polynomial.toLaurent Vf, -T (ck - 1) * Polynomial.toLaurent Vpf] ∧
      Vf ≠ 0 ∧ Vpf ≠ 0 ∧ IsCoprime Uf Vf ∧
      Uf.eval 1 = -u ∧ Vf.eval 1 = v ∧ Upf.eval 1 = -u' ∧ Vpf.eval 1 = v' ∧
      leftQRatVal ((-u / v : ℚ) : OnePoint ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) (Uf.map (Int.castRingHom ℚ)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Vf.map (Int.castRingHom ℚ)) ∧
      leftQRatVal ((-u' / v' : ℚ) : OnePoint ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) (Upf.map (Int.castRingHom ℚ)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Vpf.map (Int.castRingHom ℚ)) ∧
      (1 ≤ c₁ → PolyNonneg (-Uf) ∧ PolyNonneg Vf ∧ PolyNonneg Vpf ∧
        (-Uf).coeff 0 = 1 ∧ PolyNonneg (-Uf + X ^ (ck.toNat - 1) * Vpf)) := by
  intro cs ck Uf Vf Upf Vpf u v u' v'
  have h1 : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ le_trans (by norm_num) (hrest2 c hc)
  have hdrop_eq : cs.dropLast = c₁ :: rest.dropLast := List.dropLast_cons_of_ne_nil hrest_ne
  have hrest_drop2 : ∀ c ∈ rest.dropLast, 2 ≤ c :=
    fun c hc ↦ hrest2 c (List.mem_of_mem_dropLast hc)
  have hrest_split : rest.dropLast ++ [ck] = rest := List.dropLast_append_getLast hrest_ne
  have hck2 : 2 ≤ ck := hrest2 ck (List.getLast_mem hrest_ne)
  have hflat_split : hjQFlatPoly cs = hjQFlatPoly cs.dropLast * hjQPolyStep ck.toNat := by
    rw [hdrop_eq, hjQFlatPoly_cons, hjQFlatPoly_cons]
    nth_rw 1 [← hrest_split]
    rw [hjQPolyMatrix_append, hjQPolyMatrix_singleton, Matrix.mul_assoc]
  have h01 : hjQFlatPoly cs 0 1 = -(X ^ (ck.toNat - 1)) * Upf := by
    rw [hflat_split, Matrix.mul_apply, Fin.sum_univ_two]; simp [Upf, mul_comm]
  have h11 : hjQFlatPoly cs 1 1 = -(X ^ (ck.toNat - 1)) * Vpf := by
    rw [hflat_split, Matrix.mul_apply, Fin.sum_univ_two]; simp [Vpf, mul_comm]
  have hmat : hjQNqMat * hjQMatrix cs =
      (T (min 0 c₁ - 1) : ℤ[T;T⁻¹]) •
        !![Polynomial.toLaurent Uf, -T (ck - 1) * Polynomial.toLaurent Upf;
          Polynomial.toLaurent Vf, -T (ck - 1) * Polynomial.toLaurent Vpf] := by
    have hflat := map_toLaurent_hjQFlatPoly (c₁ := c₁) h1
    have hck_nat : ((ck.toNat - 1 : ℕ) : ℤ) = ck - 1 := by omega
    have hpoly_mat : (hjQFlatPoly cs).map Polynomial.toLaurent =
        !![Polynomial.toLaurent Uf, -T (ck - 1) * Polynomial.toLaurent Upf;
          Polynomial.toLaurent Vf, -T (ck - 1) * Polynomial.toLaurent Vpf] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Uf, Vf, h01, h11, Polynomial.toLaurent_X_pow, hck_nat]
    rw [← hpoly_mat, hflat, smul_smul, ← T_add,
      show min 0 c₁ - 1 + (1 - min 0 c₁) = 0 by omega, T_zero, one_smul]
  obtain ⟨hu_ev, hv_ev, _, hV_ne, hfrac_uv⟩ := leftQRatVal_hjFraction_eq_div
    (cs := cs) (List.cons_ne_nil c₁ rest) (by simpa [cs] using hrest2)
  have hdrop_ne : cs.dropLast ≠ [] := by rw [hdrop_eq]; exact List.cons_ne_nil _ _
  have hdrop_tail : ∀ c ∈ cs.dropLast.tail, 2 ≤ c := by
    rw [hdrop_eq, List.tail_cons]; exact hrest_drop2
  obtain ⟨hu'_ev, hv'_ev, _, hV'_ne, hfrac_uv'⟩ :=
    leftQRatVal_hjFraction_eq_div (cs := cs.dropLast) hdrop_ne hdrop_tail
  obtain ⟨_, _, _, _, _, hcl_frac, hcl_frac'⟩ := hjReflNegMat_mul_hjMatrix hrest_ne hrest2
  have hcop_UV : IsCoprime Uf Vf := isCoprime_hjQFlatPoly_col_zero hrest_ne hrest2
  have hu_q : ((-u / v : ℚ) : OnePoint ℚ) =
      ((-TauCeti.hjFraction cs : ℚ) : OnePoint ℚ) := by
    congr 1; rw [← hcl_frac]; ring
  have hu'_q : ((-u' / v' : ℚ) : OnePoint ℚ) =
      ((-TauCeti.hjFraction cs.dropLast : ℚ) : OnePoint ℚ) := by
    congr 1; rw [← hcl_frac']; ring
  refine ⟨hmat, hV_ne, hV'_ne, hcop_UV, hu_ev, hv_ev, hu'_ev, hv'_ev,
    hu_q ▸ hfrac_uv, hu'_q ▸ hfrac_uv', fun hc₁ ↦ ?_⟩
  obtain ⟨hnegU, hVnn, hc0⟩ := hjQFlatPoly_sign_of_one_le hc₁ hrest_ne hrest2
  have hV'nn : PolyNonneg Vpf := by
    dsimp only [Vpf]
    rw [hdrop_eq]
    rcases eq_or_ne rest.dropLast [] with hr0 | hrne
    · rw [hr0, hjQFlatPoly_cons, hjQPolyMatrix_nil, Matrix.mul_one, hjQFlatBasePoly_def]
      simp [show 0 ≤ c₁ by omega, polyNonneg_X_pow]
    · exact (hjQFlatPoly_sign_of_one_le hc₁ hrne hrest_drop2).2.1
  exact ⟨hnegU, hVnn, hV'nn, hc0,
    polyNonneg_add hnegU (polyNonneg_mul (polyNonneg_X_pow _) hV'nn)⟩

/-- Trace factorization and sign-definiteness for `N_q M_q(c₁ :: rest)` when `1 ≤ c₁`, `rest ≠ []`,
and all entries of `rest` are at least `2`: `(hjQNqMat * hjQMatrix (c₁ :: rest)).trace` equals
`-T (-1) * toLaurent P` where `P := -U♭ + X ^ (ck.toNat - 1) * V'♭` has nonnegative integer
coefficients, constant term `1`, and `P.eval 1 = u + v' ≥ 2`. -/
theorem hjQ_shape_matrix_trace_nonpos {c₁ : ℤ} (hc₁ : 1 ≤ c₁) {rest : List ℤ}
    (hrest_ne : rest ≠ []) (hrest2 : ∀ c ∈ rest, 2 ≤ c) :
    let cs := c₁ :: rest
    let ck := rest.getLast hrest_ne
    let Uf := hjQFlatPoly cs 0 0
    let Vpf := hjQFlatPoly cs.dropLast 1 0
    let P : ℤ[X] := -Uf + X ^ (ck.toNat - 1) * Vpf
    (hjQNqMat * hjQMatrix cs).trace =
        -T (min 0 c₁ - 1) * Polynomial.toLaurent P ∧
      min 0 c₁ - 1 = -1 ∧
      PolyNonneg P ∧
      P.coeff 0 = 1 ∧
      P.eval 1 = TauCeti.minusContinuant cs + TauCeti.minusContinuant cs.dropLast.tail ∧
      2 ≤ P.eval 1 ∧
      P ≠ 0 := by
  intro cs ck Uf Vpf P
  obtain ⟨hmat, _, _, _, hu_ev, _, _, hv'_ev, _, _, hsign⟩ :=
    hjQ_shape_matrix (c₁ := c₁) hrest_ne hrest2
  obtain ⟨_, _, _, hc0, hPnn⟩ := hsign hc₁
  have hck2 : 2 ≤ ck := hrest2 ck (List.getLast_mem hrest_ne)
  have hck_nat : ((ck.toNat - 1 : ℕ) : ℤ) = ck - 1 := by omega
  have hck_pos : ck.toNat - 1 ≠ 0 := by omega
  have hmin : min 0 c₁ - 1 = -1 := by omega
  have htr : (hjQNqMat * hjQMatrix cs).trace =
      -T (min 0 c₁ - 1) * Polynomial.toLaurent P := by
    rw [hmat, Matrix.trace_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hP_laur : Polynomial.toLaurent P =
        -Polynomial.toLaurent Uf + T (ck - 1) * Polynomial.toLaurent Vpf := by
      simp [P, map_add, map_neg, map_mul, Polynomial.toLaurent_X_pow, hck_nat]
    rw [hP_laur]
    ring
  have hcoeff0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (-Uf + X ^ (ck.toNat - 1) * Vpf).eval 0 = 1
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow hck_pos, zero_mul, add_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    exact hc0
  have heval1 : P.eval 1 =
      TauCeti.minusContinuant cs + TauCeti.minusContinuant cs.dropLast.tail := by
    change (-hjQFlatPoly cs 0 0 + X ^ (ck.toNat - 1) * hjQFlatPoly cs.dropLast 1 0).eval 1 = _
    rw [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, one_mul, hu_ev, hv'_ev]
    ring
  have hu_ge1 : 1 ≤ TauCeti.minusContinuant cs := by
    obtain ⟨b, s, rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
    have hlt := TauCeti.minusContinuant_lt_cons (hrest2 b List.mem_cons_self)
      (fun x hx ↦ hrest2 x (List.mem_cons_of_mem b hx))
    have hpos : 1 ≤ TauCeti.minusContinuant (b :: s) := TauCeti.one_le_minusContinuant hrest2
    change 1 ≤ TauCeti.minusContinuant (c₁ :: b :: s)
    rw [TauCeti.minusContinuant_cons_cons]
    nlinarith
  have hv'_ge1 : 1 ≤ TauCeti.minusContinuant cs.dropLast.tail := by
    dsimp only [cs]
    rw [List.dropLast_cons_of_ne_nil hrest_ne, List.tail_cons]
    exact TauCeti.one_le_minusContinuant (fun x hx ↦ hrest2 x (List.mem_of_mem_dropLast hx))
  have hge2 : 2 ≤ P.eval 1 := by omega
  have hne0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.eval_zero] at hge2; omega
  exact ⟨htr, hmin, hPnn, hcoeff0, heval1, hge2, hne0⟩

private noncomputable def laurentRqMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![T 1, 1; 0, 1]
private noncomputable def laurentSqMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![0, -T (-1); 1, 0]
private noncomputable def laurentLqMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![T 1, 0; T 1, 1]
private noncomputable def laurentJqMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T 1 - 1, 1; T 1, 1 - T 1]
private noncomputable def laurentPMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![1, 0; 1 - T 1, 1]
private noncomputable def laurentPInvMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![1, 0; T 1 - 1, 1]
private noncomputable def hjQPolyR' : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1, 1; 0, X]
private noncomputable def hjQPolyL' : Matrix (Fin 2) (Fin 2) ℤ[X] := !![X, 0; tPoly, 1]

private lemma laurentP_mul_PInv : laurentPMat * laurentPInvMat = 1 := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
    simp [laurentPMat, laurentPInvMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma laurentPInv_mul_P : laurentPInvMat * laurentPMat = 1 := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
    simp [laurentPInvMat, laurentPMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma laurentPInv_mul_Jq_mul_P :
    laurentPInvMat * laurentJqMat * laurentPMat = !![0, 1; tLaurent, 0] := by
  have h2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      laurentPInvMat, laurentJqMat, laurentPMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, tLaurent_def]
  · ring
  · ring
  · linear_combination h2
  · ring

private lemma laurentPInv_mul_step_mul_P (b : Bool) :
    laurentPInvMat * (if b = true then laurentRqMat else laurentLqMat) * laurentPMat =
      (if b = true then hjQPolyR' else hjQPolyL').map Polynomial.toLaurent := by
  have h2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  cases b <;> refine Matrix.ext fun i j ↦ ?_ <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
      Matrix.mul_apply, Fin.sum_univ_two, laurentPInvMat, laurentLqMat, laurentRqMat, laurentPMat,
      hjQPolyL', hjQPolyR', Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, toLaurent_tPoly, tLaurent_def,
      Polynomial.toLaurent_X, map_one, map_zero]
  · ring
  · ring
  · linear_combination h2
  · ring
  · ring
  · ring
  · ring
  · ring

private lemma laurentJq_eq_smul_nq_s :
    laurentJqMat = (T 1 : ℤ[T;T⁻¹]) • (hjQNqMat * laurentSqMat) := by
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentJqMat, laurentSqMat,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination h1m1
  · linear_combination -h1m1
  · ring
  · rw [show (T 1 : ℤ[T;T⁻¹]) * ((T 1 - 1) * -T (-1) + 1 * 0) =
      -(T 1 - 1) * (T 1 * T (-1)) by ring, h1m1]; ring

private lemma laurentRq_mul_hjQStep (c : ℤ) :
    laurentRqMat * hjQStep c = hjQStep (c + 1) := by
  have hq : qIntLaurent (c + 1) = 1 + T 1 * qIntLaurent c := by
    have h := qIntZ_succ' qLaurentUnit c
    rw [val_qLaurentUnit, ← qIntLaurent_def, ← qIntLaurent_def] at h
    exact h
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (c - 1) = T c := by rw [← T_add]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [laurentRqMat, hjQStep_apply, Matrix.mul_apply, Fin.sum_univ_two, hq, hT, add_comm]

private lemma laurentRq_mul_laurentSq : laurentRqMat * laurentSqMat = hjQStep 1 := by
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [laurentRqMat, laurentSqMat, hjQStep_apply, qIntLaurent_def, Matrix.mul_apply,
      Fin.sum_univ_two, h1m1]

private lemma hjQStep_one_mul_laurentRq : hjQStep 1 * laurentRqMat = laurentLqMat := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [hjQStep_apply, qIntLaurent_def, laurentRqMat, laurentLqMat, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma hjQStep_eq_rq_pow_mul_sq {c : ℤ} (hc : 1 ≤ c) :
    hjQStep c = laurentRqMat ^ c.toNat * laurentSqMat := by
  have hnat : ∀ n : ℕ, laurentRqMat ^ (n + 1) * laurentSqMat = hjQStep (n + 1 : ℤ) := fun n ↦ by
    induction n with
    | zero => simpa using laurentRq_mul_laurentSq
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, laurentRq_mul_hjQStep, Nat.cast_succ, add_assoc]
  have hc1 : c.toNat = (c.toNat - 1) + 1 := by omega
  have hcast : ((c.toNat - 1 : ℕ) : ℤ) + 1 = c := by omega
  rw [hc1, hnat, hcast]

private lemma hjQMatrix_eq_word_mul_sq {c₁ : ℤ} (hc₁ : 1 ≤ c₁) {rest : List ℤ}
    (hrest : ∀ c ∈ rest, 2 ≤ c) :
    ∃ w : List Bool, w ≠ [] ∧
      hjQMatrix (c₁ :: rest) =
        (w.map fun b ↦ if b = true then laurentRqMat else laurentLqMat).prod * laurentSqMat := by
  induction rest generalizing c₁ with
  | nil =>
    refine ⟨List.replicate c₁.toNat true, ?_, ?_⟩
    · simp [List.replicate_eq_nil_iff]; omega
    · simp [hjQMatrix_singleton, hjQStep_eq_rq_pow_mul_sq hc₁]
  | cons c₂ s ih =>
    have hc₂ : 2 ≤ c₂ := hrest c₂ List.mem_cons_self
    have hs : ∀ c ∈ s, 2 ≤ c := fun c hc ↦ hrest c (List.mem_cons_of_mem c₂ hc)
    obtain ⟨w, hwne, hw⟩ := ih (c₁ := c₂ - 1) (by omega) hs
    have hc2_eq : hjQStep c₂ = laurentRqMat * hjQStep (c₂ - 1) := by
      rw [laurentRq_mul_hjQStep, sub_add_cancel]
    have hstep1 : hjQStep c₁ * hjQStep c₂ =
        laurentRqMat ^ (c₁.toNat - 1) * laurentLqMat * hjQStep (c₂ - 1) := by
      set k := c₁.toNat - 1
      have hc1_eq : hjQStep c₁ = laurentRqMat ^ k * hjQStep 1 := by
        have hk : c₁.toNat = k + 1 := by omega
        rw [hjQStep_eq_rq_pow_mul_sq hc₁, hk, pow_succ, mul_assoc, laurentRq_mul_laurentSq]
      rw [hc1_eq, hc2_eq, mul_assoc, ← mul_assoc (hjQStep 1), hjQStep_one_mul_laurentRq,
        ← mul_assoc]
    refine ⟨List.replicate (c₁.toNat - 1) true ++ [false] ++ w, by simp, ?_⟩
    rw [hjQMatrix_cons, hjQMatrix_cons, ← Matrix.mul_assoc, hstep1, Matrix.mul_assoc,
      ← hjQMatrix_cons, hw, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp [Matrix.mul_assoc]

private lemma polyNonneg_eval_one_nonneg {P : ℤ[X]} (hP : PolyNonneg P) : 0 ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using (polyNonneg_def P).mp hP i

private lemma hjQPoly_RL_positivity (w : List Bool) :
    let Y := (w.map fun b ↦ if b = true then hjQPolyR' else hjQPolyL').prod
    ∃ z₁₀ : ℤ[X],
      Y 1 0 = tPoly * z₁₀ ∧
        PolyNonneg (Y 0 0) ∧ PolyNonneg (Y 0 1) ∧ PolyNonneg z₁₀ ∧ PolyNonneg (Y 1 1) ∧
        PolyNonneg (X * Y 0 0 + tPoly * Y 0 1) ∧
        PolyNonneg (tPoly * z₁₀ + X * Y 1 1) ∧
        1 ≤ (Y 0 0).eval 1 ∧ 1 ≤ (Y 1 1).eval 1 ∧
        (w ≠ [] → 1 ≤ (z₁₀ + Y 0 1).eval 1) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, by simp, polyNonneg_one, polyNonneg_zero, polyNonneg_zero, polyNonneg_one,
      by simp [polyNonneg_X], by simp [polyNonneg_X], by simp, by simp, fun h ↦ absurd rfl h⟩
  | append_singleton init b ih =>
    obtain ⟨z₁₀, hy10, hy00, hy01, hz10, hy11, htop, hbot, hev00, hev11, _⟩ := ih
    set Y := (init.map fun x ↦ if x = true then hjQPolyR' else hjQPolyL').prod
    have hX1_t : PolyNonneg ((X + 1) * tPoly) := by
      have heq : (X + 1) * tPoly = X ^ 3 + 1 := by rw [tPoly_def]; ring
      rw [heq]; exact polyNonneg_add (polyNonneg_X_pow 3) polyNonneg_one
    rw [show ((init ++ [b]).map fun x ↦ if x = true then hjQPolyR' else hjQPolyL').prod =
      Y * (if b = true then hjQPolyR' else hjQPolyL') by simp [Y, List.prod_append]]
    cases b with
    | false =>
      have h00 : (Y * hjQPolyL') 0 0 = X * Y 0 0 + tPoly * Y 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyL']; ring
      have h01 : (Y * hjQPolyL') 0 1 = Y 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyL']
      have h10 : (Y * hjQPolyL') 1 0 = tPoly * (X * z₁₀ + Y 1 1) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyL', hy10]; ring
      have h11 : (Y * hjQPolyL') 1 1 = Y 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyL']
      simp only [Bool.false_eq_true, ↓reduceIte, h00, h01, h10, h11]
      refine ⟨X * z₁₀ + Y 1 1, rfl, htop, hy01,
        polyNonneg_add (polyNonneg_mul polyNonneg_X hz10) hy11, hy11, ?_, ?_, ?_, hev11, ?_⟩
      · rw [show X * (X * Y 0 0 + tPoly * Y 0 1) + tPoly * Y 0 1 =
          X ^ 2 * Y 0 0 + ((X + 1) * tPoly) * Y 0 1 by ring]
        exact polyNonneg_add (polyNonneg_mul (polyNonneg_X_pow 2) hy00)
          (polyNonneg_mul hX1_t hy01)
      · rw [show tPoly * (X * z₁₀ + Y 1 1) + X * Y 1 1 =
          X * (tPoly * z₁₀ + X * Y 1 1) + Y 1 1 by rw [tPoly_def]; ring]
        exact polyNonneg_add (polyNonneg_mul polyNonneg_X hbot) hy11
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, tPoly_eval_one,
          one_mul]
        linarith [polyNonneg_eval_one_nonneg hy01]
      · intro _; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
        linarith [polyNonneg_eval_one_nonneg hz10, polyNonneg_eval_one_nonneg hy01]
    | true =>
      have h00 : (Y * hjQPolyR') 0 0 = Y 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyR']
      have h01 : (Y * hjQPolyR') 0 1 = Y 0 0 + X * Y 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyR']; ring
      have h10 : (Y * hjQPolyR') 1 0 = tPoly * z₁₀ := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyR', hy10]
      have h11 : (Y * hjQPolyR') 1 1 = tPoly * z₁₀ + X * Y 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hjQPolyR', hy10]; ring
      simp only [↓reduceIte, h00, h01, h10, h11]
      refine ⟨z₁₀, rfl, hy00, polyNonneg_add hy00 (polyNonneg_mul polyNonneg_X hy01), hz10, hbot,
        ?_, ?_, hev00, ?_, ?_⟩
      · rw [show X * Y 0 0 + tPoly * (Y 0 0 + X * Y 0 1) =
          Y 0 0 + X * (X * Y 0 0 + tPoly * Y 0 1) by rw [tPoly_def]; ring]
        exact polyNonneg_add hy00 (polyNonneg_mul polyNonneg_X htop)
      · rw [show tPoly * z₁₀ + X * (tPoly * z₁₀ + X * Y 1 1) =
          ((X + 1) * tPoly) * z₁₀ + X ^ 2 * Y 1 1 by ring]
        exact polyNonneg_add (polyNonneg_mul hX1_t hz10)
          (polyNonneg_mul (polyNonneg_X_pow 2) hy11)
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, tPoly_eval_one,
          one_mul]
        linarith [polyNonneg_eval_one_nonneg hz10]
      · intro _; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
        linarith [polyNonneg_eval_one_nonneg hz10, polyNonneg_eval_one_nonneg hy01]

private lemma hjQNqMat_mul_step0_comm : hjQNqMat * hjQStep 0 = -(hjQStep 0 * hjQNqMat) := by
  have hq0 : qIntLaurent 0 = 0 := by rw [qIntLaurent_def, qIntZ_zero]
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.neg_apply, hjQNqMat_apply, hjQStep_apply, hq0, zero_sub, mul_zero, zero_mul,
      add_zero, mul_one, one_mul]
  · linear_combination -h1m1
  · ring
  · ring
  · linear_combination -h1m1

private lemma laurentPInv_conj_word (w : List Bool) :
    laurentPInvMat * (w.map fun b ↦ if b = true then laurentRqMat else laurentLqMat).prod *
        laurentPMat =
      ((w.map fun b ↦ if b = true then hjQPolyR' else hjQPolyL').prod).map
        Polynomial.toLaurent := by
  induction w with
  | nil => simp [laurentPInv_mul_P]
  | cons b s ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.map_mul]
    calc laurentPInvMat * ((if b = true then laurentRqMat else laurentLqMat) *
            (s.map fun x ↦ if x = true then laurentRqMat else laurentLqMat).prod) *
            laurentPMat
        = (laurentPInvMat * (if b = true then laurentRqMat else laurentLqMat) * laurentPMat) *
            (laurentPInvMat *
              (s.map fun x ↦ if x = true then laurentRqMat else laurentLqMat).prod *
              laurentPMat) := by
            calc laurentPInvMat * ((if b = true then laurentRqMat else laurentLqMat) *
                    (s.map fun x ↦ if x = true then laurentRqMat else laurentLqMat).prod) *
                    laurentPMat
                = laurentPInvMat * (if b = true then laurentRqMat else laurentLqMat) *
                    (laurentPMat * laurentPInvMat) *
                    (s.map fun x ↦ if x = true then laurentRqMat else laurentLqMat).prod *
                      laurentPMat := by
                    rw [laurentP_mul_PInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = (if b = true then hjQPolyR' else hjQPolyL').map Polynomial.toLaurent *
            ((s.map fun x ↦ if x = true then hjQPolyR' else hjQPolyL').prod).map
              Polynomial.toLaurent := by
            rw [ih, laurentPInv_mul_step_mul_P]

/-- Cyclotomic-quotient positivity for `N_q M_q(c₁ :: rest)` when `1 ≤ c₁` and all entries of
`rest` are at least `2`: `Tr(N_q M_q(c₁ :: rest)) = -T (-1) * tLaurent * toLaurent W` with
`PolyNonneg W`, `W ≠ 0`, and `1 ≤ W.eval 1`. -/
theorem hjQ_shape_trace_div_t_pos {c₁ : ℤ} (hc₁ : 1 ≤ c₁) {rest : List ℤ}
    (hrest : ∀ c ∈ rest, 2 ≤ c) :
    ∃ W : ℤ[X], PolyNonneg W ∧ W ≠ 0 ∧ 1 ≤ W.eval 1 ∧
      (hjQNqMat * hjQMatrix (c₁ :: rest)).trace =
        -T (-1) * tLaurent * Polynomial.toLaurent W := by
  obtain ⟨w, hwne, hw_eq⟩ := hjQMatrix_eq_word_mul_sq hc₁ hrest
  obtain ⟨z₁₀, hy10, _, hy01, hz10, _, _, _, _, _, hev⟩ := hjQPoly_RL_positivity w
  set Y : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    (w.map fun b ↦ if b = true then hjQPolyR' else hjQPolyL').prod
  set Xmat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
    (w.map fun b ↦ if b = true then laurentRqMat else laurentLqMat).prod
  have hconj : laurentPInvMat * Xmat * laurentPMat = Y.map Polynomial.toLaurent :=
    laurentPInv_conj_word w
  have htr_jq : (laurentJqMat * Xmat).trace =
      tLaurent * Polynomial.toLaurent (z₁₀ + Y 0 1) := by
    have h1 : (laurentJqMat * Xmat).trace =
        ((laurentPInvMat * laurentJqMat * laurentPMat) *
          (laurentPInvMat * Xmat * laurentPMat)).trace := by
      calc (laurentJqMat * Xmat).trace
          = (laurentPMat * laurentPInvMat * (laurentJqMat * Xmat)).trace := by
              rw [laurentP_mul_PInv, Matrix.one_mul]
        _ = (laurentPInvMat * (laurentJqMat * Xmat) * laurentPMat).trace := by
              rw [Matrix.mul_assoc laurentPMat, Matrix.trace_mul_comm]
        _ = ((laurentPInvMat * laurentJqMat * laurentPMat) *
              (laurentPInvMat * Xmat * laurentPMat)).trace := by
              calc (laurentPInvMat * (laurentJqMat * Xmat) * laurentPMat).trace
                  = (laurentPInvMat * laurentJqMat * (laurentPMat * laurentPInvMat) * Xmat *
                      laurentPMat).trace := by
                      rw [laurentP_mul_PInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1, laurentPInv_mul_Jq_mul_P, hconj, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
      one_mul, hy10, map_mul, map_add, toLaurent_tPoly]
    ring
  have htr_full : (hjQNqMat * hjQMatrix (c₁ :: rest)).trace =
      -T (-1) * (laurentJqMat * Xmat).trace := by
    have h1m1 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
    have hsq0 : laurentSqMat = hjQStep 0 := by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
        simp [laurentSqMat, hjQStep_apply, qIntLaurent_def]
    calc (hjQNqMat * hjQMatrix (c₁ :: rest)).trace
        = (hjQNqMat * (Xmat * hjQStep 0)).trace := by rw [hw_eq, hsq0]
      _ = ((hjQStep 0 * hjQNqMat) * Xmat).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = -(hjQNqMat * hjQStep 0 * Xmat).trace := by
          rw [← neg_neg (hjQStep 0 * hjQNqMat), ← hjQNqMat_mul_step0_comm,
            Matrix.neg_mul, Matrix.trace_neg]
      _ = -T (-1) * (laurentJqMat * Xmat).trace := by
          rw [laurentJq_eq_smul_nq_s, hsq0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            ← mul_assoc, show -T (-1) * T 1 = -(T (-1) * T 1) by ring, h1m1, neg_one_mul]
  have hW_ne : z₁₀ + Y 0 1 ≠ 0 := fun h0 ↦ by
    have h1 := hev hwne; rw [h0, Polynomial.eval_zero] at h1; omega
  refine ⟨z₁₀ + Y 0 1, polyNonneg_add hz10 hy01, hW_ne, hev hwne, ?_⟩
  rw [htr_full, htr_jq]; ring

end Papers.arxiv_2503_02122
