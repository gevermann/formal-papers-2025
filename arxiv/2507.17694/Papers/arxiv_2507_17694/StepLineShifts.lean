module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2507_17694.GrlexMonomials

/-!
# Step-Line Index Sequences, Erased Row Sets, and Shift Matrices

Formalization under standard Lean axioms of the step-line index sequence $s_r$, the index maps
$n_r^-$, $n_{r;k}^+$, and $N_{r;k}^-$, the erased row sets $J_{r;k}$, their bijections and Galois
connection on $\mathbb{N}_0$, and the semi-infinite shift matrices $\Lambda_{[r];k}$ together with
their growing-block decompositions, row/column support finiteness, and polynomial/real spectral
identities on $X_{[r]}(\boldsymbol{x})$. Variable indices $k \in \{1, 2\}$ are represented by
`k : Fin 2` (`0` for $x_1$, `1` for $x_2$).

## Main declarations

- **Step-line sequences and bijections**: `StepSeqElem`, `nMinus`, `nPlusSeq`, `stepSeqEquiv`,
  `stepSeqEquiv_symm_fst_int`, `stepSeqEquiv_symm_snd_int`, `nMinus_inverse_paper_sign_erratum`,
  `nMinus_inverse_paper_sign_erratum_example`.
- **Erased row sets and shifted maps**: `erasedRowSet`, `mem_erasedRowSet_zero_iff_div`,
  `mem_erasedRowSet_one_iff_div`, `mem_erasedRowSet_iff_degreeOf_eq_zero`, `nPlus`, `nPlusEquiv`,
  `range_nPlus`, `stepSeqPlusEquiv`, `stepSeqPlusEquiv_zero_symm`, `stepSeqPlusEquiv_one_symm`.
- **Row-offset index and Galois connection**: `nextKeptRow`, `NMinus`, `NMinus_coe_int`,
  `NMinus_coe_int_of_notMem`, `NMinus_le_iff_le_nPlus`, `galoisConnection_NMinus_nPlus`,
  `NMinus_succ_le_self`, `NMinus_two_zero_five_ne_one_zero_five`,
  `NMinus_two_zero_four_eq_one_zero_four`.
- **Shift matrices and spectral identities**: `shiftGrowingBlock`, `shiftMatrix`,
  `growingBlock_shiftMatrix_succ`, `growingBlock_shiftMatrix_of_ne`, `shiftMatrix_apply`,
  `shiftMatrix_transpose_apply`, `growingBlock_shiftMatrix_transpose`,
  `finite_rowSupport_shiftMatrix`, `finite_colSupport_shiftMatrix`,
  `shiftGrowingBlock_mul_monomialGrowingBlock`, `shiftMatrix_mul_monomialMatrix`,
  `shiftMatrix_mul_monomialMatrixEval`.

## Source correspondence

- Section 2 (`arXiv:2507.17694v2`, lines 380–611): Definition 2.10, Definition 2.12,
  Proposition 2.14, Definition 2.15, Proposition 2.16,
  `\label{Prop: Position of 1s TLambda}`.
- Section 4 (`arXiv:2507.17694v2`, Definition 4.4, lines 992–1001): `nextKeptRow`, `NMinus`,
  `NMinus_coe_int`, `NMinus_coe_int_of_notMem`, `NMinus_le_iff_le_nPlus`,
  `galoisConnection_NMinus_nPlus`, `NMinus_succ_le_self`.
- Section 5 (`arXiv:2507.17694v2`, Christoffel–Darboux slice examples, lines 1422–1594):
  `NMinus_two_zero_four_eq_one_zero_four`, `NMinus_two_zero_five_ne_one_zero_five`.

## Formalization Notes

- **Proposition 2.11 (`\label{Prop: Biyection with N_0}`, line 401 of `arXiv:2507.17694v2`)**:
  Since $n_r^-(i, j) = r \frac{i(i - 1)}{2} + j$ for $i \ge 1$ and $0 \le j < ir$, the inverse map
  satisfies $j = n_r^- - r \frac{i(i - 1)}{2}$ (`stepSeqEquiv`, `stepSeqEquiv_symm_snd_int`). Line
  401 writes $n_r^- - r \frac{i(i + 1)}{2}$, which equals $j - ir < 0$ for all $r \ge 1$ and
  $(i, j) \in s_r$ (`nMinus_inverse_paper_sign_erratum`,
  `nMinus_inverse_paper_sign_erratum_example`).
-/

public section

namespace Papers.arxiv_2507_17694

open scoped Matrix Real

/-! ### 1. Step-Line Index Sequences, Erased Row Sets, and Galois Connection -/

/-- Elements $(i, j)$ of the step-line sequence $s_r$ with $i \ge 1$ and $0 \le j < ir$. -/
@[expose] def StepSeqElem (r : ℕ) : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.2 < p.1 * r}

/-- Decidable equality on `StepSeqElem r`. -/
instance instDecidableEqStepSeqElem (r : ℕ) : DecidableEq (StepSeqElem r) :=
  inferInstanceAs (DecidableEq {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.2 < p.1 * r})

/-- Extensionality for `StepSeqElem r` via the underlying pair in `ℕ × ℕ`. -/
@[ext] theorem StepSeqElem.ext {r : ℕ} {p q : StepSeqElem r} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

/-- Step-line index map $n_r^-(i, j) = r \frac{i(i - 1)}{2} + j$. -/
def nMinus (r : ℕ) (p : StepSeqElem r) : ℕ := r * (p.1.1 * (p.1.1 - 1) / 2) + p.1.2

theorem nMinus_def (r : ℕ) (p : StepSeqElem r) :
    nMinus r p = r * (p.1.1 * (p.1.1 - 1) / 2) + p.1.2 := by rfl

private lemma nMinus_eq_triNum_pred (r : ℕ) (p : StepSeqElem r) :
    nMinus r p = r * triNum (p.1.1 - 1) + p.1.2 := by rw [nMinus_def, triNum_pred_eq p.2.1]

/-- Shifted step-line index maps $n_{r;k}^+(i, j) = r \frac{i(i + 1)}{2} + j + k r$. -/
def nPlusSeq (r : ℕ) (k : Fin 2) (p : StepSeqElem r) : ℕ :=
  r * triNum p.1.1 + p.1.2 + (k : ℕ) * r

theorem nPlusSeq_def (r : ℕ) (k : Fin 2) (p : StepSeqElem r) :
    nPlusSeq r k p = r * triNum p.1.1 + p.1.2 + (k : ℕ) * r := by rfl

@[simp, grind =] theorem nPlusSeq_zero (r : ℕ) (p : StepSeqElem r) :
    nPlusSeq r 0 p = r * triNum p.1.1 + p.1.2 := by simp [nPlusSeq_def]

@[simp, grind =] theorem nPlusSeq_one (r : ℕ) (p : StepSeqElem r) :
    nPlusSeq r 1 p = r * triNum p.1.1 + p.1.2 + r := by simp [nPlusSeq_def]

/-- Bijection between $s_r$ (`StepSeqElem r`) and $\mathbb{N}_0$ induced by $n_r^-$. -/
noncomputable def stepSeqEquiv (r : ℕ) [NeZero r] : StepSeqElem r ≃ ℕ where
  toFun := nMinus r
  invFun n := ⟨((specialF ((n : ℝ) / r)).toNat + 1,
    n - r * (((specialF ((n : ℝ) / r)).toNat + 1) *
      ((specialF ((n : ℝ) / r)).toNat + 1 - 1) / 2)), by
    have ⟨hlo, hhi⟩ := triNum_mul_le_and_lt_of_pos (NeZero.pos r) n
    rw [← specialF_div_natCast r n] at hlo hhi; set m := (specialF ((n : ℝ) / r)).toNat
    have htri : (m + 1) * (m + 1 - 1) / 2 = triNum m := (triNum_pred_eq (Nat.le_add_left 1 m)).symm
    change 1 ≤ m + 1 ∧ n - r * ((m + 1) * (m + 1 - 1) / 2) < (m + 1) * r
    rw [htri, Nat.mul_comm r]; rw [triNum_succ, Nat.add_mul] at hhi
    exact ⟨Nat.le_add_left 1 m, by omega⟩⟩
  left_inv p := by
    have hr : 0 < r := NeZero.pos r
    have hjdiv : p.1.2 / r < p.1.1 := (Nat.div_lt_iff_lt_mul hr).mpr p.2.2
    have hF : specialF ((nMinus r p : ℝ) / r) = ((p.1.1 - 1 : ℕ) : ℤ) := by
      rw [specialF_div_natCast, nMinus_eq_triNum_pred, Nat.mul_add_div hr]
      exact specialF_eq_natCast_iff.mpr ⟨by exact_mod_cast Nat.le_add_right _ _,
        by exact_mod_cast (by rw [triNum_succ]; have := p.2.1; omega :
          triNum (p.1.1 - 1) + p.1.2 / r < triNum (p.1.1 - 1 + 1))⟩
    have hi_eq : (specialF ((nMinus r p : ℝ) / r)).toNat + 1 = p.1.1 := by
      rw [hF, Int.toNat_natCast, Nat.sub_add_cancel p.2.1]
    apply StepSeqElem.ext; apply Prod.ext; · exact hi_eq
    · dsimp only; rw [hi_eq, nMinus_def]; omega
  right_inv n := by
    have ⟨hlo, _⟩ := triNum_mul_le_and_lt_of_pos (NeZero.pos r) n
    rw [← specialF_div_natCast r n] at hlo; set m := (specialF ((n : ℝ) / r)).toNat
    have htri : (m + 1) * (m + 1 - 1) / 2 = triNum m := (triNum_pred_eq (Nat.le_add_left 1 m)).symm
    change r * ((m + 1) * (m + 1 - 1) / 2) + (n - r * ((m + 1) * (m + 1 - 1) / 2)) = n
    rw [htri, Nat.mul_comm r]; omega

@[simp, grind =] theorem stepSeqEquiv_apply (r : ℕ) [NeZero r] (p : StepSeqElem r) :
    stepSeqEquiv r p = nMinus r p := by rfl

/-- Exact integer formula $i = \mathcal{F}_1^+(n / r)$ for `(stepSeqEquiv r).symm`. -/
@[simp, grind =] theorem stepSeqEquiv_symm_fst_int (r : ℕ) [NeZero r] (n : ℕ) :
    ((((stepSeqEquiv r).symm n).1.1 : ℕ) : ℤ) = specialF1Plus ((n : ℝ) / r) := by
  change (((specialF ((n : ℝ) / r)).toNat + 1 : ℕ) : ℤ) = specialF1Plus ((n : ℝ) / r)
  rw [specialF1Plus_def, Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg (specialF_nonneg (by positivity))]

/-- Repaired integer formula $j = n - r \frac{i(i - 1)}{2}$ for `(stepSeqEquiv r).symm`. -/
theorem stepSeqEquiv_symm_snd_int (r : ℕ) [NeZero r] (n : ℕ) :
    ((((stepSeqEquiv r).symm n).1.2 : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) *
      ((((stepSeqEquiv r).symm n).1.1 : ℤ) * ((((stepSeqEquiv r).symm n).1.1 : ℤ) - 1) / 2) := by
  let p := (stepSeqEquiv r).symm n
  have hn : nMinus r p = n := by
    rw [← stepSeqEquiv_apply]; exact (stepSeqEquiv r).apply_symm_apply n
  have htri : ((p.1.1 * (p.1.1 - 1) / 2 : ℕ) : ℤ) = (p.1.1 : ℤ) * ((p.1.1 : ℤ) - 1) / 2 := by
    rw [← triNum_pred_eq p.2.1, cast_triNum_int,
      show ((p.1.1 - 1 : ℕ) : ℤ) = (p.1.1 : ℤ) - 1 by have := p.2.1; omega,
      sub_add_cancel, mul_comm]
  have hn' : (n : ℤ) = (r : ℤ) * ((p.1.1 * (p.1.1 - 1) / 2 : ℕ) : ℤ) + (p.1.2 : ℤ) := by
    exact_mod_cast hn.symm
  change (p.1.2 : ℤ) = (n : ℤ) - (r : ℤ) * ((p.1.1 : ℤ) * ((p.1.1 : ℤ) - 1) / 2)
  rw [← htri]; linarith

/-- Sign-discrepancy counterexample: for every $r \ge 1$ and $(i, j) \in s_r$ with
$n = n_r^-(i, j)$ and $i = \mathcal{F}_1^+(n / r)$, $n - r \frac{i(i + 1)}{2} < 0$. -/
theorem nMinus_inverse_paper_sign_erratum (r : ℕ) [NeZero r] (p : StepSeqElem r) :
    (nMinus r p : ℤ) - (r : ℤ) * (specialF1Plus ((nMinus r p : ℝ) / r) *
      (specialF1Plus ((nMinus r p : ℝ) / r) + 1) / 2) < 0 := by
  have hp_symm : (stepSeqEquiv r).symm (nMinus r p) = p := by
    rw [← stepSeqEquiv_apply]; exact (stepSeqEquiv r).symm_apply_apply p
  rw [show specialF1Plus ((nMinus r p : ℝ) / r) = (p.1.1 : ℤ) by
      rw [← stepSeqEquiv_symm_fst_int r (nMinus r p), hp_symm],
    ← cast_triNum_int, nMinus_eq_triNum_pred, triNum_eq_triNum_pred_add p.2.1]
  push_cast
  have hj : (p.1.2 : ℤ) < (p.1.1 : ℤ) * (r : ℤ) := by exact_mod_cast p.2.2
  linarith

/-- Concrete witness at $r = 1$ and $(1, 0) \in s_1$, where the plus-sign formula gives $-1$. -/
theorem nMinus_inverse_paper_sign_erratum_example :
    let p : StepSeqElem 1 := ⟨(1, 0), by omega⟩
    (nMinus 1 p : ℤ) - 1 * (specialF1Plus ((nMinus 1 p : ℝ) / 1) *
      (specialF1Plus ((nMinus 1 p : ℝ) / 1) + 1) / 2) = -1 := by
  have hn : nMinus 1 (⟨(1, 0), by omega⟩ : StepSeqElem 1) = 0 := by rfl
  dsimp only; rw [hn]; norm_num [specialF1Plus_def, specialF_zero]

/-- Excluded row sets $J_{r;k} \subset \mathbb{N}_0$ (`k = 0` gives $J_{r;1}$, `k = 1` gives
$J_{r;2}$), where variable $x_k$ has exponent $0$ in $X_{[r]}(\boldsymbol{x})$. -/
def erasedRowSet (r : ℕ) (k : Fin 2) : Set ℕ :=
  if (k : ℕ) = 0 then {n : ℕ | ∃ m : ℕ, ∃ a < r, n = (triNum (m + 1) - 1) * r + a}
  else {n : ℕ | ∃ m : ℕ, ∃ a < r, n = triNum m * r + a}

theorem erasedRowSet_def (r : ℕ) (k : Fin 2) :
    erasedRowSet r k =
      if (k : ℕ) = 0 then {n : ℕ | ∃ m : ℕ, ∃ a < r, n = (triNum (m + 1) - 1) * r + a}
      else {n : ℕ | ∃ m : ℕ, ∃ a < r, n = triNum m * r + a} := by rfl

@[simp, grind =] theorem erasedRowSet_zero (r : ℕ) :
    erasedRowSet r 0 = {n : ℕ | ∃ m : ℕ, ∃ a < r, n = (triNum (m + 1) - 1) * r + a} := by rfl

@[simp, grind =] theorem erasedRowSet_one (r : ℕ) :
    erasedRowSet r 1 = {n : ℕ | ∃ m : ℕ, ∃ a < r, n = triNum m * r + a} := by rfl

/-- Graded-lexicographic characterization of $J_{r;1}$ (`k = 0`): $n \in J_{r;1}$ iff the
components $(i, j)$ of `grlexEquiv.symm (n / r)` satisfy $i = j$. -/
theorem mem_erasedRowSet_zero_iff_div (r : ℕ) [NeZero r] (n : ℕ) :
    n ∈ erasedRowSet r 0 ↔ (grlexEquiv.symm (n / r)).1.1 = (grlexEquiv.symm (n / r)).1.2 := by
  simp only [erasedRowSet_zero, Set.mem_ofPred_eq]
  have hr : 0 < r := NeZero.pos r
  refine ⟨?_, fun heq ↦ ⟨(grlexEquiv.symm (n / r)).1.1, n % r, Nat.mod_lt n hr, ?_⟩⟩
  · rintro ⟨m, a, ha, rfl⟩
    have hdiv : ((triNum (m + 1) - 1) * r + a) / r = triNum m + m := by
      rw [show triNum (m + 1) - 1 = triNum m + m by rw [triNum_succ]; omega,
        Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt ha, Nat.add_zero]
    rw [hdiv, (grlexRel_iff_grlexEquiv_symm (triNum m + m) m m).mp
      ((grlexRel_iff _ _ _).mpr ⟨le_rfl, rfl⟩)]
  · let p := grlexEquiv.symm (n / r)
    have hI : n / r = triNum p.1.1 + p.1.2 := by
      rw [← grlexEquiv_apply]; exact (grlexEquiv.apply_symm_apply (n / r)).symm
    have heq' : p.1.1 = p.1.2 := heq
    rw [show triNum (p.1.1 + 1) - 1 = n / r by rw [triNum_succ, hI, ← heq']; omega,
      Nat.mul_comm, Nat.div_add_mod]

/-- Graded-lexicographic characterization of $J_{r;2}$ (`k = 1`): $n \in J_{r;2}$ iff the second
component $j$ of `grlexEquiv.symm (n / r)` equals $0$. -/
theorem mem_erasedRowSet_one_iff_div (r : ℕ) [NeZero r] (n : ℕ) :
    n ∈ erasedRowSet r 1 ↔ (grlexEquiv.symm (n / r)).1.2 = 0 := by
  simp only [erasedRowSet_one, Set.mem_ofPred_eq]
  have hr : 0 < r := NeZero.pos r
  refine ⟨?_, fun heq ↦ ⟨(grlexEquiv.symm (n / r)).1.1, n % r, Nat.mod_lt n hr, ?_⟩⟩
  · rintro ⟨m, a, ha, rfl⟩
    have hdiv : (triNum m * r + a) / r = triNum m := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt ha, Nat.add_zero]
    rw [hdiv, (grlexRel_iff_grlexEquiv_symm (triNum m) m 0).mp (grlexRel_triNum_zero m)]
  · let p := grlexEquiv.symm (n / r)
    have hI : n / r = triNum p.1.1 + p.1.2 := by
      rw [← grlexEquiv_apply]; exact (grlexEquiv.apply_symm_apply (n / r)).symm
    have heq' : p.1.2 = 0 := heq
    rw [show triNum p.1.1 = n / r by rw [hI, heq', Nat.add_zero], Nat.mul_comm, Nat.div_add_mod]

/-- Monomial-degree characterization: $n \in J_{r;k}$ iff the diagonal monomial in row $n$ of
`monomialMatrix r` has degree $0$ in variable $x_k$. -/
theorem mem_erasedRowSet_iff_degreeOf_eq_zero (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    n ∈ erasedRowSet r k ↔
      MvPolynomial.degreeOf k (monomialMatrix r n ⟨n % r, Nat.mod_lt n (NeZero.pos r)⟩) = 0 := by
  set a := (grlexEquiv.symm (n / r)).1.1; set b := (grlexEquiv.symm (n / r)).1.2
  rw [show monomialMatrix r n ⟨n % r, Nat.mod_lt n (NeZero.pos r)⟩ =
    MvPolynomial.X 0 ^ (a - b) * MvPolynomial.X 1 ^ b by simp [monomialMatrix_apply, a, b]]
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
  · rw [mem_erasedRowSet_zero_iff_div, MvPolynomial.degreeOf_mul_X_pow_of_ne b (by decide),
      MvPolynomial.degreeOf_X_self_pow]
    have hp : b ≤ a := (grlexEquiv.symm (n / r)).2; omega
  · rw [mem_erasedRowSet_one_iff_div, mul_comm,
      MvPolynomial.degreeOf_mul_X_pow_of_ne (a - b) (by decide), MvPolynomial.degreeOf_X_self_pow]

/-- Direct map $n \mapsto n + r \mathcal{F}(n / r) + ((k : \mathbb{N}) + 1) r$. -/
noncomputable def nPlus (r : ℕ) (k : Fin 2) (n : ℕ) : ℕ :=
  n + r * (specialF ((n : ℝ) / r)).toNat + ((k : ℕ) + 1) * r

theorem nPlus_def (r : ℕ) (k : Fin 2) (n : ℕ) :
    nPlus r k n = n + r * (specialF ((n : ℝ) / r)).toNat + ((k : ℕ) + 1) * r := by rfl

/-- Integer formula `(nPlus r k n : ℤ) = n + r * specialFPlus k (n / r)`. -/
theorem nPlus_coe_int (r : ℕ) (k : Fin 2) (n : ℕ) :
    (nPlus r k n : ℤ) = (n : ℤ) + (r : ℤ) * specialFPlus k ((n : ℝ) / r) := by
  rw [nPlus_def, specialFPlus_def]
  have hF : (((specialF ((n : ℝ) / r)).toNat : ℕ) : ℤ) = specialF ((n : ℝ) / r) :=
    Int.toNat_of_nonneg (specialF_nonneg (by positivity))
  push_cast; rw [hF]; ring

@[simp] theorem nPlus_nMinus (r : ℕ) [NeZero r] (k : Fin 2) (p : StepSeqElem r) :
    nPlus r k (nMinus r p) = nPlusSeq r k p := by
  have hp_symm : (stepSeqEquiv r).symm (nMinus r p) = p := by
    rw [← stepSeqEquiv_apply]; exact (stepSeqEquiv r).symm_apply_apply p
  have hF : specialF ((nMinus r p : ℝ) / r) = ((p.1.1 - 1 : ℕ) : ℤ) := by
    have h1 := stepSeqEquiv_symm_fst_int r (nMinus r p)
    rw [hp_symm, specialF1Plus_def] at h1; have hi := p.2.1; omega
  rw [nPlus_def, hF, Int.toNat_natCast, nMinus_eq_triNum_pred, nPlusSeq_def,
    triNum_eq_triNum_pred_add p.2.1]
  have hsub : r * (p.1.1 - 1) + r = r * p.1.1 := by
    calc r * (p.1.1 - 1) + r = r * (p.1.1 - 1 + 1) := by ring
      _ = r * p.1.1 := by rw [Nat.sub_add_cancel p.2.1]
  linarith

/-- Strict monotonicity of `nPlus r k`. -/
theorem strictMono_nPlus (r : ℕ) (k : Fin 2) : StrictMono (nPlus r k) := by
  intro n₁ n₂ hlt; rw [nPlus_def, nPlus_def]
  by_cases hr : r = 0
  · subst hr; simp [hlt]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hmul : r * (specialF ((n₁ : ℝ) / r)).toNat ≤ r * (specialF ((n₂ : ℝ) / r)).toNat :=
      Nat.mul_le_mul_left r (Int.toNat_le_toNat
        (monotone_specialF (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) hr_pos.le)))
    omega

/-- Every index $n$ is strictly less than `nPlus r k n` when $r \ge 1$. -/
theorem lt_nPlus_self (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) : n < nPlus r k n := by
  rw [nPlus_def]
  have hr : 0 < ((k : ℕ) + 1) * r :=
    Nat.mul_pos (Nat.add_pos_right _ Nat.one_pos) (NeZero.pos r)
  omega

@[simp] theorem nPlus_mod (r : ℕ) (k : Fin 2) (n : ℕ) : nPlus r k n % r = n % r := by
  rw [nPlus_def, show n + r * (specialF ((n : ℝ) / r)).toNat + ((k : ℕ) + 1) * r =
    n + ((specialF ((n : ℝ) / r)).toNat + ((k : ℕ) + 1)) * r by ring]
  exact Nat.add_mul_mod_self_right _ _ _

/-- Action of `nPlus r k` on the graded-lexicographic block index `n / r`: it shifts $(i, j)$ to
$(i + 1, j + k)$. -/
theorem grlexEquiv_symm_nPlus_div (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    (grlexEquiv.symm (nPlus r k n / r)).1 =
      ((grlexEquiv.symm (n / r)).1.1 + 1, (grlexEquiv.symm (n / r)).1.2 + (k : ℕ)) := by
  have hr : 0 < r := NeZero.pos r
  set a := (grlexEquiv.symm (n / r)).1.1; set b := (grlexEquiv.symm (n / r)).1.2
  have hI : n / r = triNum a + b := by
    dsimp only [a, b]; rw [← grlexEquiv_apply]; exact (grlexEquiv.apply_symm_apply (n / r)).symm
  have hF : (specialF ((n : ℝ) / r)).toNat = a := by
    dsimp only [a]; rw [specialF_div_natCast r n, grlexEquiv_symm_fst]
  have hrew : nPlus r k n = r * (n / r + a + ((k : ℕ) + 1)) + n % r := by
    have hdm : (n / r) * r + n % r = n := by rw [Nat.mul_comm, Nat.div_add_mod]
    rw [nPlus_def, hF]; ring_nf; linarith
  refine (grlexRel_iff_grlexEquiv_symm _ _ _).mp ((grlexRel_iff _ _ _).mpr ⟨?_, ?_⟩)
  · have := (grlexEquiv.symm (n / r)).2; have := Nat.le_of_lt_succ k.isLt; omega
  · rw [hrew, Nat.mul_add_div hr, Nat.div_eq_of_lt (Nat.mod_lt n hr), Nat.add_zero, hI,
      triNum_succ]; ring

/-- Every value of `nPlus r k` lies outside `erasedRowSet r k`. -/
theorem nPlus_notMem_erasedRowSet (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    nPlus r k n ∉ erasedRowSet r k := by
  have hp := (grlexEquiv.symm (n / r)).2; have hpair := grlexEquiv_symm_nPlus_div r k n
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
  · rw [mem_erasedRowSet_zero_iff_div, hpair]; dsimp only; omega
  · rw [mem_erasedRowSet_one_iff_div, hpair]; dsimp only; omega

/-- Every value of `nPlusSeq r k` lies outside `erasedRowSet r k`. -/
theorem nPlusSeq_notMem_erasedRowSet (r : ℕ) [NeZero r] (k : Fin 2) (p : StepSeqElem r) :
    nPlusSeq r k p ∉ erasedRowSet r k := by
  rw [← nPlus_nMinus r k p]; exact nPlus_notMem_erasedRowSet r k (nMinus r p)

/-- Surjectivity of `nPlusSeq r k` onto `(erasedRowSet r k)ᶜ`. -/
theorem exists_nPlusSeq_eq_of_notMem (r : ℕ) [NeZero r] (k : Fin 2) {m : ℕ}
    (hm : m ∉ erasedRowSet r k) : ∃ p : StepSeqElem r, nPlusSeq r k p = m := by
  have hr : 0 < r := NeZero.pos r
  set a := (grlexEquiv.symm (m / r)).1.1; set b := (grlexEquiv.symm (m / r)).1.2
  have hle : b ≤ a := (grlexEquiv.symm (m / r)).2
  have hI : m / r = triNum a + b := by
    dsimp only [a, b]; rw [← grlexEquiv_apply]; exact (grlexEquiv.apply_symm_apply (m / r)).symm
  have hdm : (m / r) * r + m % r = m := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod : m % r < r := Nat.mod_lt m hr
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
  · rw [mem_erasedRowSet_zero_iff_div] at hm
    have hlt : b + 1 ≤ a := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hm))
    refine ⟨⟨(a, b * r + m % r), ⟨by omega,
      lt_of_lt_of_le (by linarith) (Nat.mul_le_mul_right r hlt)⟩⟩, ?_⟩
    change r * triNum a + (b * r + m % r) + 0 * r = m
    calc r * triNum a + (b * r + m % r) + 0 * r = (triNum a + b) * r + m % r := by ring
      _ = m := by rw [← hI, hdm]
  · rw [mem_erasedRowSet_one_iff_div] at hm
    have hpos : 1 ≤ b := Nat.pos_of_ne_zero hm
    have hpr : (b - 1) * r + r = b * r := by
      calc (b - 1) * r + r = (b - 1 + 1) * r := by ring
        _ = b * r := by rw [Nat.sub_add_cancel hpos]
    refine ⟨⟨(a, (b - 1) * r + m % r), ⟨by omega,
      lt_of_lt_of_le (by linarith : (b - 1) * r + m % r < b * r)
        (Nat.mul_le_mul_right r hle)⟩⟩, ?_⟩
    change r * triNum a + ((b - 1) * r + m % r) + 1 * r = m
    calc r * triNum a + ((b - 1) * r + m % r) + 1 * r = (triNum a + b) * r + m % r := by linarith
      _ = m := by rw [← hI, hdm]

private lemma specialFMinus_nPlusSeq_div (r : ℕ) [NeZero r] (k : Fin 2) (p : StepSeqElem r) :
    specialFMinus k ((nPlusSeq r k p : ℝ) / r) = (p.1.1 : ℤ) + (k : ℕ) := by
  have hr : 0 < r := NeZero.pos r
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hsub : (nPlusSeq r k p : ℝ) / r - (k : ℕ) =
      ((r * triNum p.1.1 + p.1.2 : ℕ) : ℝ) / r := by
    rw [nPlusSeq_def]; push_cast; field_simp; ring
  have hjdiv : p.1.2 / r < p.1.1 := (Nat.div_lt_iff_lt_mul hr).mpr p.2.2
  rw [specialFMinus_def, hsub, specialF_div_natCast r _, Nat.mul_add_div hr,
    specialF_eq_natCast_iff.mpr ⟨by exact_mod_cast Nat.le_add_right _ _,
      by exact_mod_cast (by rw [triNum_succ]; omega :
        triNum p.1.1 + p.1.2 / r < triNum (p.1.1 + 1))⟩]

private lemma toNat_sub_specialFMinus_nPlusSeq (r : ℕ) [NeZero r] (k : Fin 2)
    (p : StepSeqElem r) : (((nPlusSeq r k p : ℤ) - (r : ℤ) *
      specialFMinus k ((nPlusSeq r k p : ℝ) / r)).toNat) = nMinus r p := by
  rw [specialFMinus_nPlusSeq_div, nPlusSeq_def, nMinus_eq_triNum_pred,
    triNum_eq_triNum_pred_add p.2.1]
  have h : ((r * (triNum (p.1.1 - 1) + p.1.1) + p.1.2 + (k : ℕ) * r : ℕ) : ℤ) -
      (r : ℤ) * ((p.1.1 : ℤ) + (k : ℕ)) = ((r * triNum (p.1.1 - 1) + p.1.2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.toNat_natCast]

/-- Bijection $\mathbb{N}_0 \simeq \mathbb{N}_0 \setminus J_{r;k}$ induced by `nPlus r k`. -/
noncomputable def nPlusEquiv (r : ℕ) [NeZero r] (k : Fin 2) : ℕ ≃ ↥(erasedRowSet r k)ᶜ where
  toFun n := ⟨nPlus r k n, nPlus_notMem_erasedRowSet r k n⟩
  invFun m := ((m.1 : ℤ) - (r : ℤ) * specialFMinus k ((m.1 : ℝ) / r)).toNat
  left_inv n := by
    let p := (stepSeqEquiv r).symm n
    have hn : nMinus r p = n := by
      rw [← stepSeqEquiv_apply]; exact (stepSeqEquiv r).apply_symm_apply n
    dsimp only; rw [← hn, nPlus_nMinus, toNat_sub_specialFMinus_nPlusSeq]
  right_inv m := by
    obtain ⟨p, hp⟩ := exists_nPlusSeq_eq_of_notMem r k m.2
    ext; dsimp only; rw [← hp, toNat_sub_specialFMinus_nPlusSeq, nPlus_nMinus]

@[simp, grind =] theorem nPlusEquiv_apply_coe (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    ((nPlusEquiv r k n : ↥(erasedRowSet r k)ᶜ) : ℕ) = nPlus r k n := by rfl

/-- The range of `nPlus r k` is `(erasedRowSet r k)ᶜ`. -/
@[simp] theorem range_nPlus (r : ℕ) [NeZero r] (k : Fin 2) :
    Set.range (nPlus r k) = (erasedRowSet r k)ᶜ := by
  ext m; simp only [Set.mem_range, Set.mem_compl_iff]
  refine ⟨fun ⟨n, h⟩ ↦ h ▸ nPlus_notMem_erasedRowSet r k n,
    fun hm ↦ ⟨(nPlusEquiv r k).symm ⟨m, hm⟩, ?_⟩⟩
  have h := congr_arg Subtype.val ((nPlusEquiv r k).apply_symm_apply ⟨m, hm⟩)
  rwa [nPlusEquiv_apply_coe] at h

/-- Exact inverse formula `((nPlusEquiv r k).symm m : ℤ) = m - r * specialFMinus k (m / r)`. -/
theorem nPlusEquiv_symm_coe_int (r : ℕ) [NeZero r] (k : Fin 2) (m : ↥(erasedRowSet r k)ᶜ) :
    (((nPlusEquiv r k).symm m : ℕ) : ℤ) =
      (m.1 : ℤ) - (r : ℤ) * specialFMinus k ((m.1 : ℝ) / r) := by
  obtain ⟨p, hp⟩ := exists_nPlusSeq_eq_of_notMem r k m.2
  change ((((m.1 : ℤ) - (r : ℤ) * specialFMinus k ((m.1 : ℝ) / r)).toNat : ℕ) : ℤ) = _
  rw [← hp, toNat_sub_specialFMinus_nPlusSeq, specialFMinus_nPlusSeq_div, nPlusSeq_def,
    nMinus_eq_triNum_pred, triNum_eq_triNum_pred_add p.2.1]; push_cast; ring

/-- Bijection between $s_r$ (`StepSeqElem r`) and $\mathbb{N}_0 \setminus J_{r;k}$ induced by
`nPlusSeq r k`. -/
noncomputable def stepSeqPlusEquiv (r : ℕ) [NeZero r] (k : Fin 2) :
    StepSeqElem r ≃ ↥(erasedRowSet r k)ᶜ := (stepSeqEquiv r).trans (nPlusEquiv r k)

@[simp, grind =] theorem stepSeqPlusEquiv_apply_coe (r : ℕ) [NeZero r] (k : Fin 2)
    (p : StepSeqElem r) :
    ((stepSeqPlusEquiv r k p : ↥(erasedRowSet r k)ᶜ) : ℕ) = nPlusSeq r k p := by
  change ((nPlusEquiv r k (stepSeqEquiv r p) : ↥(erasedRowSet r k)ᶜ) : ℕ) = nPlusSeq r k p
  rw [nPlusEquiv_apply_coe, stepSeqEquiv_apply, nPlus_nMinus]

/-- Inverse formula `(i : ℤ) = specialF (m / r)` and `j = m - r * triNum i` for
`stepSeqPlusEquiv r 0`. -/
theorem stepSeqPlusEquiv_zero_symm (r : ℕ) [NeZero r] (m : ↥(erasedRowSet r 0)ᶜ) :
    ((((stepSeqPlusEquiv r 0).symm m).1.1 : ℕ) : ℤ) = specialF ((m.1 : ℝ) / r) ∧
      ((stepSeqPlusEquiv r 0).symm m).1.2 =
        m.1 - r * triNum ((stepSeqPlusEquiv r 0).symm m).1.1 := by
  let p := (stepSeqPlusEquiv r 0).symm m
  have hp : nPlusSeq r 0 p = m.1 := by
    have h := congr_arg Subtype.val ((stepSeqPlusEquiv r 0).apply_symm_apply m)
    rwa [stepSeqPlusEquiv_apply_coe] at h
  have hF := specialFMinus_nPlusSeq_div r 0 p
  rw [hp, specialFMinus_zero, specialF1Minus_def] at hF
  refine ⟨by simpa [p] using hF.symm, ?_⟩
  rw [← hp, nPlusSeq_zero]
  change p.1.2 = r * triNum p.1.1 + p.1.2 - r * triNum p.1.1; omega

/-- Inverse formula `(i : ℤ) = specialF (m / r - 1)` and `j = m - r * triNum i - r` for
`stepSeqPlusEquiv r 1`. -/
theorem stepSeqPlusEquiv_one_symm (r : ℕ) [NeZero r] (m : ↥(erasedRowSet r 1)ᶜ) :
    ((((stepSeqPlusEquiv r 1).symm m).1.1 : ℕ) : ℤ) = specialF ((m.1 : ℝ) / r - 1) ∧
      ((stepSeqPlusEquiv r 1).symm m).1.2 =
        m.1 - r * triNum ((stepSeqPlusEquiv r 1).symm m).1.1 - r := by
  let p := (stepSeqPlusEquiv r 1).symm m
  have hp : nPlusSeq r 1 p = m.1 := by
    have h := congr_arg Subtype.val ((stepSeqPlusEquiv r 1).apply_symm_apply m)
    rwa [stepSeqPlusEquiv_apply_coe] at h
  have hF := specialFMinus_nPlusSeq_div r 1 p
  rw [hp, specialFMinus_one, specialF2Minus_def] at hF
  simp only [Fin.val_one, Nat.cast_one] at hF
  refine ⟨by change (p.1.1 : ℤ) = _; linarith, ?_⟩
  rw [← hp, nPlusSeq_one]
  change p.1.2 = r * triNum p.1.1 + p.1.2 + r - r * triNum p.1.1 - r; omega

/-- Existence of an index $N \ge n$ lying outside `erasedRowSet r k`. -/
theorem exists_ge_notMem_erasedRowSet (r : ℕ) (k : Fin 2) (n : ℕ) :
    ∃ N : ℕ, n ≤ N ∧ N ∉ erasedRowSet r k := by
  by_cases hr : r = 0
  · subst hr; refine ⟨n, le_rfl, ?_⟩; fin_cases k <;> simp [erasedRowSet]
  · have : NeZero r := ⟨hr⟩
    exact ⟨nPlus r k n, (lt_nPlus_self r k n).le, nPlus_notMem_erasedRowSet r k n⟩

/-- Smallest integer $N \ge n$ lying in `(erasedRowSet r k)ᶜ`. -/
noncomputable def nextKeptRow (r : ℕ) (k : Fin 2) (n : ℕ) : ℕ :=
  @Nat.find (fun N ↦ n ≤ N ∧ N ∉ erasedRowSet r k)
    (fun _ ↦ Classical.propDecidable _) (exists_ge_notMem_erasedRowSet r k n)

/-- Lower bound `n ≤ nextKeptRow r k n`. -/
theorem le_nextKeptRow (r : ℕ) (k : Fin 2) (n : ℕ) : n ≤ nextKeptRow r k n :=
  (@Nat.find_spec (fun N ↦ n ≤ N ∧ N ∉ erasedRowSet r k)
    (fun _ ↦ Classical.propDecidable _) (exists_ge_notMem_erasedRowSet r k n)).1

/-- `nextKeptRow r k n` lies outside `erasedRowSet r k`. -/
theorem nextKeptRow_notMem_erasedRowSet (r : ℕ) (k : Fin 2) (n : ℕ) :
    nextKeptRow r k n ∉ erasedRowSet r k :=
  (@Nat.find_spec (fun N ↦ n ≤ N ∧ N ∉ erasedRowSet r k)
    (fun _ ↦ Classical.propDecidable _) (exists_ge_notMem_erasedRowSet r k n)).2

/-- Minimality of `nextKeptRow r k n` among indices $N \ge n$ outside `erasedRowSet r k`. -/
theorem nextKeptRow_le_of_notMem {r : ℕ} {k : Fin 2} {n N : ℕ}
    (hle : n ≤ N) (hN : N ∉ erasedRowSet r k) : nextKeptRow r k n ≤ N :=
  @Nat.find_min' (fun M ↦ n ≤ M ∧ M ∉ erasedRowSet r k)
    (fun _ ↦ Classical.propDecidable _) (exists_ge_notMem_erasedRowSet r k n) N ⟨hle, hN⟩

/-- When $n \notin J_{r;k}$, `nextKeptRow r k n = n`. -/
@[simp] theorem nextKeptRow_eq_self_of_notMem {r : ℕ} {k : Fin 2} {n : ℕ}
    (hn : n ∉ erasedRowSet r k) : nextKeptRow r k n = n :=
  le_antisymm (nextKeptRow_le_of_notMem le_rfl hn) (le_nextKeptRow r k n)

/-- Row-offset index $N_{r;k}^-(n) = N - r \mathcal{F}_k^-(N / r)$, where $N$ is the smallest
integer $\ge n$ in $\mathbb{N}_0 \setminus J_{r;k}$. -/
noncomputable def NMinus (r : ℕ) (k : Fin 2) (n : ℕ) : ℕ :=
  let N := nextKeptRow r k n; ((N : ℤ) - (r : ℤ) * specialFMinus k ((N : ℝ) / r)).toNat

theorem NMinus_def (r : ℕ) (k : Fin 2) (n : ℕ) :
    NMinus r k n = ((nextKeptRow r k n : ℤ) -
      (r : ℤ) * specialFMinus k ((nextKeptRow r k n : ℝ) / r)).toNat := by rfl

private lemma NMinus_eq_nPlusEquiv_symm (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    NMinus r k n =
      (nPlusEquiv r k).symm ⟨nextKeptRow r k n, nextKeptRow_notMem_erasedRowSet r k n⟩ := by rfl

/-- Exact integer formula `(NMinus r k n : ℤ) = N - r * specialFMinus k (N / r)` with
`N = nextKeptRow r k n`. -/
theorem NMinus_coe_int (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    (NMinus r k n : ℤ) =
      (nextKeptRow r k n : ℤ) - (r : ℤ) * specialFMinus k ((nextKeptRow r k n : ℝ) / r) :=
  nPlusEquiv_symm_coe_int r k ⟨nextKeptRow r k n, nextKeptRow_notMem_erasedRowSet r k n⟩

/-- When $n \notin J_{r;k}$, `(NMinus r k n : ℤ) = n - r * specialFMinus k (n / r)`. -/
theorem NMinus_coe_int_of_notMem {r : ℕ} [NeZero r] {k : Fin 2} {n : ℕ}
    (hn : n ∉ erasedRowSet r k) :
    (NMinus r k n : ℤ) = (n : ℤ) - (r : ℤ) * specialFMinus k ((n : ℝ) / r) := by
  rw [NMinus_coe_int, nextKeptRow_eq_self_of_notMem hn]

@[simp] theorem nPlus_NMinus_eq_nextKeptRow (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    nPlus r k (NMinus r k n) = nextKeptRow r k n := by
  rw [NMinus_eq_nPlusEquiv_symm, ← nPlusEquiv_apply_coe, Equiv.apply_symm_apply]

/-- Galois connection equivalence `NMinus r k n ≤ m ↔ n ≤ nPlus r k m`. -/
@[simp, grind =] theorem NMinus_le_iff_le_nPlus (r : ℕ) [NeZero r] (k : Fin 2) (n m : ℕ) :
    NMinus r k n ≤ m ↔ n ≤ nPlus r k m := by
  rw [← (strictMono_nPlus r k).le_iff_le, nPlus_NMinus_eq_nextKeptRow]
  exact ⟨le_trans (le_nextKeptRow r k n),
    fun h ↦ nextKeptRow_le_of_notMem h (nPlus_notMem_erasedRowSet r k m)⟩

/-- `NMinus r k` and `nPlus r k` form a Galois connection on `ℕ`. -/
theorem galoisConnection_NMinus_nPlus (r : ℕ) [NeZero r] (k : Fin 2) :
    GaloisConnection (NMinus r k) (nPlus r k) := NMinus_le_iff_le_nPlus r k

/-- Monotonicity of `NMinus r k`. -/
theorem monotone_NMinus (r : ℕ) [NeZero r] (k : Fin 2) : Monotone (NMinus r k) :=
  (galoisConnection_NMinus_nPlus r k).monotone_l

/-- For all $n \in \mathbb{N}_0$ and $r \ge 1$, `NMinus r k n ≤ n`. -/
theorem NMinus_le_self (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) : NMinus r k n ≤ n :=
  (NMinus_le_iff_le_nPlus r k n n).mpr (lt_nPlus_self r k n).le

/-- Successor upper bound `NMinus r k (n + 1) ≤ n` for $r \ge 1$. -/
theorem NMinus_succ_le_self (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    NMinus r k (n + 1) ≤ n :=
  (NMinus_le_iff_le_nPlus r k (n + 1) n).mpr (lt_nPlus_self r k n)

/-- Strict separation `NMinus p k n < nPlus q k n` for positive block sizes $p, q$. -/
theorem NMinus_lt_nPlus (p q : ℕ) [NeZero p] [NeZero q] (k : Fin 2) (n : ℕ) :
    NMinus p k n < nPlus q k n := lt_of_le_of_lt (NMinus_le_self p k n) (lt_nPlus_self q k n)

@[simp] theorem NMinus_nPlus (r : ℕ) [NeZero r] (k : Fin 2) (n : ℕ) :
    NMinus r k (nPlus r k n) = n := by
  rw [NMinus_eq_nPlusEquiv_symm]
  have h := nextKeptRow_eq_self_of_notMem (nPlus_notMem_erasedRowSet r k n)
  apply (nPlusEquiv r k).injective; ext; simp [h]

/-- When $n \notin J_{r;k}$, `nPlus r k (NMinus r k n) = n`. -/
theorem nPlus_NMinus_of_notMem {r : ℕ} [NeZero r] {k : Fin 2} {n : ℕ}
    (hn : n ∉ erasedRowSet r k) : nPlus r k (NMinus r k n) = n := by
  rw [nPlus_NMinus_eq_nextKeptRow, nextKeptRow_eq_self_of_notMem hn]

private lemma nPlus_zero_small_vals :
    nPlus 2 0 1 = 3 ∧ nPlus 2 0 2 = 6 ∧ nPlus 1 0 2 = 4 ∧ nPlus 1 0 3 = 6 := by
  have hF1 : specialF 1 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 1) (i := 1)).mpr (by norm_num [triNum_def])
  have hF2 : specialF 2 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 2) (i := 1)).mpr (by norm_num [triNum_def])
  have hF3 : specialF 3 = 2 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 3) (i := 2)).mpr (by norm_num [triNum_def])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nPlus_def, specialF_div_natCast 2 1]; simp
  · rw [nPlus_def, specialF_div_natCast 2 2]; simp [hF1]
  · rw [nPlus_def, specialF_div_natCast 1 2]; simp [hF2]
  · rw [nPlus_def, specialF_div_natCast 1 3]; simp [hF3]

/-- Concrete evaluations $N_{2;1}^-(5) = 2$ and $N_{1;1}^-(5) = 3$ at $n = 5$, witnessing
$N_{2;1}^-(5) \neq N_{1;1}^-(5)$. -/
theorem NMinus_two_zero_five_ne_one_zero_five : NMinus 2 0 5 = 2 ∧ NMinus 1 0 5 = 3 := by
  rcases nPlus_zero_small_vals with ⟨h21, h22, h12, h13⟩
  have hle2 : NMinus 2 0 5 ≤ 2 := (NMinus_le_iff_le_nPlus 2 0 5 2).mpr (by omega)
  have hgt2 : ¬ NMinus 2 0 5 ≤ 1 := by rw [NMinus_le_iff_le_nPlus]; omega
  have hle1 : NMinus 1 0 5 ≤ 3 := (NMinus_le_iff_le_nPlus 1 0 5 3).mpr (by omega)
  have hgt1 : ¬ NMinus 1 0 5 ≤ 2 := by rw [NMinus_le_iff_le_nPlus]; omega
  omega

/-- Concrete evaluations $N_{2;1}^-(4) = 2$ and $N_{1;1}^-(4) = 2$ at $n = 4$. -/
theorem NMinus_two_zero_four_eq_one_zero_four : NMinus 2 0 4 = 2 ∧ NMinus 1 0 4 = 2 := by
  rcases nPlus_zero_small_vals with ⟨h21, h22, h12, _⟩
  have hle2 : NMinus 2 0 4 ≤ 2 := (NMinus_le_iff_le_nPlus 2 0 4 2).mpr (by omega)
  have hgt2 : ¬ NMinus 2 0 4 ≤ 1 := by rw [NMinus_le_iff_le_nPlus]; omega
  have heq1 : NMinus 1 0 4 = 2 := by rw [← h12, NMinus_nPlus]
  exact ⟨by omega, heq1⟩

/-! ### 2. Shift Operators $\Lambda_{[r];k}$ and Spectral Relations -/

/-- Superdiagonal growing block $\Lambda_{[i, i + 1]; k}$ of size $(i + 1)r \times (i + 2)r$. -/
def shiftGrowingBlock (r : ℕ) (k : Fin 2) (i : ℕ) :
    Matrix (Fin ((i + 1) * r)) (Fin ((i + 2) * r)) ℝ :=
  Matrix.of fun a b ↦ if (b : ℕ) = (a : ℕ) + (k : ℕ) * r then 1 else 0

theorem shiftGrowingBlock_def (r : ℕ) (k : Fin 2) (i : ℕ) :
    shiftGrowingBlock r k i =
      Matrix.of fun (a : Fin ((i + 1) * r)) (b : Fin ((i + 2) * r)) ↦
        if (b : ℕ) = (a : ℕ) + (k : ℕ) * r then 1 else 0 := by rfl

@[simp, grind =] theorem shiftGrowingBlock_apply (r : ℕ) (k : Fin 2) (i : ℕ)
    (a : Fin ((i + 1) * r)) (b : Fin ((i + 2) * r)) :
    shiftGrowingBlock r k i a b = if (b : ℕ) = (a : ℕ) + (k : ℕ) * r then 1 else 0 := by rfl

/-- Subblock formula for `shiftGrowingBlock`: its $(j, c)$-th $r \times r$ block is $I_r$ when
$c = j + k$ and $0_r$ otherwise. -/
theorem shiftGrowingBlock_subblock (r : ℕ) (k : Fin 2) (i : ℕ)
    (j : Fin (i + 1)) (c : Fin (i + 2)) (u v : Fin r) :
    shiftGrowingBlock r k i
        ⟨(j : ℕ) * r + u, lt_of_lt_of_le (by linarith [u.isLt])
          (Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.isLt))⟩
        ⟨(c : ℕ) * r + v, lt_of_lt_of_le (by linarith [v.isLt])
          (Nat.mul_le_mul_right r (Nat.succ_le_of_lt c.isLt))⟩ =
      if (c : ℕ) = (j : ℕ) + (k : ℕ) ∧ u = v then 1 else 0 := by
  simp only [shiftGrowingBlock_apply, Fin.ext_iff]
  have heq : ((c : ℕ) * r + (v : ℕ) = (j : ℕ) * r + (u : ℕ) + (k : ℕ) * r) ↔
      (c : ℕ) = (j : ℕ) + (k : ℕ) ∧ (u : ℕ) = (v : ℕ) := by
    refine ⟨fun h ↦ ?_, fun ⟨hc, huv⟩ ↦ by rw [hc, huv]; ring⟩
    have hdiv := congr_arg (· / r) (show (c : ℕ) * r + (v : ℕ) =
      ((j : ℕ) + (k : ℕ)) * r + (u : ℕ) by linarith)
    rw [Nat.mul_comm (c : ℕ) r, Nat.mul_add_div u.pos, Nat.div_eq_of_lt v.isLt,
      Nat.mul_comm ((j : ℕ) + (k : ℕ)) r, Nat.mul_add_div u.pos, Nat.div_eq_of_lt u.isLt] at hdiv
    exact ⟨by omega, by nlinarith⟩
  by_cases h : (c : ℕ) = (j : ℕ) + (k : ℕ) ∧ (u : ℕ) = (v : ℕ)
  · rcases h with ⟨hc, huv⟩
    simp only [hc, huv, and_self, ↓reduceIte, ite_eq_left_iff]
    intro hne; exact absurd (by ring) hne
  · simp [h, mt heq.mp h]

/-- Local index of row $n$ inside its growing block `(specialF (n / r : ℕ)).toNat`. -/
noncomputable def growingLocalIdx {r : ℕ} (hr : 0 < r) (n : ℕ) :
    Fin (((specialF (n / r : ℕ)).toNat + 1) * r) :=
  ⟨n - triNum (specialF (n / r : ℕ)).toNat * r, by
    have ⟨_, hhi⟩ := triNum_mul_le_and_lt_of_pos hr n
    rw [triNum_succ, Nat.add_mul] at hhi; omega⟩

/-- Semi-infinite shift matrix $\Lambda_{[r];k} : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$,
with `shiftGrowingBlock r k i` on superdiagonal growing blocks $(i, i + 1)$ and $0$ elsewhere. -/
noncomputable def shiftMatrix (r : ℕ) (k : Fin 2) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n m ↦
    if hr : 0 < r then
      if h : (specialF (m / r : ℕ)).toNat = (specialF (n / r : ℕ)).toNat + 1 then
        shiftGrowingBlock r k (specialF (n / r : ℕ)).toNat (growingLocalIdx hr n)
          (Fin.cast (by rw [h]) (growingLocalIdx hr m))
      else 0
    else 0

private lemma shiftMatrix_raw_apply (r : ℕ) (k : Fin 2) (n m : ℕ) :
    shiftMatrix r k n m =
      if hr : 0 < r then
        if h : (specialF (m / r : ℕ)).toNat = (specialF (n / r : ℕ)).toNat + 1 then
          shiftGrowingBlock r k (specialF (n / r : ℕ)).toNat (growingLocalIdx hr n)
            (Fin.cast (by rw [h]) (growingLocalIdx hr m))
        else 0
      else 0 := by rfl

private lemma specialF_growingBlock_offset {r i : ℕ} (hr : 0 < r) (a : Fin ((i + 1) * r)) :
    (specialF ((triNum i * r + a) / r : ℕ)).toNat = i := by
  have halt : (a : ℕ) / r < i + 1 := (Nat.div_lt_iff_lt_mul hr).mpr a.isLt
  rw [Nat.mul_comm, Nat.mul_add_div hr, specialF_eq_natCast_iff.mpr
    ⟨by exact_mod_cast Nat.le_add_right _ _,
     by exact_mod_cast (by rw [triNum_succ]; omega :
       triNum i + (a : ℕ) / r < triNum (i + 1))⟩, Int.toNat_natCast]

/-- The $(i, i + 1)$-th growing block of `shiftMatrix r k` is `shiftGrowingBlock r k i`. -/
@[simp, grind =] theorem growingBlock_shiftMatrix_succ (r : ℕ) (k : Fin 2) (i : ℕ) :
    growingBlock r r (shiftMatrix r k) i (i + 1) = shiftGrowingBlock r k i := by
  ext a b; rw [growingBlock_apply, shiftMatrix_raw_apply]
  split_ifs with hr hblk
  · simp only [shiftGrowingBlock_apply, growingLocalIdx, Fin.val_cast,
      specialF_growingBlock_offset hr a, specialF_growingBlock_offset hr b,
      Nat.add_sub_cancel_left]
  · exfalso
    rw [specialF_growingBlock_offset hr a, specialF_growingBlock_offset hr b] at hblk
    exact hblk rfl
  · have hr0 : r = 0 := by omega
    subst hr0; exact Fin.elim0 (Nat.mul_zero (i + 1) ▸ a)

/-- Every off-superdiagonal growing block $(i, j)$ ($j \neq i + 1$) of `shiftMatrix r k` is $0$. -/
theorem growingBlock_shiftMatrix_of_ne (r : ℕ) (k : Fin 2) {i j : ℕ} (hne : j ≠ i + 1) :
    growingBlock r r (shiftMatrix r k) i j = 0 := by
  ext a b; rw [growingBlock_apply, shiftMatrix_raw_apply, Matrix.zero_apply]
  split_ifs with hr hblk
  · exfalso
    rw [specialF_growingBlock_offset hr a, specialF_growingBlock_offset hr b] at hblk
    exact hne hblk
  · rfl
  · rfl

/-- Position of the $1$s in $\Lambda_{[r];k}$: entry $(n, m)$ equals $1$ if $m = n_{r;k}^+(n)$
and $0$ otherwise. -/
@[simp, grind =] theorem shiftMatrix_apply (r : ℕ) [NeZero r] (k : Fin 2) (n m : ℕ) :
    shiftMatrix r k n m = if m = nPlus r k n then 1 else 0 := by
  have hr : 0 < r := NeZero.pos r
  have ⟨hn_lo, hn_hi⟩ := triNum_mul_le_and_lt_of_pos hr n
  set i := (specialF (n / r : ℕ)).toNat
  have hi_real : (specialF ((n : ℝ) / r)).toNat = i := by rw [specialF_div_natCast r n]
  have hnPlus_eq : nPlus r k n = triNum (i + 1) * r + (n - triNum i * r + (k : ℕ) * r) := by
    rw [nPlus_def, hi_real, triNum_succ, show (triNum i + (i + 1)) * r =
      triNum i * r + r * i + r by ring, show ((k : ℕ) + 1) * r = (k : ℕ) * r + r by ring]; omega
  rw [shiftMatrix_raw_apply, dite_eq_left_of_eq_true (eq_true hr)]
  by_cases hblk : (specialF (m / r : ℕ)).toNat = i + 1
  · rw [dite_eq_left_of_eq_true (eq_true hblk)]
    simp only [shiftGrowingBlock_apply, growingLocalIdx, Fin.val_cast, hblk]
    change (if m - triNum (i + 1) * r = n - triNum i * r + (k : ℕ) * r then (1 : ℝ) else 0) =
      if m = nPlus r k n then 1 else 0
    have ⟨hm_lo, _⟩ := triNum_mul_le_and_lt_of_pos hr m; rw [hblk] at hm_lo
    by_cases hm_eq : m = nPlus r k n
    · simp only [hm_eq, show nPlus r k n - triNum (i + 1) * r = n - triNum i * r + (k : ℕ) * r by
        rw [hnPlus_eq]; omega, ↓reduceIte]
    · simp only [show m - triNum (i + 1) * r ≠ n - triNum i * r + (k : ℕ) * r from fun h ↦
        hm_eq (by rw [hnPlus_eq]; omega), hm_eq, ↓reduceIte]
  · rw [dite_eq_right_of_eq_false (eq_false hblk)]
    have hm_ne : m ≠ nPlus r k n := by
      rintro rfl; apply hblk
      have ha_lt : n - triNum i * r + (k : ℕ) * r < (i + 2) * r := by
        have hk_r : (k : ℕ) * r ≤ 1 * r := Nat.mul_le_mul_right r (Nat.le_of_lt_succ k.isLt)
        rw [triNum_succ, Nat.add_mul] at hn_hi
        rw [show (i + 2) * r = (i + 1) * r + 1 * r by ring]; omega
      rw [hnPlus_eq]
      exact specialF_growingBlock_offset hr ⟨n - triNum i * r + (k : ℕ) * r, ha_lt⟩
    simp only [hm_ne, ↓reduceIte]

/-- Columns indexed by $m \in J_{r;k}$ of `shiftMatrix r k` vanish identically. -/
theorem shiftMatrix_eq_zero_of_mem_erasedRowSet {r : ℕ} [NeZero r] {k : Fin 2} {m : ℕ}
    (hm : m ∈ erasedRowSet r k) (n : ℕ) : shiftMatrix r k n m = 0 := by
  rw [shiftMatrix_apply]
  have hne : m ≠ nPlus r k n := fun h ↦ nPlus_notMem_erasedRowSet r k n (h ▸ hm)
  simp only [hne, ↓reduceIte]

/-- Position of the $1$s in $\Lambda_{[r];k}^\top$: entry $(m, n)$ is $1$ iff $m = n_{r;k}^+(n)$. -/
@[grind =] theorem shiftMatrix_transpose_apply (r : ℕ) [NeZero r] (k : Fin 2) (m n : ℕ) :
    (shiftMatrix r k)ᵀ m n = if m = nPlus r k n then 1 else 0 := by
  rw [Matrix.transpose_apply, shiftMatrix_apply]

/-- Subdiagonal growing-block structure of $\Lambda_{[r];k}^\top$. -/
theorem growingBlock_shiftMatrix_transpose (r : ℕ) (k : Fin 2) (i : ℕ) :
    growingBlock r r (shiftMatrix r k)ᵀ (i + 1) i = (shiftGrowingBlock r k i)ᵀ ∧
      ∀ a b : ℕ, a ≠ b + 1 → growingBlock r r (shiftMatrix r k)ᵀ a b = 0 := by
  refine ⟨by rw [← growingBlock_transpose, growingBlock_shiftMatrix_succ], fun a b hab ↦ ?_⟩
  rw [← growingBlock_transpose, growingBlock_shiftMatrix_of_ne r k hab, Matrix.transpose_zero]

/-- Every row of `shiftMatrix r k` has finite support. -/
theorem finite_rowSupport_shiftMatrix (r : ℕ) (k : Fin 2) (n : ℕ) :
    {m : ℕ | shiftMatrix r k n m ≠ 0}.Finite := by
  refine Set.Subsingleton.finite fun m₁ hm₁ m₂ hm₂ ↦ ?_
  by_cases hr : r = 0
  · subst hr; rw [Set.mem_ofPred_eq, shiftMatrix_raw_apply] at hm₁; simp at hm₁
  · have : NeZero r := ⟨hr⟩
    rw [Set.mem_ofPred_eq, shiftMatrix_apply] at hm₁ hm₂
    have h₁ : m₁ = nPlus r k n := by by_contra h; simp [h] at hm₁
    have h₂ : m₂ = nPlus r k n := by by_contra h; simp [h] at hm₂
    exact h₁.trans h₂.symm

/-- Every column of `shiftMatrix r k` has finite support. -/
theorem finite_colSupport_shiftMatrix (r : ℕ) (k : Fin 2) (m : ℕ) :
    {n : ℕ | shiftMatrix r k n m ≠ 0}.Finite := by
  refine Set.Subsingleton.finite fun n₁ hn₁ n₂ hn₂ ↦ ?_
  by_cases hr : r = 0
  · subst hr; rw [Set.mem_ofPred_eq, shiftMatrix_raw_apply] at hn₁; simp at hn₁
  · have : NeZero r := ⟨hr⟩
    rw [Set.mem_ofPred_eq, shiftMatrix_apply] at hn₁ hn₂
    have h₁ : m = nPlus r k n₁ := by by_contra h; simp [h] at hn₁
    have h₂ : m = nPlus r k n₂ := by by_contra h; simp [h] at hn₂
    exact (strictMono_nPlus r k).injective (h₁.symm.trans h₂)

/-- The $i$-th $(i + 1)r \times r$ growing block of `monomialMatrix r`. -/
noncomputable def monomialGrowingBlock (r : ℕ) (i : ℕ) :
    Matrix (Fin ((i + 1) * r)) (Fin r) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a b ↦ monomialMatrix r (triNum i * r + a) b

theorem monomialGrowingBlock_def (r : ℕ) (i : ℕ) :
    monomialGrowingBlock r i =
      Matrix.of fun (a : Fin ((i + 1) * r)) (b : Fin r) ↦
        monomialMatrix r (triNum i * r + a) b := by rfl

@[simp, grind =] theorem monomialGrowingBlock_apply (r : ℕ) (i : ℕ)
    (a : Fin ((i + 1) * r)) (b : Fin r) :
    monomialGrowingBlock r i a b = monomialMatrix r (triNum i * r + a) b := by rfl

/-- Finite growing-block spectral relation:
$\Lambda_{[i, i + 1]; k} X_{[r], [i + 1]}(\boldsymbol{x}) = x_k X_{[r], [i]}(\boldsymbol{x})$. -/
theorem shiftGrowingBlock_mul_monomialGrowingBlock (r : ℕ) (k : Fin 2) (i : ℕ) :
    (shiftGrowingBlock r k i).map MvPolynomial.C * monomialGrowingBlock r (i + 1) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • monomialGrowingBlock r i := by
  refine Matrix.ext fun a b ↦ ?_
  have hr : 0 < r := b.pos; have hk_le : (k : ℕ) ≤ 1 := Nat.le_of_lt_succ k.isLt
  let c : Fin ((i + 2) * r) := ⟨(a : ℕ) + (k : ℕ) * r, by have := a.isLt; nlinarith⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, shiftGrowingBlock_apply, Matrix.smul_apply,
    monomialGrowingBlock_apply, smul_eq_mul]; rw [Finset.sum_eq_single c]
  · simp only [c, ↓reduceIte, map_one, one_mul, monomialMatrix_apply]
    rw [show (triNum (i + 1) * r + ((a : ℕ) + (k : ℕ) * r)) % r = (triNum i * r + (a : ℕ)) % r by
      rw [show triNum (i + 1) * r + ((a : ℕ) + (k : ℕ) * r) =
        (a : ℕ) + (triNum (i + 1) + (k : ℕ)) * r by ring,
        show triNum i * r + (a : ℕ) = (a : ℕ) + triNum i * r by ring,
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]]
    split_ifs with hab
    · set d := (a : ℕ) / r
      have hj_lt : d < i + 1 := (Nat.div_lt_iff_lt_mul hr).mpr a.isLt
      have hdiv₁ : (triNum i * r + (a : ℕ)) / r = triNum i + d := by
        rw [Nat.mul_comm, Nat.mul_add_div hr]
      have hdiv₂ : (triNum (i + 1) * r + ((a : ℕ) + (k : ℕ) * r)) / r =
          triNum (i + 1) + (d + (k : ℕ)) := by
        rw [show triNum (i + 1) * r + ((a : ℕ) + (k : ℕ) * r) =
          r * (triNum (i + 1) + (k : ℕ)) + (a : ℕ) by ring, Nat.mul_add_div hr]
        change triNum (i + 1) + (k : ℕ) + d = triNum (i + 1) + (d + (k : ℕ)); omega
      rw [(grlexRel_iff_grlexEquiv_symm _ _ _).mp ((grlexRel_iff _ _ _).mpr ⟨by omega, hdiv₁⟩),
        (grlexRel_iff_grlexEquiv_symm _ _ _).mp ((grlexRel_iff _ _ _).mpr ⟨by omega, hdiv₂⟩)]
      dsimp only
      rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · rw [show i + 1 - (d + (0 : Fin 2).val) = i - d + 1 by simp; omega,
          show d + (0 : Fin 2).val = d by simp, pow_succ]; ring
      · rw [show i + 1 - (d + (1 : Fin 2).val) = i - d by simp,
          show d + (1 : Fin 2).val = d + 1 by simp, pow_succ]; ring
    · rw [mul_zero]
  · intro d _ hdc
    simp only [show (d : ℕ) ≠ (a : ℕ) + (k : ℕ) * r from fun h ↦ hdc (Fin.ext h),
      ↓reduceIte, map_zero, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Semi-infinite polynomial spectral identity
$\Lambda_{[r];k} X_{[r]}(\boldsymbol{x}) = x_k X_{[r]}(\boldsymbol{x})$. -/
theorem shiftMatrix_mul_monomialMatrix (r : ℕ) (k : Fin 2) (n : ℕ) (b : Fin r) :
    (∑ᶠ m : ℕ, MvPolynomial.C (shiftMatrix r k n m) * monomialMatrix r m b) =
      MvPolynomial.X k * monomialMatrix r n b := by
  have : NeZero r := ⟨b.pos.ne'⟩; rw [finsum_eq_single _ (nPlus r k n)]
  · simp only [shiftMatrix_apply, ↓reduceIte, map_one, one_mul, monomialMatrix_apply, nPlus_mod]
    split_ifs with hmod
    · rw [grlexEquiv_symm_nPlus_div]
      set p := grlexEquiv.symm (n / r); have hp : p.1.2 ≤ p.1.1 := p.2; dsimp only
      rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · rw [show p.1.1 + 1 - (p.1.2 + (0 : Fin 2).val) = p.1.1 - p.1.2 + 1 by simp; omega,
          show p.1.2 + (0 : Fin 2).val = p.1.2 by simp, pow_succ]; ring
      · rw [show p.1.1 + 1 - (p.1.2 + (1 : Fin 2).val) = p.1.1 - p.1.2 by simp,
          show p.1.2 + (1 : Fin 2).val = p.1.2 + 1 by simp, pow_succ]; ring
    · rw [mul_zero]
  · intro m hm; simp only [shiftMatrix_apply, hm, ↓reduceIte, map_zero, zero_mul]

/-- Evaluated real spectral identity
$\Lambda_{[r];k} X_{[r]}(\boldsymbol{x}) = x_k X_{[r]}(\boldsymbol{x})$. -/
theorem shiftMatrix_mul_monomialMatrixEval (r : ℕ) (k : Fin 2) (x : ℝ × ℝ) (n : ℕ) (b : Fin r) :
    (∑ᶠ m : ℕ, shiftMatrix r k n m * monomialMatrixEval r x m b) =
      (![x.1, x.2] k) * monomialMatrixEval r x n b := by
  have : NeZero r := ⟨b.pos.ne'⟩
  have hpoly := congr_arg (MvPolynomial.eval ![x.1, x.2]) (shiftMatrix_mul_monomialMatrix r k n b)
  rw [finsum_eq_single _ (nPlus r k n)] at hpoly ⊢
  · simp only [shiftMatrix_apply, ↓reduceIte, map_one, one_mul, map_mul, MvPolynomial.eval_X]
      at hpoly
    simpa [shiftMatrix_apply, monomialMatrixEval_apply] using hpoly
  · intro m hm; simp only [shiftMatrix_apply, hm, ↓reduceIte, zero_mul]
  · intro m hm; simp only [shiftMatrix_apply, hm, ↓reduceIte, map_zero, zero_mul]

end Papers.arxiv_2507_17694
