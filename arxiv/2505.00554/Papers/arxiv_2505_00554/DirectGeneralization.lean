module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00554.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (Generalization Sketch): Mixed-Radix Inverse Kronecker Map and Quotient Decomposition

Formalization of the *Generalizing and Reducing Rounds (Sketch)* subsection of Malcom Mohamed,
*Protocols for Univariate Sumcheck* (`arXiv:2505.00554`, `main.tex:902-980`):

- Mixed-radix bases `kronBase t j = 2 ^ (∑_{l < j} t l)` (`main.tex:906`) and mixed-radix
  inverse Kronecker map `kron t f` (`main.tex:909`).
- Mixed-radix Kronecker evaluation identity `eval_eq_eval_kron_pow` (`main.tex:913-917`).
- Generalized Round-1 sumcheck consistency `generalized_direct_round_sum` (`main.tex:923-925`).
- Existence and uniqueness of the quotient decomposition Eq. (7) (`eq:quotients`,
  `main.tex:939-941`): `kron_quotient_decomposition` and `kron_quotient_decomposition_unique`.
- Triangular schedule `t_j = j` round count `triangular_sum_eq` (`main.tex:965-970`) and linear
  prover work bound `triangular_work_sum_lt` (`∑_{j=1}^c 2^(j - j(j-1)/2) < 5.3`,
  `main.tex:974-979`).
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial
open scoped BigOperators

section MixedRadixKronecker

variable {F : Type*} [Field F]

/-- Mixed-radix base `b_j = 2 ^ (∑_{l < j} t_l)` (`main.tex:906`): `b_0 = 1`, `b_1 = 2^{t_0}`,
etc. -/
def kronBase {c : ℕ} (t : Fin c → ℕ) (j : Fin c) : ℕ :=
  2 ^ (∑ l ∈ Finset.univ.filter (· < j), t l)

/-- `kronBase t 0 = 1`. -/
theorem kronBase_zero {c : ℕ} (t : Fin (c + 1) → ℕ) : kronBase t 0 = 1 := by
  rw [kronBase]
  have hemp : Finset.univ.filter (· < (0 : Fin (c + 1))) = ∅ := by
    ext l; simp
  rw [hemp, Finset.sum_empty, pow_zero]

/-- `kronBase t j.succ = 2 ^ (t 0) * kronBase (Fin.tail t) j`. -/
theorem kronBase_succ {c : ℕ} (t : Fin (c + 1) → ℕ) (j : Fin c) :
    kronBase t j.succ = 2 ^ (t 0) * kronBase (Fin.tail t) j := by
  rw [kronBase, kronBase, ← pow_add]
  congr 1
  have hsplit : Finset.univ.filter (· < j.succ) =
      insert (0 : Fin (c + 1)) ((Finset.univ.filter (· < j)).image Fin.succ) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    induction l using Fin.cases with
    | zero => simp
    | succ l => simp [Fin.succ_lt_succ_iff]
  rw [hsplit, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
  rfl

/-- `kronBase t (Fin.castSucc j) = kronBase (Fin.init t) j`. -/
theorem kronBase_castSucc {c : ℕ} (t : Fin (c + 1) → ℕ) (j : Fin c) :
    kronBase t j.castSucc = kronBase (Fin.init t) j := by
  rw [kronBase, kronBase]
  congr 1
  have himg : Finset.univ.filter (· < j.castSucc) =
      (Finset.univ.filter (· < j)).image Fin.castSucc := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hlt
      have hl : l.val < c := lt_trans hlt j.isLt
      exact ⟨⟨l.val, hl⟩, hlt, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
  rfl

/-- `kronBase t (Fin.last c) = 2 ^ (∑ j : Fin c, Fin.init t j)`. -/
theorem kronBase_last {c : ℕ} (t : Fin (c + 1) → ℕ) :
    kronBase t (Fin.last c) = 2 ^ (∑ j : Fin c, Fin.init t j) := by
  rw [kronBase]
  congr 1
  have himg : Finset.univ.filter (· < Fin.last c) =
      (Finset.univ : Finset (Fin c)).image Fin.castSucc := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hlt; exact ⟨⟨l.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩; exact a.isLt
  rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
  rfl

/-- `kronBase t j * 2 ^ (t j) ≤ kronBase t (Fin.last c)` for every `j < Fin.last c`. -/
theorem kronBase_mul_pow_le_last {c : ℕ} (t : Fin (c + 1) → ℕ) (j : Fin c) :
    kronBase t j.castSucc * 2 ^ (t j.castSucc) ≤ kronBase t (Fin.last c) := by
  rw [kronBase_castSucc, kronBase_last, kronBase, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hmem : j ∉ Finset.univ.filter (· < j) := by simp
  have hsub : insert j (Finset.univ.filter (· < j)) ⊆ Finset.univ := Finset.subset_univ _
  calc (∑ l ∈ Finset.univ.filter (· < j), Fin.init t l) + t j.castSucc
      = ∑ l ∈ insert j (Finset.univ.filter (· < j)), Fin.init t l := by
        rw [Finset.sum_insert hmem, add_comm]; rfl
    _ ≤ ∑ l : Fin c, Fin.init t l := Finset.sum_le_sum_of_subset hsub

/-- Mixed-radix bijection between digit tuples `(j : Fin c) → Fin (2 ^ (t j))` and
`Fin (2 ^ (∑ j, t j))` (`main.tex:915-918`). -/
def mixedRadixEquiv : ∀ {c : ℕ} (t : Fin c → ℕ),
    ((j : Fin c) → Fin (2 ^ (t j))) ≃ Fin (2 ^ (∑ j : Fin c, t j))
  | 0, _ =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ j => j.elim0
      left_inv := fun idx => funext fun j => j.elim0
      right_inv := fun n => Fin.ext (by simp [Fin.eq_zero n]) }
  | c + 1, t =>
    let ih := mixedRadixEquiv (Fin.tail t)
    have hsum : ∑ j : Fin (c + 1), t j = t 0 + ∑ j : Fin c, Fin.tail t j :=
      Fin.sum_univ_succ t
    have hpow : 2 ^ (∑ j : Fin (c + 1), t j) = 2 ^ (t 0) * 2 ^ (∑ j : Fin c, Fin.tail t j) := by
      rw [hsum, pow_add]
    { toFun := fun idx =>
        let lo := (idx 0).val
        let hi := (ih (Fin.tail idx)).val
        ⟨lo + 2 ^ (t 0) * hi, by
          rw [hpow]
          have hlo := (idx 0).isLt
          have hhi := (ih (Fin.tail idx)).isLt
          have h1 : lo + 2 ^ (t 0) * hi < 2 ^ (t 0) * (hi + 1) := by nlinarith
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hhi)⟩
      invFun := fun n =>
        let lo : Fin (2 ^ (t 0)) := ⟨n.val % 2 ^ (t 0), Nat.mod_lt _ (by positivity)⟩
        let hi : Fin (2 ^ (∑ j : Fin c, Fin.tail t j)) :=
          ⟨n.val / 2 ^ (t 0), by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            exact lt_of_lt_of_eq n.isLt (by rw [hpow, mul_comm])⟩
        Fin.cons lo (ih.symm hi)
      left_inv := fun idx => by
        funext j
        have hmod : ((idx 0).val + 2 ^ (t 0) * (ih (Fin.tail idx)).val) % 2 ^ (t 0) =
            (idx 0).val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (idx 0).isLt]
        have hdiv : ((idx 0).val + 2 ^ (t 0) * (ih (Fin.tail idx)).val) / 2 ^ (t 0) =
            (ih (Fin.tail idx)).val := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (idx 0).isLt, zero_add]
        induction j using Fin.cases with
        | zero => exact Fin.ext hmod
        | succ j =>
          have hhi : (⟨((idx 0).val + 2 ^ (t 0) * (ih (Fin.tail idx)).val) / 2 ^ (t 0),
              by
                rw [Nat.div_lt_iff_lt_mul (by positivity)]
                have hlo := (idx 0).isLt
                have hhi' := (ih (Fin.tail idx)).isLt
                have h1 : (idx 0).val + 2 ^ (t 0) * (ih (Fin.tail idx)).val <
                    2 ^ (t 0) * ((ih (Fin.tail idx)).val + 1) := by nlinarith
                have h2 := lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hhi')
                simpa [mul_comm] using h2⟩ :
              Fin (2 ^ (∑ j : Fin c, Fin.tail t j))) = ih (Fin.tail idx) := Fin.ext hdiv
          change (ih.symm _) j = idx j.succ
          rw [hhi]
          exact congrFun (ih.symm_apply_apply (Fin.tail idx)) j
      right_inv := fun n => by
        apply Fin.ext
        change n.val % 2 ^ (t 0) + 2 ^ (t 0) * (ih (ih.symm _)).val = n.val
        rw [ih.apply_symm_apply]
        dsimp only
        rw [add_comm, Nat.div_add_mod] }

/-- Explicit mixed-radix value formula:
`(mixedRadixEquiv t idx).val = ∑ j : Fin c, kronBase t j * (idx j).val`. -/
theorem val_mixedRadixEquiv : ∀ {c : ℕ} (t : Fin c → ℕ) (idx : (j : Fin c) → Fin (2 ^ (t j))),
    (mixedRadixEquiv t idx).val = ∑ j : Fin c, kronBase t j * (idx j).val
  | 0, _, _ => by simp [mixedRadixEquiv]
  | c + 1, t, idx => by
    change (idx 0).val + 2 ^ (t 0) * (mixedRadixEquiv (Fin.tail t) (Fin.tail idx)).val = _
    rw [val_mixedRadixEquiv (Fin.tail t) (Fin.tail idx), Fin.sum_univ_succ, kronBase_zero, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kronBase_succ, mul_assoc]
    rfl

/-- **Generalized mixed-radix inverse Kronecker polynomial** `κ[f]` (`main.tex:909`):
`κ[f](x₁, ..., x_c) = ∑ idx, f[∑ j, b_j * idx j] * ∏ j, x_j^{idx j}`. -/
noncomputable def kron {c : ℕ} (t : Fin c → ℕ) (f : Polynomial F) : MvPolynomial (Fin c) F :=
  ∑ idx : (j : Fin c) → Fin (2 ^ (t j)),
    MvPolynomial.C (f.coeff (∑ j : Fin c, kronBase t j * (idx j).val)) *
      ∏ j : Fin c, MvPolynomial.X j ^ (idx j).val

/-- Evaluation formula for `kron t f`. -/
theorem eval_kron {c : ℕ} (t : Fin c → ℕ) (f : Polynomial F) (x : Fin c → F) :
    MvPolynomial.eval x (kron t f) =
      ∑ idx : (j : Fin c) → Fin (2 ^ (t j)),
        f.coeff (∑ j : Fin c, kronBase t j * (idx j).val) * ∏ j : Fin c, x j ^ (idx j).val := by
  simp [kron, map_sum, map_mul, map_prod, map_pow]

/-- **Mixed-radix Kronecker identity** (`main.tex:913-917`): whenever `f.degree < 2 ^ (∑ j, t j)`
(in particular when `m ≤ ∑ j, t j` and `f.degree < 2 ^ m`),
`f(x) = κ[f](x^{b_1}, ..., x^{b_c})` for all `x : F`. -/
theorem eval_eq_eval_kron_pow {c : ℕ} {t : Fin c → ℕ} {f : Polynomial F}
    (hf : f.degree < (2 ^ (∑ j : Fin c, t j) : ℕ)) (x : F) :
    f.eval x = MvPolynomial.eval (fun j : Fin c => x ^ kronBase t j) (kron t f) := by
  have hnat : f.natDegree < 2 ^ (∑ j : Fin c, t j) := by
    by_cases h0 : f = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hf
      exact_mod_cast hf
  rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range, eval_kron]
  refine (Fintype.sum_equiv (mixedRadixEquiv t) _ _ fun idx => ?_).symm
  rw [val_mixedRadixEquiv]
  congr 1
  calc ∏ j : Fin c, (x ^ kronBase t j) ^ (idx j).val
      = ∏ j : Fin c, x ^ (kronBase t j * (idx j).val) :=
        Finset.prod_congr rfl fun j _ => (pow_mul x _ _).symm
    _ = x ^ (∑ j : Fin c, kronBase t j * (idx j).val) := Finset.prod_pow_eq_pow_sum ..

/-- **Generalized Round-1 sumcheck check (`main.tex:923-925`)**: for `t : Fin (c + 1) → ℕ` with
`t 0 ≤ m ≤ ∑ j, t j`, primitive `2^m`-th root `w`, and `deg(f_k) < 2^m`, summing the generalized
round polynomial `p₁(y)` over `y ∈ {w^(2^(m - t 0) * j) | j < 2^(t 0)}` equals
`∑_{i < 2^m} g(f₁(w^i), ..., f_q(w^i))`. -/
theorem generalized_direct_round_sum {c q m : ℕ} {t : Fin (c + 1) → ℕ}
    (ht0 : t 0 ≤ m) (htm : m ≤ ∑ j : Fin (c + 1), t j) {w : F} (hw : IsPrimitiveRoot w (2 ^ m))
    (g : MvPolynomial (Fin q) F) {f : Fin q → Polynomial F}
    (hf : ∀ k, (f k).degree < (2 ^ m : ℕ)) :
    (∑ j : Fin (2 ^ (t 0)),
      ∑ i : Fin (2 ^ (m - t 0)),
        MvPolynomial.eval
          (fun k =>
            MvPolynomial.eval
              (Fin.cons (w ^ (2 ^ (m - t 0) * j.val) * w ^ i.val)
                (fun r : Fin c => (w ^ i.val) ^ kronBase t r.succ))
              (kron t (f k)))
          g) =
      ∑ a : Fin (2 ^ m), MvPolynomial.eval (fun k => (f k).eval (w ^ a.val)) g := by
  have hpow : 2 ^ m = 2 ^ (m - t 0) * 2 ^ (t 0) := by
    rw [← pow_add, Nat.sub_add_cancel ht0]
  let e : Fin (2 ^ (t 0)) × Fin (2 ^ (m - t 0)) ≃ Fin (2 ^ m) :=
    { toFun := fun ji =>
        ⟨2 ^ (m - t 0) * ji.1.val + ji.2.val, by
          rw [hpow]
          have h1 : 2 ^ (m - t 0) * ji.1.val + ji.2.val < 2 ^ (m - t 0) * (ji.1.val + 1) := by
            have := ji.2.isLt; nlinarith
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ ji.1.isLt)⟩
      invFun := fun a =>
        (⟨a.val / 2 ^ (m - t 0), by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          exact lt_of_lt_of_eq a.isLt (by rw [hpow, mul_comm])⟩,
         ⟨a.val % 2 ^ (m - t 0), Nat.mod_lt _ (by positivity)⟩)
      left_inv := fun ji => by
        ext
        · simp only [Nat.mul_add_div (by positivity : 0 < 2 ^ (m - t 0)),
            Nat.div_eq_of_lt ji.2.isLt, add_zero]
        · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ji.2.isLt]
      right_inv := fun a => Fin.ext (Nat.div_add_mod a.val (2 ^ (m - t 0))) }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨j, i⟩ => ?_
  refine congrArg (fun x => MvPolynomial.eval x g) (funext fun k => ?_)
  have hfk : (f k).degree < (2 ^ (∑ l : Fin (c + 1), t l) : ℕ) :=
    (hf k).trans_le (WithBot.coe_le_coe.mpr (Nat.pow_le_pow_right (by omega) htm))
  rw [eval_eq_eval_kron_pow hfk (w ^ (e (j, i)).val)]
  refine congrArg (fun x => MvPolynomial.eval x (kron t (f k))) (funext fun l => ?_)
  induction l using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, kronBase_zero, pow_one, e, Equiv.coe_fn_mk, pow_add]
  | succ r =>
    simp only [Fin.cons_succ, e, Equiv.coe_fn_mk]
    rw [kronBase_succ, pow_add, mul_pow]
    have hkill : (w ^ (2 ^ (m - t 0) * j.val)) ^ (2 ^ (t 0) * kronBase (Fin.tail t) r) = 1 := by
      have hexp : 2 ^ (m - t 0) * j.val * (2 ^ (t 0) * kronBase (Fin.tail t) r) =
          2 ^ m * (j.val * kronBase (Fin.tail t) r) := by
        rw [hpow]; ring
      rw [← pow_mul, hexp, pow_mul, hw.pow_eq_one, one_pow]
    rw [hkill, one_mul]

/-- Helper: `X ^ a - C z` divides `(X ^ a) ^ k - C (z ^ k)` in `F[X]`. -/
private theorem X_pow_sub_C_dvd_pow_sub (a k : ℕ) (z : F) :
    ∃ q : Polynomial F,
      (Polynomial.X ^ a : Polynomial F) ^ k - Polynomial.C (z ^ k) =
        q * (Polynomial.X ^ a - Polynomial.C z) := by
  have hdvd : (Polynomial.X ^ a - Polynomial.C z) ∣
      ((Polynomial.X ^ a : Polynomial F) ^ k - (Polynomial.C z) ^ k) :=
    sub_dvd_pow_sub_pow (Polynomial.X ^ a) (Polynomial.C z) k
  rw [← map_pow] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, by rw [hq, mul_comm]⟩

/-- **Equation (7) — Quotient Decomposition Existence (`eq:quotients`, `main.tex:939-941`)**:
for any `t : Fin c → ℕ`, `f : Polynomial F` with `f.degree < 2 ^ (∑ j, t j)`, and `z : Fin c → F`,
there exist polynomials `q : Fin c → Polynomial F` with `(q j * (X^{b_j} - z_j)).degree <
b_j * 2^{t_j}` such that
`f = C (κ[f](z)) + ∑ j, q_j * (X^{b_j} - C (z_j))`. -/
theorem kron_quotient_decomposition : ∀ {c : ℕ} (t : Fin c → ℕ) (f : Polynomial F)
    (_hf : f.degree < (2 ^ (∑ j : Fin c, t j) : ℕ)) (z : Fin c → F),
    ∃ q : Fin c → Polynomial F,
      f = Polynomial.C (MvPolynomial.eval z (kron t f)) +
        ∑ j : Fin c, q j * (Polynomial.X ^ kronBase t j - Polynomial.C (z j)) ∧
      ∀ j : Fin c,
        (q j * (Polynomial.X ^ kronBase t j - Polynomial.C (z j))).degree <
          ((kronBase t j * 2 ^ (t j) : ℕ) : WithBot ℕ)
  | 0, t, f, hf, z => by
    refine ⟨Fin.elim0, ?_, fun j => j.elim0⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [eval_kron]
    have h1 : (Finset.univ : Finset ((j : Fin 0) → Fin (2 ^ (t j)))) = {fun j => j.elim0} := by
      ext x; simp [funext_iff]
    rw [h1, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, mul_one]
    ext n
    rcases n with _ | n
    · simp
    · simp only [Polynomial.coeff_C_succ]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (hf.trans_le (WithBot.coe_le_coe.mpr (by simp)))
  | c + 1, t, f, hf, z => by
    let t' : Fin c → ℕ := Fin.init t
    let z' : Fin c → F := Fin.init z
    let N : ℕ := 2 ^ (∑ j : Fin c, t' j)
    let M : ℕ := 2 ^ (t (Fin.last c))
    have hsum : ∑ j : Fin (c + 1), t j = (∑ j : Fin c, t' j) + t (Fin.last c) :=
      Fin.sum_univ_castSucc t
    have hNM : 2 ^ (∑ j : Fin (c + 1), t j) = N * M := by rw [hsum, pow_add]
    have hbLast : kronBase t (Fin.last c) = N := kronBase_last t
    have hnat : f.natDegree < N * M := by
      by_cases h0 : f = 0
      · simp [h0, N, M]
      · rw [Polynomial.degree_eq_natDegree h0, hNM] at hf
        exact_mod_cast hf
    let slice (k : Fin M) : Polynomial F :=
      ∑ u : Fin N, Polynomial.C (f.coeff (u.val + N * k.val)) * Polynomial.X ^ u.val
    let r : Polynomial F := ∑ k : Fin M, Polynomial.C (z (Fin.last c) ^ k.val) * slice k
    have hr_deg : r.degree < (N : ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun k _ => ?_
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      have hs : (slice k).degree < (N : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun u _ => ?_
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have hle : (Polynomial.C (f.coeff (u.val + N * k.val))).degree +
            (Polynomial.X ^ u.val : Polynomial F).degree ≤ (u.val : WithBot ℕ) := by
          calc (Polynomial.C (f.coeff (u.val + N * k.val))).degree +
                (Polynomial.X ^ u.val : Polynomial F).degree
              ≤ (0 : WithBot ℕ) + (u.val : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le u.val)
            _ = (u.val : WithBot ℕ) := zero_add _
        exact hle.trans_lt (WithBot.coe_lt_coe.mpr u.isLt)
      have h0 : (0 : WithBot ℕ) + (slice k).degree < (N : WithBot ℕ) := by rw [zero_add]; exact hs
      exact (add_le_add Polynomial.degree_C_le le_rfl).trans_lt h0
    have hf_decomp : f = ∑ k : Fin M, (Polynomial.X ^ N) ^ k.val * slice k := by
      rw [Polynomial.as_sum_range' f (N * M) hnat]
      let e : Fin M × Fin N ≃ Fin (N * M) :=
        { toFun := fun ku =>
            ⟨ku.2.val + N * ku.1.val, by
              have hu := ku.2.isLt
              have hk := ku.1.isLt
              have h1 : ku.2.val + N * ku.1.val < N * (ku.1.val + 1) := by nlinarith
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left N hk)⟩
          invFun := fun a =>
            (⟨a.val / N, (Nat.div_lt_iff_lt_mul (by positivity)).mpr
              (by simpa [mul_comm] using a.isLt)⟩,
             ⟨a.val % N, Nat.mod_lt _ (by positivity)⟩)
          left_inv := fun ku => by
            ext
            · simp [Nat.add_mul_div_left _ _ (by positivity : 0 < N), Nat.div_eq_of_lt ku.2.isLt]
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ku.2.isLt]
          right_inv := fun a => Fin.ext (by dsimp only; rw [add_comm, Nat.div_add_mod]) }
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [slice, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv e _ _ fun ⟨k, u⟩ => ?_).symm
      simp only [e, Equiv.coe_fn_mk, ← Polynomial.C_mul_X_pow_eq_monomial, ← pow_mul, pow_add]
      ring
    have hdiff_dvd : ∃ qLast : Polynomial F,
        f - r = qLast * (Polynomial.X ^ N - Polynomial.C (z (Fin.last c))) := by
      choose qk hqk using fun k : Fin M => X_pow_sub_C_dvd_pow_sub N k.val (z (Fin.last c))
      refine ⟨∑ k : Fin M, slice k * qk k, ?_⟩
      rw [hf_decomp, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc (Polynomial.X ^ N) ^ k.val * slice k - Polynomial.C (z (Fin.last c) ^ k.val) * slice k
          = ((Polynomial.X ^ N) ^ k.val - Polynomial.C (z (Fin.last c) ^ k.val)) * slice k := by
            ring
        _ = (qk k * (Polynomial.X ^ N - Polynomial.C (z (Fin.last c)))) * slice k := by rw [hqk k]
        _ = slice k * qk k * (Polynomial.X ^ N - Polynomial.C (z (Fin.last c))) := by ring
    obtain ⟨qLast, hqLast⟩ := hdiff_dvd
    obtain ⟨q', hq'eq, hq'deg⟩ := kron_quotient_decomposition t' r hr_deg z'
    have heval_eq : MvPolynomial.eval z' (kron t' r) = MvPolynomial.eval z (kron t f) := by
      rw [eval_kron, eval_kron]
      have hrcoeff : ∀ u : Fin N, r.coeff u.val =
          ∑ k : Fin M, z (Fin.last c) ^ k.val * f.coeff (u.val + N * k.val) := by
        intro u
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single u]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro v _ hv
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, (Fin.val_ne_of_ne hv).symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      let eIdx : (((j : Fin c) → Fin (2 ^ (t' j))) × Fin M) ≃
          ((j : Fin (c + 1)) → Fin (2 ^ (t j))) :=
        { toFun := fun pk j =>
            Fin.lastCases (motive := fun j => Fin (2 ^ (t j))) pk.2 (fun i => pk.1 i) j
          invFun := fun idx => (fun j => idx j.castSucc, idx (Fin.last c))
          left_inv := fun ⟨p, k⟩ => by
            ext j
            · exact congrArg Fin.val
                (Fin.lastCases_castSucc (motive := fun j => Fin (2 ^ (t j)))
                  (last := k) (cast := fun i => p i) j)
            · exact congrArg Fin.val
                (Fin.lastCases_last (motive := fun j => Fin (2 ^ (t j)))
                  (last := k) (cast := fun i => p i))
          right_inv := fun idx => by
            funext j
            induction j using Fin.lastCases with
            | last => simp [Fin.lastCases_last]
            | cast j => simp [Fin.lastCases_castSucc] }
      have hsum_split : (∑ idx : (j : Fin c) → Fin (2 ^ (t' j)),
          r.coeff (∑ j : Fin c, kronBase t' j * (idx j).val) *
            ∏ j : Fin c, z' j ^ (idx j).val) =
          ∑ p : ((j : Fin c) → Fin (2 ^ (t' j))) × Fin M,
            f.coeff ((∑ j : Fin c, kronBase t' j * (p.1 j).val) + N * p.2.val) *
              ((∏ j : Fin c, z' j ^ (p.1 j).val) * z (Fin.last c) ^ p.2.val) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hu := (mixedRadixEquiv t' idx).isLt
        rw [val_mixedRadixEquiv] at hu
        rw [hrcoeff ⟨_, hu⟩, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_split]
      refine Fintype.sum_equiv eIdx _ _ fun ⟨idx, k⟩ => ?_
      have hidx_cast : ∀ j : Fin c, eIdx (idx, k) j.castSucc = idx j := fun j =>
        Fin.lastCases_castSucc (motive := fun j => Fin (2 ^ (t j)))
          (last := k) (cast := fun i => idx i) j
      have hidx_last : eIdx (idx, k) (Fin.last c) = k :=
        Fin.lastCases_last (motive := fun j => Fin (2 ^ (t j)))
          (last := k) (cast := fun i => idx i)
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hbLast]
      have hsum_cast : (∑ j : Fin c, kronBase t j.castSucc * (eIdx (idx, k) j.castSucc).val) =
          ∑ j : Fin c, kronBase t' j * (idx j).val :=
        Finset.sum_congr rfl fun j _ => by rw [kronBase_castSucc, hidx_cast]
      have hprod_cast : (∏ j : Fin c, z j.castSucc ^ (eIdx (idx, k) j.castSucc).val) =
          ∏ j : Fin c, z' j ^ (idx j).val :=
        Finset.prod_congr rfl fun j _ => by rw [hidx_cast]; rfl
      rw [hsum_cast, hprod_cast, hidx_last]
    refine ⟨(Fin.snoc q' qLast : Fin (c + 1) → Polynomial F), ?_, fun j => ?_⟩
    · rw [Fin.sum_univ_castSucc, hbLast]
      have hsum_q : (∑ j : Fin c,
          (Fin.snoc q' qLast : Fin (c + 1) → Polynomial F) j.castSucc *
            (Polynomial.X ^ kronBase t j.castSucc - Polynomial.C (z j.castSucc))) =
          ∑ j : Fin c, q' j * (Polynomial.X ^ kronBase t' j - Polynomial.C (z' j)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Fin.snoc_castSucc, kronBase_castSucc]; rfl
      rw [hsum_q, Fin.snoc_last, ← heval_eq, ← add_assoc, ← hq'eq, ← hqLast]
      ring
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, hbLast, ← hqLast]
        have hr_lt : r.degree < ((N * M : ℕ) : WithBot ℕ) :=
          hr_deg.trans_le (WithBot.coe_le_coe.mpr (Nat.le_mul_of_pos_right N (by positivity)))
        have hf_lt : f.degree < ((N * M : ℕ) : WithBot ℕ) := by rwa [← hNM]
        exact (Polynomial.degree_sub_le f r).trans_lt (max_lt hf_lt hr_lt)
      | cast j =>
        rw [Fin.snoc_castSucc, kronBase_castSucc]
        exact hq'deg j

/-- **Equation (7) — Quotient Decomposition Uniqueness (`eq:quotients`, `main.tex:939-941`)**:
the constant `s` and quotients `q` satisfying `(q j * (X^{b_j} - z_j)).degree < b_j * 2^{t_j}`
are uniquely determined by `f`. -/
theorem kron_quotient_decomposition_unique : ∀ {c : ℕ} (t : Fin c → ℕ) (z : Fin c → F)
    {s₁ s₂ : F} {q₁ q₂ : Fin c → Polynomial F},
    (∀ j : Fin c,
      (q₁ j * (Polynomial.X ^ kronBase t j - Polynomial.C (z j))).degree <
        ((kronBase t j * 2 ^ (t j) : ℕ) : WithBot ℕ)) →
    (∀ j : Fin c,
      (q₂ j * (Polynomial.X ^ kronBase t j - Polynomial.C (z j))).degree <
        ((kronBase t j * 2 ^ (t j) : ℕ) : WithBot ℕ)) →
    Polynomial.C s₁ + ∑ j : Fin c, q₁ j * (Polynomial.X ^ kronBase t j - Polynomial.C (z j)) =
      Polynomial.C s₂ + ∑ j : Fin c, q₂ j * (Polynomial.X ^ kronBase t j - Polynomial.C (z j)) →
    s₁ = s₂ ∧ q₁ = q₂
  | 0, _, _, s₁, s₂, q₁, q₂, _, _, heq => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at heq
    exact ⟨Polynomial.C_injective heq, funext fun j => j.elim0⟩
  | c + 1, t, z, s₁, s₂, q₁, q₂, hd₁, hd₂, heq => by
    let N := kronBase t (Fin.last c)
    have hN : 0 < N := by dsimp only [N, kronBase]; positivity
    have hdegD : (Polynomial.X ^ N - Polynomial.C (z (Fin.last c))).degree = (N : WithBot ℕ) :=
      Polynomial.degree_X_pow_sub_C hN _
    have hqLast_eq : q₁ (Fin.last c) = q₂ (Fin.last c) := by
      by_contra hne
      have hsub_ne : q₁ (Fin.last c) - q₂ (Fin.last c) ≠ 0 := sub_ne_zero.mpr hne
      have hrearr : (q₁ (Fin.last c) - q₂ (Fin.last c)) *
          (Polynomial.X ^ N - Polynomial.C (z (Fin.last c))) =
          (Polynomial.C (s₂ - s₁) +
            ∑ j : Fin c, (q₂ j.castSucc - q₁ j.castSucc) *
              (Polynomial.X ^ kronBase t j.castSucc - Polynomial.C (z j.castSucc))) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
        simp only [sub_mul, map_sub, Finset.sum_sub_distrib]
        linear_combination heq
      have hge : (N : WithBot ℕ) ≤
          ((q₁ (Fin.last c) - q₂ (Fin.last c)) *
            (Polynomial.X ^ N - Polynomial.C (z (Fin.last c)))).degree := by
        rw [Polynomial.degree_mul, hdegD]
        have h0le : (0 : WithBot ℕ) ≤ (q₁ (Fin.last c) - q₂ (Fin.last c)).degree :=
          Polynomial.zero_le_degree_iff.mpr hsub_ne
        calc (N : WithBot ℕ) = 0 + (N : WithBot ℕ) := (zero_add _).symm
          _ ≤ (q₁ (Fin.last c) - q₂ (Fin.last c)).degree + (N : WithBot ℕ) :=
            add_le_add h0le le_rfl
      have hlt : (Polynomial.C (s₂ - s₁) +
          ∑ j : Fin c, (q₂ j.castSucc - q₁ j.castSucc) *
            (Polynomial.X ^ kronBase t j.castSucc - Polynomial.C (z j.castSucc))).degree <
          (N : WithBot ℕ) := by
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hN)
        · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_
          rw [sub_mul]
          have hbj : kronBase t j.castSucc * 2 ^ (t j.castSucc) ≤ N :=
            kronBase_mul_pow_le_last t j
          refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (hd₂ j.castSucc).trans_le (WithBot.coe_le_coe.mpr hbj)
          · exact (hd₁ j.castSucc).trans_le (WithBot.coe_le_coe.mpr hbj)
      rw [hrearr] at hge
      exact not_lt_of_ge hge hlt
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hqLast_eq] at heq
    have heq' : Polynomial.C s₁ +
        ∑ j : Fin c, q₁ j.castSucc *
          (Polynomial.X ^ kronBase (Fin.init t) j - Polynomial.C (Fin.init z j)) =
        Polynomial.C s₂ +
        ∑ j : Fin c, q₂ j.castSucc *
          (Polynomial.X ^ kronBase (Fin.init t) j - Polynomial.C (Fin.init z j)) := by
      have hcancel : Polynomial.C s₁ +
          ∑ j : Fin c, q₁ j.castSucc *
            (Polynomial.X ^ kronBase t j.castSucc - Polynomial.C (z j.castSucc)) =
          Polynomial.C s₂ +
          ∑ j : Fin c, q₂ j.castSucc *
            (Polynomial.X ^ kronBase t j.castSucc - Polynomial.C (z j.castSucc)) := by
        linear_combination heq
      convert hcancel using 2 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
        rw [kronBase_castSucc] <;> rfl
    have hih := kron_quotient_decomposition_unique (Fin.init t) (Fin.init z)
      (fun j => by have h := hd₁ j.castSucc; rw [kronBase_castSucc] at h; exact h)
      (fun j => by have h := hd₂ j.castSucc; rw [kronBase_castSucc] at h; exact h)
      heq'
    refine ⟨hih.1, funext fun j => ?_⟩
    induction j using Fin.lastCases with
    | last => exact hqLast_eq
    | cast j => exact congrFun hih.2 j

end MixedRadixKronecker

/-! ### Triangular schedule `t_j = j` round count and prover work bound (`main.tex:964-979`) -/

section TriangularSchedule

/-- Triangular sum identity (`main.tex:965`): `∑_{j=1}^c j = c * (c + 1) / 2`. -/
theorem triangular_sum_eq (c : ℕ) :
    (∑ j ∈ Finset.range c, (j + 1)) = c * (c + 1) / 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self c).two_dvd
    obtain ⟨b, hb⟩ := (Nat.even_mul_succ_self (c + 1)).two_dvd
    rw [ha, hb, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    nlinarith

/-- **Triangular schedule prover-work bound (`main.tex:974-979`)**:
for every `c : ℕ`, `∑_{j=1}^c 2^{j - j(j-1)/2} < 5.3 = 53 / 10`. -/
theorem triangular_work_sum_lt (c : ℕ) :
    (∑ j ∈ Finset.range c, (2 : ℚ) ^ ((j + 1 : ℤ) - ((j + 1) * j / 2 : ℕ))) < 53 / 10 := by
  have htail : ∀ k : ℕ,
      (∑ i ∈ Finset.range k,
        (2 : ℚ) ^ (((i + 5) + 1 : ℤ) - (((i + 5) + 1) * (i + 5) / 2 : ℕ))) ≤
        (1 / 256 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hexp : (((k + 5) + 1 : ℤ) - (((k + 5) + 1) * (k + 5) / 2 : ℕ)) ≤ -((k + 9 : ℕ) : ℤ) := by
        have htri : ((k + 5) + 1) * (k + 5) / 2 ≥ 15 + 5 * k := by
          have h2 : 2 * (15 + 5 * k) ≤ ((k + 5) + 1) * (k + 5) := by nlinarith
          omega
        omega
      have hpow_le : (2 : ℚ) ^ (((k + 5) + 1 : ℤ) - (((k + 5) + 1) * (k + 5) / 2 : ℕ)) ≤
          (2 : ℚ) ^ (-((k + 9 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hexp
      have hterm : (2 : ℚ) ^ (-((k + 9 : ℕ) : ℤ)) = (1 / 256 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by
        rw [zpow_neg, zpow_natCast, pow_add, one_div_pow, one_div, pow_succ]
        norm_num
        ring
      have hle : (1 / 256 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) + (1 / 256 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) =
          (1 / 256 : ℚ) * (1 - (1 / 2 : ℚ) ^ (k + 1)) := by
        rw [pow_succ]
        ring
      linarith
  by_cases hc : c ≤ 5
  · interval_cases c <;> simp [Finset.sum_range_succ] <;> norm_num
  · have hsplit : c = 5 + (c - 5) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hfirst : (∑ j ∈ Finset.range 5,
        (2 : ℚ) ^ ((j + 1 : ℤ) - ((j + 1) * j / 2 : ℕ))) = 169 / 32 := by
      simp [Finset.sum_range_succ]; norm_num
    have hrest : (∑ i ∈ Finset.range (c - 5),
        (2 : ℚ) ^ (((5 + i : ℕ) + 1 : ℤ) - (((5 + i) + 1) * (5 + i) / 2 : ℕ))) ≤ 1 / 256 := by
      have hrew : (∑ i ∈ Finset.range (c - 5),
          (2 : ℚ) ^ (((5 + i : ℕ) + 1 : ℤ) - (((5 + i) + 1) * (5 + i) / 2 : ℕ))) =
          ∑ i ∈ Finset.range (c - 5),
            (2 : ℚ) ^ (((i + 5) + 1 : ℤ) - (((i + 5) + 1) * (i + 5) / 2 : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by
          congr 1
          have h1 : (5 + i : ℕ) = i + 5 := Nat.add_comm 5 i
          rw [h1]
          push_cast
          ring
      rw [hrew]
      have h1 := htail (c - 5)
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (c - 5) := by positivity
      linarith
    linarith

end TriangularSchedule

end Papers.arxiv_2505_00554
