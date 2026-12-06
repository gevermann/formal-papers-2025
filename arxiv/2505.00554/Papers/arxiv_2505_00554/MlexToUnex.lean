module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_00554.Defs

import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Crypto.Protocols.FRI.Folding
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Evaluating `mlex` via `unex` (`proto:mlex2unex`, `prop:mlex2unex`)

Formalization of Section 3 of Malcom Mohamed, *Protocols for Univariate Sumcheck*
(`arXiv:2505.00554`, `main.tex:340-525`):

- Square and non-square decomposition `squarePart` (`f_sq`) and `nonSquarePart` (`f_no`)
  (`main.tex:365-376`), and generalized Lagrange / CRT interpolation (`crt_interpolation`,
  `eq:crt_interpolation`, `main.tex:380-382`).
- Protocol 2 (`proto:mlex2unex`, `main.tex:391-411`) as a black-box polynomial-oracle interactive
  proof (`mlexToUnexReduction`) in `Cslib.Interactive`.
- Proposition 1 (`prop:mlex2unex`, `main.tex:413-462`):
  - Perfect completeness (`prop_mlex2unex_complete`).
  - Round-by-round soundness (`prop_mlex2unex_rbrSound`) and soundness (`prop_mlex2unex_sound`)
    with error `max (2 ^ m - 1) (D + 2 ^ (m - 1)) / |F|`, specializing to `2 * D / |F|` when
    `2 ^ m - 1 ≤ D` (`prop_mlex2unex_sound_le_two_mul`).
  - Exact verifier query budget (`mlexToUnex_queryBounded`: `3 * m` prover-oracle queries plus `1`
    input-oracle query at `r`, with `2 * m + 1` queries at `r`), `1` round, `2 * m` oracles, `0`
    field elements, and linear prover operation count `∑ j < m, 2 ^ (m - (j + 1)) < 2 ^ m`.
  - Compiling witness (`mlex2unex_proof_bound_witness`) illustrating that the proof's intermediate
    unshifted bound `D / |F|` (`main.tex:451-452`) does not hold when `D < 2 ^ (m - 1)` (e.g.
    `m = 2, D = 0` on `ZMod 5`), while Proposition 1's `O(D / |F|)` statement holds with explicit
    constant `2` for `2 ^ m - 1 ≤ D`.
- Section 3.3 (`sec:round_reduction`, `main.tex:496-512`): early-stopped `k`-step adaptor
  authenticating partial multilinear evaluations on `{w^(2^k * i)}`, plus the logarithmic
  round-reduction complexity bound `(m - log₂ m) * 2^(m - log₂ m) = 2^m * (1 - log₂ m / m) < 2^m`.
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial Cslib Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp
open Cslib.Crypto.Protocols.FRI
open scoped BigOperators ENNReal

/-! ### Square and non-square polynomial decomposition -/

section SquareDecomposition

variable {F : Type*} [Field F]

/-- The **square part** `f_sq = f %ₘ (X^(2^k) - 1)` (`main.tex:373`), of degree `< 2 ^ k`. -/
noncomputable def squarePart (k : ℕ) (f : Polynomial F) : Polynomial F :=
  f %ₘ (Polynomial.X ^ (2 ^ k) - 1)

/-- The **non-square part** `f_no(X) = (f %ₘ (X^(2^k) + 1))(ω * X)` (`main.tex:374`), of
degree `< 2 ^ k`. -/
noncomputable def nonSquarePart (ω : F) (k : ℕ) (f : Polynomial F) : Polynomial F :=
  (f %ₘ (Polynomial.X ^ (2 ^ k) + 1)).comp (Polynomial.C ω * Polynomial.X)

/-- `squarePart k f` has degree strictly less than `2 ^ k`. -/
theorem degree_squarePart_lt (k : ℕ) (f : Polynomial F) :
    (squarePart k f).degree < (2 ^ k : ℕ) := by
  have hpos : 0 < 2 ^ k := by positivity
  have h := Polynomial.degree_modByMonic_lt f (monic_X_pow_sub_one (F := F) hpos)
  rwa [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hpos (1 : F)] at h

/-- `squarePart k f` has `natDegree ≤ 2 ^ k - 1`. -/
theorem natDegree_squarePart_le (k : ℕ) (f : Polynomial F) :
    (squarePart k f).natDegree ≤ 2 ^ k - 1 := by
  have hdeg := degree_squarePart_lt k f
  by_cases h0 : squarePart k f = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0] at hdeg
    have hlt : (squarePart k f).natDegree < 2 ^ k := by exact_mod_cast hdeg
    omega

/-- `nonSquarePart ω k f` has degree strictly less than `2 ^ k`. -/
theorem degree_nonSquarePart_lt (ω : F) (k : ℕ) (f : Polynomial F) :
    (nonSquarePart ω k f).degree < (2 ^ k : ℕ) := by
  have hpos : 0 < 2 ^ k := by positivity
  have hrem : (f %ₘ (Polynomial.X ^ (2 ^ k) + 1)).degree < (2 ^ k : ℕ) := by
    have h := Polynomial.degree_modByMonic_lt f (monic_X_pow_add_one (F := F) hpos)
    have hdeg : (Polynomial.X ^ (2 ^ k) + 1 : Polynomial F).degree = (2 ^ k : ℕ) := by
      rw [show (Polynomial.X ^ (2 ^ k) + 1 : Polynomial F) =
        Polynomial.X ^ (2 ^ k) - Polynomial.C (-1 : F) by simp [sub_neg_eq_add]]
      exact Polynomial.degree_X_pow_sub_C hpos (-1 : F)
    rwa [hdeg] at h
  by_cases h0 : nonSquarePart ω k f = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    have hnat : (nonSquarePart ω k f).natDegree ≤
        (f %ₘ (Polynomial.X ^ (2 ^ k) + 1)).natDegree *
          (Polynomial.C ω * Polynomial.X).natDegree :=
      Polynomial.natDegree_comp_le
    have hlin : (Polynomial.C ω * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le ω Polynomial.X).trans (by simp)
    have hremNat : (f %ₘ (Polynomial.X ^ (2 ^ k) + 1)).natDegree < 2 ^ k := by
      by_cases hr : f %ₘ (Polynomial.X ^ (2 ^ k) + 1) = 0
      · simp [hr]
      · rw [Polynomial.degree_eq_natDegree hr] at hrem
        exact_mod_cast hrem
    have hlt : (nonSquarePart ω k f).natDegree < 2 ^ k := by nlinarith
    exact_mod_cast hlt

/-- `nonSquarePart ω k f` has `natDegree ≤ 2 ^ k - 1`. -/
theorem natDegree_nonSquarePart_le (ω : F) (k : ℕ) (f : Polynomial F) :
    (nonSquarePart ω k f).natDegree ≤ 2 ^ k - 1 := by
  have hdeg := degree_nonSquarePart_lt ω k f
  by_cases h0 : nonSquarePart ω k f = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0] at hdeg
    have hlt : (nonSquarePart ω k f).natDegree < 2 ^ k := by exact_mod_cast hdeg
    omega

/-- `squarePart k f` agrees with `f` at all even powers `ω ^ (2 * i)` (`main.tex:367`). -/
theorem eval_squarePart {ω : F} {k : ℕ} (hω : IsPrimitiveRoot ω (2 ^ (k + 1)))
    (f : Polynomial F) (i : ℕ) :
    (squarePart k f).eval (ω ^ (2 * i)) = f.eval (ω ^ (2 * i)) := by
  have hpow : (ω ^ (2 * i)) ^ (2 ^ k) = 1 := by
    rw [← pow_mul, show 2 * i * 2 ^ k = 2 ^ (k + 1) * i by rw [pow_succ']; ring,
      pow_mul, hω.pow_eq_one, one_pow]
  exact eval_modByMonic_X_pow_sub_one hpow f

/-- `nonSquarePart ω k f` evaluated at `ω ^ (2 * i)` equals `f(ω ^ (2 * i + 1))`
(`main.tex:368`). -/
theorem eval_nonSquarePart {ω : F} {k : ℕ} (hω : IsPrimitiveRoot ω (2 ^ (k + 1)))
    (f : Polynomial F) (i : ℕ) :
    (nonSquarePart ω k f).eval (ω ^ (2 * i)) = f.eval (ω ^ (2 * i + 1)) := by
  rw [nonSquarePart, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, show ω * ω ^ (2 * i) = ω ^ (2 * i + 1) by rw [pow_succ']]
  have hpow : (ω ^ (2 * i + 1)) ^ (2 ^ k) = -1 := by
    rw [pow_add, pow_one, mul_pow, ← pow_mul,
      show 2 * i * 2 ^ k = 2 ^ (k + 1) * i by rw [pow_succ']; ring,
      pow_mul, hω.pow_eq_one, one_pow, one_mul]
    exact pow_two_pow_eq_neg_one hω
  exact eval_modByMonic_X_pow_add_one hpow f

/-- **Generalized Lagrange / CRT interpolation identity** (`eq:crt_interpolation`,
`main.tex:380-382`): for any `f` of degree `< 2 ^ (k + 1)` and primitive `2 ^ (k + 1)`-th root
`ω`,
`f(X) = ((1 + X^(2^k)) / 2) * f_sq(X) + ((1 - X^(2^k)) / 2) * f_no(ω⁻¹ * X)`. -/
theorem crt_interpolation {ω : F} {k : ℕ} (hω : IsPrimitiveRoot ω (2 ^ (k + 1)))
    {f : Polynomial F} (hf : f.degree < (2 ^ (k + 1) : ℕ)) :
    f = Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X ^ (2 ^ k)) * squarePart k f +
        Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X ^ (2 ^ k)) *
          (nonSquarePart ω k f).comp (Polynomial.C ω⁻¹ * Polynomial.X) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hω
  have hω0 : ω ≠ 0 := hω.ne_zero (by positivity)
  have hinj : Set.InjOn (fun i : Fin (2 ^ (k + 1)) => ω ^ i.val)
      (Finset.univ : Finset (Fin (2 ^ (k + 1)))) :=
    fun i _ j _ hij => Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  let rhs : Polynomial F :=
    Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X ^ (2 ^ k)) * squarePart k f +
    Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X ^ (2 ^ k)) *
      (nonSquarePart ω k f).comp (Polynomial.C ω⁻¹ * Polynomial.X)
  have hrhs_deg : rhs.degree < (2 ^ (k + 1) : ℕ) := by
    have hdeg1 : (Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X ^ (2 ^ k))).degree ≤
        ((2 ^ k : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hc : (Polynomial.C (2 : F)⁻¹).degree ≤ 0 := Polynomial.degree_C_le
      have hp : (1 + Polynomial.X ^ (2 ^ k) : Polynomial F).degree ≤ ((2 ^ k : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_add_le _ _).trans (max_le (by simp) (Polynomial.degree_X_pow_le _))
      simpa using add_le_add hc hp
    have hdeg2 : (Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X ^ (2 ^ k))).degree ≤
        ((2 ^ k : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hc : (Polynomial.C (2 : F)⁻¹).degree ≤ 0 := Polynomial.degree_C_le
      have hp : (1 - Polynomial.X ^ (2 ^ k) : Polynomial F).degree ≤ ((2 ^ k : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans (max_le (by simp) (Polynomial.degree_X_pow_le _))
      simpa using add_le_add hc hp
    have hsq := degree_squarePart_lt k f
    have hno : ((nonSquarePart ω k f).comp (Polynomial.C ω⁻¹ * Polynomial.X)).degree <
        ((2 ^ k : ℕ) : WithBot ℕ) := by
      by_cases h0 : (nonSquarePart ω k f).comp (Polynomial.C ω⁻¹ * Polynomial.X) = 0
      · rw [h0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h0]
        have hnat := Polynomial.natDegree_comp_le (p := nonSquarePart ω k f)
          (q := Polynomial.C ω⁻¹ * Polynomial.X)
        have hlin : (Polynomial.C ω⁻¹ * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have hle := natDegree_nonSquarePart_le ω k f
        have hpos : 0 < 2 ^ k := by positivity
        have hnoLt : (nonSquarePart ω k f).natDegree < 2 ^ k := by omega
        have hlt : ((nonSquarePart ω k f).comp (Polynomial.C ω⁻¹ * Polynomial.X)).natDegree <
            2 ^ k := by nlinarith
        exact_mod_cast hlt
    have h2k : ((2 ^ k : ℕ) : WithBot ℕ) + ((2 ^ k : ℕ) : WithBot ℕ) =
        ((2 ^ (k + 1) : ℕ) : WithBot ℕ) := by
      norm_cast; rw [pow_succ', two_mul]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [← h2k]
      exact (add_le_add hdeg1 le_rfl).trans_lt (WithBot.add_lt_add_left WithBot.coe_ne_bot hsq)
    · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [← h2k]
      exact (add_le_add hdeg2 le_rfl).trans_lt (WithBot.add_lt_add_left WithBot.coe_ne_bot hno)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj ?_ ?_ fun i _ => ?_
  · simpa using hf
  · simpa using hrhs_deg
  · change f.eval (ω ^ i.val) = rhs.eval (ω ^ i.val)
    dsimp only [rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp]
    rcases Nat.even_or_odd' i.val with ⟨q, hq | hq⟩
    · rw [hq]
      have hpow : (ω ^ (2 * q)) ^ (2 ^ k) = 1 := by
        rw [← pow_mul, show 2 * q * 2 ^ k = 2 ^ (k + 1) * q by rw [pow_succ']; ring,
          pow_mul, hω.pow_eq_one, one_pow]
      rw [hpow, eval_squarePart hω f q]
      field_simp [h2]
      ring
    · rw [hq]
      have hpow : (ω ^ (2 * q + 1)) ^ (2 ^ k) = -1 := by
        rw [pow_add, pow_one, mul_pow, ← pow_mul,
          show 2 * q * 2 ^ k = 2 ^ (k + 1) * q by rw [pow_succ']; ring,
          pow_mul, hω.pow_eq_one, one_pow, one_mul]
        exact pow_two_pow_eq_neg_one hω
      have hshift : ω⁻¹ * ω ^ (2 * q + 1) = ω ^ (2 * q) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
      rw [hpow, hshift, eval_nonSquarePart hω f q]
      field_simp [h2]
      ring

/-- Pointwise evaluation form of `crt_interpolation` (`eq:crt_interpolation`, `main.tex:381`). -/
theorem eval_crt_interpolation {ω : F} {k : ℕ} (hω : IsPrimitiveRoot ω (2 ^ (k + 1)))
    {f : Polynomial F} (hf : f.degree < (2 ^ (k + 1) : ℕ)) (r : F) :
    f.eval r =
      (1 + r ^ (2 ^ k)) / 2 * (squarePart k f).eval r +
        (1 - r ^ (2 ^ k)) / 2 * (nonSquarePart ω k f).eval (ω⁻¹ * r) := by
  have h := congrArg (Polynomial.eval r) (crt_interpolation hω hf)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp] at h
  convert h using 2 <;> ring

/-- Folding the `unex` polynomial via `squarePart` and `nonSquarePart` equals `unex` of the
folded vector (`main.tex:378`). -/
theorem fold_unex_eq {w : F} {m j : ℕ} (hj : j < m) (hw : IsPrimitiveRoot w (2 ^ m))
    (v : Fin (2 ^ (m - j)) → F) (z : F) :
    Polynomial.C (1 - z) * squarePart (m - (j + 1)) (unex w m (m - j) v) +
      Polynomial.C z * nonSquarePart (w ^ (2 ^ j)) (m - (j + 1)) (unex w m (m - j) v) =
      unex w m (m - (j + 1))
        (foldVec z (fun i : Fin (2 ^ (m - (j + 1) + 1)) =>
          v ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (2 ^ ·) (by omega))⟩)) := by
  have hω : IsPrimitiveRoot (w ^ (2 ^ j)) (2 ^ (m - (j + 1) + 1)) := by
    rw [show m - (j + 1) + 1 = m - j by omega]
    exact isPrimitiveRoot_pow_two_pow hw (by omega)
  have hdeg : (Polynomial.C (1 - z) * squarePart (m - (j + 1)) (unex w m (m - j) v) +
      Polynomial.C z * nonSquarePart (w ^ (2 ^ j)) (m - (j + 1)) (unex w m (m - j) v)).degree <
      (2 ^ (m - (j + 1)) : ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact ((Polynomial.degree_mul_le _ _).trans
        (by simpa using add_le_add (Polynomial.degree_C_le (a := 1 - z)) le_rfl)).trans_lt
        (degree_squarePart_lt _ _)
    · exact ((Polynomial.degree_mul_le _ _).trans
        (by simpa using add_le_add (Polynomial.degree_C_le (a := z)) le_rfl)).trans_lt
        (degree_nonSquarePart_lt _ _ _)
  refine eq_unex_of_degree_lt_of_eval_eq (by omega) hw hdeg fun i => ?_
  have hdom : domainNode w m (m - (j + 1)) i = (w ^ (2 ^ j)) ^ (2 * i.val) := by
    rw [domainNode_sub w (by omega), ← pow_mul, ← pow_mul]
    congr 1
    rw [pow_succ]
    ring
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, hdom, eval_squarePart hω, eval_nonSquarePart hω]
  have hev : (w ^ (2 ^ j)) ^ (2 * i.val) =
      domainNode w m (m - j) ⟨2 * i.val, by
        rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
    rw [domainNode_sub w (by omega)]
  have hod : (w ^ (2 ^ j)) ^ (2 * i.val + 1) =
      domainNode w m (m - j) ⟨2 * i.val + 1, by
        rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
    rw [domainNode_sub w (by omega)]
  rw [hev, hod, eval_unex (by omega) hw, eval_unex (by omega) hw]
  rfl

end SquareDecomposition

/-! ### Iterated folded evaluation vectors and polynomials (`main.tex:389`) -/

section FoldedSequence

variable {F : Type*} [Field F]

/-- Cast invariance of `mlex` along an index equality `a = b`. -/
private theorem eval_mlex_cast {a b : ℕ} (h : a = b) (v : Fin (2 ^ a) → F) (xs : Fin b → F) :
    MvPolynomial.eval xs (mlex b (fun i => v ⟨i.val, by have hi := i.isLt; rwa [h]⟩)) =
      MvPolynomial.eval (fun i => xs ⟨i.val, by have hi := i.isLt; rwa [← h]⟩) (mlex a v) := by
  subst h
  rfl

/-- Cast invariance of `unex` along an index equality `a = b`. -/
private theorem unex_cast {w : F} {m a b : ℕ} (h : a = b) (v : Fin (2 ^ a) → F) :
    unex w m b (fun i => v ⟨i.val, by have hi := i.isLt; rwa [h]⟩) = unex w m a v := by
  subst h
  rfl

/-- The `j`-th folded evaluation vector of `v : Fin (2 ^ m) → F` under `z : Fin m → F`
(`main.tex:389`), of length `2 ^ (m - j)`. -/
def foldedVec (m : ℕ) (v : Fin (2 ^ m) → F) (z : Fin m → F) :
    (j : ℕ) → j ≤ m → Fin (2 ^ (m - j)) → F
  | 0, _, i => v ⟨i.val, by simp⟩
  | j + 1, hj, i =>
    foldVec (z ⟨j, by omega⟩)
      (fun a : Fin (2 ^ (m - (j + 1) + 1)) =>
        foldedVec m v z j (by omega)
          ⟨a.val, lt_of_lt_of_eq a.isLt (congrArg (2 ^ ·) (by omega))⟩) i

/-- `mlex` of `foldedVec m v z j hj` equals `mlex m v` with the first `j` coordinates fixed to
`z 0, ..., z (j - 1)`. -/
theorem eval_mlex_foldedVec (m : ℕ) (v : Fin (2 ^ m) → F) (z : Fin m → F) :
    ∀ (j : ℕ) (hj : j ≤ m) (xs : Fin (m - j) → F),
      MvPolynomial.eval xs (mlex (m - j) (foldedVec m v z j hj)) =
        MvPolynomial.eval
          (fun i : Fin m => if h : i.val < j then z ⟨i.val, by omega⟩ else xs ⟨i.val - j, by omega⟩)
          (mlex m v)
  | 0, _, xs => by
    have h0 := eval_mlex_cast (a := m) (b := m - 0) (Nat.sub_zero m).symm v xs
    have hfv : foldedVec m v z 0 (Nat.zero_le m) =
        fun i : Fin (2 ^ (m - 0)) => v ⟨i.val, by simp⟩ := rfl
    rw [hfv, h0]
    congr 2
  | j + 1, hj, xs => by
    have ih := eval_mlex_foldedVec m v z j (by omega)
    let v' : Fin (2 ^ (m - (j + 1) + 1)) → F := fun a =>
      foldedVec m v z j (by omega)
        ⟨a.val, lt_of_lt_of_eq a.isLt (congrArg (2 ^ ·) (by omega))⟩
    have hstep : MvPolynomial.eval xs (mlex (m - (j + 1)) (foldedVec m v z (j + 1) hj)) =
        MvPolynomial.eval (Fin.cons (z ⟨j, by omega⟩) xs) (mlex (m - (j + 1) + 1) v') :=
      (eval_mlex_cons v' (z ⟨j, by omega⟩) xs).symm
    have hcast : MvPolynomial.eval (Fin.cons (z ⟨j, by omega⟩) xs) (mlex (m - (j + 1) + 1) v') =
        MvPolynomial.eval
          (fun a : Fin (m - j) =>
            (Fin.cons (z ⟨j, by omega⟩) xs : Fin (m - (j + 1) + 1) → F)
              ⟨a.val, by omega⟩)
          (mlex (m - j) (foldedVec m v z j (by omega))) :=
      eval_mlex_cast (a := m - j) (b := m - (j + 1) + 1) (by omega)
        (foldedVec m v z j (by omega)) (Fin.cons (z ⟨j, by omega⟩) xs)
    rw [hstep, hcast, ih]
    congr 2
    funext i
    split_ifs with h1 h2
    · rfl
    · omega
    · have hij : i.val = j := by omega
      have h0 : (⟨i.val - j, by omega⟩ : Fin (m - (j + 1) + 1)) = 0 := Fin.ext (by dsimp; omega)
      rw [h0, Fin.cons_zero]
      exact congrArg z (Fin.ext hij.symm)
    · have hsucc : (⟨i.val - j, by omega⟩ : Fin (m - (j + 1) + 1)) =
          Fin.succ ⟨i.val - (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsucc, Fin.cons_succ]

/-- At `j = m`, `foldedVec m v z m le_rfl` has sole entry `mlex[v](z)`. -/
theorem foldedVec_last (m : ℕ) (v : Fin (2 ^ m) → F) (z : Fin m → F) :
    foldedVec m v z m le_rfl ⟨0, by simp⟩ = MvPolynomial.eval z (mlex m v) := by
  let emptyPt : Fin (m - m) → F := fun i => (Fin.cast (Nat.sub_self m) i).elim0
  have h := eval_mlex_foldedVec m v z m le_rfl emptyPt
  have heq : MvPolynomial.eval
      (fun i : Fin m => if hlt : i.val < m then z ⟨i.val, hlt⟩ else emptyPt ⟨i.val - m, by omega⟩)
      (mlex m v) = MvPolynomial.eval z (mlex m v) := by
    congr 2
    funext i
    simp [i.isLt]
  rw [heq] at h
  rw [← h]
  have hcast := eval_mlex_cast (a := m - m) (b := 0) (Nat.sub_self m)
    (foldedVec m v z m le_rfl) Fin.elim0
  have hpt : (fun i : Fin (m - m) => (Fin.elim0 (⟨i.val, by omega⟩ : Fin 0) : F)) = emptyPt := by
    funext i
    exact (Fin.cast (Nat.sub_self m) i).elim0
  rw [hpt] at hcast
  rw [← hcast, eval_mlex_zero]

/-- The `j`-th folded univariate polynomial `f_j = unex[foldedVec j]` (`main.tex:389`). -/
noncomputable def foldedPoly (w : F) (m : ℕ) (v : Fin (2 ^ m) → F) (z : Fin m → F)
    (j : ℕ) (hj : j ≤ m) : Polynomial F :=
  unex w m (m - j) (foldedVec m v z j hj)

/-- `foldedPoly` at `j = 0` is `unex w m m v`. -/
theorem foldedPoly_zero (w : F) (m : ℕ) (v : Fin (2 ^ m) → F) (z : Fin m → F) :
    foldedPoly w m v z 0 (Nat.zero_le m) = unex w m m v := by
  simp only [foldedPoly, Nat.sub_zero, foldedVec, Fin.eta]

/-- `foldedPoly` at `j = m` is the constant polynomial `C (mlex[v](z))`. -/
theorem foldedPoly_last (w : F) (m : ℕ) (v : Fin (2 ^ m) → F) (z : Fin m → F) :
    foldedPoly w m v z m le_rfl = Polynomial.C (MvPolynomial.eval z (mlex m v)) := by
  rw [← foldedVec_last m v z, foldedPoly]
  rw [← unex_cast (a := m - m) (b := 0) (Nat.sub_self m) (foldedVec m v z m le_rfl), unex_zero]

/-- Recurrence for `foldedPoly`: `f_{j+1} = (1 - z_j) f_{j,sq} + z_j f_{j,no}`. -/
theorem foldedPoly_succ {w : F} {m j : ℕ} (hj : j < m) (hw : IsPrimitiveRoot w (2 ^ m))
    (v : Fin (2 ^ m) → F) (z : Fin m → F) :
    Polynomial.C (1 - z ⟨j, hj⟩) * squarePart (m - (j + 1)) (foldedPoly w m v z j (by omega)) +
      Polynomial.C (z ⟨j, hj⟩) *
        nonSquarePart (w ^ (2 ^ j)) (m - (j + 1)) (foldedPoly w m v z j (by omega)) =
      foldedPoly w m v z (j + 1) hj := by
  exact fold_unex_eq hj hw (foldedVec m v z j (by omega)) (z ⟨j, hj⟩)

end FoldedSequence

/-! ### Protocol 2 (`proto:mlex2unex`) and Proposition 1 (`prop:mlex2unex`) -/

/-- Statement of the `mlex`-to-`unex` PIOP (`main.tex:417`): an input polynomial oracle `f₀` of
degree `< 2 ^ m`, evaluation point `z ∈ F^m`, and claimed evaluation `s ∈ F`. -/
@[ext]
public structure MlexToUnexStmt (F : Type) [Semiring F] (m : ℕ) where
  /-- The input univariate extension oracle `f₀` (degree `≤ 2 ^ m - 1`). -/
  f0 : BoundedPoly F (2 ^ m - 1)
  /-- The multilinear evaluation point `(z₁, ..., zₘ)`. -/
  z : Fin m → F
  /-- The claimed evaluation `s = mlex[v](z₁, ..., zₘ)`. -/
  s : F

/-- Protocol 2 specification (`proto:mlex2unex`, `main.tex:391-411`): `1` round consisting of `2m`
polynomial oracles `(f_{j,sq}, f_{j,no})` of degree `≤ D` (indexed by `Fin m × Bool`), `0` plain
field elements, and `1` uniform verifier challenge `r : F`. -/
abbrev mlexToUnexSpec (F : Type) [Semiring F] (D m : ℕ) : Spec :=
  [.prover (Fin m × Bool → BoundedPoly F D) (polyVecOracle F D (Fin m × Bool)), .verifier F]

section MlexToUnexHelpers

variable {F : Type} [Field F]

/-- The relation `R` of Proposition 1 (`main.tex:416-420`):
`f₀ = unex[v] ∧ mlex[v](z₁, ..., zₘ) = s`. -/
def mlexToUnexRel (w : F) (m : ℕ) : MlexToUnexStmt F m → (Fin (2 ^ m) → F) → Prop :=
  fun x v => x.f0.poly = unex w m m v ∧ MvPolynomial.eval x.z (mlex m v) = x.s

/-- Characterization of `mlexToUnexRel`. -/
theorem mlexToUnexRel_iff (w : F) (m : ℕ) (x : MlexToUnexStmt F m) (v : Fin (2 ^ m) → F) :
    mlexToUnexRel w m x v ↔
      x.f0.poly = unex w m m v ∧ MvPolynomial.eval x.z (mlex m v) = x.s := by rfl

/-- Query a finite family `Fin k` of oracle queries sequentially inside `OracleComp`. -/
def queryFin {ι : Type} {spec : OracleSpec ι} {α : Type} :
    (k : ℕ) → (Fin k → (q : ι) × (spec q → α)) → OracleComp spec (Fin k → α)
  | 0, _ => pure Fin.elim0
  | k + 1, f => do
    let a ← OracleComp.query (f 0).1
    let rest ← queryFin k (fun j => f j.succ)
    return Fin.cons ((f 0).2 a) rest

/-- Query budget of `queryFin k`: at most `k` oracle calls. -/
theorem isQueryBounded_queryFin {ι : Type} {spec : OracleSpec ι} {α : Type} :
    ∀ (k : ℕ) (f : Fin k → (q : ι) × (spec q → α)),
      IsQueryBounded (queryFin k f) k
  | 0, _ => .pure _ 0
  | k + 1, f => by
    have h1 : IsQueryBounded (OracleComp.query (spec := spec) (f 0).1) 1 :=
      IsCostBounded.query (f 0).1
    have h2 : ∀ a, IsQueryBounded
        (queryFin k (fun j => f j.succ) >>= fun rest =>
          pure (Fin.cons (α := fun _ => α) ((f 0).2 a) rest)) k := by
      intro a
      exact ((isQueryBounded_queryFin k (fun j => f j.succ)).bind fun _ => .pure _ 0).mono
        (by omega)
    exact (h1.bind h2).mono (by omega)

/-- Deterministic interpretation of `queryFin` under any answer function `ans`. -/
theorem interpret_queryFin {ι : Type} {spec : OracleSpec ι} {α : Type}
    (ans : (q : ι) → spec q) :
    ∀ (k : ℕ) (f : Fin k → (q : ι) × (spec q → α)),
      OracleComp.interpret (m := Id) ans (queryFin k f) =
        fun j => (f j).2 (ans (f j).1)
  | 0, _ => funext fun j => j.elim0
  | k + 1, f => by
    rw [queryFin, OracleComp.interpret_bind, OracleComp.interpret_query]
    change OracleComp.interpret (m := Id) ans
      (queryFin k (fun j => f j.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) ((f 0).2 (ans (f 0).1)) rest)) = _
    rw [OracleComp.interpret_bind, interpret_queryFin ans k]
    simp_rw [OracleComp.interpret_pure]
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j' => rfl

/-- Verifier algebraic check of Protocol 2 (`main.tex:396-409`) given the queried values
`f0_r = f₀(r)`, `sq_r j = f_{j,sq}(r)`, `no_r j = f_{j,no}(r)`, and
`no_shift j = f_{j,no}(w^(-2^j) * r)`. -/
abbrev mlexToUnexCheck (m : ℕ) (z : Fin m → F) (s r f0_r : F)
    (sq_r no_r no_shift : Fin m → F) : Prop :=
  let lhsVal : Fin (m + 1) → F := fun j =>
    Fin.cases (motive := fun _ => F) f0_r
      (fun j' => (1 - z j') * sq_r j' + z j' * no_r j') j
  (∀ j : Fin m,
    lhsVal j.castSucc =
      (1 + r ^ (2 ^ (m - (j.val + 1)))) / 2 * sq_r j +
        (1 - r ^ (2 ^ (m - (j.val + 1)))) / 2 * no_shift j) ∧
  lhsVal (Fin.last m) = s

/-- The `3 * m` prover-oracle queries made by Protocol 2's verifier at challenge `r`
(`main.tex:395`): for each `j : Fin m`, query `f_{j,sq}(r)`, `f_{j,no}(r)`, and
`f_{j,no}(w^(-2^j) * r)`. -/
def mlexToUnexVerifierDecide [DecidableEq F] (w : F) (D m : ℕ) (x : MlexToUnexStmt F m) (r : F) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (mlexToUnexSpec F D m)) (Option Unit) := do
  let sq_r ← queryFin m (fun j => ⟨.inr (.inl ((j, false), r)), id⟩)
  let no_r ← queryFin m (fun j => ⟨.inr (.inl ((j, true), r)), id⟩)
  let no_shift ← queryFin m (fun j => ⟨.inr (.inl ((j, true), (w ^ (2 ^ j.val))⁻¹ * r)), id⟩)
  return if mlexToUnexCheck m x.z x.s r (x.f0.poly.eval r) sq_r no_r no_shift then some () else none

/-- **Protocol 2 verifier query bound** (`main.tex:430`): `mlexToUnexVerifierDecide` makes at
most `3 * m` black-box queries to the prover's `2 * m` polynomial oracles (plus `1` evaluation of
the input oracle `f₀` at `r`, for `3 * m + 1` total oracle queries, `2 * m + 1` of them at `r`). -/
theorem mlexToUnex_queryBounded [DecidableEq F] (w : F) (D m : ℕ) (x : MlexToUnexStmt F m)
    (r : F) :
    IsQueryBounded (mlexToUnexVerifierDecide w D m x r) (3 * m) := by
  rw [mlexToUnexVerifierDecide, show 3 * m = m + (m + (m + 0)) by omega]
  refine (isQueryBounded_queryFin m _).bind fun _ => ?_
  refine (isQueryBounded_queryFin m _).bind fun _ => ?_
  refine (isQueryBounded_queryFin m _).bind fun _ => ?_
  exact .pure _ 0

/-- The `m + 1` check-difference polynomials of Protocol 2 for a prover message `oracles`:
all vanish at `r` iff the verifier accepts at `r`. -/
private noncomputable def mlexCheckPoly (w : F) (D m : ℕ) (x : MlexToUnexStmt F m)
    (oracles : Fin m × Bool → BoundedPoly F D) : Fin (m + 1) → Polynomial F :=
  let gPoly : Fin (m + 1) → Polynomial F := fun j =>
    Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
      (fun j' => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
        Polynomial.C (x.z j') * (oracles (j', true)).poly) j
  Fin.lastCases (motive := fun _ => Polynomial F)
    (gPoly (Fin.last m) - Polynomial.C x.s)
    (fun j : Fin m =>
      gPoly j.castSucc -
        (Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X ^ (2 ^ (m - (j.val + 1)))) *
          (oracles (j, false)).poly +
         Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X ^ (2 ^ (m - (j.val + 1)))) *
          (oracles (j, true)).poly.comp (Polynomial.C (w ^ (2 ^ j.val))⁻¹ * Polynomial.X)))

/-- Evaluating all `mlexCheckPoly` at `r` equals `0` iff `mlexToUnexCheck` holds at `r`. -/
private theorem mlexToUnexCheck_iff_forall_eval_eq_zero (w : F) (D m : ℕ)
    (x : MlexToUnexStmt F m) (oracles : Fin m × Bool → BoundedPoly F D) (r : F) :
    mlexToUnexCheck m x.z x.s r (x.f0.poly.eval r)
      (fun j => (oracles (j, false)).poly.eval r)
      (fun j => (oracles (j, true)).poly.eval r)
      (fun j => (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r)) ↔
      ∀ k : Fin (m + 1), (mlexCheckPoly w D m x oracles k).eval r = 0 := by
  have hgeval : ∀ j : Fin (m + 1),
      (Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
        (fun j' : Fin m => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
          Polynomial.C (x.z j') * (oracles (j', true)).poly) j).eval r =
      Fin.cases (motive := fun _ => F) (x.f0.poly.eval r)
        (fun j' : Fin m => (1 - x.z j') * (oracles (j', false)).poly.eval r +
          x.z j' * (oracles (j', true)).poly.eval r) j := by
    intro j
    induction j using Fin.cases with
    | zero => rfl
    | succ j' =>
      simp only [Fin.cases_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hsplit : (∀ k : Fin (m + 1), (mlexCheckPoly w D m x oracles k).eval r = 0) ↔
      (∀ j : Fin m, (mlexCheckPoly w D m x oracles j.castSucc).eval r = 0) ∧
        (mlexCheckPoly w D m x oracles (Fin.last m)).eval r = 0 :=
    ⟨fun h => ⟨fun j => h j.castSucc, h (Fin.last m)⟩,
      fun ⟨h1, h2⟩ k => Fin.lastCases h2 h1 k⟩
  rw [hsplit]
  dsimp only [mlexToUnexCheck, mlexCheckPoly]
  constructor
  · rintro ⟨hstep, hlast⟩
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Fin.lastCases_castSucc, Polynomial.eval_sub, hgeval j.castSucc,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp]
      rw [hstep j]
      ring
    · simp only [Fin.lastCases_last, Polynomial.eval_sub, hgeval (Fin.last m), Polynomial.eval_C]
      rw [hlast, sub_self]
  · rintro ⟨hstep, hlast⟩
    refine ⟨fun j => ?_, ?_⟩
    · have hj := hstep j
      simp only [Fin.lastCases_castSucc, Polynomial.eval_sub, hgeval j.castSucc,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp] at hj
      have hsub := sub_eq_zero.mp hj
      rw [hsub]
      ring
    · simp only [Fin.lastCases_last, Polynomial.eval_sub, hgeval (Fin.last m),
        Polynomial.eval_C] at hlast
      exact sub_eq_zero.mp hlast

/-- Degree bound for each `mlexCheckPoly`: `natDegree ≤ max (2 ^ m - 1) (D + 2 ^ (m - 1))`. -/
private theorem natDegree_mlexCheckPoly_le (w : F) (D m : ℕ) (x : MlexToUnexStmt F m)
    (oracles : Fin m × Bool → BoundedPoly F D) (k : Fin (m + 1)) :
    (mlexCheckPoly w D m x oracles k).natDegree ≤ max (2 ^ m - 1) (D + 2 ^ (m - 1)) := by
  have hgDeg : ∀ j : Fin (m + 1),
      (Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
        (fun j' : Fin m => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
          Polynomial.C (x.z j') * (oracles (j', true)).poly) j).natDegree ≤
        max (2 ^ m - 1) D := by
    intro j
    induction j using Fin.cases with
    | zero => exact x.f0.natDegree_le.trans (le_max_left _ _)
    | succ j' =>
      simp only [Fin.cases_succ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (oracles (j', false)).natDegree_le).trans
          (le_max_right _ _)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (oracles (j', true)).natDegree_le).trans
          (le_max_right _ _)
  have hmaxLe : max (2 ^ m - 1) D ≤ max (2 ^ m - 1) (D + 2 ^ (m - 1)) :=
    max_le (le_max_left _ _) ((Nat.le_add_right D _).trans (le_max_right _ _))
  induction k using Fin.lastCases with
  | last =>
    simp only [mlexCheckPoly, Fin.lastCases_last]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (hgDeg (Fin.last m)).trans hmaxLe
  | cast j =>
    simp only [mlexCheckPoly, Fin.lastCases_castSucc]
    have hpowLe : 2 ^ (m - (j.val + 1)) ≤ 2 ^ (m - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X ^ (2 ^ (m - (j.val + 1)))) *
        (oracles (j, false)).poly).natDegree ≤ D + 2 ^ (m - 1) := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hfac : (Polynomial.C (2 : F)⁻¹ *
          (1 + Polynomial.X ^ (2 ^ (m - (j.val + 1))))).natDegree ≤ 2 ^ (m - (j.val + 1)) := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) (Polynomial.natDegree_X_pow_le _))
      have hor := (oracles (j, false)).natDegree_le
      omega
    have h2 : (Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X ^ (2 ^ (m - (j.val + 1)))) *
        (oracles (j, true)).poly.comp (Polynomial.C (w ^ (2 ^ j.val))⁻¹ * Polynomial.X)).natDegree ≤
        D + 2 ^ (m - 1) := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hfac : (Polynomial.C (2 : F)⁻¹ *
          (1 - Polynomial.X ^ (2 ^ (m - (j.val + 1))))).natDegree ≤ 2 ^ (m - (j.val + 1)) := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) (Polynomial.natDegree_X_pow_le _))
      have hcomp : ((oracles (j, true)).poly.comp
          (Polynomial.C (w ^ (2 ^ j.val))⁻¹ * Polynomial.X)).natDegree ≤ D := by
        refine Polynomial.natDegree_comp_le.trans ?_
        have hlin : (Polynomial.C (w ^ (2 ^ j.val))⁻¹ * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have hor := (oracles (j, true)).natDegree_le
        nlinarith
      omega
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (hgDeg j.castSucc).trans hmaxLe
    · exact ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)).trans (le_max_right _ _)

/-- **Core algebraic soundness lemma for Protocol 2**: if all `m + 1` check polynomials vanish
identically (for arbitrary degree-`≤ D` prover oracles, without requiring intermediate degree
bounds), then `x ∈ language (mlexToUnexRel w m)`. -/
private theorem mem_language_of_forall_mlexCheckPoly_eq_zero {w : F} {D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {x : MlexToUnexStmt F m}
    {oracles : Fin m × Bool → BoundedPoly F D}
    (hall : ∀ k : Fin (m + 1), mlexCheckPoly w D m x oracles k = 0) :
    x ∈ language (mlexToUnexRel w m) := by
  let v : Fin (2 ^ m) → F := fun i => x.f0.poly.eval (domainNode w m m i)
  have hf0 : x.f0.poly = unex w m m v := by
    refine eq_unex_of_degree_lt_of_eval_eq le_rfl hw ?_ fun i => rfl
    by_cases h0 : x.f0.poly = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      have hle := x.f0.natDegree_le
      have hpos : 0 < 2 ^ m := by positivity
      have hlt : x.f0.poly.natDegree < 2 ^ m := by omega
      exact_mod_cast hlt
  refine ⟨v, hf0, ?_⟩
  let gPoly : Fin (m + 1) → Polynomial F := fun j =>
    Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
      (fun j' => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
        Polynomial.C (x.z j') * (oracles (j', true)).poly) j
  have hagree : ∀ (j : ℕ) (hj : j ≤ m) (i : Fin (2 ^ (m - j))),
      (gPoly ⟨j, by omega⟩).eval (domainNode w m (m - j) i) = foldedVec m v x.z j hj i := by
    intro j
    induction j with
    | zero =>
      intro _ i
      simp [gPoly, foldedVec, v]
    | succ j ih =>
      intro hj i
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hw
      have hstep := hall ⟨j, by omega⟩
      have hchk : ∀ r : F,
          (gPoly ⟨j, by omega⟩).eval r =
            (1 + r ^ (2 ^ (m - (j + 1)))) / 2 * (oracles (⟨j, hj⟩, false)).poly.eval r +
            (1 - r ^ (2 ^ (m - (j + 1)))) / 2 *
              (oracles (⟨j, hj⟩, true)).poly.eval ((w ^ (2 ^ j))⁻¹ * r) := by
        intro r
        have hev := congrArg (Polynomial.eval r) hstep
        simp only [mlexCheckPoly, show (⟨j, by omega⟩ : Fin (m + 1)) = (⟨j, hj⟩ : Fin m).castSucc
            from rfl, Fin.lastCases_castSucc, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_zero] at hev
        have hsub := sub_eq_zero.mp hev
        dsimp only [gPoly]
        change (Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
          (fun j' => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
            Polynomial.C (x.z j') * (oracles (j', true)).poly)
          (⟨j, hj⟩ : Fin m).castSucc).eval r = _
        rw [hsub]
        ring
      have hω : IsPrimitiveRoot (w ^ (2 ^ j)) (2 ^ (m - (j + 1) + 1)) := by
        rw [show m - (j + 1) + 1 = m - j by omega]
        exact isPrimitiveRoot_pow_two_pow hw (by omega)
      have hω0 : w ^ (2 ^ j) ≠ 0 := hω.ne_zero (by positivity)
      let x0 : F := domainNode w m (m - (j + 1)) i
      have hx0_eq : x0 = (w ^ (2 ^ j)) ^ (2 * i.val) := by
        rw [show x0 = domainNode w m (m - (j + 1)) i from rfl, domainNode_sub w (by omega),
          ← pow_mul, ← pow_mul]
        congr 1; rw [pow_succ]; ring
      have hx0_pow : x0 ^ (2 ^ (m - (j + 1))) = 1 := by
        rw [hx0_eq, ← pow_mul,
          show 2 * i.val * 2 ^ (m - (j + 1)) = 2 ^ (m - (j + 1) + 1) * i.val by
            rw [pow_succ']; ring,
          pow_mul, hω.pow_eq_one, one_pow]
      have hsq : (oracles (⟨j, hj⟩, false)).poly.eval x0 =
          foldedVec m v x.z j (by omega)
            ⟨2 * i.val, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
        have hc := hchk x0
        rw [hx0_pow] at hc
        have hsimp : (1 + (1 : F)) / 2 = 1 ∧ (1 - (1 : F)) / 2 = 0 := by
          constructor <;> field_simp [h2] <;> ring
        rw [hsimp.1, hsimp.2, one_mul, zero_mul, add_zero] at hc
        rw [← hc]
        have hdom0 : x0 = domainNode w m (m - j)
            ⟨2 * i.val, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
          rw [hx0_eq, domainNode_sub w (by omega)]
        rw [hdom0]
        exact ih (by omega) _
      let x1 : F := (w ^ (2 ^ j)) ^ (2 * i.val + 1)
      have hx1_pow : x1 ^ (2 ^ (m - (j + 1))) = -1 := by
        rw [show x1 = (w ^ (2 ^ j)) ^ (2 * i.val + 1) from rfl, pow_add, pow_one, mul_pow,
          ← pow_mul,
          show 2 * i.val * 2 ^ (m - (j + 1)) = 2 ^ (m - (j + 1) + 1) * i.val by
            rw [pow_succ']; ring,
          pow_mul, hω.pow_eq_one, one_pow, one_mul]
        exact pow_two_pow_eq_neg_one hω
      have hx1_shift : (w ^ (2 ^ j))⁻¹ * x1 = x0 := by
        rw [show x1 = (w ^ (2 ^ j)) ^ (2 * i.val + 1) from rfl, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hω0, one_mul, hx0_eq]
      have hno : (oracles (⟨j, hj⟩, true)).poly.eval x0 =
          foldedVec m v x.z j (by omega)
            ⟨2 * i.val + 1, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
        have hc := hchk x1
        rw [hx1_pow, hx1_shift] at hc
        have hsimp : (1 + (-1 : F)) / 2 = 0 ∧ (1 - (-1 : F)) / 2 = 1 := by
          constructor <;> field_simp [h2] <;> ring
        rw [hsimp.1, hsimp.2, zero_mul, one_mul, zero_add] at hc
        rw [← hc]
        have hdom1 : x1 = domainNode w m (m - j)
            ⟨2 * i.val + 1, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
          rw [show x1 = (w ^ (2 ^ j)) ^ (2 * i.val + 1) from rfl, domainNode_sub w (by omega)]
        rw [hdom1]
        exact ih (by omega) _
      have hgsucc : (gPoly ⟨j + 1, by omega⟩).eval x0 =
          (1 - x.z ⟨j, hj⟩) * (oracles (⟨j, hj⟩, false)).poly.eval x0 +
            x.z ⟨j, hj⟩ * (oracles (⟨j, hj⟩, true)).poly.eval x0 := by
        change (Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
          (fun j' => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
            Polynomial.C (x.z j') * (oracles (j', true)).poly) (Fin.succ ⟨j, hj⟩)).eval x0 = _
        simp only [Fin.cases_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [show domainNode w m (m - (j + 1)) i = x0 from rfl, hgsucc, hsq, hno]
      rfl
  have hlast_poly := hall (Fin.last m)
  simp only [mlexCheckPoly, Fin.lastCases_last] at hlast_poly
  have hlast_eval := congrArg (Polynomial.eval (1 : F)) hlast_poly
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero] at hlast_eval
  have hg1 : (gPoly (Fin.last m)).eval 1 = x.s := sub_eq_zero.mp hlast_eval
  have hdomLast : domainNode w m (m - m) ⟨0, by simp⟩ = 1 := by
    rw [domainNode_sub w le_rfl]
    simp
  have hfin := hagree m le_rfl ⟨0, by simp⟩
  rw [hdomLast] at hfin
  rw [← foldedVec_last m v x.z, ← hfin]
  exact hg1

/-- **Proposition 1 — Structural and Arithmetic Complexity Metrics**
(`main.tex:426-431, 454-458`): Protocol 2 has `1` round (`2` spec entries: `1` prover oracle
round + `1` verifier challenge), `2 * m` prover oracles, `3 * m` prover-oracle queries (`3 * m + 1`
total including `f₀(r)`), and prover folding work `∑ j < m, 2 ^ (m - (j + 1)) < 2 ^ m`. -/
theorem prop_mlex2unex_metrics (D m : ℕ) :
    (mlexToUnexSpec F D m).length = 2 ∧
    Fintype.card (Fin m × Bool) = 2 * m ∧
    (∑ j ∈ Finset.range m, 2 ^ (m - (j + 1))) + 1 = 2 ^ m := by
  refine ⟨rfl, by simp [mul_comm], ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [show (∑ k ∈ Finset.range m, 2 ^ (m - (k + 1))) + 2 ^ m + 1 =
      ((∑ k ∈ Finset.range m, 2 ^ (m - (k + 1))) + 1) + 2 ^ m by omega, ih, pow_succ']
    omega

end MlexToUnexHelpers

section MlexToUnexProtocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Protocol 2 (`proto:mlex2unex`, `main.tex:391-411`)** as a public-coin PIOP (`Reduction` to
`Accept` in `Cslib.Interactive`). Requires `2 ^ (m - 1) - 1 ≤ D` so the honest prover's square and
non-square oracle polynomials fit within the global degree bound `D`. -/
noncomputable def mlexToUnexReduction (w : F) (D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    Reduction OracleSpec.empty OracleSpec.empty (mlexToUnexSpec F D m)
      (MlexToUnexStmt F m) (Fin (2 ^ m) → F) Unit Unit where
  prover x v :=
    let oracles : Fin m × Bool → BoundedPoly F D := fun jb =>
      let fj := foldedPoly w m v x.z jb.1.val (Nat.le_of_lt jb.1.isLt)
      let k := m - (jb.1.val + 1)
      have hk : 2 ^ k - 1 ≤ D := by
        have hle : k ≤ m - 1 := by omega
        have hpow : 2 ^ k ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hle
        omega
      if jb.2 then
        ⟨nonSquarePart (w ^ (2 ^ jb.1.val)) k fj,
          (natDegree_nonSquarePart_le _ _ _).trans hk⟩
      else
        ⟨squarePart k fj, (natDegree_squarePart_le _ _).trans hk⟩
    pure (show ProbOracleComp OracleSpec.empty
        ((Fin m × Bool → BoundedPoly F D) ×
          (F → ProbOracleComp OracleSpec.empty (Unit × Unit))) from
      pure (oracles, fun _ => pure ((), ())))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun x c => mlexToUnexVerifierDecide w D m x c.1 }

/-- Deterministic evaluation of Protocol 2's verifier on a complete transcript
`(oracles, r, ())`. -/
private theorem mlexToUnex_outputOn (w : F) (D m : ℕ) (hD : 2 ^ (m - 1) - 1 ≤ D)
    (x : MlexToUnexStmt F m) (oracles : Fin m × Bool → BoundedPoly F D) (r : F) :
    (mlexToUnexReduction w D m hD).verifier.outputOn x (oracles, r, ()) =
      if mlexToUnexCheck m x.z x.s r (x.f0.poly.eval r)
        (fun j => (oracles (j, false)).poly.eval r)
        (fun j => (oracles (j, true)).poly.eval r)
        (fun j => (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r))
      then some () else none := by
  simp only [Verifier.outputOn, mlexToUnexReduction, mlexToUnexVerifierDecide,
    Transcript.challenges, OracleComp.interpret_bind, OracleComp.interpret_pure,
    interpret_queryFin]
  rfl

/-- **Proposition 1 — Perfect Completeness** (`prop:mlex2unex`, `main.tex:424, 437-441`):
Protocol 2 has perfect completeness (error `0`) for `mlexToUnexRel w m`. -/
theorem prop_mlex2unex_complete {w : F} {D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (mlexToUnexReduction w D m hD).Complete World.plain (mlexToUnexRel w m) Accept 0 := by
  intro x v ⟨hf0, hmlex⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [mlexToUnexReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun hnot => hnot ⟨?_, trivial⟩
  change (mlexToUnexReduction w D m hD).verifier.outputOn x (_, r, ()) = some ()
  rw [mlexToUnex_outputOn]
  refine ite_eq_left ?_
  have hlhs : ∀ j : Fin (m + 1),
      (Fin.cases (motive := fun _ => F) (x.f0.poly.eval r)
        (fun j' : Fin m =>
          (1 - x.z j') *
            (squarePart (m - (j'.val + 1)) (foldedPoly w m v x.z j'.val (by omega))).eval r +
          x.z j' * (nonSquarePart (w ^ (2 ^ j'.val)) (m - (j'.val + 1))
            (foldedPoly w m v x.z j'.val (by omega))).eval r) j) =
        (foldedPoly w m v x.z j.val (Nat.le_of_lt_succ j.isLt)).eval r := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change x.f0.poly.eval r = (foldedPoly w m v x.z 0 (Nat.zero_le m)).eval r
      rw [foldedPoly_zero, hf0]
    | succ j' =>
      simp only [Fin.cases_succ]
      change (1 - x.z j') *
          (squarePart (m - (j'.val + 1)) (foldedPoly w m v x.z j'.val (by omega))).eval r +
        x.z j' * (nonSquarePart (w ^ (2 ^ j'.val)) (m - (j'.val + 1))
          (foldedPoly w m v x.z j'.val (by omega))).eval r =
        (foldedPoly w m v x.z (j'.val + 1) j'.isLt).eval r
      have hrec := congrArg (Polynomial.eval r) (foldedPoly_succ j'.isLt hw v x.z)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Fin.eta] using hrec
  refine ⟨fun j => ?_, ?_⟩
  · dsimp only [mlexToUnexCheck]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlhs j.castSucc]
    have hωj : IsPrimitiveRoot (w ^ (2 ^ j.val)) (2 ^ (m - (j.val + 1) + 1)) := by
      rw [show m - (j.val + 1) + 1 = m - j.val by omega]
      exact isPrimitiveRoot_pow_two_pow hw (Nat.le_of_lt j.isLt)
    have hdegj : (foldedPoly w m v x.z j.val (Nat.le_of_lt j.isLt)).degree <
        (2 ^ (m - (j.val + 1) + 1) : ℕ) := by
      rw [show m - (j.val + 1) + 1 = m - j.val by omega]
      exact degree_unex_lt (by omega) hw _
    exact eval_crt_interpolation hωj hdegj r
  · dsimp only [mlexToUnexCheck]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlhs (Fin.last m)]
    change (foldedPoly w m v x.z m le_rfl).eval r = x.s
    rw [foldedPoly_last, Polynomial.eval_C, hmlex]

/-- **Proposition 1 — Round-by-Round Soundness** (`prop:mlex2unex`, `main.tex:425, 443-452`):
Protocol 2 is round-by-round sound with error `max (2 ^ m - 1) (D + 2 ^ (m - 1)) / |F|`. -/
theorem prop_mlex2unex_rbrSound {w : F} {D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (mlexToUnexReduction w D m hD).verifier.RbrSound
      (language (mlexToUnexRel w m)) Set.univ
      (((max (2 ^ m - 1) (D + 2 ^ (m - 1)) : ℕ) : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun x p => match p with
    | none => x ∈ language (mlexToUnexRel w m)
    | some (_, none) => x ∈ language (mlexToUnexRel w m)
    | some (oracles, some (r, _)) =>
      ∀ k : Fin (m + 1), (mlexCheckPoly w D m x oracles k).eval r = 0,
    fun _ hx => hx, fun x => ⟨fun hS _ => hS, fun oracles => ⟨?_, ?_⟩⟩⟩
  · intro hS
    change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
      { r : F | ∀ k : Fin (m + 1), (mlexCheckPoly w D m x oracles k).eval r = 0 } ≤
        ((max (2 ^ m - 1) (D + 2 ^ (m - 1)) : ℕ) : ℝ≥0∞) / Fintype.card F
    have hex : ∃ k : Fin (m + 1), mlexCheckPoly w D m x oracles k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hS (mem_language_of_forall_mlexCheckPoly_eq_zero hw hall)
    obtain ⟨k, hk⟩ := hex
    rw [ProbComp.eval_uniform]
    exact Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
      hk (natDegree_mlexCheckPoly_le w D m x oracles k) (by simp)
      fun r hr => by simpa using hr k
  · rintro r hS ⟨_, _, hout⟩
    rw [mlexToUnex_outputOn] at hout
    split_ifs at hout with hchk
    exact hS ((mlexToUnexCheck_iff_forall_eval_eq_zero w D m x oracles r).mp hchk)

/-- **Proposition 1 — Soundness** (`prop:mlex2unex`, `main.tex:425`): against any prover
strategy, Protocol 2 accepts a false claim with probability at most
`max (2 ^ m - 1) (D + 2 ^ (m - 1)) / |F|`. -/
theorem prop_mlex2unex_sound {w : F} {D m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) (hD : 2 ^ (m - 1) - 1 ≤ D) :
    (mlexToUnexReduction w D m hD).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (mlexToUnexRel w m)) Set.univ
      (((max (2 ^ m - 1) (D + 2 ^ (m - 1)) : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  have h := (prop_mlex2unex_rbrSound hw hD).sound
  simpa [PerChallenge.sum] using h

/-- **Proposition 1 — `O(D / |F|)` Soundness Corollary** (`prop:mlex2unex`, `main.tex:425`):
whenever the global oracle degree bound satisfies `2 ^ m - 1 ≤ D` (the degree of `f₀ = unex[v]`)
and `1 ≤ m`, Protocol 2 has soundness error at most `(2 * D) / |F|`. -/
theorem prop_mlex2unex_sound_le_two_mul {w : F} {D m : ℕ} (hm : 1 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) (hD : 2 ^ m - 1 ≤ D) :
    (mlexToUnexReduction w D m (by
      have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
      omega)).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (mlexToUnexRel w m)) Set.univ
      (((2 * D : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  have hD' : 2 ^ (m - 1) - 1 ≤ D := by
    have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
    omega
  intro x hx α P
  refine (prop_mlex2unex_sound hw hD' x hx α P).trans ?_
  gcongr
  have hle1 : 2 ^ (m - 1) ≤ D := by
    have hmul : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  exact_mod_cast (max_le (by omega) (by omega) : max (2 ^ m - 1) (D + 2 ^ (m - 1)) ≤ 2 * D)

end MlexToUnexProtocol

/-! ### Formalization Note witness: intermediate `D / |F|` bound in `prop:mlex2unex` proof -/

section ProofBoundWitness

/-- Concrete witness (`main.tex:451-452`): over `ZMod 5` (`|F| = 5`, `w = 2`, primitive `4`th root
of unity, `m = 2`) and degree bound `D = 0` (`f₀ = 0`, `z = (0, 0)`, false claim `s = 1 ≠ 0`),
there exist degree-`0` prover oracles accepted at two field elements `r ∈ {2, 3}`, giving
acceptance probability `2 / 5 > 0 = D / 5`. This confirms why the exact error is
`max (2 ^ m - 1) (D + 2 ^ (m - 1)) / |F|` (which is `≤ 2 * D / |F|` once `2 ^ m - 1 ≤ D`). -/
theorem mlex2unex_proof_bound_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (w : F) (x : MlexToUnexStmt F 2) (oracles : Fin 2 × Bool → BoundedPoly F 0),
      Fintype.card F = 5 ∧
      IsPrimitiveRoot w (2 ^ 2) ∧
      x ∉ language (mlexToUnexRel w 2) ∧
      2 ≤ (Finset.univ.filter fun r : F =>
        mlexToUnexCheck 2 x.z x.s r (x.f0.poly.eval r)
          (fun j => (oracles (j, false)).poly.eval r)
          (fun j => (oracles (j, true)).poly.eval r)
          (fun j => (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r))).card := by
  have h2_4 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have h2_1 : (2 : ZMod 5) ^ 1 ≠ 1 := by decide
  have h2_2 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
  have h2_3 : (2 : ZMod 5) ^ 3 ≠ 1 := by decide
  have h23 : (2 : ZMod 5) * 3 = 1 := by decide
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h2ne3 : (2 : ZMod 5) ≠ 3 := by decide
  have h1_22 : (1 : ZMod 5) + 2 ^ 2 = 0 := by decide
  have h1_32 : (1 : ZMod 5) + 3 ^ 2 = 0 := by decide
  have hcard5 : Fintype.card (ZMod 5) = 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let w : ZMod 5 := 2
  let x : MlexToUnexStmt (ZMod 5) 2 := ⟨BoundedPoly.zero 3, fun _ => 0, 1⟩
  let oracles : Fin 2 × Bool → BoundedPoly (ZMod 5) 0 := fun jb =>
    if jb = (⟨0, by omega⟩, true) then BoundedPoly.zero 0 else ⟨1, by simp⟩
  have hw : IsPrimitiveRoot w (2 ^ 2) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨h2_4, fun l hl => ?_⟩
    have hpow : (2 : ZMod 5) ^ (l % 4) = 1 := by
      have hdiv := Nat.div_add_mod l 4
      rw [← hdiv, pow_add, pow_mul, h2_4, one_pow, one_mul] at hl
      exact hl
    have hlt : l % 4 < 4 := Nat.mod_lt l (by omega)
    interval_cases h : l % 4
    · exact Nat.dvd_of_mod_eq_zero h
    · exact absurd hpow h2_1
    · exact absurd hpow h2_2
    · exact absurd hpow h2_3
  have hinv2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right h23
  refine ⟨ZMod 5, inferInstance, inferInstance, inferInstance, w, x, oracles, hcard5, hw, ?_, ?_⟩
  · rintro ⟨v, hf0, hmlex⟩
    have hv : ∀ i : Fin (2 ^ 2), v i = 0 := by
      intro i
      have hev := congrArg (Polynomial.eval (domainNode w 2 2 i)) hf0
      rw [eval_unex le_rfl hw] at hev
      simpa [x, BoundedPoly.zero_poly] using hev.symm
    have h0 : MvPolynomial.eval (fun _ : Fin 2 => (0 : ZMod 5)) (mlex 2 v) = 0 := by
      have hpt : (fun _ : Fin 2 => (0 : ZMod 5)) = Cslib.BitString.bitPoint (fun _ => false) := by
        funext i; rfl
      rw [hpt, eval_mlex_bitPoint, hv]
    rw [h0] at hmlex
    exact h01 hmlex
  · have hsub : ({2, 3} : Finset (ZMod 5)) ⊆ Finset.univ.filter fun r : ZMod 5 =>
        mlexToUnexCheck 2 x.z x.s r (x.f0.poly.eval r)
          (fun j => (oracles (j, false)).poly.eval r)
          (fun j => (oracles (j, true)).poly.eval r)
          (fun j => (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r)) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have hc1 : Fin.cases (motive := fun _ => ZMod 5) 0 (fun _ : Fin 2 => 1) 1 = 1 := rfl
      have hc2 : Fin.cases (motive := fun _ => ZMod 5) 0 (fun _ : Fin 2 => 1) 2 = 1 := rfl
      rcases hr with rfl | rfl
      · refine ⟨fun j => ?_, ?_⟩
        · fin_cases j
          · simp [x, oracles, BoundedPoly.zero_poly, div_eq_mul_inv, hinv2, h1_22]
          · have h1 : (1 : ZMod 5) = (1 + 2) * 3 + (1 - 2) * 3 := by
              calc (1 : ZMod 5) = 2 * 3 := h23.symm
                _ = (1 + 2) * 3 + (1 - 2) * 3 := by ring
            simpa [x, oracles, BoundedPoly.zero_poly, div_eq_mul_inv, hinv2, hc1] using h1
        · simp [x, oracles, BoundedPoly.zero_poly, hc2]
      · refine ⟨fun j => ?_, ?_⟩
        · fin_cases j
          · simp [x, oracles, BoundedPoly.zero_poly, div_eq_mul_inv, hinv2, h1_32]
          · have h1 : (1 : ZMod 5) = (1 + 3) * 3 + (1 - 3) * 3 := by
              calc (1 : ZMod 5) = 2 * 3 := h23.symm
                _ = (1 + 3) * 3 + (1 - 3) * 3 := by ring
            simpa [x, oracles, BoundedPoly.zero_poly, div_eq_mul_inv, hinv2, hc1] using h1
        · simp [x, oracles, BoundedPoly.zero_poly, hc2]
    have hcard : ({2, 3} : Finset (ZMod 5)).card = 2 := Finset.card_pair h2ne3
    calc 2 = ({2, 3} : Finset (ZMod 5)).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub

end ProofBoundWitness

/-! ### Counterexample: literal global degree bound `D` on `f₀` (`main.tex:417-425`) -/

section HigherDegreeCounterexample

/-- Statement of Protocol 2 using the literal global oracle degree bound `D` (`main.tex:285, 425`)
for `f₀ : BoundedPoly F D`, without the implicit `deg(f₀) < 2 ^ m` restriction. -/
@[ext]
public structure MlexToUnexRawStmt (F : Type) [Semiring F] (D m : ℕ) where
  /-- Input polynomial `f₀` subject only to the global degree bound `D`. -/
  f0 : BoundedPoly F D
  /-- Evaluation point `(z₁, ..., zₘ)`. -/
  z : Fin m → F
  /-- Claimed evaluation `s`. -/
  s : F

/-- Relation `R` of Proposition 1 (`main.tex:416-420`) on `MlexToUnexRawStmt`. -/
def mlexToUnexRawRel {F : Type} [Field F] (w : F) (D m : ℕ) :
    MlexToUnexRawStmt F D m → (Fin (2 ^ m) → F) → Prop :=
  fun x v => x.f0.poly = unex w m m v ∧ MvPolynomial.eval x.z (mlex m v) = x.s

/-- Protocol 2 verifier applied directly to `MlexToUnexRawStmt F D m`. -/
noncomputable def mlexToUnexRawVerifier {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (w : F) (D m : ℕ) :
    Verifier OracleSpec.empty (mlexToUnexSpec F D m) (MlexToUnexRawStmt F D m) Unit where
  samplers := (ProbComp.uniform F, ())
  decide x c := do
    let r : F := c.1
    let sq_r ← queryFin m (fun j => ⟨.inr (.inl ((j, false), r)), id⟩)
    let no_r ← queryFin m (fun j => ⟨.inr (.inl ((j, true), r)), id⟩)
    let no_shift ← queryFin m
      (fun j => ⟨.inr (.inl ((j, true), (w ^ (2 ^ j.val))⁻¹ * r)), id⟩)
    return if mlexToUnexCheck m x.z x.s r (x.f0.poly.eval r) sq_r no_r no_shift
      then some () else none

/-- **Counterexample to literal global degree bound `D` on `f₀`** (`prop:mlex2unex`,
`main.tex:413-432`): for every `m ≥ 1`, every `D ≥ 2 ^ m`, and every finite field `F` with a
primitive `2^m`-th root of unity `w`, there exist a false instance `x ∉ L(R)`
(with `deg(f₀) = 2^m ≤ D`, outside the range of `unex`) and a cheating prover accepted by
Protocol 2's verifier with **exact probability `1`**. Hence enforcing
`f₀ : BoundedPoly F (2 ^ m - 1)` in `MlexToUnexStmt` is both necessary and sharp. -/
theorem mlex2unex_higher_deg_f0_not_sound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w : F} {D m : ℕ} (hm : 1 ≤ m) (hD : 2 ^ m ≤ D) (hw : IsPrimitiveRoot w (2 ^ m)) :
    ∃ (x : MlexToUnexRawStmt F D m)
      (P : ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) (mlexToUnexSpec F D m) Unit)),
      x ∉ language (mlexToUnexRawRel w D m) ∧
      (World.plain.eval ((mlexToUnexRawVerifier w D m).execute x P)).toOuterMeasure
        { r | r.output = some () } = 1 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow hm hw
  have hm_eq : m = (m - 1) + 1 := by omega
  have hw_pow : w ^ (2 ^ (m - 1)) = -1 := by
    have hw' : IsPrimitiveRoot w (2 ^ ((m - 1) + 1)) := hm_eq ▸ hw
    exact pow_two_pow_eq_neg_one hw'
  have hwinv_pow : (w⁻¹) ^ (2 ^ (m - 1)) = -1 := by
    rw [inv_pow, hw_pow, inv_neg, inv_one]
  let k := 2 ^ (m - 1)
  have hk_add : k + k = 2 ^ m := by
    dsimp [k]
    rw [← two_mul, ← pow_succ', ← hm_eq]
  have hk_lt : k < 2 ^ m := by
    have hk_pos : 0 < k := by positivity
    omega
  let f0Poly : Polynomial F :=
    Polynomial.C (2 : F)⁻¹ * (Polynomial.X ^ (2 ^ m) - Polynomial.X ^ k)
  have hf0_deg_le : f0Poly.natDegree ≤ D := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    exact (max_le (Polynomial.natDegree_X_pow_le _)
      ((Polynomial.natDegree_X_pow_le _).trans hk_lt.le)).trans hD
  let x : MlexToUnexRawStmt F D m := ⟨⟨f0Poly, hf0_deg_le⟩, fun _ => 0, 0⟩
  let oracles : Fin m × Bool → BoundedPoly F D := fun jb =>
    if jb.1.val = 0 ∧ jb.2 = true then
      ⟨Polynomial.X ^ k, (Polynomial.natDegree_X_pow_le _).trans (hk_lt.le.trans hD)⟩
    else BoundedPoly.zero D
  let P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (mlexToUnexSpec F D m) Unit) :=
    pure (show ProbOracleComp OracleSpec.empty
        ((Fin m × Bool → BoundedPoly F D) × (F → ProbOracleComp OracleSpec.empty Unit)) from
      pure (oracles, fun _ => pure ()))
  refine ⟨x, P, ?_, ?_⟩
  · rintro ⟨v, hf0, _⟩
    have hdeg_unex : (unex w m m v).degree < (2 ^ m : ℕ) := degree_unex_lt le_rfl hw v
    have hcoeff : f0Poly.coeff (2 ^ m) = (2 : F)⁻¹ := by
      simp only [f0Poly, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      simp [hk_lt.ne.symm]
    have hcoeff_unex : (unex w m m v).coeff (2 ^ m) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt hdeg_unex
    have heq := congrArg (fun p : Polynomial F => p.coeff (2 ^ m)) hf0
    change f0Poly.coeff (2 ^ m) = (unex w m m v).coeff (2 ^ m) at heq
    rw [hcoeff, hcoeff_unex] at heq
    exact (inv_ne_zero h2) heq
  · have hcheck_all : ∀ r : F,
        mlexToUnexCheck m x.z x.s r (x.f0.poly.eval r)
          (fun j => (oracles (j, false)).poly.eval r)
          (fun j => (oracles (j, true)).poly.eval r)
          (fun j => (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r)) := by
      intro r
      have hsq_zero : ∀ j : Fin m, (oracles (j, false)).poly = 0 := fun j => by
        simp [oracles, BoundedPoly.zero_poly]
      have hno_ne : ∀ j : Fin m, j.val ≠ 0 → (oracles (j, true)).poly = 0 := fun j hj => by
        simp [oracles, hj, BoundedPoly.zero_poly]
      have hlhs_succ : ∀ j : Fin m,
          Fin.cases (motive := fun _ => F) (x.f0.poly.eval r)
            (fun j' : Fin m =>
              (1 - x.z j') * (oracles (j', false)).poly.eval r +
                x.z j' * (oracles (j', true)).poly.eval r) j.succ = 0 := by
        intro j
        simp [x, hsq_zero j]
      refine ⟨fun j => ?_, ?_⟩
      · dsimp only
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
          subst hj_eq
          have hsub_exp : m - (0 + 1) = m - 1 := by omega
          have h_lhs : Fin.cases (motive := fun _ => F) (x.f0.poly.eval r)
              (fun j' : Fin m =>
                (1 - x.z j') * (oracles (j', false)).poly.eval r +
                  x.z j' * (oracles (j', true)).poly.eval r) (Fin.castSucc ⟨0, hm⟩) =
              f0Poly.eval r := rfl
          rw [h_lhs, hsub_exp]
          have hor0f : (oracles (⟨0, hm⟩, false)).poly.eval r = 0 := by
            simp [oracles, BoundedPoly.zero_poly]
          have hor0t : (oracles (⟨0, hm⟩, true)).poly.eval ((w ^ (2 ^ 0))⁻¹ * r) =
              -(r ^ k) := by
            simp only [oracles, pow_zero, pow_one, and_self, ↓reduceIte, Polynomial.eval_pow,
              Polynomial.eval_X, mul_pow]
            dsimp only [k]
            rw [hwinv_pow, neg_mul, one_mul]
          rw [hor0f, hor0t]
          change f0Poly.eval r =
            (1 + r ^ k) / 2 * 0 + (1 - r ^ k) / 2 * -(r ^ k)
          have hrpow : r ^ (2 ^ m) = r ^ k * r ^ k := by
            rw [← hk_add, pow_add]
          simp only [f0Poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, hrpow]
          ring
        · have hj_eq : j.castSucc = (⟨j.val - 1, by omega⟩ : Fin m).succ := by
            ext; simp; omega
          rw [hj_eq, hlhs_succ]
          have hsq0 : (oracles (j, false)).poly.eval r = 0 := by
            simp [oracles, BoundedPoly.zero_poly]
          have hno0 : (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r) = 0 := by
            rw [hno_ne j (by omega), Polynomial.eval_zero]
          simp [hsq0, hno0]
      · dsimp only
        have hlast : Fin.last m = (⟨m - 1, by omega⟩ : Fin m).succ := by
          ext; simp; omega
        rw [hlast, hlhs_succ]
    have hsam : (mlexToUnexRawVerifier w D m).samplers = (ProbComp.uniform F, ()) := rfl
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, hsam]
    simp only [P, runStrategy, plainLaw_bind, plainLaw_pure,
      plainLaw_sample, PMF.pure_bind, PMF.bind_bind,
      PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ r : F,
        (PMF.pure ((oracles, r, ()), ())).toOuterMeasure
          ((fun res : Transcript (mlexToUnexSpec F D m) × Unit =>
            (res.1, (mlexToUnexRawVerifier w D m).outputOn x res.1, res.2)) ⁻¹'
            { res | res.2.1 = some () }) = 1 := by
      intro r
      rw [PMF.toOuterMeasure_pure_apply]
      have hout : (mlexToUnexRawVerifier w D m).outputOn x (oracles, r, ()) = some () := by
        have hdef : (mlexToUnexRawVerifier w D m).outputOn x (oracles, r, ()) =
            if mlexToUnexCheck m x.z x.s r (x.f0.poly.eval r)
              (fun j => (oracles (j, false)).poly.eval r)
              (fun j => (oracles (j, true)).poly.eval r)
              (fun j => (oracles (j, true)).poly.eval ((w ^ (2 ^ j.val))⁻¹ * r))
            then some () else none := by
          simp only [Verifier.outputOn, mlexToUnexRawVerifier, Transcript.challenges,
            OracleComp.interpret_bind, OracleComp.interpret_pure, interpret_queryFin]
          rfl
        rw [hdef]
        exact ite_eq_left (hcheck_all r)
      simp [hout]
    simp_rw [hterm, mul_one]
    exact (ProbComp.eval (ProbComp.uniform F)).tsum_coe

end HigherDegreeCounterexample

/-! ### Section 3.3: Early-stopped adaptor and logarithmic round reduction (`main.tex:496-512`) -/

/-- Statement for the early-stopped `k`-step adaptor (`main.tex:499-501`): authenticates a
reduced polynomial `f_k` agreeing on `{w^(2^k * i)}` with the partial multilinear evaluation
`mlex[v](z₁, ..., zₖ, x_{k+1}, ..., xₘ)`. -/
@[ext]
public structure EarlyStopStmt (F : Type) [Semiring F] (m k : ℕ) where
  /-- The input polynomial `f₀` of degree `< 2 ^ m`. -/
  f0 : BoundedPoly F (2 ^ m - 1)
  /-- The first `k` coordinates `(z₁, ..., zₖ)` fixed by early-stopped sumcheck. -/
  z : Fin k → F

section RoundReduction

variable {F : Type} [Field F]

/-- Early-stopped `k`-step verification lemma (`main.tex:500`): if `k ≤ m` and the first `k`
CRT checks hold as polynomial identities, then the `k`-th folded polynomial `g_k` agrees on
all `2 ^ (m - k)` nodes `{w^(2^k * i)}` with `mlex[v](z₁, ..., zₖ, ·)`. -/
theorem earlyStop_eval_eq_foldedVec {w : F} {D m k : ℕ} (hk : k ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) (x : EarlyStopStmt F m k)
    (oracles : Fin k × Bool → BoundedPoly F D)
    (hchecks : ∀ j : Fin k,
      let gPrev : Polynomial F :=
        Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
          (fun j' : Fin k => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
            Polynomial.C (x.z j') * (oracles (j', true)).poly) j.castSucc
      gPrev =
        Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X ^ (2 ^ (m - (j.val + 1)))) *
          (oracles (j, false)).poly +
        Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X ^ (2 ^ (m - (j.val + 1)))) *
          (oracles (j, true)).poly.comp (Polynomial.C (w ^ (2 ^ j.val))⁻¹ * Polynomial.X)) :
    let v : Fin (2 ^ m) → F := fun i => x.f0.poly.eval (domainNode w m m i)
    let zExt : Fin m → F := fun i => if h : i.val < k then x.z ⟨i.val, h⟩ else 0
    let gEnd : Polynomial F :=
      Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
        (fun j' : Fin k => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
          Polynomial.C (x.z j') * (oracles (j', true)).poly) (Fin.last k)
    ∀ i : Fin (2 ^ (m - k)),
      gEnd.eval (domainNode w m (m - k) i) = foldedVec m v zExt k hk i := by
  intro v zExt gEnd
  let gPoly : Fin (k + 1) → Polynomial F := fun j =>
    Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
      (fun j' => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
        Polynomial.C (x.z j') * (oracles (j', true)).poly) j
  have hagree : ∀ (j : ℕ) (hj : j ≤ k) (i : Fin (2 ^ (m - j))),
      (gPoly ⟨j, by omega⟩).eval (domainNode w m (m - j) i) =
        foldedVec m v zExt j (by omega) i := by
    intro j
    induction j with
    | zero =>
      intro _ i
      simp [gPoly, foldedVec, v]
    | succ j ih =>
      intro hj i
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hw
      have hstep := hchecks ⟨j, hj⟩
      have hω : IsPrimitiveRoot (w ^ (2 ^ j)) (2 ^ (m - (j + 1) + 1)) := by
        rw [show m - (j + 1) + 1 = m - j by omega]
        exact isPrimitiveRoot_pow_two_pow hw (by omega)
      have hω0 : w ^ (2 ^ j) ≠ 0 := hω.ne_zero (by positivity)
      let x0 : F := domainNode w m (m - (j + 1)) i
      have hx0_eq : x0 = (w ^ (2 ^ j)) ^ (2 * i.val) := by
        rw [show x0 = domainNode w m (m - (j + 1)) i from rfl, domainNode_sub w (by omega),
          ← pow_mul, ← pow_mul]
        congr 1; rw [pow_succ]; ring
      have hx0_pow : x0 ^ (2 ^ (m - (j + 1))) = 1 := by
        rw [hx0_eq, ← pow_mul,
          show 2 * i.val * 2 ^ (m - (j + 1)) = 2 ^ (m - (j + 1) + 1) * i.val by
            rw [pow_succ']; ring,
          pow_mul, hω.pow_eq_one, one_pow]
      have hsq : (oracles (⟨j, hj⟩, false)).poly.eval x0 =
          foldedVec m v zExt j (by omega)
            ⟨2 * i.val, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
        have hc := congrArg (Polynomial.eval x0) hstep
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp,
          hx0_pow] at hc
        have hsimp : (2 : F)⁻¹ * (1 + 1) = 1 ∧ (2 : F)⁻¹ * (1 - 1) = 0 := by
          constructor <;> field_simp [h2] <;> ring
        rw [hsimp.1, hsimp.2, one_mul, zero_mul, add_zero] at hc
        rw [← hc]
        have hdom0 : x0 = domainNode w m (m - j)
            ⟨2 * i.val, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
          rw [hx0_eq, domainNode_sub w (by omega)]
        rw [hdom0]
        exact ih (by omega) _
      let x1 : F := (w ^ (2 ^ j)) ^ (2 * i.val + 1)
      have hx1_pow : x1 ^ (2 ^ (m - (j + 1))) = -1 := by
        rw [show x1 = (w ^ (2 ^ j)) ^ (2 * i.val + 1) from rfl, pow_add, pow_one, mul_pow,
          ← pow_mul,
          show 2 * i.val * 2 ^ (m - (j + 1)) = 2 ^ (m - (j + 1) + 1) * i.val by
            rw [pow_succ']; ring,
          pow_mul, hω.pow_eq_one, one_pow, one_mul]
        exact pow_two_pow_eq_neg_one hω
      have hx1_shift : (w ^ (2 ^ j))⁻¹ * x1 = x0 := by
        rw [show x1 = (w ^ (2 ^ j)) ^ (2 * i.val + 1) from rfl, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hω0, one_mul, hx0_eq]
      have hno : (oracles (⟨j, hj⟩, true)).poly.eval x0 =
          foldedVec m v zExt j (by omega)
            ⟨2 * i.val + 1, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
        have hc := congrArg (Polynomial.eval x1) hstep
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp,
          hx1_pow, hx1_shift] at hc
        have hsimp : (2 : F)⁻¹ * (1 + -1) = 0 ∧ (2 : F)⁻¹ * (1 - -1) = 1 := by
          constructor <;> field_simp [h2] <;> ring
        rw [hsimp.1, hsimp.2, zero_mul, one_mul, zero_add] at hc
        rw [← hc]
        have hdom1 : x1 = domainNode w m (m - j)
            ⟨2 * i.val + 1, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
          rw [show x1 = (w ^ (2 ^ j)) ^ (2 * i.val + 1) from rfl, domainNode_sub w (by omega)]
        rw [hdom1]
        exact ih (by omega) _
      have hgsucc : (gPoly ⟨j + 1, by omega⟩).eval x0 =
          (1 - x.z ⟨j, hj⟩) * (oracles (⟨j, hj⟩, false)).poly.eval x0 +
            x.z ⟨j, hj⟩ * (oracles (⟨j, hj⟩, true)).poly.eval x0 := by
        change (Fin.cases (motive := fun _ => Polynomial F) x.f0.poly
          (fun j' => Polynomial.C (1 - x.z j') * (oracles (j', false)).poly +
            Polynomial.C (x.z j') * (oracles (j', true)).poly) (Fin.succ ⟨j, hj⟩)).eval x0 = _
        simp only [Fin.cases_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have hjlt : j < k := hj
      have hz : zExt ⟨j, by omega⟩ = x.z ⟨j, hjlt⟩ := dite_eq_left hjlt
      have hfold : foldedVec m v zExt (j + 1) (by omega) i =
          (1 - x.z ⟨j, hjlt⟩) *
            foldedVec m v zExt j (by omega)
              ⟨2 * i.val, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ +
          x.z ⟨j, hjlt⟩ *
            foldedVec m v zExt j (by omega)
              ⟨2 * i.val + 1, by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']; omega⟩ := by
        rw [← hz]; rfl
      rw [show domainNode w m (m - (j + 1)) i = x0 from rfl, hgsucc, hsq, hno, hfold]
  exact hagree k le_rfl

/-- **Logarithmic round-reduction complexity identity** (`main.tex:504-509`): for any real
`m ≥ 2`, `(m - log₂ m) * 2^(m - log₂ m) = 2^m * (1 - log₂ m / m) < 2^m`, showing that stopping
after `k = log₂ m` rounds makes a quasilinear single-round sumcheck strictly linear `O(2^m)`. -/
theorem roundReduction_log_bound {m : ℝ} (hm : 2 ≤ m) :
    (m - Real.logb 2 m) * (2 : ℝ) ^ (m - Real.logb 2 m) =
      (2 : ℝ) ^ m * (1 - Real.logb 2 m / m) ∧
    (2 : ℝ) ^ m * (1 - Real.logb 2 m / m) < (2 : ℝ) ^ m := by
  have hm_pos : 0 < m := by linarith
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ (m - Real.logb 2 m) = (2 : ℝ) ^ m / m := by
    rw [Real.rpow_sub h2_pos, Real.rpow_logb h2_pos (by norm_num) hm_pos]
  have heq : (m - Real.logb 2 m) * (2 : ℝ) ^ (m - Real.logb 2 m) =
      (2 : ℝ) ^ m * (1 - Real.logb 2 m / m) := by
    rw [hpow]
    field_simp [hm_pos.ne']
  refine ⟨heq, ?_⟩
  have hlog_pos : 0 < Real.logb 2 m := by
    rw [Real.logb_pos_iff (by norm_num) hm_pos]
    linarith
  have hpow_pos : 0 < (2 : ℝ) ^ m := Real.rpow_pos_of_pos h2_pos m
  have hfrac_pos : 0 < Real.logb 2 m / m := div_pos hlog_pos hm_pos
  nlinarith

end RoundReduction

end Papers.arxiv_2505_00554
