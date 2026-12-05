module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Feng, Liang Feng Zhang, "On the
   Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing", arXiv:2512.01604,
   https://arxiv.org/abs/2512.01604. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01604.Defs
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Context-Hiding Property of Shamir-Based IT-HSS for Monomials

Formalization of Section 4 (`\label{sec_mon}`, `main.tex:295-505`) of
*On the Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing*
by Shuai Feng and Liang Feng Zhang (`arXiv:2512.01604`).

## Main definitions

- `Papers.arxiv_2512_01604.multilinearMonomial`: the multilinear monomial
  `f(x) = x_1 ⋯ x_d`.
- `Papers.arxiv_2512_01604.univariatePowerMonomial`: the univariate power monomial
  `f(x) = x^d`.
- `Papers.arxiv_2512_01604.generalMonomial`: the general monomial
  `f(x) = x_1^{d_1} ⋯ x_n^{d_n}`.
- `Papers.arxiv_2512_01604.nonzeroDomain`: the restricted domain `(F^*)^n`.
- `Papers.arxiv_2512_01604.multilinearAttackAdversary`: the explicit Vandermonde-based
  distinguisher constructed in the proof of Theorem 2.

## Main results

- `shamirITHSS_perfectlyContextHiding_one` and `shamirITHSS_perfectlyContextHiding_var`
  (Theorem 1, `main.tex:301-303`): perfect context hiding for `f_0 = 1` on any domain and
  `f_1(x) = x` on `F`.
- `multilinearAttackAdversary_adv`, `shamirITHSS_not_perfectlyContextHiding_multilinear`, and
  `shamirITHSS_not_contextHiding_multilinear` (Theorem 2,
  `main.tex:307-397`): exact advantage `(q - 1)^{d-1} / (2 q^{d-1}) ≥ 1 / 2^d` and failure of
  (perfect and asymptotic) context hiding for `f(x) = ∏_{i=1}^d x_i` (`d ≥ 2`).
- `shamirITHSS_perfectlyContextHiding_power` (Theorem 3,
  `main.tex:402-453`): perfect context hiding for `f(x) = x^d` on `F`.
- `shamirITHSS_perfectlyContextHiding_generalMonomial` (Theorem 4,
  `main.tex:458-504`): perfect context hiding for `f(x) = ∏_{i=1}^n x_i^{d_i}` on `(F^*)^n`.
-/

public section

namespace Papers.arxiv_2512_01604

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal ENNReal

/-- The `d`-variate multilinear monomial `f(x) = ∏_{i=1}^d x_i`. -/
@[expose]
noncomputable def multilinearMonomial (F : Type*) [CommSemiring F] (d : ℕ) :
    MvPolynomial (Fin d) F :=
  ∏ i : Fin d, MvPolynomial.X i

/-- The univariate monomial `f(x) = x^d` viewed as a 1-variate polynomial. -/
@[expose]
noncomputable def univariatePowerMonomial (F : Type*) [CommSemiring F] (d : ℕ) :
    MvPolynomial (Fin 1) F :=
  MvPolynomial.X 0 ^ d

/-- The general `n`-variate monomial `f(x) = ∏_{i=1}^n x_i^{d_i}`. -/
@[expose]
noncomputable def generalMonomial (F : Type*) [CommSemiring F] {n : ℕ} (d : Fin n → ℕ) :
    MvPolynomial (Fin n) F :=
  ∏ i : Fin n, MvPolynomial.X i ^ d i

/-- The nonzero domain `(F^*)^n = { x ∈ F^n | ∀ i, x_i ≠ 0 }`. -/
@[expose]
def nonzeroDomain (F : Type*) [Zero F] (n : ℕ) : Set (Fin n → F) :=
  { x | ∀ i, x i ≠ 0 }

@[simp]
theorem eval_multilinearMonomial {F : Type*} [CommSemiring F] {d : ℕ} (x : Fin d → F) :
    MvPolynomial.eval x (multilinearMonomial F d) = ∏ i : Fin d, x i := by
  simp [multilinearMonomial]

/-- Explicit 2-variable expansion `multilinearMonomial F 2 = X 0 * X 1`. -/
theorem multilinearMonomial_two (F : Type*) [CommSemiring F] :
    multilinearMonomial F 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [multilinearMonomial, Fin.prod_univ_two]

@[simp]
theorem eval_univariatePowerMonomial {F : Type*} [CommSemiring F] {d : ℕ} (x : Fin 1 → F) :
    MvPolynomial.eval x (univariatePowerMonomial F d) = (x 0) ^ d := by
  simp [univariatePowerMonomial]

@[simp]
theorem eval_generalMonomial {F : Type*} [CommSemiring F] {n : ℕ} (d : Fin n → ℕ)
    (x : Fin n → F) :
    MvPolynomial.eval x (generalMonomial F d) = ∏ i : Fin n, (x i) ^ d i := by
  simp [generalMonomial]

/-! ### Theorem 1 (`main.tex:301-303`) -/

/-- **Theorem 1 (part 1)** (`main.tex:301-303`): Shamir-based IT-HSS is perfectly context-hiding
for the constant monomial `f₀ = 1` on an arbitrary (in particular non-empty) domain `D`. -/
theorem shamirITHSS_perfectlyContextHiding_one {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (n : ℕ) (D : Set (Fin n → F)) :
    IsPerfectlyContextHiding (shamirITHSS params n) (1 : MvPolynomial (Fin n) F) D := by
  rw [isPerfectlyContextHiding_iff_outShareDist_eq]
  intro x₀ _ x₁ _ _ _
  simp [shamirITHSS_outShareDist]

/-- **Theorem 1 (part 2)** (`main.tex:301-303`): Shamir-based IT-HSS is perfectly context-hiding
for `f₁(x) = x` on the full domain `F`. -/
theorem shamirITHSS_perfectlyContextHiding_var {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    IsPerfectlyContextHiding (shamirITHSS params 1)
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F) Set.univ := by
  apply isPerfectlyContextHiding_of_injOn
  intro x _ y _ hxy
  ext i
  rw [Fin.eq_zero i]
  simpa using hxy

/-- **Theorem 1** (`main.tex:301-303`) specialized to `𝔽_p = ZMod p`. -/
theorem theorem_one_zp (p m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p)
    (n : ℕ) (D : Set (Fin n → ZMod p)) :
    IsPerfectlyContextHiding (shamirITHSSZp p n m t ht hm)
        (1 : MvPolynomial (Fin n) (ZMod p)) D ∧
      IsPerfectlyContextHiding (shamirITHSSZp p 1 m t ht hm)
        (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod p)) Set.univ :=
  ⟨shamirITHSS_perfectlyContextHiding_one (shamirParams p m t ht hm) n D,
    shamirITHSS_perfectlyContextHiding_var (shamirParams p m t ht hm)⟩

/-! ### Theorem 2 (`\label{thm_m22}`, `main.tex:307-397`) -/

private theorem attack_dim_le {m d t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t) (hdt : d * t < m) :
    d * t - d + 2 ≤ m := by
  have h1 : d ≤ d * t := Nat.le_mul_of_pos_right d ht
  omega

private theorem attack_dim_pos {d t : ℕ} : 0 < d * t - d + 2 := by
  omega

private noncomputable def shiftedVandermonde {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) :
    Matrix (Fin (d * params.threshold - d + 2)) (Fin (d * params.threshold - d + 2)) F :=
  Matrix.of fun r j ↦
    (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ (d - 1 + r.1)

private theorem shiftedVandermonde_eq {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) :
    shiftedVandermonde params hd ht hdt =
      Matrix.transpose (Matrix.vandermonde fun j : Fin (d * params.threshold - d + 2) ↦
          params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) *
        Matrix.diagonal fun j : Fin (d * params.threshold - d + 2) ↦
          (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ (d - 1) := by
  ext r j
  simp only [shiftedVandermonde, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.vandermonde_apply, pow_add, mul_comm]

private theorem det_shiftedVandermonde_ne_zero {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) :
    (shiftedVandermonde params hd ht hdt).det ≠ 0 := by
  rw [shiftedVandermonde_eq params hd ht hdt, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_vandermonde]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    refine sub_ne_zero.mpr fun heq ↦ ?_
    have hfin : j = i := Fin.castLE_injective _ (params.point_injective heq)
    exact ne_of_gt hj hfin
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact pow_ne_zero _ (params.point_nonzero _)

/-- The linear-combination vector `a ∈ F^{dt - d + 2}` satisfying `A a = (1, 0, …, 0)^⊤`
from the proof of Theorem 2 (`main.tex:350-365`). -/
noncomputable def multilinearAttackWeights {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) :
    Fin (d * params.threshold - d + 2) → F :=
  (shiftedVandermonde params hd ht hdt)⁻¹.mulVec (Pi.single ⟨0, attack_dim_pos⟩ 1)

private theorem shiftedVandermonde_mulVec_attackWeights {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) :
    (shiftedVandermonde params hd ht hdt).mulVec
        (multilinearAttackWeights params hd ht hdt) =
      Pi.single ⟨0, attack_dim_pos⟩ 1 := by
  rw [multilinearAttackWeights, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_shiftedVandermonde_ne_zero _ hd ht hdt)),
    Matrix.one_mulVec]

private theorem sum_attackWeights_pow {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (r : Fin (d * params.threshold - d + 2)) :
    ∑ j : Fin (d * params.threshold - d + 2),
        multilinearAttackWeights params hd ht hdt j *
          (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ (d - 1 + r.1) =
      if r.1 = 0 then 1 else 0 := by
  have h := congrFun (shiftedVandermonde_mulVec_attackWeights params hd ht hdt) r
  simp only [Matrix.mulVec, dotProduct, shiftedVandermonde, Matrix.of_apply,
    Pi.single_apply] at h
  have hcomm :
      ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ (d - 1 + r.1) =
        ∑ j : Fin (d * params.threshold - d + 2),
          (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ (d - 1 + r.1) *
            multilinearAttackWeights params hd ht hdt j := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcomm, h]
  exact if_congr ⟨fun heq ↦ congrArg Fin.val heq, fun heq ↦ Fin.ext heq⟩ rfl rfl

private theorem sum_attackWeights_eval_poly {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (P : Polynomial F)
    (hlow : ∀ e < d - 1, P.coeff e = 0) (hhigh : P.natDegree ≤ d * params.threshold) :
    ∑ j : Fin (d * params.threshold - d + 2),
        multilinearAttackWeights params hd ht hdt j *
          P.eval (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) =
      P.coeff (d - 1) := by
  have h1 : d ≤ d * params.threshold := Nat.le_mul_of_pos_right d ht
  have hlt : P.natDegree < d * params.threshold + 1 := Nat.lt_succ_of_le hhigh
  have hrewrite :
      ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            P.eval (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) =
        ∑ e ∈ Finset.range (d * params.threshold + 1),
          P.coeff e *
            ∑ j : Fin (d * params.threshold - d + 2),
              multilinearAttackWeights params hd ht hdt j *
                (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ e := by
    calc
      ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            P.eval (params.point (Fin.castLE (attack_dim_le hd ht hdt) j))
          = ∑ j : Fin (d * params.threshold - d + 2),
              ∑ e ∈ Finset.range (d * params.threshold + 1),
                P.coeff e *
                  (multilinearAttackWeights params hd ht hdt j *
                    (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ e) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
      _ = ∑ e ∈ Finset.range (d * params.threshold + 1),
            ∑ j : Fin (d * params.threshold - d + 2),
              P.coeff e *
                (multilinearAttackWeights params hd ht hdt j *
                  (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) ^ e) :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrewrite, Finset.sum_eq_single (d - 1)]
  · have hsum0 := sum_attackWeights_pow params hd ht hdt ⟨0, attack_dim_pos⟩
    simp only [Nat.add_zero, ↓reduceIte] at hsum0
    rw [hsum0, mul_one]
  · intro e he hne
    rw [Finset.mem_range] at he
    by_cases hlt' : e < d - 1
    · rw [hlow e hlt', zero_mul]
    · have hge : d - 1 < e := lt_of_le_of_ne (Nat.not_lt.mp hlt') (Ne.symm hne)
      have hrlt : e - (d - 1) < d * params.threshold - d + 2 := by omega
      have hsum := sum_attackWeights_pow params hd ht hdt ⟨e - (d - 1), hrlt⟩
      have hadd : d - 1 + (e - (d - 1)) = e := by omega
      have hne0 : e - (d - 1) ≠ 0 := by omega
      simp only [hadd, hne0, ↓reduceIte] at hsum
      rw [hsum, mul_zero]
  · intro hnotmem
    exfalso
    exact hnotmem (Finset.mem_range.mpr (by omega))

/-- The explicit context-hiding adversary for `f(x) = ∏_{i=1}^d x_i` on any domain `D` containing
`0` and the standard basis vector `e_{i₀}` (`main.tex:317-378`). -/
noncomputable def multilinearAttackAdversary {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (D : Set (Fin d → F)) (i₀ : Fin d)
    (h0 : (0 : Fin d → F) ∈ D) (h1 : Pi.single i₀ (1 : F) ∈ D) :
    ContextHidingAdversary (OutShare := F) (m := m) (multilinearMonomial F d) D where
  x₀ := 0
  x₁ := Pi.single i₀ 1
  hx₀ := h0
  hx₁ := h1
  hne := by
    intro heq
    have h := congrFun heq i₀
    simp at h
  heval := by
    have hex : ∃ i : Fin d, i ≠ i₀ := by
      by_cases hi : i₀.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
    obtain ⟨i₁, hi₁⟩ := hex
    simp only [eval_multilinearMonomial, Pi.zero_apply]
    have hL : (∏ _i : Fin d, (0 : F)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) rfl
    have hR : (∏ i : Fin d, (Pi.single i₀ (1 : F) : Fin d → F) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₁) (Pi.single_eq_of_ne hi₁ _)
    rw [hL, hR]
  guess := fun y ↦ by
    classical
    exact PMF.pure <| decide <|
      (∑ j : Fin (d * params.threshold - d + 2),
        multilinearAttackWeights params hd ht hdt j *
          y (Fin.castLE (attack_dim_le hd ht hdt) j)) ≠ 0

private theorem attack_linear_comb_zero {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (r : Fin d → Shamir.Randomness params) :
    ∑ j : Fin (d * params.threshold - d + 2),
        multilinearAttackWeights params hd ht hdt j *
          (∏ i : Fin d,
            Shamir.share params (r i) 0 (Fin.castLE (attack_dim_le hd ht hdt) j)) = 0 := by
  let q : Fin d → Polynomial F := fun i ↦
    Shamir.Polynomial.tailPolynomial params.threshold (r i)
  let P : Polynomial F := Polynomial.X ^ d * ∏ i : Fin d, q i
  have hP_eval : ∀ x : F,
      P.eval x = ∏ i : Fin d,
        (Shamir.Polynomial.sharingPolynomial 0 (q i)).eval x := by
    intro x
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Shamir.Polynomial.sharingPolynomial_eval, zero_add]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP_low : ∀ e < d, P.coeff e = 0 := fun e he ↦ by
    have h := Polynomial.coeff_X_pow_mul' (∏ i : Fin d, q i) d e
    have hnot : ¬ d ≤ e := not_le.mpr he
    simpa [P, hnot] using h
  have hP_deg : P.natDegree ≤ d * params.threshold := by
    have hP_eq : P = ∏ i : Fin d, Shamir.Polynomial.sharingPolynomial 0 (q i) := by
      simp only [P, Shamir.Polynomial.sharingPolynomial, map_zero, zero_add,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hP_eq]
    calc
      (∏ i : Fin d, Shamir.Polynomial.sharingPolynomial 0 (q i)).natDegree
          ≤ ∑ i : Fin d, (Shamir.Polynomial.sharingPolynomial 0 (q i)).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin d, params.threshold :=
            Finset.sum_le_sum fun i _ ↦
              Shamir.Polynomial.natDegree_sharingPolynomial_le 0 (q i)
                (Shamir.Polynomial.tailPolynomial_degree_lt params.threshold (r i))
      _ = d * params.threshold := by simp
  have hsum := sum_attackWeights_eval_poly params hd ht hdt P
    (fun e he ↦ hP_low e (by omega)) hP_deg
  have hmatch :
      ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            (∏ i : Fin d,
              Shamir.share params (r i) 0 (Fin.castLE (attack_dim_le hd ht hdt) j)) =
        ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            P.eval (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP_eval]
    rfl
  rw [hmatch, hsum, hP_low (d - 1) (by omega)]

private theorem attack_linear_comb_one {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (i₀ : Fin d) (r : Fin d → Shamir.Randomness params) :
    ∑ j : Fin (d * params.threshold - d + 2),
        multilinearAttackWeights params hd ht hdt j *
          (∏ i : Fin d,
            Shamir.share params (r i) ((Pi.single i₀ (1 : F) : Fin d → F) i)
              (Fin.castLE (attack_dim_le hd ht hdt) j)) =
      ∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩ := by
  let q : Fin d → Polynomial F := fun i ↦
    Shamir.Polynomial.tailPolynomial params.threshold (r i)
  let Q : Polynomial F :=
    (∏ i ∈ Finset.univ.erase i₀, q i) * (1 + Polynomial.X * q i₀)
  let P : Polynomial F := Polynomial.X ^ (d - 1) * Q
  have hcard : (Finset.univ.erase i₀).card = d - 1 := by
    simp [Finset.card_erase_of_mem]
  have hP_eq : P = ∏ i : Fin d,
      Shamir.Polynomial.sharingPolynomial ((Pi.single i₀ (1 : F) : Fin d → F) i) (q i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hprod :
        (∏ i ∈ Finset.univ.erase i₀,
          Shamir.Polynomial.sharingPolynomial ((Pi.single i₀ (1 : F) : Fin d → F) i) (q i)) =
          Polynomial.X ^ (d - 1) * ∏ i ∈ Finset.univ.erase i₀, q i := by
      have hterm :
          (∏ i ∈ Finset.univ.erase i₀,
            Shamir.Polynomial.sharingPolynomial ((Pi.single i₀ (1 : F) : Fin d → F) i) (q i)) =
            ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X * q i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [Shamir.Polynomial.sharingPolynomial, Pi.single_eq_of_ne hne]
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hprod]
    simp only [P, Q, Shamir.Polynomial.sharingPolynomial, Pi.single_eq_same, map_one]
    ring
  have hP_low : ∀ e < d - 1, P.coeff e = 0 := fun e he ↦ by
    have h := Polynomial.coeff_X_pow_mul' Q (d - 1) e
    have hnot : ¬ d - 1 ≤ e := not_le.mpr he
    simpa [P, hnot] using h
  have hP_deg : P.natDegree ≤ d * params.threshold := by
    rw [hP_eq]
    calc
      (∏ i : Fin d,
          Shamir.Polynomial.sharingPolynomial
            ((Pi.single i₀ (1 : F) : Fin d → F) i) (q i)).natDegree
          ≤ ∑ i : Fin d,
              (Shamir.Polynomial.sharingPolynomial
                ((Pi.single i₀ (1 : F) : Fin d → F) i) (q i)).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin d, params.threshold :=
            Finset.sum_le_sum fun i _ ↦
              Shamir.Polynomial.natDegree_sharingPolynomial_le _ (q i)
                (Shamir.Polynomial.tailPolynomial_degree_lt params.threshold (r i))
      _ = d * params.threshold := by simp
  have hP_coeff : P.coeff (d - 1) = ∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩ := by
    have hc : P.coeff (d - 1) = Q.coeff 0 := by
      simpa [P] using Polynomial.coeff_X_pow_mul Q (d - 1) 0
    rw [hc, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, zero_mul, add_zero, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Shamir.Polynomial.tailPolynomial_coeff params.threshold (r i) ⟨0, ht⟩
  have hsum := sum_attackWeights_eval_poly params hd ht hdt P hP_low hP_deg
  have hmatch :
      ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            (∏ i : Fin d,
              Shamir.share params (r i) ((Pi.single i₀ (1 : F) : Fin d → F) i)
                (Fin.castLE (attack_dim_le hd ht hdt) j)) =
        ∑ j : Fin (d * params.threshold - d + 2),
          multilinearAttackWeights params hd ht hdt j *
            P.eval (params.point (Fin.castLE (attack_dim_le hd ht hdt) j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP_eq, Polynomial.eval_prod]
    rfl
  rw [hmatch, hsum, hP_coeff]

private theorem card_filter_prod_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d t : ℕ} (ht : 1 ≤ t) (i₀ : Fin d) :
    (Finset.univ.filter fun r : Fin d → Fin t → F ↦
        (∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0).card =
      (Fintype.card F - 1) ^ (d - 1) * (Fintype.card F) ^ (t + (d - 1) * (t - 1)) := by
  let S : Fin d → Fin t → Finset F := fun i u ↦
    if i ≠ i₀ ∧ u = ⟨0, ht⟩ then Finset.univ.erase 0 else Finset.univ
  have hfilt :
      (Finset.univ.filter fun r : Fin d → Fin t → F ↦
          (∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0) =
        Fintype.piFinset fun i ↦ Fintype.piFinset fun u ↦ S i u := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.prod_ne_zero_iff, Finset.mem_erase]
    constructor
    · intro h i u
      by_cases hiu : i ≠ i₀ ∧ u = ⟨0, ht⟩
      · rcases hiu with ⟨hi, rfl⟩
        simp [S, hi, h i ⟨hi, trivial⟩]
      · simp [S, hiu]
    · intro h i ⟨hne, _⟩
      have hi := h i ⟨0, ht⟩
      simpa [S, hne] using hi
  rw [hfilt, Fintype.card_piFinset]
  have hinner : ∀ i : Fin d,
      (Fintype.piFinset fun u ↦ S i u).card =
        if i = i₀ then (Fintype.card F) ^ t
        else (Fintype.card F - 1) * (Fintype.card F) ^ (t - 1) := by
    intro i
    rw [Fintype.card_piFinset]
    by_cases hi : i = i₀
    · simp [S, hi]
    · simp only [hi, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, ht⟩ : Fin t))]
      have h0 : (S i ⟨0, ht⟩).card = Fintype.card F - 1 := by
        simp [S, hi, Finset.card_erase_of_mem]
      have hrest :
          (∏ u ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (S i u).card) =
            (Fintype.card F) ^ (t - 1) := by
        have hconst :
            (∏ u ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (S i u).card) =
              ∏ _u ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), Fintype.card F := by
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          have hne : u ≠ ⟨0, ht⟩ := (Finset.mem_erase.mp hu).1
          simp [S, hne]
        rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [h0, hrest]
  have hprod :
      (∏ i : Fin d, (Fintype.piFinset fun u ↦ S i u).card) =
        (Fintype.card F) ^ t *
          ((Fintype.card F - 1) * (Fintype.card F) ^ (t - 1)) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [hinner i₀]
    simp only [↓reduceIte]
    congr 1
    have hconst :
        (∏ i ∈ Finset.univ.erase i₀, (Fintype.piFinset fun u ↦ S i u).card) =
          ∏ _i ∈ Finset.univ.erase i₀,
            ((Fintype.card F - 1) * (Fintype.card F) ^ (t - 1)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [hinner i, hne, ↓reduceIte]
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_pow, ← pow_mul]
  have hexp : t + (t - 1) * (d - 1) = t + (d - 1) * (t - 1) := by ring
  calc
    Fintype.card F ^ t * ((Fintype.card F - 1) ^ (d - 1) * Fintype.card F ^ ((t - 1) * (d - 1)))
        = (Fintype.card F - 1) ^ (d - 1) *
            (Fintype.card F ^ t * Fintype.card F ^ ((t - 1) * (d - 1))) := by ring
    _ = (Fintype.card F - 1) ^ (d - 1) * Fintype.card F ^ (t + (t - 1) * (d - 1)) := by
          rw [← pow_add]
    _ = (Fintype.card F - 1) ^ (d - 1) * Fintype.card F ^ (t + (d - 1) * (t - 1)) := by
          rw [hexp]

/-- Exact advantage of `multilinearAttackAdversary` (`main.tex:380-395`):
`Adv = (|F| - 1)^{d - 1} / (2 * |F|^{d - 1})`. -/
theorem multilinearAttackAdversary_adv {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (D : Set (Fin d → F)) (i₀ : Fin d)
    (h0 : (0 : Fin d → F) ∈ D) (h1 : Pi.single i₀ (1 : F) ∈ D) :
    ((contextHidingAdv (shamirITHSS params d) (multilinearMonomial F d) D
        (multilinearAttackAdversary params hd ht hdt D i₀ h0 h1) : ℝ≥0) : ℝ) =
      ((Fintype.card F - 1 : ℕ) : ℝ) ^ (d - 1) / (2 * (Fintype.card F : ℝ) ^ (d - 1)) := by
  classical
  let A := multilinearAttackAdversary params hd ht hdt D i₀ h0 h1
  rw [contextHidingAdv_coe_eq_half_abs_sub]
  have hp0 :
      (((shamirITHSS params d).outShareDist (multilinearMonomial F d) A.x₀).bind A.guess) true =
        0 := by
    rw [shamirITHSS_outShareDist, PMF.bind_apply, tsum_eq_zero_iff]
    intro y
    by_cases hy : y ∈
        ((PMF.uniformOfFintype (Fin d → Shamir.Randomness params)).map
          (fun r j ↦ MvPolynomial.eval (fun i ↦ Shamir.share params (r i) (A.x₀ i) j)
            (multilinearMonomial F d))).support
    · rw [PMF.mem_support_map_iff] at hy
      obtain ⟨r, _, rfl⟩ := hy
      have hcomb :
          ∑ j : Fin (d * params.threshold - d + 2),
              multilinearAttackWeights params hd ht hdt j *
                MvPolynomial.eval
                  (fun i ↦ Shamir.share params (r i) (0 : F)
                    (Fin.castLE (attack_dim_le hd ht hdt) j))
                  (multilinearMonomial F d) = 0 := by
        simpa [eval_multilinearMonomial] using attack_linear_comb_zero params hd ht hdt r
      have hguess : A.guess
          (fun j ↦ MvPolynomial.eval (fun i ↦ Shamir.share params (r i) (A.x₀ i) j)
            (multilinearMonomial F d)) true = 0 := by
        dsimp only [A, multilinearAttackAdversary, Pi.zero_apply]
        rw [hcomb]
        simp
      rw [hguess, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hy
      rw [hy, zero_mul]
  have hp1 :
      ((((shamirITHSS params d).outShareDist (multilinearMonomial F d) A.x₁).bind A.guess)
          true).toReal =
        ((Fintype.card F - 1 : ℕ) : ℝ) ^ (d - 1) / (Fintype.card F : ℝ) ^ (d - 1) := by
    have hbind :
        (((shamirITHSS params d).outShareDist (multilinearMonomial F d) A.x₁).bind A.guess)
            true =
          ((PMF.uniformOfFintype (Fin d → Shamir.Randomness params)).map
            (fun r ↦ decide ((∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0))) true := by
      rw [shamirITHSS_outShareDist, PMF.bind_map]
      have hfun :
          (A.guess ∘ fun r j ↦ MvPolynomial.eval (fun i ↦ Shamir.share params (r i) (A.x₁ i) j)
              (multilinearMonomial F d)) =
          (fun r : Fin d → Shamir.Randomness params ↦
            PMF.pure (decide ((∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0))) := by
        funext r
        have hcomb :
            ∑ j : Fin (d * params.threshold - d + 2),
                multilinearAttackWeights params hd ht hdt j *
                  MvPolynomial.eval
                    (fun i ↦ Shamir.share params (r i) ((Pi.single i₀ (1 : F) : Fin d → F) i)
                      (Fin.castLE (attack_dim_le hd ht hdt) j))
                    (multilinearMonomial F d) =
              ∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩ := by
          simpa [eval_multilinearMonomial] using
            attack_linear_comb_one params hd ht hdt i₀ r
        dsimp only [Function.comp_def, A, multilinearAttackAdversary]
        rw [hcomb]
      rw [hfun]
      rfl
    have hprob_enn :
        (((shamirITHSS params d).outShareDist (multilinearMonomial F d) A.x₁).bind A.guess)
            true =
          ((Finset.univ.filter fun r : Fin d → Fin params.threshold → F ↦
              (∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0).card : ℝ≥0∞) *
            ((Fintype.card F : ℝ≥0∞) ^ (d * params.threshold))⁻¹ := by
      rw [hbind, PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
        mul_comm params.threshold d, Nat.cast_pow]
      rw [← Finset.sum_filter]
      have hfeq :
          (Finset.univ.filter fun r : Fin d → Fin params.threshold → F ↦
              true = decide ((∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0)) =
            Finset.univ.filter fun r : Fin d → Fin params.threshold → F ↦
              (∏ i ∈ Finset.univ.erase i₀, r i ⟨0, ht⟩) ≠ 0 := by
        ext r
        simp
      rw [hfeq, Finset.sum_const, nsmul_eq_mul]
    rw [hprob_enn, card_filter_prod_ne_zero ht i₀, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hexp : (d - 1) + (params.threshold + (d - 1) * (params.threshold - 1)) =
        d * params.threshold := by
      have hd1 : 1 ≤ d := by omega
      zify [hd1, ht]
      ring
    rw [← hexp, pow_add]
    have hne1 : (Fintype.card F : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hq_pos)
    have hne2 : (Fintype.card F : ℝ) ^ (params.threshold + (d - 1) * (params.threshold - 1)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hq_pos)
    field_simp [hne1, hne2]
    rw [pow_add]
    ring
  rw [hp0, ENNReal.toReal_zero, sub_zero, hp1]
  have hnonneg :
      0 ≤ ((Fintype.card F - 1 : ℕ) : ℝ) ^ (d - 1) / (Fintype.card F : ℝ) ^ (d - 1) := by
    positivity
  rw [abs_of_nonneg hnonneg, div_div, mul_comm ((Fintype.card F : ℝ) ^ (d - 1)) 2]

/-- Uniform lower bound `Adv ≥ 1 / 2^d` on `multilinearAttackAdversary`, valid over every
finite field `F` (`|F| ≥ 2`). -/
theorem multilinearAttackAdversary_adv_ge {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) (D : Set (Fin d → F)) (i₀ : Fin d)
    (h0 : (0 : Fin d → F) ∈ D) (h1 : Pi.single i₀ (1 : F) ∈ D) :
    (1 / 2 ^ d : ℝ≥0) ≤
      contextHidingAdv (shamirITHSS params d) (multilinearMonomial F d) D
        (multilinearAttackAdversary params hd ht hdt D i₀ h0 h1) := by
  change ((1 / 2 ^ d : ℝ≥0) : ℝ) ≤
    ((contextHidingAdv (shamirITHSS params d) (multilinearMonomial F d) D
      (multilinearAttackAdversary params hd ht hdt D i₀ h0 h1) : ℝ≥0) : ℝ)
  rw [multilinearAttackAdversary_adv]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hratio : (1 / 2 : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]
    have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    rw [hcast]
    have hq2r : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  have hpow : (1 / 2 : ℝ) ^ (d - 1) ≤
      (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) :=
    pow_le_pow_left₀ (by norm_num) hratio (d - 1)
  have hdiv2 : (1 / 2 : ℝ) ^ (d - 1) / 2 ≤
      (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) / 2 :=
    div_le_div_of_nonneg_right hpow (by norm_num)
  have hL : ((1 / 2 ^ d : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ (d - 1) / 2 := by
    push_cast
    rw [one_div_pow, div_div]
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hR : (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) / 2 =
      ((Fintype.card F - 1 : ℕ) : ℝ) ^ (d - 1) / (2 * (Fintype.card F : ℝ) ^ (d - 1)) := by
    rw [div_pow, div_div, mul_comm ((Fintype.card F : ℝ) ^ (d - 1)) 2]
  rw [hL, ← hR]
  exact hdiv2

/-- **Theorem 2 (perfect context-hiding failure)** (`\label{thm_m22}`, `main.tex:307-397`):
Shamir-based IT-HSS is not perfectly context-hiding for `f(x) = ∏_{i=1}^d x_i` (`d ≥ 2`) on
any domain `D` containing `0` and a standard basis vector `e_{i₀}` (in particular `D = F^d`). -/
theorem shamirITHSS_not_perfectlyContextHiding_multilinear {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) {d : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ params.threshold)
    (hdt : d * params.threshold < m) :
    ¬ IsPerfectlyContextHiding (shamirITHSS params d) (multilinearMonomial F d) Set.univ := by
  intro hperf
  let i₀ : Fin d := ⟨d - 1, by omega⟩
  have hge := multilinearAttackAdversary_adv_ge params hd ht hdt Set.univ i₀ trivial trivial
  rw [hperf] at hge
  have hpos : (0 : ℝ≥0) < 1 / 2 ^ d := by positivity
  exact not_lt_of_ge hge hpos

/-- **Theorem 2 (asymptotic context-hiding failure)** (`\label{thm_m22}`, `main.tex:307-397`):
for any security-parameter-indexed family of Shamir-based IT-HSS schemes over finite fields
(in particular any prime sequence `p(λ)` with `m(λ) < p(λ)`), the scheme family is not
context-hiding for `f(x) = ∏_{i=1}^d x_i` (`d ≥ 2`) on `F_λ^d`. -/
theorem shamirITHSS_not_contextHiding_multilinear {F : ℕ → Type*}
    [∀ lam, Field (F lam)] [∀ lam, Fintype (F lam)] {m : ℕ → ℕ}
    (params : ∀ lam, Shamir.Params (F lam) (Fin (m lam))) {d : ℕ} (hd : 2 ≤ d)
    (ht : ∀ lam, 1 ≤ (params lam).threshold)
    (hdt : ∀ lam, d * (params lam).threshold < m lam) :
    ¬ IsContextHidingFamily
        (fun lam ↦ shamirITHSS (params lam) d)
        (fun lam ↦ multilinearMonomial (F lam) d)
        (fun _ ↦ Set.univ) := by
  intro hch
  let i₀ : Fin d := ⟨d - 1, by omega⟩
  let A : ∀ lam,
      ContextHidingAdversary (OutShare := F lam) (m := m lam)
        (multilinearMonomial (F lam) d) Set.univ :=
    fun lam ↦ multilinearAttackAdversary (params lam) hd (ht lam) (hdt lam) Set.univ i₀
      trivial trivial
  have hnegl := hch A
  have hconst_negl : Cslib.Crypto.Negligible (fun _ : ℕ ↦ (1 / 2 ^ d : ℝ≥0)) :=
    Cslib.Crypto.negligible_of_le hnegl fun lam ↦
      multilinearAttackAdversary_adv_ge (params lam) hd (ht lam) (hdt lam) Set.univ i₀
        trivial trivial
  exact Cslib.Crypto.not_negligible_const (by positivity) hconst_negl

/-- **Theorem 2** (`\label{thm_m22}`, `main.tex:307-397`) specialized to prime fields `𝔽_p`:
exact advantage `(p - 1)^{d - 1} / (2 p^{d - 1})` and failure of asymptotic context hiding. -/
theorem theorem_two_zp_adv (p m t d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hdt : d * t < m) (hm : m < p) :
    ∃ A : ContextHidingAdversary (OutShare := ZMod p) (m := m)
        (multilinearMonomial (ZMod p) d) Set.univ,
      ((contextHidingAdv (shamirITHSSZp p d m t (by nlinarith) hm)
          (multilinearMonomial (ZMod p) d) Set.univ A : ℝ≥0) : ℝ) =
        ((p - 1 : ℕ) : ℝ) ^ (d - 1) / (2 * (p : ℝ) ^ (d - 1)) := by
  let ht' : t < m := by nlinarith
  let i₀ : Fin d := ⟨d - 1, by omega⟩
  refine ⟨multilinearAttackAdversary (shamirParams p m t ht' hm) hd ht hdt Set.univ i₀
    trivial trivial, ?_⟩
  rw [shamirITHSSZp_eq]
  simpa [ZMod.card] using
    multilinearAttackAdversary_adv (shamirParams p m t ht' hm) hd ht hdt Set.univ i₀
      trivial trivial

/-- **Theorem 2** (`\label{thm_m22}`, `main.tex:307-397`) specialized to any sequence of prime
fields `𝔽_{p(λ)}`. -/
theorem theorem_two_zp_not_contextHiding (p m t : ℕ → ℕ) [∀ lam, Fact (p lam).Prime]
    {d : ℕ} (hd : 2 ≤ d) (ht : ∀ lam, 1 ≤ t lam)
    (hdt : ∀ lam, d * t lam < m lam) (hm : ∀ lam, m lam < p lam) :
    ¬ IsContextHidingFamily
        (fun lam ↦ shamirITHSSZp (p lam) d (m lam) (t lam)
          (by have := ht lam; have := hdt lam; nlinarith) (hm lam))
        (fun _ ↦ multilinearMonomial (ZMod _) d)
        (fun _ ↦ Set.univ) :=
  shamirITHSS_not_contextHiding_multilinear
    (fun lam ↦ shamirParams (p lam) (m lam) (t lam)
      (by have := ht lam; have := hdt lam; nlinarith) (hm lam))
    hd ht hdt

/-! ### Theorem 3 (`\label{thm_m12}`, `main.tex:402-453`) and Theorem 4 (`\label{thm_ms22}`,
`main.tex:458-504`) -/

private def scaleRandomnessEquiv {F : Type*} [Field F] {m n : ℕ}
    (params : Shamir.Params F (Fin m)) (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    (Fin n → Shamir.Randomness params) ≃ (Fin n → Shamir.Randomness params) where
  toFun r i := c i • r i
  invFun r i := (c i)⁻¹ • r i
  left_inv r := by
    funext i u
    simp [inv_mul_cancel_left₀ (hc i)]
  right_inv r := by
    funext i u
    simp [mul_inv_cancel_left₀ (hc i)]

/-- **Theorem 4** (`\label{thm_ms22}`, `main.tex:458-504`): Shamir-based IT-HSS is perfectly
context-hiding for any general monomial `f(x) = ∏_{i=1}^n x_i^{d_i}` on the nonzero domain
`(F^*)^n`. -/
theorem shamirITHSS_perfectlyContextHiding_generalMonomial {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (params : Shamir.Params F (Fin m)) (d : Fin n → ℕ) :
    IsPerfectlyContextHiding (shamirITHSS params n) (generalMonomial F d)
      (nonzeroDomain F n) := by
  rw [isPerfectlyContextHiding_iff_outShareDist_eq]
  intro x₀ hx₀ x₁ hx₁ _ heval
  simp only [eval_generalMonomial] at heval
  let c : Fin n → F := fun i ↦ x₁ i * (x₀ i)⁻¹
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ mul_ne_zero (hx₁ i) (inv_ne_zero (hx₀ i))
  have hx₁_eq : ∀ i, x₁ i = c i * x₀ i := fun i ↦ by
    simp [c, mul_assoc, inv_mul_cancel₀ (hx₀ i)]
  have hprod_c : (∏ i : Fin n, (c i) ^ d i) = 1 := by
    have hprod_x₀_ne : (∏ i : Fin n, (x₀ i) ^ d i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx₀ i)
    have hmul : (∏ i : Fin n, (c i) ^ d i) * (∏ i : Fin n, (x₀ i) ^ d i) =
        1 * (∏ i : Fin n, (x₀ i) ^ d i) := by
      rw [one_mul, ← Finset.prod_mul_distrib]
      calc
        ∏ i : Fin n, (c i) ^ d i * (x₀ i) ^ d i
            = ∏ i : Fin n, (c i * x₀ i) ^ d i :=
              Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
        _ = ∏ i : Fin n, (x₁ i) ^ d i :=
              Finset.prod_congr rfl fun i _ ↦ by rw [hx₁_eq i]
        _ = ∏ i : Fin n, (x₀ i) ^ d i := heval.symm
    exact mul_right_cancel₀ hprod_x₀_ne hmul
  let τ := scaleRandomnessEquiv params c hc_ne
  rw [shamirITHSS_outShareDist, shamirITHSS_outShareDist]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv τ, PMF.map_comp]
  congr 1
  funext r j
  simp only [Function.comp_def, eval_generalMonomial, τ, scaleRandomnessEquiv, Equiv.coe_fn_mk]
  symm
  calc
    ∏ i : Fin n, (Shamir.share params (c i • r i) (x₁ i) j) ^ d i
        = ∏ i : Fin n, (c i * Shamir.share params (r i) (x₀ i) j) ^ d i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hx₁_eq i, Shamir.share_smul]
    _ = ∏ i : Fin n, (c i) ^ d i * (Shamir.share params (r i) (x₀ i) j) ^ d i :=
          Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
    _ = (∏ i : Fin n, (c i) ^ d i) *
          ∏ i : Fin n, (Shamir.share params (r i) (x₀ i) j) ^ d i :=
          Finset.prod_mul_distrib
    _ = ∏ i : Fin n, (Shamir.share params (r i) (x₀ i) j) ^ d i := by
          rw [hprod_c, one_mul]

/-- **Theorem 3** (`\label{thm_m12}`, `main.tex:402-453`): Shamir-based IT-HSS is perfectly
context-hiding for `f(x) = x^d` on the full field `F` (for every `d : ℕ`, in particular `d ≥ 1`).
-/
theorem shamirITHSS_perfectlyContextHiding_power {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (d : ℕ) :
    IsPerfectlyContextHiding (shamirITHSS params 1) (univariatePowerMonomial F d) Set.univ := by
  by_cases hd : d = 0
  · subst hd
    simpa [univariatePowerMonomial] using
      shamirITHSS_perfectlyContextHiding_one params 1 Set.univ
  · rw [isPerfectlyContextHiding_iff_outShareDist_eq]
    intro x₀ _ x₁ _ hne heval
    simp only [eval_univariatePowerMonomial] at heval
    have hx₀_ne : x₀ 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow hd] at heval
      have hx₁_zero : x₁ 0 = 0 := eq_zero_of_pow_eq_zero heval.symm
      exact hne (funext fun i ↦ by rw [Fin.eq_zero i, h0, hx₁_zero])
    have hx₁_ne : x₁ 0 ≠ 0 := by
      intro h1
      rw [h1, zero_pow hd] at heval
      exact hx₀_ne (eq_zero_of_pow_eq_zero heval)
    have hgen := (isPerfectlyContextHiding_iff_outShareDist_eq
      (shamirITHSS params 1) (generalMonomial F (fun _ : Fin 1 ↦ d)) (nonzeroDomain F 1)).mp
      (shamirITHSS_perfectlyContextHiding_generalMonomial params (fun _ : Fin 1 ↦ d))
    have hpoly : generalMonomial F (fun _ : Fin 1 ↦ d) = univariatePowerMonomial F d := by
      simp [generalMonomial, univariatePowerMonomial]
    rw [hpoly] at hgen
    exact hgen x₀ (fun i ↦ by rw [Fin.eq_zero i]; exact hx₀_ne)
      x₁ (fun i ↦ by rw [Fin.eq_zero i]; exact hx₁_ne) hne (by simpa using heval)

/-- **Theorem 3** (`\label{thm_m12}`, `main.tex:402-453`) specialized to `𝔽_p = ZMod p`. -/
theorem theorem_three_zp (p m t d : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p) :
    IsPerfectlyContextHiding (shamirITHSSZp p 1 m t ht hm)
      (univariatePowerMonomial (ZMod p) d) Set.univ :=
  shamirITHSS_perfectlyContextHiding_power (shamirParams p m t ht hm) d

/-- **Theorem 4** (`\label{thm_ms22}`, `main.tex:458-504`) specialized to `𝔽_p = ZMod p`. -/
theorem theorem_four_zp (p n m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p)
    (d : Fin n → ℕ) :
    IsPerfectlyContextHiding (shamirITHSSZp p n m t ht hm)
      (generalMonomial (ZMod p) d) (nonzeroDomain (ZMod p) n) :=
  shamirITHSS_perfectlyContextHiding_generalMonomial (shamirParams p m t ht hm) d

end Papers.arxiv_2512_01604
