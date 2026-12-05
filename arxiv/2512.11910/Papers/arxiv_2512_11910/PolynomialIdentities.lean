module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Characteristic Polynomial, Vieta Formulas, and Newton–Girard Power Sums

Proves that the `n + 1` branch inverses `x_j(u)` of Glasser's meromorphic transformation
`u(x) = x - ∑ k, a_k / (x - b_k)` are the roots of the monic characteristic polynomial
`glasserCharPoly n a b u` (Equation (6)), expresses their elementary symmetric polynomials
`σ_r(u)` and power sums `τ_k(u)` as polynomials in `u` via Vieta's formulas and Newton–Girard
identities (Equations (7)–(9)), and proves explicit counterexample disproofs for the printed
sign/coefficient typos in Equations (6), (8), and (9).

## Main declarations

- `Papers.«arxiv-2512.11910».glasserCharPoly_eq_prod_branches`: root factorization of
  `glasserCharPoly`.
- `Papers.«arxiv-2512.11910».glasserCharPoly_eq_sum_esymm`: Vieta expansion (Equation (6)).
- `Papers.«arxiv-2512.11910».esymm_branches_eq_eval`: elementary symmetric polynomials `σ_r(u)`.
- `Papers.«arxiv-2512.11910».glasserRootEsymmPoly_eval_of_two_le`: general formula for `σ_r(u)`.
- `Papers.«arxiv-2512.11910».glasserCharPoly_complex_powerSum_eval`: complex root power sums.
- `Papers.«arxiv-2512.11910».glasserPowerSumPoly_eval`: polynomial identity `T_k(u) = τ_k(u)`.
- `Papers.«arxiv-2512.11910».newton_powerSum_one_to_five`: Newton–Girard identities (Equation (8)).

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 2, Equations (6)–(9).

## Source discrepancies

- In Equation (6) of `EIMT.tex`, `(u - x) ∏ (x - b_k) + ∑ a_k ∏_{l ≠ k} (x - b_l)` has leading
  coefficient `-1` rather than `+1`, and the coefficient sign is printed `(-1)^k σ_{k+1}`
  rather than `(-1)^{k+1} σ_{k+1}`.
- In Equation (7), the upper summation limit is printed as `n` rather than `n + 1`.
- In Equation (8), the signs of `-2 σ_2^2 + 4 σ_4` in `τ_4` are negated (`+2 σ_2^2 - 4 σ_4`),
  and the coefficients in `τ_5` are printed as `-3, +5, +1, -1, +1, +1, +5` rather than
  `-5, +5, +5, -5, -5, +5`.
- In Equation (9), `σ_2` is printed with the opposite sign (`α_1 - β_2 - u β_1` rather than
  `β_2 + u β_1 - α_1`); Equations (12)–(14) use the corrected sign.
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology

public section

/-- The `j`-th power sum `τ_j(u) = ∑_{k=0}^n x_k(u)^j` over all `n + 1` inverse branches
(Equation (7) of `EIMT.tex`, corrected from `n` to `n + 1` branches). -/
noncomputable def glasserPowerSum {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : ℕ) (u : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (glasserBranch a b ha hb k u) ^ j

theorem glasserPowerSum_apply {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : ℕ) (u : ℝ) :
    glasserPowerSum a b ha hb j u = ∑ k : Fin (n + 1), (glasserBranch a b ha hb k u) ^ j := by
  unfold glasserPowerSum; rfl

@[simp]
theorem glasserPowerSum_zero_index {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    glasserPowerSum a b ha hb 0 u = (n : ℝ) + 1 := by
  simp [glasserPowerSum]

/-- Evaluation identity relating `glasserCharPoly` to `glasserMap` off the poles:
`(glasserCharPoly n a b u).eval x = (glasserMap n a b x - u) * ∏ k, (x - b k)`. -/
theorem glasserCharPoly_eval_eq (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) {x : ℝ}
    (hx : ∀ k : Fin n, x ≠ b k) :
    (glasserCharPoly n a b u).eval x = (glasserMap n a b x - u) * ∏ k : Fin n, (x - b k) := by
  rw [glasserCharPoly_eval, glasserMap_apply]
  have hmul : (x - ∑ k : Fin n, a k / (x - b k) - u) * ∏ k : Fin n, (x - b k) =
      (x - u) * ∏ k : Fin n, (x - b k) -
        ∑ k : Fin n, (a k / (x - b k)) * ∏ l : Fin n, (x - b l) := by
    rw [sub_right_comm, sub_mul, Finset.sum_mul]
  rw [hmul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun l => x - b l) (Finset.mem_univ k), ← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hx k))]

private lemma degree_C_mul_le' (c : ℝ) (q : Polynomial ℝ) : (C c * q).degree ≤ q.degree :=
  (degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le)

private lemma monic_and_natDegree_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (b : ι → ℝ) :
    (∏ l ∈ s, (X - C (b l))).Monic ∧ (∏ l ∈ s, (X - C (b l))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    refine ⟨(monic_X_sub_C (b k)).mul ih.1, ?_⟩
    rw [Polynomial.Monic.natDegree_mul (monic_X_sub_C (b k)) ih.1, natDegree_X_sub_C, ih.2]
    omega

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma glasserCharPoly_tail_degree_lt (n : ℕ) (a b : Fin n → ℝ) :
    (∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))).degree <
      ((n + 1 : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun k _ => ?_
  have hterm_deg : (C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))).degree ≤
      (∏ l ∈ Finset.univ.erase k, (X - C (b l))).degree := degree_C_mul_le' _ _
  obtain ⟨hprod_monic, hprod_deg⟩ := monic_and_natDegree_prod_X_sub_C (Finset.univ.erase k) b
  rw [degree_eq_natDegree hprod_monic.ne_zero, hprod_deg] at hterm_deg
  have hcard : (Finset.univ.erase k).card = n - 1 := by simp
  rw [hcard] at hterm_deg
  have hlt : n - 1 < n + 1 := by omega
  exact hterm_deg.trans_lt (WithBot.coe_lt_coe.mpr hlt)

theorem glasserCharPoly_monic (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserCharPoly n a b u).Monic := by
  rw [glasserCharPoly_def]
  obtain ⟨hprod_monic, hprod_deg⟩ :=
    monic_and_natDegree_prod_X_sub_C (Finset.univ : Finset (Fin n)) b
  have hlead : ((X - C u) * ∏ k : Fin n, (X - C (b k))).Monic :=
    (monic_X_sub_C u).mul hprod_monic
  have hdeg_lead : ((X - C u) * ∏ k : Fin n, (X - C (b k))).natDegree = n + 1 := by
    rw [Polynomial.Monic.natDegree_mul (monic_X_sub_C u) hprod_monic, natDegree_X_sub_C, hprod_deg]
    simp [add_comm]
  refine hlead.sub_of_left ?_
  rw [degree_eq_natDegree hlead.ne_zero, hdeg_lead]
  exact glasserCharPoly_tail_degree_lt n a b

theorem glasserCharPoly_natDegree (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserCharPoly n a b u).natDegree = n + 1 := by
  have hdeg : (glasserCharPoly n a b u).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [glasserCharPoly_def]
    obtain ⟨hprod_monic, hprod_deg⟩ :=
      monic_and_natDegree_prod_X_sub_C (Finset.univ : Finset (Fin n)) b
    have hlead : ((X - C u) * ∏ k : Fin n, (X - C (b k))).Monic :=
      (monic_X_sub_C u).mul hprod_monic
    have hdeg_lead : ((X - C u) * ∏ k : Fin n, (X - C (b k))).degree =
        ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hlead.ne_zero,
        Polynomial.Monic.natDegree_mul (monic_X_sub_C u) hprod_monic,
        natDegree_X_sub_C, hprod_deg, Finset.card_fin]
      norm_cast
      omega
    rw [degree_sub_eq_left_of_degree_lt
      (by rw [hdeg_lead]; exact glasserCharPoly_tail_degree_lt n a b), hdeg_lead]
  have h1 : (((glasserCharPoly n a b u).natDegree : ℕ) : WithBot ℕ) =
      ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [← degree_eq_natDegree (glasserCharPoly_monic n a b u).ne_zero, hdeg]
  exact WithBot.coe_inj.mp h1

private lemma glasserBranch_strictMono_index {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    StrictMono (fun j : Fin (n + 1) => glasserBranch a b ha hb j u) := by
  intro i j hij
  have hi := glasserBranch_mem_interval ha hb i u
  have hj := glasserBranch_mem_interval ha hb j u
  have h1 : glasserBranch a b ha hb i u < b ⟨i.val, by omega⟩ := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, glasserInterval_zero_of_pos (by omega), mem_Iio] at hi
      convert hi using 2
      ext; simp [hi0]
    · have hi_lt : i.val < n := by omega
      rw [show i = ⟨i.val, i.isLt⟩ from rfl,
        glasserInterval_inner b (Nat.pos_of_ne_zero hi0) hi_lt] at hi
      exact hi.2
  have h2 : b ⟨j.val - 1, by omega⟩ < glasserBranch a b ha hb j u := by
    by_cases hjn : j.val = n
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      rw [hj_eq, glasserInterval_last_of_pos (by omega), mem_Ioi] at hj
      convert hj using 2
      ext; simp [hjn]
    · have hj_lt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      rw [show j = ⟨j.val, j.isLt⟩ from rfl,
        glasserInterval_inner b (by omega) hj_lt] at hj
      exact hj.1
  have hle : b ⟨i.val, by omega⟩ ≤ b ⟨j.val - 1, by omega⟩ :=
    hb.monotone (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- Factorization of `glasserCharPoly n a b u` into linear factors corresponding to the `n + 1`
inverse branches `x_0(u), ..., x_n(u)` (Equation (6) of `EIMT.tex`). -/
theorem glasserCharPoly_eq_prod_branches {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    glasserCharPoly n a b u =
      ∏ j : Fin (n + 1), (X - C (glasserBranch a b ha hb j u)) := by
  let Q : Polynomial ℝ := ∏ j : Fin (n + 1), (X - C (glasserBranch a b ha hb j u))
  obtain ⟨hQ_monic, hQ_card⟩ := monic_and_natDegree_prod_X_sub_C
    (Finset.univ : Finset (Fin (n + 1))) (fun j => glasserBranch a b ha hb j u)
  have hQ_deg : Q.natDegree = n + 1 := by
    simp [Q]
  have hdvd : Q ∣ glasserCharPoly n a b u := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      refine isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit ?_)
      exact sub_ne_zero.mpr ((glasserBranch_strictMono_index ha hb u).injective.ne hij)
    · intro j _
      rw [dvd_iff_isRoot, IsRoot.def,
        glasserCharPoly_eval_eq n a b u
          (notMem_range_of_mem_glasserInterval hb (glasserBranch_mem_interval ha hb j u)),
        glasserMap_glasserBranch, sub_self, zero_mul]
  exact eq_of_monic_of_dvd_of_natDegree_le hQ_monic (glasserCharPoly_monic n a b u) hdvd
    (by rw [glasserCharPoly_natDegree, hQ_deg])

private noncomputable def glasserBranchMultiset {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) : Multiset ℝ :=
  Finset.univ.val.map (fun j : Fin (n + 1) => glasserBranch a b ha hb j u)

private lemma glasserBranchMultiset_card {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    (glasserBranchMultiset a b ha hb u).card = n + 1 := by
  simp [glasserBranchMultiset]

private lemma glasserBranchMultiset_prod_eq {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    ((glasserBranchMultiset a b ha hb u).map (fun x => X - C x)).prod =
      glasserCharPoly n a b u := by
  rw [glasserCharPoly_eq_prod_branches ha hb u]
  unfold glasserBranchMultiset
  rw [Multiset.map_map]
  rfl

private lemma esymm_glasserBranchMultiset_eq_coeff {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (u : ℝ) {r : ℕ} (hr : r ≤ n + 1) :
    (glasserBranchMultiset a b ha hb u).esymm r =
      (-1 : ℝ) ^ r * (glasserCharPoly n a b u).coeff (n + 1 - r) := by
  have h := Multiset.prod_X_sub_C_coeff (glasserBranchMultiset a b ha hb u)
    (k := n + 1 - r) (by rw [glasserBranchMultiset_card]; omega)
  rw [glasserBranchMultiset_prod_eq, glasserBranchMultiset_card] at h
  have hsub : n + 1 - (n + 1 - r) = r := by omega
  rw [hsub] at h
  have hmul := congrArg (fun t : ℝ => (-1 : ℝ) ^ r * t) h
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
  exact hmul.symm

private lemma glasserCharPoly_sub_zero (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    glasserCharPoly n a b u =
      glasserCharPoly n a b 0 - C u * ∏ k : Fin n, (X - C (b k)) := by
  simp only [glasserCharPoly_def, map_zero, sub_zero]
  ring

private lemma coeff_prod_X_sub_b (n : ℕ) (b : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (∏ i : Fin n, (X - C (b i))).coeff k =
      (-1 : ℝ) ^ (n - k) * glasserCoeffBeta n b (n - k) := by
  have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map b) (k := k) (by simp [hk])
  have hprod_eq : ((Finset.univ.val.map b).map (fun t => X - C t)).prod =
      ∏ i : Fin n, (X - C (b i)) := by
    rw [Multiset.map_map]
    rfl
  rw [hprod_eq] at h
  simp only [Multiset.card_map, Finset.card_val, Finset.card_fin] at h
  simpa [glasserCoeffBeta_def] using h

/-- Every elementary symmetric polynomial `σ_r(u)` of the `n + 1` branch inverses equals
`(glasserRootEsymmPoly n a b r).eval u` (Equation (9) of `EIMT.tex`). -/
theorem esymm_branches_eq_eval {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (r : ℕ) (u : ℝ) :
    (Finset.univ.val.map (fun j : Fin (n + 1) => glasserBranch a b ha hb j u)).esymm r =
      (glasserRootEsymmPoly n a b r).eval u := by
  change (glasserBranchMultiset a b ha hb u).esymm r = _
  by_cases hr0 : r = 0
  · subst hr0
    simp [glasserRootEsymmPoly_zero]
  · by_cases hr_le : r ≤ n + 1
    · rw [esymm_glasserBranchMultiset_eq_coeff ha hb u hr_le,
        glasserRootEsymmPoly_of_mem_Icc n a b (Nat.pos_of_ne_zero hr0) hr_le,
        glasserCharPoly_sub_zero]
      simp only [coeff_sub, coeff_C_mul, eval_add, eval_C, eval_mul, eval_X,
        glasserCharPolyAtZeroCoeff_def]
      rw [coeff_prod_X_sub_b n b (by omega), show n - (n + 1 - r) = r - 1 by omega]
      have hr_eq : r = (r - 1) + 1 := by omega
      have hpow_r : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - 1) * (-1) := by
        conv_lhs => rw [hr_eq, pow_succ]
      rw [hpow_r, mul_sub, sub_eq_add_neg]
      congr 1
      have hsq : (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1) = 1 := by
        rw [← pow_add, ← Nat.two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        -((-1 : ℝ) ^ (r - 1) * (-1) * (u * ((-1 : ℝ) ^ (r - 1) * glasserCoeffBeta n b (r - 1)))) =
            ((-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1)) * (glasserCoeffBeta n b (r - 1) * u) := by
          ring
        _ = glasserCoeffBeta n b (r - 1) * u := by
          rw [hsq, one_mul]
    · have hgt : n + 1 < r := Nat.not_le.mp hr_le
      rw [glasserRootEsymmPoly_of_gt n a b hgt, eval_zero]
      exact Multiset.esymm_of_card_lt (by rw [glasserBranchMultiset_card]; exact hgt)

/-- Vieta expansion of `glasserCharPoly n a b u` in terms of the branch elementary symmetric
polynomials `σ_1(u), ..., σ_{n+1}(u)` (Equation (6) of `EIMT.tex`, with sign corrected from
`(-1)^k` to `(-1)^{k+1}`). -/
theorem glasserCharPoly_eq_sum_esymm {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (u : ℝ) :
    glasserCharPoly n a b u =
      X ^ (n + 1) +
        ∑ k : Fin (n + 1),
          C ((-1 : ℝ) ^ (k.1 + 1) * (glasserRootEsymmPoly n a b (k.1 + 1)).eval u) *
            X ^ (n - k.1) := by
  have hcoeff_k : ∀ k : Fin (n + 1),
      (-1 : ℝ) ^ (k.1 + 1) * (glasserRootEsymmPoly n a b (k.1 + 1)).eval u =
        (glasserCharPoly n a b u).coeff (n - k.1) := by
    intro k
    rw [← esymm_branches_eq_eval ha hb (k.1 + 1) u]
    change (-1 : ℝ) ^ (k.1 + 1) * (glasserBranchMultiset a b ha hb u).esymm (k.1 + 1) = _
    rw [esymm_glasserBranchMultiset_eq_coeff ha hb u (by omega),
      show n + 1 - (k.1 + 1) = n - k.1 by omega, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_mul]
  ext m
  rw [coeff_add, coeff_X_pow, coeff_finset_sum_poly]
  simp_rw [coeff_C_mul_X_pow, hcoeff_k]
  rcases lt_trichotomy m (n + 1) with hm | rfl | hm
  · have hm_le : m ≤ n := by omega
    rw [ite_eq_right (by omega), zero_add]
    let k₀ : Fin (n + 1) := ⟨n - m, by omega⟩
    have hk₀_val : k₀.1 = n - m := rfl
    rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left (by omega), hk₀_val, Nat.sub_sub_self hm_le]
    · intro k _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      ext
      omega
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  · have hlead : (glasserCharPoly n a b u).coeff (n + 1) = 1 := by
      rw [← glasserCharPoly_natDegree n a b u]
      exact (glasserCharPoly_monic n a b u).leadingCoeff
    rw [hlead, ite_eq_left rfl, Finset.sum_eq_zero]
    · ring
    · intro k _
      exact ite_eq_right (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [glasserCharPoly_natDegree]; exact hm),
      ite_eq_right (by omega), zero_add, Finset.sum_eq_zero]
    intro k _
    exact ite_eq_right (by omega)

/-- General explicit formula for `σ_r(u)` when `2 ≤ r ≤ n + 1` (Equation (9) of `EIMT.tex`):
`σ_r(u) = β_r + u β_{r-1} - ∑_{k=0}^{n-1} a_k σ_{r-2}(b_{-k})`. -/
theorem glasserRootEsymmPoly_eval_of_two_le (n : ℕ) (a b : Fin n → ℝ) {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ n + 1) (u : ℝ) :
    (glasserRootEsymmPoly n a b r).eval u =
      glasserCoeffBeta n b r + u * glasserCoeffBeta n b (r - 1) -
        ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm (r - 2) := by
  rw [glasserRootEsymmPoly_of_mem_Icc n a b (by omega) hrn]
  simp only [eval_add, eval_C, eval_mul, eval_X, glasserCharPolyAtZeroCoeff_def]
  have hcoeff0 : (-1 : ℝ) ^ r * (glasserCharPoly n a b 0).coeff (n + 1 - r) =
      glasserCoeffBeta n b r -
        ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm (r - 2) := by
    rw [glasserCharPoly_def, map_zero, sub_zero, coeff_sub, mul_sub]
    have h1 : (-1 : ℝ) ^ r * (X * ∏ k : Fin n, (X - C (b k))).coeff (n + 1 - r) =
        glasserCoeffBeta n b r := by
      by_cases hr_top : r = n + 1
      · subst hr_top
        simp only [Nat.sub_self, coeff_X_mul_zero, mul_zero]
        rw [glasserCoeffBeta_def, Multiset.esymm_of_card_lt (by simp)]
      · have hr_le : r ≤ n := by omega
        rw [show n + 1 - r = (n - r) + 1 by omega, coeff_X_mul,
          coeff_prod_X_sub_b n b (by omega), show n - (n - r) = r by omega, ← mul_assoc,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : (-1 : ℝ) ^ r *
        (∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))).coeff (n + 1 - r) =
        ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm (r - 2) := by
      rw [coeff_finset_sum_poly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul]
      have h := Multiset.prod_X_sub_C_coeff ((Finset.univ.erase k).val.map b)
        (k := n + 1 - r) (by simp; omega)
      have hprod_eq : (((Finset.univ.erase k).val.map b).map (fun t => X - C t)).prod =
          ∏ l ∈ Finset.univ.erase k, (X - C (b l)) := by
        rw [Multiset.map_map]; rfl
      rw [hprod_eq] at h
      simp only [Multiset.card_map, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_val, Finset.card_fin] at h
      have hsub : n - 1 - (n + 1 - r) = r - 2 := by omega
      rw [hsub] at h
      rw [h]
      have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 2) = 1 := by
        rw [← pow_add, show r + (r - 2) = 2 * (r - 1) by omega, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℝ) ^ r *
            (a k * ((-1 : ℝ) ^ (r - 2) * ((Finset.univ.erase k).val.map b).esymm (r - 2))) =
            ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 2)) *
              (a k * ((Finset.univ.erase k).val.map b).esymm (r - 2)) := by ring
        _ = a k * ((Finset.univ.erase k).val.map b).esymm (r - 2) := by rw [hpow, one_mul]
    rw [h1, h2]
  rw [hcoeff0]
  ring

private lemma esymm_one_erase_eq (n : ℕ) (b : Fin n → ℝ) (k : Fin n) :
    ((Finset.univ.erase k).val.map b).esymm 1 = glasserCoeffBeta n b 1 - b k := by
  rw [Multiset.esymm_one]
  change ∑ l ∈ Finset.univ.erase k, b l = _
  rw [glasserCoeffBeta_one, eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ k)]

private lemma esymm_two_erase_eq (n : ℕ) (b : Fin n → ℝ) (k : Fin n) :
    ((Finset.univ.erase k).val.map b).esymm 2 =
      glasserCoeffBeta n b 2 - glasserCoeffBeta n b 1 * b k + b k ^ 2 := by
  have hcons : Finset.univ.val.map b = b k ::ₘ (Finset.univ.erase k).val.map b := by
    rw [← Multiset.map_cons, ← Finset.insert_val_of_notMem (Finset.notMem_erase k _),
      Finset.insert_erase (Finset.mem_univ k)]
  have h2 := congrArg (fun s : Multiset ℝ => s.esymm 2) hcons
  rw [Multiset.esymm_cons, esymm_one_erase_eq, ← glasserCoeffBeta_def] at h2
  linarith

/-- Explicit formula `σ_1(u) = β_1 + u` (Equation (9) of `EIMT.tex`). -/
theorem glasserRootEsymmPoly_one_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserRootEsymmPoly n a b 1).eval u = glasserCoeffBeta n b 1 + u := by
  rw [glasserRootEsymmPoly_of_mem_Icc n a b le_rfl (by omega)]
  simp only [eval_add, eval_C, eval_mul, eval_X, glasserCharPolyAtZeroCoeff_def, pow_one,
    neg_one_mul, Nat.add_sub_cancel, Nat.sub_self, glasserCoeffBeta_zero, one_mul]
  have hcoeff : (glasserCharPoly n a b 0).coeff n = -glasserCoeffBeta n b 1 := by
    by_cases hn : n = 0
    · subst hn
      rw [glasserCoeffBeta_def, Multiset.esymm_of_card_lt (by simp)]
      simp [glasserCharPoly_def]
    · rw [glasserCharPoly_def, map_zero, sub_zero, coeff_sub]
      have hsum_zero : (∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))).coeff n =
          0 := by
        rw [coeff_finset_sum_poly]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [coeff_C_mul]
        obtain ⟨_, hdeg_eq⟩ := monic_and_natDegree_prod_X_sub_C (Finset.univ.erase k) b
        have hdeg : (∏ l ∈ Finset.univ.erase k, (X - C (b l))).natDegree < n := by
          rw [hdeg_eq]; simp; omega
        rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      have hX : (X * ∏ k : Fin n, (X - C (b k))).coeff n =
          (X * ∏ k : Fin n, (X - C (b k))).coeff ((n - 1) + 1) := by
        congr 1; omega
      rw [hsum_zero, sub_zero, hX, coeff_X_mul, coeff_prod_X_sub_b n b (by omega),
        show n - (n - 1) = 1 by omega, pow_one, neg_one_mul]
  rw [hcoeff, neg_neg, add_comm]

/-- Explicit formula `σ_2(u) = β_2 + u β_1 - α_1` (Equation (9) of `EIMT.tex`, with sign
corrected so `σ_2` matches Equations (12)–(14)). -/
theorem glasserRootEsymmPoly_two_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserRootEsymmPoly n a b 2).eval u =
      glasserCoeffBeta n b 2 + u * glasserCoeffBeta n b 1 - glasserCoeffAlpha n a 1 := by
  by_cases hn : n = 0
  · subst hn
    rw [glasserRootEsymmPoly_of_gt 0 a b (by omega)]
    have hb2 : glasserCoeffBeta 0 b 2 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp)
    simp [hb2]
  · rw [glasserRootEsymmPoly_eval_of_two_le n a b le_rfl (by omega) u]
    simp [glasserCoeffAlpha_one]

/-- Explicit formula `σ_3(u) = β_3 + u β_2 - α_1 β_1 + ∑_k a_k b_k` used to derive Equation (14). -/
theorem glasserRootEsymmPoly_three_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserRootEsymmPoly n a b 3).eval u =
      glasserCoeffBeta n b 3 + u * glasserCoeffBeta n b 2 -
        glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 1 + ∑ k : Fin n, a k * b k := by
  have hsum : ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm 1 =
      glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 1 - ∑ k : Fin n, a k * b k := by
    simp_rw [esymm_one_erase_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← glasserCoeffAlpha_one]
  by_cases hn : n ≤ 1
  · have hb2 : glasserCoeffBeta n b 2 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp; omega)
    have hb3 : glasserCoeffBeta n b 3 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp; omega)
    have hzero : ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm 1 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [Multiset.esymm_of_card_lt (by simp; omega), mul_zero]
    rw [glasserRootEsymmPoly_of_gt n a b (by omega), eval_zero, hb2, hb3]
    linarith
  · rw [glasserRootEsymmPoly_eval_of_two_le n a b (by omega) (by omega) u, show 3 - 2 = 1 by rfl,
      hsum]
    ring

/-- Explicit formula
`σ_4(u) = β_4 + u β_3 - α_1 β_2 + β_1 ∑_k a_k b_k - ∑_k a_k b_k^2` used to compute `q_4`. -/
theorem glasserRootEsymmPoly_four_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserRootEsymmPoly n a b 4).eval u =
      glasserCoeffBeta n b 4 + u * glasserCoeffBeta n b 3 -
        glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 2 +
        glasserCoeffBeta n b 1 * ∑ k : Fin n, a k * b k -
        ∑ k : Fin n, a k * b k ^ 2 := by
  have hsum : ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm 2 =
      glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 2 -
        glasserCoeffBeta n b 1 * ∑ k : Fin n, a k * b k +
        ∑ k : Fin n, a k * b k ^ 2 := by
    simp_rw [esymm_two_erase_eq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have hmul : ∑ x : Fin n, a x * (glasserCoeffBeta n b 1 * b x) =
        glasserCoeffBeta n b 1 * ∑ x : Fin n, a x * b x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, ← glasserCoeffAlpha_one]
  by_cases hn : n ≤ 2
  · have hb3 : glasserCoeffBeta n b 3 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp; omega)
    have hb4 : glasserCoeffBeta n b 4 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp; omega)
    have hzero : ∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm 2 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [Multiset.esymm_of_card_lt (by simp; omega), mul_zero]
    rw [glasserRootEsymmPoly_of_gt n a b (by omega), eval_zero, hb3, hb4]
    linarith
  · rw [glasserRootEsymmPoly_eval_of_two_le n a b (by omega) (by omega) u, show 4 - 2 = 2 by rfl,
      hsum]
    ring

/-- Complexified characteristic polynomial
`(X - u) ∏_{k} (X - b_k) - ∑_{k} a_k ∏_{l ≠ k} (X - b_l)` over `ℂ`. -/
noncomputable def glasserCharPolyComplex (n : ℕ) (a b : Fin n → ℝ) (u : ℂ) : Polynomial ℂ :=
  (X - C u) * ∏ k : Fin n, (X - C (b k : ℂ)) -
    ∑ k : Fin n, C (a k : ℂ) * ∏ l ∈ Finset.univ.erase k, (X - C (b l : ℂ))

theorem glasserCharPolyComplex_def (n : ℕ) (a b : Fin n → ℝ) (u : ℂ) :
    glasserCharPolyComplex n a b u =
      (X - C u) * ∏ k : Fin n, (X - C (b k : ℂ)) -
        ∑ k : Fin n, C (a k : ℂ) * ∏ l ∈ Finset.univ.erase k, (X - C (b l : ℂ)) := by
  unfold glasserCharPolyComplex; rfl

@[simp]
theorem glasserCharPolyComplex_eval (n : ℕ) (a b : Fin n → ℝ) (u z : ℂ) :
    (glasserCharPolyComplex n a b u).eval z =
      (z - u) * ∏ k : Fin n, (z - b k) -
        ∑ k : Fin n, (a k : ℂ) * ∏ l ∈ Finset.univ.erase k, (z - b l) := by
  simp only [glasserCharPolyComplex, eval_sub, eval_mul, eval_X, eval_C,
    ← Polynomial.coe_evalRingHom z, map_sum, map_prod, Polynomial.coe_evalRingHom]

theorem glasserCharPolyComplex_ofReal (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (glasserCharPoly n a b u).map (algebraMap ℝ ℂ) = glasserCharPolyComplex n a b u := by
  simp only [glasserCharPoly_def, glasserCharPolyComplex_def, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.map_sum]
  rfl

private lemma map_multiset_prod_X_sub_C (t : Multiset ℝ) :
    ((t.map (algebraMap ℝ ℂ)).map (fun z => X - C z)).prod =
      (t.map (fun c => X - C c)).prod.map (algebraMap ℝ ℂ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, ih]

private lemma map_multiset_sum_pow (t : Multiset ℝ) (k : ℕ) :
    ((t.map (algebraMap ℝ ℂ)).map (fun z : ℂ => z ^ k)).sum =
      ((t.map (fun x : ℝ => x ^ k)).sum : ℂ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.coe_algebraMap,
      Complex.ofReal_add, Complex.ofReal_pow]
    rw [← Complex.coe_algebraMap, ih, Complex.coe_algebraMap]

private lemma esymm_complex_roots_eq {n : ℕ} {a b : Fin n → ℝ} {u : ℂ}
    (s : Multiset ℂ) (hs_card : s.card = n + 1)
    (hs_prod : (s.map (fun z => X - C z)).prod = glasserCharPolyComplex n a b u) (r : ℕ) :
    s.esymm r = ((glasserRootEsymmPoly n a b r).map (algebraMap ℝ ℂ)).eval u := by
  by_cases hr0 : r = 0
  · subst hr0; simp [glasserRootEsymmPoly_zero]
  · by_cases hr_le : r ≤ n + 1
    · have h := Multiset.prod_X_sub_C_coeff s (k := n + 1 - r) (by rw [hs_card]; omega)
      rw [hs_prod, hs_card, show n + 1 - (n + 1 - r) = r by omega] at h
      have hmul := congrArg (fun t : ℂ => (-1 : ℂ) ^ r * t) h
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
      have hdecomp : glasserCharPolyComplex n a b u =
          (glasserCharPoly n a b 0).map (algebraMap ℝ ℂ) -
            C u * (∏ k : Fin n, (X - C (b k))).map (algebraMap ℝ ℂ) := by
        simp only [glasserCharPolyComplex_def, glasserCharPoly_def, Polynomial.map_sub,
          Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
          Polynomial.map_sum, map_zero, sub_zero, Complex.coe_algebraMap]
        ring
      rw [← hmul, hdecomp, coeff_sub, coeff_C_mul, coeff_map, coeff_map,
        coeff_prod_X_sub_b n b (by omega), show n - (n + 1 - r) = r - 1 by omega,
        glasserRootEsymmPoly_of_mem_Icc n a b (Nat.pos_of_ne_zero hr0) hr_le]
      simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
        eval_add, eval_C, eval_mul, eval_X, glasserCharPolyAtZeroCoeff_def,
        Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one]
      have hpow_r : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - 1) * (-1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hsq : (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ (r - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hpow_r]
      calc
        (-1 : ℂ) ^ (r - 1) * (-1) *
            (((glasserCharPoly n a b 0).coeff (n + 1 - r) : ℂ) -
              u * ((-1 : ℂ) ^ (r - 1) * (glasserCoeffBeta n b (r - 1) : ℂ))) =
            (-1 : ℂ) ^ (r - 1) * (-1) * ((glasserCharPoly n a b 0).coeff (n + 1 - r) : ℂ) +
              ((-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ (r - 1)) *
                ((glasserCoeffBeta n b (r - 1) : ℂ) * u) := by ring
        _ = (-1 : ℂ) ^ (r - 1) * (-1) * ((glasserCharPoly n a b 0).coeff (n + 1 - r) : ℂ) +
              (glasserCoeffBeta n b (r - 1) : ℂ) * u := by rw [hsq, one_mul]
    · have hgt : n + 1 < r := Nat.not_le.mp hr_le
      rw [glasserRootEsymmPoly_of_gt n a b hgt, Polynomial.map_zero, eval_zero]
      exact Multiset.esymm_of_card_lt (by rw [hs_card]; exact hgt)

/-- For any complex parameter `u : ℂ` and any multiset `s` of `n + 1` roots of
`glasserCharPolyComplex n a b u`, the `k`-th complex power sum `(s.map (· ^ k)).sum` equals
`((glasserPowerSumPoly n a b k).map (algebraMap ℝ ℂ)).eval u`. -/
theorem glasserCharPoly_complex_powerSum_eval {n : ℕ} {a b : Fin n → ℝ} {u : ℂ}
    (s : Multiset ℂ) (hs_card : s.card = n + 1)
    (hs_prod : (s.map (fun z => X - C z)).prod = glasserCharPolyComplex n a b u) (k : ℕ) :
    ((glasserPowerSumPoly n a b k).map (algebraMap ℝ ℂ)).eval u = (s.map (· ^ k)).sum := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [glasserPowerSumPoly_zero, Polynomial.map_C, eval_C, pow_zero,
        Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hs_card,
        Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
        Nat.cast_add, Nat.cast_one]
    | succ m =>
      rw [glasserPowerSumPoly_succ, Polynomial.map_add, Polynomial.map_sum, eval_add,
        ← Polynomial.coe_evalRingHom u, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, eval_mul,
        eval_C]
      have hnewton := Multiset.mul_esymm_eq_sum s (m + 1)
      simp_rw [esymm_complex_roots_eq s hs_card hs_prod] at hnewton
      have hanti : ∑ c ∈ Finset.antidiagonal (m + 1) with c.1 < m + 1,
          (-1 : ℂ) ^ c.1 * ((glasserRootEsymmPoly n a b c.1).map (algebraMap ℝ ℂ)).eval u *
            (s.map (· ^ c.2)).sum =
          (s.map (· ^ (m + 1))).sum +
            ∑ r ∈ Finset.Icc 1 m,
              (-1 : ℂ) ^ r * ((glasserRootEsymmPoly n a b r).map (algebraMap ℝ ℂ)).eval u *
                (s.map (· ^ (m + 1 - r))).sum := by
        rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          if i < m + 1 then
            (-1 : ℂ) ^ i * ((glasserRootEsymmPoly n a b i).map (algebraMap ℝ ℂ)).eval u *
              (s.map (· ^ j)).sum
          else 0), Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [lt_irrefl, ↓reduceIte, Nat.zero_lt_succ, pow_zero, one_mul,
          glasserRootEsymmPoly_zero, Polynomial.map_one, eval_one, Nat.sub_zero, add_zero]
        have hrest_eq : ∑ i ∈ Finset.range m,
            (if i + 1 < m + 1 then
              (-1 : ℂ) ^ (i + 1) *
                ((glasserRootEsymmPoly n a b (i + 1)).map (algebraMap ℝ ℂ)).eval u *
                (s.map (· ^ (m + 1 - (i + 1)))).sum
            else 0) =
            ∑ r ∈ Finset.Icc 1 m,
              (-1 : ℂ) ^ r * ((glasserRootEsymmPoly n a b r).map (algebraMap ℝ ℂ)).eval u *
                (s.map (· ^ (m + 1 - r))).sum := by
          refine Finset.sum_bij (fun i _ => i + 1)
            (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun r hr => ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
              by have := Finset.mem_Icc.mp hr; omega⟩)
            (fun i hi => by have := Finset.mem_range.mp hi; rw [ite_eq_left (by omega)])
        rw [hrest_eq, add_comm]
      rw [hanti] at hnewton
      have hmul := congrArg (fun t : ℂ => (-1 : ℂ) ^ m * t) hnewton
      have hsign1 : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (m + 1 + 1) *
          ((s.map (· ^ (m + 1))).sum +
            ∑ r ∈ Finset.Icc 1 m,
              (-1 : ℂ) ^ r * ((glasserRootEsymmPoly n a b r).map (algebraMap ℝ ℂ)).eval u *
                (s.map (· ^ (m + 1 - r))).sum)) =
          (s.map (· ^ (m + 1))).sum +
            ∑ r ∈ Finset.Icc 1 m,
              (-1 : ℂ) ^ r * ((glasserRootEsymmPoly n a b r).map (algebraMap ℝ ℂ)).eval u *
                (s.map (· ^ (m + 1 - r))).sum := by
        rw [← mul_assoc, ← pow_add, show m + (m + 1 + 1) = 2 * (m + 1) by omega,
          pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hsign1] at hmul
      rw [eq_sub_of_add_eq hmul.symm, sub_eq_add_neg, add_comm]
      congr 1
      · push_cast; ring
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr2 : r ≤ m := (Finset.mem_Icc.mp hr).2
        rw [ih (m + 1 - r) (by omega)]
        have hr_pow : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - 1) * (-1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        rw [hr_pow]; push_cast; ring

/-- The polynomial `glasserPowerSumPoly n a b k` evaluates at `u` to the `k`-th power sum
`τ_k(u) = ∑_{j=0}^n x_j(u)^k` for every `k : ℕ` (Equations (7)–(8) of `EIMT.tex`). -/
theorem glasserPowerSumPoly_eval {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (k : ℕ) (u : ℝ) :
    (glasserPowerSumPoly n a b k).eval u = glasserPowerSum a b ha hb k u := by
  let s : Multiset ℂ := (glasserBranchMultiset a b ha hb u).map (algebraMap ℝ ℂ)
  have hs_card : s.card = n + 1 := by simp [s, glasserBranchMultiset_card]
  have hs_prod : (s.map (fun z => X - C z)).prod = glasserCharPolyComplex n a b u := by
    rw [map_multiset_prod_X_sub_C, glasserBranchMultiset_prod_eq, glasserCharPolyComplex_ofReal]
  have h := glasserCharPoly_complex_powerSum_eval s hs_card hs_prod k
  have hsum : (s.map (fun z : ℂ => z ^ k)).sum =
      ((glasserPowerSum a b ha hb k u : ℝ) : ℂ) := by
    rw [map_multiset_sum_pow]
    congr 1
    unfold glasserBranchMultiset glasserPowerSum
    rw [Multiset.map_map]
    rfl
  rw [hsum, eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap] at h
  exact Complex.ofReal_injective h

/-- Newton–Girard identities for `τ_1, ..., τ_5` in terms of `σ_1, ..., σ_5`
(Equation (8) of `EIMT.tex`, with corrected signs in `τ_4` and `τ_5`). -/
theorem newton_powerSum_one_to_five (s : Multiset ℝ) :
    (s.map (· ^ 1)).sum = s.esymm 1 ∧
    (s.map (· ^ 2)).sum = s.esymm 1 ^ 2 - 2 * s.esymm 2 ∧
    (s.map (· ^ 3)).sum = s.esymm 1 ^ 3 - 3 * s.esymm 1 * s.esymm 2 + 3 * s.esymm 3 ∧
    (s.map (· ^ 4)).sum =
      s.esymm 1 ^ 4 - 4 * s.esymm 1 ^ 2 * s.esymm 2 + 4 * s.esymm 1 * s.esymm 3 +
        2 * s.esymm 2 ^ 2 - 4 * s.esymm 4 ∧
    (s.map (· ^ 5)).sum =
      s.esymm 1 ^ 5 - 5 * s.esymm 1 ^ 3 * s.esymm 2 + 5 * s.esymm 1 ^ 2 * s.esymm 3 +
        5 * s.esymm 1 * s.esymm 2 ^ 2 - 5 * s.esymm 1 * s.esymm 4 -
        5 * s.esymm 2 * s.esymm 3 + 5 * s.esymm 5 := by
  have h1 : (s.map (· ^ 1)).sum = s.esymm 1 := by simp [Multiset.esymm_one]
  have h1' : (s.map (fun x : ℝ => x)).sum = s.esymm 1 := by simpa using h1
  have h2 := Multiset.sum_map_pow_two_eq_esymm s
  have h3 := Multiset.sum_map_pow_three_eq_esymm s
  have h4_raw := Multiset.mul_esymm_eq_sum s 4
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    if i < 4 then (-1 : ℝ) ^ i * s.esymm i * (s.map (· ^ j)).sum else 0)] at h4_raw
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, lt_irrefl, ↓reduceIte,
    Nat.lt_succ_self, Nat.reduceLT, pow_zero, pow_one, Multiset.esymm_zero, one_mul,
    Nat.sub_zero, Nat.reduceSub, Nat.cast_ofNat] at h4_raw
  have h4 : (s.map (· ^ 4)).sum =
      s.esymm 1 ^ 4 - 4 * s.esymm 1 ^ 2 * s.esymm 2 + 4 * s.esymm 1 * s.esymm 3 +
        2 * s.esymm 2 ^ 2 - 4 * s.esymm 4 := by
    rw [h1', h2, h3] at h4_raw
    norm_num at h4_raw
    linarith
  have h5_raw := Multiset.mul_esymm_eq_sum s 5
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    if i < 5 then (-1 : ℝ) ^ i * s.esymm i * (s.map (· ^ j)).sum else 0)] at h5_raw
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, lt_irrefl, ↓reduceIte,
    Nat.lt_succ_self, Nat.reduceLT, pow_zero, pow_one, Multiset.esymm_zero, one_mul,
    Nat.sub_zero, Nat.reduceSub, Nat.cast_ofNat] at h5_raw
  have h5 : (s.map (· ^ 5)).sum =
      s.esymm 1 ^ 5 - 5 * s.esymm 1 ^ 3 * s.esymm 2 + 5 * s.esymm 1 ^ 2 * s.esymm 3 +
        5 * s.esymm 1 * s.esymm 2 ^ 2 - 5 * s.esymm 1 * s.esymm 4 -
        5 * s.esymm 2 * s.esymm 3 + 5 * s.esymm 5 := by
    rw [h1', h2, h3, h4] at h5_raw
    norm_num at h5_raw
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Counterexample disproving the printed Newton–Girard formulas for `τ_4` and `τ_5` in
Equation (8) (`EIMT.tex:56–57`), and the printed sign in `σ_2` in Equation (9) (`EIMT.tex:59`). -/
theorem eq8_and_eq9_printed_counterexamples :
    (let s4 : Multiset ℝ := {(1 : ℝ), -1, 0, 0}
     (s4.map (· ^ 4)).sum ≠
       s4.esymm 1 ^ 4 - 4 * s4.esymm 1 ^ 2 * s4.esymm 2 + 4 * s4.esymm 1 * s4.esymm 3 -
         2 * s4.esymm 2 ^ 2 + 4 * s4.esymm 4) ∧
    (let s5 : Multiset ℝ := {(1 : ℝ), -1, 1, 0, 0}
     (s5.map (· ^ 5)).sum ≠
       s5.esymm 1 ^ 5 - 3 * s5.esymm 1 ^ 3 * s5.esymm 2 + 5 * s5.esymm 1 ^ 2 * s5.esymm 3 +
         s5.esymm 1 * s5.esymm 4 - s5.esymm 1 * s5.esymm 2 ^ 2 +
         s5.esymm 2 * s5.esymm 3 + s5.esymm 1 * s5.esymm 4 + 5 * s5.esymm 5) ∧
    ((glasserRootEsymmPoly 1 (fun _ => 1) (fun _ => 0) 2).eval 0 ≠
      glasserCoeffAlpha 1 (fun _ => 1) 1 - glasserCoeffBeta 1 (fun _ => 0) 2 -
        0 * glasserCoeffBeta 1 (fun _ => 0) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have h := newton_powerSum_one_to_five {(1 : ℝ), -1, 0, 0}
    have he1 : ({(1 : ℝ), -1, 0, 0} : Multiset ℝ).esymm 1 = 0 := by simp [Multiset.esymm_one]
    have he2 : ({(1 : ℝ), -1, 0, 0} : Multiset ℝ).esymm 2 = -1 := by
      simp [Multiset.esymm_cons, Multiset.esymm_one, Multiset.esymm_of_card_lt]
    have he3 : ({(1 : ℝ), -1, 0, 0} : Multiset ℝ).esymm 3 = 0 := by
      simp [Multiset.esymm_cons, Multiset.esymm_one, Multiset.esymm_of_card_lt]
    have he4 : ({(1 : ℝ), -1, 0, 0} : Multiset ℝ).esymm 4 = 0 := by
      simp [Multiset.esymm_cons, Multiset.esymm_of_card_lt]
    rw [h.2.2.2.1, he1, he2, he3, he4]
    norm_num
  · dsimp only
    have h := newton_powerSum_one_to_five {(1 : ℝ), -1, 1, 0, 0}
    have he1 : ({(1 : ℝ), -1, 1, 0, 0} : Multiset ℝ).esymm 1 = 1 := by simp [Multiset.esymm_one]
    have he2 : ({(1 : ℝ), -1, 1, 0, 0} : Multiset ℝ).esymm 2 = -1 := by
      simp [Multiset.esymm_cons, Multiset.esymm_one, Multiset.esymm_of_card_lt]
    have he3 : ({(1 : ℝ), -1, 1, 0, 0} : Multiset ℝ).esymm 3 = -1 := by
      simp [Multiset.esymm_cons, Multiset.esymm_one, Multiset.esymm_of_card_lt]
    have he4 : ({(1 : ℝ), -1, 1, 0, 0} : Multiset ℝ).esymm 4 = 0 := by
      simp [Multiset.esymm_cons, Multiset.esymm_one, Multiset.esymm_of_card_lt]
    have he5 : ({(1 : ℝ), -1, 1, 0, 0} : Multiset ℝ).esymm 5 = 0 := by
      simp [Multiset.esymm_cons, Multiset.esymm_of_card_lt]
    rw [h.2.2.2.2, he1, he2, he3, he4, he5]
    norm_num
  · rw [glasserRootEsymmPoly_two_eval, glasserCoeffAlpha_one, glasserCoeffBeta_one]
    have hb2 : glasserCoeffBeta 1 (fun _ : Fin 1 => (0 : ℝ)) 2 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp)
    rw [hb2]
    simp only [Fin.sum_univ_one, zero_mul, sub_zero, zero_add]
    norm_num

end

end Papers.arxiv_2512_11910
