module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_03101.BitLowering
public import Papers.arxiv_2505_03101.CantorOrder
public import Papers.arxiv_2505_03101.InterpMul
public import Papers.arxiv_2505_03101.ModularGadgets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Binary Polynomial Multiplication (`SMA`, Section 5)

This module formalizes Section 5 (Lemmas 5.1, 5.2, and 5.3) of Chunlei Liu, "Multiplication of
polynomials over the binary field" (`arXiv:2505.03101`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

## Main declarations

- `Papers.«arxiv-2505.03101».smaL`: the tower parameter $L = \lceil \log_2 (m + 1) \rceil$ and
  arithmetic splitting identities (`smaL_pos`, `smaL_le`, `smaL_sub_one_le`, `two_pow_smaL_le`,
  `sma_mul_cond`, `two_pow_sma_split`, `two_pow_sma_split_double`).
- `Papers.«arxiv-2505.03101».special_mul_mechanism`, `special_mul_mechanism_coeff`: Lemma 5.1
  (Kronecker-style splitting into $2^{m - L + 1}$ chunks of degree $< 2^{L - 1}$ evaluated at
  $\beta_{2^L}$, followed by overlap-add reassembly).
- `Papers.«arxiv-2505.03101».smaBase0Circuit`, `smaEncodeCircuit`, `smaReassembleCircuit`,
  `smaBitCircuitWith`: constructive bit-level circuit for $\mathrm{SMA}$ parameterized by any
  $\mathrm{GF}(2^{2^L})$ multiplication gadget `mulGadget`, with exact correctness
  (`smaBitCircuitWith_eval_poly`, `smaBitCircuitWith_eval`).
- `Papers.«arxiv-2505.03101».sma_gf2Pow_mulCount_le`, `sma_gf2Pow_addCount_le`,
  `smaBitCircuitWith_totalCount_le`: Lemma 5.2 (multiplication and addition cost in
  $\mathrm{GF}(2^{2^L})$ and lowered bit-gate count).
- `Papers.«arxiv-2505.03101».chosenCantorBasis`, `coarseSMACircuit`,
  `coarseSMACircuit_eval_poly`, `coarseSMACircuit_eval`, `coarseSMACircuit_totalCount_le`:
  Lemma 5.3 (coarse bit-operation upper bound $2^{m + 2} (3m + 9) (4m + 3 + \log_2 (m + 2))$).

## Source correspondence

* Section 5, `SMA` parameter $L$: `smaL`, `smaL_def`, `smaL_pos`, `smaL_sub_one_le`,
  `two_pow_smaL_le`, `sma_mul_cond`, `two_pow_sma_split`, `two_pow_sma_split_double`.
* Section 5, Lemma 5.1 (special multiplication mechanism): `special_mul_mechanism`,
  `special_mul_mechanism_coeff`.
* Section 5, `SMA` pseudocode: `smaBase0Circuit`, `smaEncodeCircuit`, `smaReassembleCircuit`,
  `smaBitCircuitWith`, `smaBitCircuitWith_eval_poly`, `smaBitCircuitWith_eval`.
* Section 5, Lemma 5.2 (multiplication cost): `sma_gf2Pow_mulCount_le`, `sma_gf2Pow_addCount_le`,
  `smaBitCircuitWith_totalCount_le`.
* Section 5, Lemma 5.3 (coarse cost in bit operations): `chosenCantorBasis`,
  `chosenCantorBasis_isCantorBasis`, `coarseSMACircuit`, `coarseSMACircuit_eval_poly`,
  `coarseSMACircuit_eval`, `coarseSMACircuit_totalCount_le`.
-/

public section

namespace Papers.arxiv_2505_03101

open Finset

/-! ### 1. Parameter `smaL` and Arithmetic Helpers -/

/-- The tower level $L = \lceil \log_2 (m + 1) \rceil$ used by $\mathrm{SMA}(f, g, m)$. -/
def smaL (m : ℕ) : ℕ := Nat.clog 2 (m + 1)

/-- Definitional unfolding of `smaL`. -/
theorem smaL_def (m : ℕ) : smaL m = Nat.clog 2 (m + 1) := by
  rw [smaL]

/-- For every $m \ge 1$, the tower level satisfies $L = \lceil \log_2 (m + 1) \rceil \ge 1$. -/
theorem smaL_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ smaL m := by
  rw [smaL_def]
  exact Nat.clog_pos one_lt_two (by omega)

/-- For every $m \ge 1$, $2^{L - 1} \le m$. -/
private lemma two_pow_smaL_sub_one_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ (smaL m - 1) ≤ m := by
  have hm1 : 1 < m + 1 := by omega
  have hlt : 2 ^ (smaL m - 1) < m + 1 := by
    simpa [smaL_def] using two_pow_pred_clog_lt_self hm1
  omega

/-- For every $m \ge 1$, $L = \lceil \log_2 (m + 1) \rceil \le m$. -/
theorem smaL_le {m : ℕ} (hm : 1 ≤ m) : smaL m ≤ m := by
  have hpos : 1 ≤ smaL m := smaL_pos hm
  have hpow : 2 ^ (smaL m - 1) ≤ m := two_pow_smaL_sub_one_le hm
  have hlt : smaL m - 1 < 2 ^ (smaL m - 1) := Nat.lt_two_pow_self
  omega

/-- For every $m \ge 1$, $L - 1 \le m$. -/
theorem smaL_sub_one_le {m : ℕ} (hm : 1 ≤ m) : smaL m - 1 ≤ m := by
  have h := smaL_le hm
  omega

/-- For every $m \ge 1$, $2^L \le 2m$. -/
theorem two_pow_smaL_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ smaL m ≤ 2 * m := by
  have hpos : 1 ≤ smaL m := smaL_pos hm
  have hhalf : 2 ^ (smaL m - 1) ≤ m := two_pow_smaL_sub_one_le hm
  have hpow : 2 ^ smaL m = 2 * 2 ^ (smaL m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  omega

/-- For every $m \in \mathbb{N}$, $2^L \le 2m + 1$. -/
theorem two_pow_smaL_le (m : ℕ) : 2 ^ smaL m ≤ 2 * m + 1 := by
  rcases m with _ | m
  · simp [smaL_def]
  · exact (two_pow_smaL_le_two_mul (Nat.succ_pos m)).trans (Nat.le_succ _)

/-- For every $m \ge 1$, the subproblem degree parameter $k = m - L + 1$ satisfies
$k + 1 \le 2^L$, as required by `mulCircuit`. -/
theorem sma_mul_cond {m : ℕ} (hm : 1 ≤ m) : (m - smaL m + 1) + 1 ≤ 2 ^ smaL m := by
  have hpos : 1 ≤ smaL m := smaL_pos hm
  have hle : smaL m ≤ m := smaL_le hm
  have hclog : m + 1 ≤ 2 ^ smaL m := Nat.le_pow_clog one_lt_two (m + 1)
  omega

/-- Dyadic splitting identity $2^{L - 1} \cdot 2^{m - L + 1} = 2^m$ for $m \ge 1$. -/
theorem two_pow_sma_split {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (smaL m - 1) * 2 ^ (m - smaL m + 1) = 2 ^ m := by
  have hpos : 1 ≤ smaL m := smaL_pos hm
  have hle : smaL m ≤ m := smaL_le hm
  rw [← pow_add]
  congr 1
  omega

/-- Doubled dyadic splitting identity $2^{L - 1} \cdot 2^{m - L + 2} = 2^{m + 1}$ for $m \ge 1$. -/
theorem two_pow_sma_split_double {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (smaL m - 1) * 2 ^ (m - smaL m + 2) = 2 ^ (m + 1) := by
  have hpos : 1 ≤ smaL m := smaL_pos hm
  have hle : smaL m ≤ m := smaL_le hm
  rw [← pow_add]
  congr 1
  omega

/-! ### 2. Lemma 5.1: Special Multiplication Mechanism -/

private lemma poly_chunk_decomp {R : Type*} [CommRing R] {m L : ℕ} (hL : 1 ≤ L) (hLm : L - 1 ≤ m)
    (f : Polynomial R) (hf : f.degree < (2 ^ m : ℕ)) :
    f = ∑ i : Fin (2 ^ (m - L + 1)),
      Polynomial.X ^ (2 ^ (L - 1) * i.val) *
        ∑ j : Fin (2 ^ (L - 1)),
          Polynomial.C (f.coeff (2 ^ (L - 1) * i.val + j.val)) * Polynomial.X ^ j.val := by
  set s := 2 ^ (L - 1)
  set N := 2 ^ (m - L + 1)
  have hs_pos : 0 < s := Nat.two_pow_pos (L - 1)
  have hcov : 2 ^ m ≤ s * N := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  ext n
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin N,
      (Polynomial.X ^ (s * i.val) *
        polyOfVec (fun j : Fin s ↦ f.coeff (s * i.val + j.val))).coeff n =
      if i.val = n / s then f.coeff n else 0 := by
    intro i
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hle : s * i.val ≤ n
    · rw [ite_eq_left hle, coeff_polyOfVec]
      by_cases hlt : n - s * i.val < s
      · rw [dite_eq_left hlt]
        have hiq : i.val = n / s := by
          have hdiv : (s * i.val + (n - s * i.val)) / s = i.val := by
            rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hlt, add_zero]
          simpa [Nat.add_sub_of_le hle] using hdiv.symm
        rw [ite_eq_left hiq, Nat.add_sub_of_le hle]
      · rw [dite_eq_right hlt]
        have hne : i.val ≠ n / s := by
          intro heq
          have hrem : n - s * i.val = n % s := by
            have hdm := Nat.div_add_mod n s
            rw [← heq] at hdm
            omega
          exact hlt (hrem ▸ Nat.mod_lt n hs_pos)
        rw [ite_eq_right hne]
    · rw [ite_eq_right hle]
      have hne : i.val ≠ n / s := by
        intro heq
        exact hle (heq ▸ Nat.mul_div_le n s)
      rw [ite_eq_right hne]
  have hrew : (∑ i : Fin N, (Polynomial.X ^ (s * i.val) *
        ∑ j : Fin s, Polynomial.C (f.coeff (s * i.val + j.val)) * Polynomial.X ^ j.val).coeff n) =
      ∑ i : Fin N, if i.val = n / s then f.coeff n else 0 :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hrew]
  by_cases hq : n / s < N
  · rw [Finset.sum_eq_single ⟨n / s, hq⟩]
    · simp
    · intro i _ hne
      exact ite_eq_right (fun heq ↦ hne (Fin.ext heq))
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · have hge : 2 ^ m ≤ n := by
      have hq' : N ≤ n / s := Nat.not_lt.mp hq
      have h1 : s * N ≤ s * (n / s) := Nat.mul_le_mul_left s hq'
      exact hcov.trans (h1.trans (Nat.mul_div_le n s))
    rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun heq : i.val = n / s ↦ hq (heq ▸ i.isLt))]
    exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp hf n hge

private lemma degree_mul_polyOfVec_lt {R : Type*} [CommRing R] {L : ℕ} (hL : 1 ≤ L)
    (u v : Fin (2 ^ (L - 1)) → R) :
    (polyOfVec u * polyOfVec v).degree < (2 ^ L : ℕ) := by
  by_cases hu : polyOfVec u = 0
  · simp only [hu, zero_mul, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · by_cases hv : polyOfVec v = 0
    · simp only [hv, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hu_nat : (polyOfVec u).natDegree < 2 ^ (L - 1) :=
        natDegree_polyOfVec_lt u (Nat.two_pow_pos (L - 1))
      have hv_nat : (polyOfVec v).natDegree < 2 ^ (L - 1) :=
        natDegree_polyOfVec_lt v (Nat.two_pow_pos (L - 1))
      have h2L : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ, mul_two]
      have hsum_lt : (polyOfVec u).natDegree + (polyOfVec v).natDegree < 2 ^ L := by omega
      calc
        (polyOfVec u * polyOfVec v).degree ≤ (polyOfVec u).degree + (polyOfVec v).degree :=
          Polynomial.degree_mul_le _ _
        _ = (((polyOfVec u).natDegree + (polyOfVec v).natDegree : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hu, Polynomial.degree_eq_natDegree hv, Nat.cast_add]
        _ < (2 ^ L : ℕ) := WithBot.coe_lt_coe.mpr hsum_lt

/-- Lemma 5.1 (special multiplication mechanism): splitting degree-$< 2^m$ binary polynomials
$f, g$ into $2^{m - L + 1}$ chunks $F_i, G_i$ of degree $< 2^{L - 1}$, multiplying
$F(X) = \sum_i F_i(\beta_{2^L}) X^i$ and $G(X) = \sum_i G_i(\beta_{2^L}) X^i$ over
$\mathrm{GF}(2^{2^L})$, expanding each coefficient $C_i = [X^i](FG)$ in the power basis
$(\beta_{2^L}^j)_{j < 2^L}$, and overlap-adding recovers $f g$ exactly. -/
theorem special_mul_mechanism {m L : ℕ} (hL : 1 ≤ L) (hLm : L - 1 ≤ m)
    {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {f g : Polynomial (ZMod 2)} (hf : f.degree < (2 ^ m : ℕ)) (hg : g.degree < (2 ^ m : ℕ)) :
    let F_c : Fin (2 ^ (m - L + 1)) → Polynomial (ZMod 2) := fun i ↦
      ∑ j : Fin (2 ^ (L - 1)),
        Polynomial.C (f.coeff (2 ^ (L - 1) * i.val + j.val)) * Polynomial.X ^ j.val
    let G_c : Fin (2 ^ (m - L + 1)) → Polynomial (ZMod 2) := fun i ↦
      ∑ j : Fin (2 ^ (L - 1)),
        Polynomial.C (g.coeff (2 ^ (L - 1) * i.val + j.val)) * Polynomial.X ^ j.val
    let F : Polynomial (GF2Pow L) :=
      ∑ i : Fin (2 ^ (m - L + 1)),
        Polynomial.C (Polynomial.aeval (cantorTop β) (F_c i)) * Polynomial.X ^ i.val
    let G : Polynomial (GF2Pow L) :=
      ∑ i : Fin (2 ^ (m - L + 1)),
        Polynomial.C (Polynomial.aeval (cantorTop β) (G_c i)) * Polynomial.X ^ i.val
    let H : Polynomial (GF2Pow L) := F * G
    let h : Fin (2 ^ (m - L + 2)) → Fin (2 ^ L) → ZMod 2 := fun i j ↦
      hβ.powerBasis.repr (H.coeff i.val) j
    f * g = ∑ i : Fin (2 ^ (m - L + 2)),
      Polynomial.X ^ (2 ^ (L - 1) * i.val) *
        ∑ j : Fin (2 ^ L), Polynomial.C (h i j) * Polynomial.X ^ j.val := by
  dsimp only
  set s := 2 ^ (L - 1)
  set N := 2 ^ (m - L + 1)
  have h2N : 2 ^ (m - L + 2) = 2 * N := by
    rw [show m - L + 2 = (m - L + 1) + 1 by omega, pow_succ, mul_comm]
  let F_c : Fin N → Polynomial (ZMod 2) := fun i ↦
    polyOfVec (fun j : Fin s ↦ f.coeff (s * i.val + j.val))
  let G_c : Fin N → Polynomial (ZMod 2) := fun i ↦
    polyOfVec (fun j : Fin s ↦ g.coeff (s * i.val + j.val))
  let A : Fin N → GF2Pow L := fun i ↦ Polynomial.aeval (cantorTop β) (F_c i)
  let B : Fin N → GF2Pow L := fun i ↦ Polynomial.aeval (cantorTop β) (G_c i)
  let F : Polynomial (GF2Pow L) := ∑ i : Fin N, Polynomial.C (A i) * Polynomial.X ^ i.val
  let G : Polynomial (GF2Pow L) := ∑ i : Fin N, Polynomial.C (B i) * Polynomial.X ^ i.val
  let H : Polynomial (GF2Pow L) := F * G
  let h : Fin (2 ^ (m - L + 2)) → Fin (2 ^ L) → ZMod 2 := fun i j ↦
    hβ.powerBasis.repr (H.coeff i.val) j
  let H_c : Fin (2 ^ (m - L + 2)) → Polynomial (ZMod 2) := fun i ↦ polyOfVec (h i)
  let S_c : Fin (2 ^ (m - L + 2)) → Polynomial (ZMod 2) := fun i ↦
    ∑ u : Fin N, ∑ v : Fin N, if u.val + v.val = i.val then F_c u * G_c v else 0
  have hH_coeff : ∀ i : Fin (2 ^ (m - L + 2)),
      H.coeff i.val = ∑ u : Fin N, ∑ v : Fin N, if u.val + v.val = i.val then A u * B v else 0 := by
    intro i
    have hFG : H = ∑ u : Fin N, ∑ v : Fin N,
        Polynomial.C (A u * B v) * Polynomial.X ^ (u.val + v.val) := by
      dsimp only [H, F, G]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_mul, pow_add]; ring
    rw [hFG, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  have hHc_eq_Sc : ∀ i : Fin (2 ^ (m - L + 2)), H_c i = S_c i := by
    intro i
    have haeval_H : Polynomial.aeval (cantorTop β) (H_c i) = H.coeff i.val := by
      simp only [H_c, polyOfVec_def, map_sum, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X]
      have hsum : (∑ j : Fin (2 ^ L), algebraMap (ZMod 2) (GF2Pow L) (h i j) *
            cantorTop β ^ j.val) =
          ∑ j : Fin (2 ^ L), hβ.powerBasis.repr (H.coeff i.val) j • hβ.powerBasis j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, hβ.powerBasis_apply]
      rw [hsum, hβ.powerBasis.sum_repr]
    have haeval_S : Polynomial.aeval (cantorTop β) (S_c i) = H.coeff i.val := by
      rw [hH_coeff i]
      simp only [S_c, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs
      · simp [A, B]
      · simp
    have hroot : Polynomial.aeval (cantorTop β) (H_c i - S_c i) = 0 := by
      rw [map_sub, haeval_H, haeval_S, sub_self]
    have hdvd : minpoly (ZMod 2) (cantorTop β) ∣ H_c i - S_c i :=
      minpoly.dvd (ZMod 2) (cantorTop β) hroot
    have hdeg_S : (S_c i).degree < (2 ^ L : ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro u _
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro v _
      split_ifs
      · exact degree_mul_polyOfVec_lt hL _ _
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    have hdeg_diff : (H_c i - S_c i).degree < (2 ^ L : ℕ) :=
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_polyOfVec_lt (h i)) hdeg_S)
    by_contra hne
    have hsub_ne : H_c i - S_c i ≠ 0 := sub_ne_zero.mpr hne
    have hle_deg : (minpoly (ZMod 2) (cantorTop β)).natDegree ≤ (H_c i - S_c i).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hsub_ne
    rw [hβ.natDegree_minpoly_cantorTop] at hle_deg
    rw [Polynomial.degree_eq_natDegree hsub_ne] at hdeg_diff
    have hlt_nat : (H_c i - S_c i).natDegree < 2 ^ L := WithBot.coe_lt_coe.mp hdeg_diff
    omega
  change f * g = ∑ i : Fin (2 ^ (m - L + 2)), Polynomial.X ^ (s * i.val) * H_c i
  simp_rw [hHc_eq_Sc]
  have hf_dec : f = ∑ u : Fin N, Polynomial.X ^ (s * u.val) * F_c u :=
    poly_chunk_decomp hL hLm f hf
  have hg_dec : g = ∑ v : Fin N, Polynomial.X ^ (s * v.val) * G_c v :=
    poly_chunk_decomp hL hLm g hg
  calc
    f * g
      = (∑ u : Fin N, Polynomial.X ^ (s * u.val) * F_c u) *
          (∑ v : Fin N, Polynomial.X ^ (s * v.val) * G_c v) := by
          conv_lhs => rw [hf_dec, hg_dec]
    _ = ∑ u : Fin N, ∑ v : Fin N,
          Polynomial.X ^ (s * (u.val + v.val)) * (F_c u * G_c v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [mul_add, pow_add]; ring
    _ = ∑ u : Fin N, ∑ v : Fin N, ∑ i : Fin (2 ^ (m - L + 2)),
          Polynomial.X ^ (s * i.val) * (if u.val + v.val = i.val then F_c u * G_c v else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          have huv : u.val + v.val < 2 ^ (m - L + 2) := by omega
          rw [Finset.sum_eq_single ⟨u.val + v.val, huv⟩]
          · simp
          · intro i _ hne
            have hne' : u.val + v.val ≠ i.val := fun heq ↦ hne (Fin.ext heq.symm)
            simp [hne']
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
    _ = ∑ u : Fin N, ∑ i : Fin (2 ^ (m - L + 2)), ∑ v : Fin N,
          Polynomial.X ^ (s * i.val) * (if u.val + v.val = i.val then F_c u * G_c v else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin (2 ^ (m - L + 2)), Polynomial.X ^ (s * i.val) * S_c i := by
          rw [Finset.sum_comm]
          simp_rw [S_c, Finset.mul_sum]

/-- Coefficient-wise overlap-add form of Lemma 5.1: for every output index $t < 2^{m + 1}$ with
quotient $q = \lfloor t / 2^{L - 1} \rfloor$ and remainder $r = t \bmod 2^{L - 1}$, the
coefficient $[X^t](fg)$ equals $h_{q, r}$ when $q = 0$, and $h_{q, r} + h_{q - 1, 2^{L - 1} + r}$
when $q > 0$. -/
theorem special_mul_mechanism_coeff {m L : ℕ} (hL : 1 ≤ L) (hLm : L - 1 ≤ m)
    {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {f g : Polynomial (ZMod 2)} (hf : f.degree < (2 ^ m : ℕ)) (hg : g.degree < (2 ^ m : ℕ))
    (t : Fin (2 ^ (m + 1))) :
    let F_c : Fin (2 ^ (m - L + 1)) → Polynomial (ZMod 2) := fun i ↦
      ∑ j : Fin (2 ^ (L - 1)),
        Polynomial.C (f.coeff (2 ^ (L - 1) * i.val + j.val)) * Polynomial.X ^ j.val
    let G_c : Fin (2 ^ (m - L + 1)) → Polynomial (ZMod 2) := fun i ↦
      ∑ j : Fin (2 ^ (L - 1)),
        Polynomial.C (g.coeff (2 ^ (L - 1) * i.val + j.val)) * Polynomial.X ^ j.val
    let F : Polynomial (GF2Pow L) :=
      ∑ i : Fin (2 ^ (m - L + 1)),
        Polynomial.C (Polynomial.aeval (cantorTop β) (F_c i)) * Polynomial.X ^ i.val
    let G : Polynomial (GF2Pow L) :=
      ∑ i : Fin (2 ^ (m - L + 1)),
        Polynomial.C (Polynomial.aeval (cantorTop β) (G_c i)) * Polynomial.X ^ i.val
    let H : Polynomial (GF2Pow L) := F * G
    let h : Fin (2 ^ (m - L + 2)) → Fin (2 ^ L) → ZMod 2 := fun i j ↦
      hβ.powerBasis.repr (H.coeff i.val) j
    let s := 2 ^ (L - 1)
    let q := t.val / s
    let r := t.val % s
    have hq : q < 2 ^ (m - L + 2) := by
      have hpow : 2 ^ (m + 1) ≤ s * 2 ^ (m - L + 2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le t.isLt hpow)
    have hr : r < 2 ^ L := by
      have h1 : r < s := Nat.mod_lt t.val (Nat.two_pow_pos (L - 1))
      have h2 : s ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.sub_le L 1)
      exact lt_of_lt_of_le h1 h2
    (f * g).coeff t.val =
      h ⟨q, hq⟩ ⟨r, hr⟩ +
        if 0 < q then
          h ⟨q - 1, lt_of_le_of_lt (Nat.sub_le q 1) hq⟩
            ⟨s + r, by
              have h1 : r < s := Nat.mod_lt t.val (Nat.two_pow_pos (L - 1))
              have h2L : 2 ^ L = s + s := by
                dsimp only [s]; conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ, mul_two]
              omega⟩
        else 0 := by
  dsimp only
  set s := 2 ^ (L - 1)
  set q := t.val / s
  set r := t.val % s
  have hs_pos : 0 < s := Nat.two_pow_pos (L - 1)
  have h2L : 2 ^ L = s + s := by
    dsimp only [s]; conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ, mul_two]
  have hr_lt_s : r < s := Nat.mod_lt t.val hs_pos
  have htr : s * q + r = t.val := Nat.div_add_mod t.val s
  have hq : q < 2 ^ (m - L + 2) := by
    have hpow : 2 ^ (m + 1) ≤ s * 2 ^ (m - L + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le t.isLt hpow)
  have hr : r < 2 ^ L := by omega
  have hmech := special_mul_mechanism hL hLm hβ hf hg
  dsimp only at hmech
  set F_c : Fin (2 ^ (m - L + 1)) → Polynomial (ZMod 2) := fun i ↦
    ∑ j : Fin s, Polynomial.C (f.coeff (s * i.val + j.val)) * Polynomial.X ^ j.val
  set G_c : Fin (2 ^ (m - L + 1)) → Polynomial (ZMod 2) := fun i ↦
    ∑ j : Fin s, Polynomial.C (g.coeff (s * i.val + j.val)) * Polynomial.X ^ j.val
  set F : Polynomial (GF2Pow L) :=
    ∑ i : Fin (2 ^ (m - L + 1)),
      Polynomial.C (Polynomial.aeval (cantorTop β) (F_c i)) * Polynomial.X ^ i.val
  set G : Polynomial (GF2Pow L) :=
    ∑ i : Fin (2 ^ (m - L + 1)),
      Polynomial.C (Polynomial.aeval (cantorTop β) (G_c i)) * Polynomial.X ^ i.val
  set H : Polynomial (GF2Pow L) := F * G
  set h : Fin (2 ^ (m - L + 2)) → Fin (2 ^ L) → ZMod 2 := fun i j ↦
    hβ.powerBasis.repr (H.coeff i.val) j
  have hcoeff_eq : (f * g).coeff t.val =
      ∑ i : Fin (2 ^ (m - L + 2)),
        (Polynomial.X ^ (s * i.val) * polyOfVec (h i)).coeff t.val := by
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff t.val) hmech
    rw [Polynomial.finsetSum_coeff] at hc
    exact hc
  rw [hcoeff_eq]
  have hterm : ∀ i : Fin (2 ^ (m - L + 2)),
      (Polynomial.X ^ (s * i.val) * polyOfVec (h i)).coeff t.val =
      if hle : s * i.val ≤ t.val then
        if hlt : t.val - s * i.val < 2 ^ L then h i ⟨t.val - s * i.val, hlt⟩ else 0
      else 0 := by
    intro i
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hle : s * i.val ≤ t.val
    · rw [ite_eq_left hle, dite_eq_left hle, coeff_polyOfVec]
    · rw [ite_eq_right hle, dite_eq_right hle]
  have hterm_q : (Polynomial.X ^ (s * q) * polyOfVec (h ⟨q, hq⟩)).coeff t.val =
      h ⟨q, hq⟩ ⟨r, hr⟩ := by
    have hle : s * q ≤ t.val := by omega
    have hsub : t.val - s * q = r := by omega
    rw [hterm ⟨q, hq⟩, dite_eq_left hle, dite_eq_left (hsub.symm ▸ hr)]
    congr 1
    exact Fin.ext hsub
  by_cases hq0 : 0 < q
  · rw [ite_eq_left hq0]
    let iq : Fin (2 ^ (m - L + 2)) := ⟨q, hq⟩
    let iq1 : Fin (2 ^ (m - L + 2)) := ⟨q - 1, lt_of_le_of_lt (Nat.sub_le q 1) hq⟩
    have hne_pair : iq ≠ iq1 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [iq, iq1] at hval
      omega
    have hterm_q1 : (Polynomial.X ^ (s * iq1.val) * polyOfVec (h iq1)).coeff t.val =
        h iq1 ⟨s + r, by omega⟩ := by
      have hle : s * (q - 1) ≤ t.val := by
        have h1 : s * (q - 1) ≤ s * q := Nat.mul_le_mul_left s (Nat.sub_le q 1)
        omega
      have hsub : t.val - s * (q - 1) = s + r := by
        have hmul : s * (q - 1) + s = s * q := by
          rw [← mul_add_one]
          congr 1
          omega
        omega
      have hsr : t.val - s * (q - 1) < 2 ^ L := by omega
      rw [hterm iq1]
      change (if hle' : s * (q - 1) ≤ t.val then
        if hlt' : t.val - s * (q - 1) < 2 ^ L then h iq1 ⟨t.val - s * (q - 1), hlt'⟩ else 0
        else 0) = h iq1 ⟨s + r, by omega⟩
      rw [dite_eq_left hle, dite_eq_left hsr]
      congr 1
      exact Fin.ext hsub
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ (m - L + 2)))),
        i ≠ iq ∧ i ≠ iq1 → (Polynomial.X ^ (s * i.val) * polyOfVec (h i)).coeff t.val = 0 := by
      intro i _ ⟨hiq, hiq1⟩
      have hval1 : i.val ≠ q := fun heq ↦ hiq (Fin.ext heq)
      have hval2 : i.val ≠ q - 1 := fun heq ↦ hiq1 (Fin.ext heq)
      rw [hterm i]
      by_cases hle : s * i.val ≤ t.val
      · rw [dite_eq_left hle]
        have hi_le : i.val + 2 ≤ q := by
          have hle_q : i.val ≤ q := by
            by_contra hgt
            have h1 : s * (q + 1) ≤ s * i.val := Nat.mul_le_mul_left s (by omega)
            rw [mul_add, mul_one] at h1
            omega
          omega
        have hge2s : 2 ^ L ≤ t.val - s * i.val := by
          have h1 : s * (i.val + 2) ≤ s * q := Nat.mul_le_mul_left s hi_le
          rw [mul_add, mul_two] at h1
          omega
        rw [dite_eq_right (Nat.not_lt.mpr hge2s)]
      · rw [dite_eq_right hle]
    rw [Finset.sum_eq_add iq iq1 hne_pair hzero (fun h ↦ (h (Finset.mem_univ _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim), hterm_q, hterm_q1]
  · rw [ite_eq_right hq0, add_zero]
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    let iq : Fin (2 ^ (m - L + 2)) := ⟨q, hq⟩
    rw [Finset.sum_eq_single iq]
    · exact hterm_q
    · intro i _ hiq
      have hpos : 1 ≤ i.val := by
        have hne : i.val ≠ q := fun heq ↦ hiq (Fin.ext heq)
        omega
      have hgt : t.val < s * i.val := by
        have h1 : s * 1 ≤ s * i.val := Nat.mul_le_mul_left s hpos
        rw [hq_eq, mul_zero, zero_add] at htr
        omega
      rw [hterm i, dite_eq_right (Nat.not_le.mpr hgt)]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim

/-! ### 3. Constructive Parameterized `SMA` Bit Circuit -/

/-- Base-case ($m = 0$) bit circuit multiplying two constant polynomials $f_0, g_0 \in \mathbb{F}_2$
using $1$ bit multiplication gate and $0$ addition gates. -/
def smaBase0Circuit : ArithCircuit (ZMod 2) (Fin (2 ^ 0) ⊕ Fin (2 ^ 0)) (Fin (2 ^ 1)) where
  size := 1
  gates _ := .mul (.input (.inl ⟨0, Nat.one_pos⟩)) (.input (.inr ⟨0, Nat.one_pos⟩))
  outputs k := if k.val = 0 then .gate ⟨0, Nat.one_pos⟩ else .const 0

/-- Definitional unfolding of `smaBase0Circuit`. -/
theorem smaBase0Circuit_def :
    smaBase0Circuit =
      { size := 1
        gates := fun _ ↦ .mul (.input (.inl ⟨0, Nat.one_pos⟩)) (.input (.inr ⟨0, Nat.one_pos⟩))
        outputs := fun k ↦ if k.val = 0 then .gate ⟨0, Nat.one_pos⟩ else .const 0 } := by
  rw [smaBase0Circuit]

/-- `smaBase0Circuit` uses exactly $1$ multiplication gate. -/
@[simp, grind =]
theorem smaBase0Circuit_mulCount : smaBase0Circuit.mulCount = 1 := by
  rw [ArithCircuit.mulCount_eq_size_of_forall (fun _ ↦ ArithGate.isMul_mul)]
  rfl

/-- `smaBase0Circuit` uses $0$ addition gates. -/
@[simp, grind =]
theorem smaBase0Circuit_addCount : smaBase0Circuit.addCount = 0 :=
  ArithCircuit.addCount_eq_zero_of_forall (fun _ ↦ ArithGate.isAdd_mul)

/-- `smaBase0Circuit` uses exactly $1$ total bit gate. -/
@[simp, grind =]
theorem smaBase0Circuit_totalCount : smaBase0Circuit.totalCount = 1 := by
  rw [ArithCircuit.totalCount_def, smaBase0Circuit_addCount, smaBase0Circuit_mulCount]

/-- Coefficient-wise correctness of `smaBase0Circuit`. -/
theorem smaBase0Circuit_eval (f g : Fin (2 ^ 0) → ZMod 2) (k : Fin (2 ^ 1)) :
    smaBase0Circuit.eval (Sum.elim f g) k = (polyOfVec f * polyOfVec g).coeff k.val := by
  have hf_eq : polyOfVec f = Polynomial.C (f ⟨0, Nat.one_pos⟩) := by
    simp [polyOfVec_def]
  have hg_eq : polyOfVec g = Polynomial.C (g ⟨0, Nat.one_pos⟩) := by
    simp [polyOfVec_def]
  rw [hf_eq, hg_eq, ← map_mul]
  fin_cases k
  · rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]
    dsimp only [smaBase0Circuit]
    rw [ite_eq_left rfl, ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]
    simp
  · rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]
    dsimp only [smaBase0Circuit]
    rw [ite_eq_right (by decide), ArithWire.evalVal_const,
      Polynomial.coeff_C_of_ne_zero one_ne_zero]

/-- Polynomial correctness of `smaBase0Circuit`. -/
theorem smaBase0Circuit_eval_poly (f g : Fin (2 ^ 0) → ZMod 2) :
    polyOfVec (smaBase0Circuit.eval (Sum.elim f g)) = polyOfVec f * polyOfVec g := by
  have hfun : smaBase0Circuit.eval (Sum.elim f g) =
      fun k : Fin (2 ^ 1) ↦ (polyOfVec f * polyOfVec g).coeff k.val :=
    funext (smaBase0Circuit_eval f g)
  rw [hfun]
  exact polyOfVec_coeff_eq_self _ (fun _ hm ↦ coeff_polyOfVec_mul_ge f g hm)

/-- Zero-gate wire-routing circuit packing the coefficients of $f, g \in \mathbb{F}_2[X]$ of degree
$< 2^m$ into power-basis coordinates of the $2^{m - L + 1}$ degree-$< 2^{L - 1}$ chunks in
$\mathrm{GF}(2^{2^L})$. -/
def smaEncodeCircuit (m : ℕ) (hm : 1 ≤ m) :
    ArithCircuit (ZMod 2) (Fin (2 ^ m) ⊕ Fin (2 ^ m))
      ((Fin (2 ^ (m - smaL m + 1)) ⊕ Fin (2 ^ (m - smaL m + 1))) × Fin (2 ^ smaL m)) :=
  ArithCircuit.constWire fun p ↦
    if hj : p.2.val < 2 ^ (smaL m - 1) then
      match p.1 with
      | .inl i =>
        .input (.inl ⟨2 ^ (smaL m - 1) * i.val + p.2.val, by
          have h1 : 2 ^ (smaL m - 1) * i.val + p.2.val < 2 ^ (smaL m - 1) * (i.val + 1) := by
            rw [mul_add, mul_one]; omega
          have h2 : 2 ^ (smaL m - 1) * (i.val + 1) ≤
              2 ^ (smaL m - 1) * 2 ^ (m - smaL m + 1) :=
            Nat.mul_le_mul_left _ i.isLt
          exact lt_of_lt_of_le h1 (h2.trans_eq (two_pow_sma_split hm))⟩)
      | .inr i =>
        .input (.inr ⟨2 ^ (smaL m - 1) * i.val + p.2.val, by
          have h1 : 2 ^ (smaL m - 1) * i.val + p.2.val < 2 ^ (smaL m - 1) * (i.val + 1) := by
            rw [mul_add, mul_one]; omega
          have h2 : 2 ^ (smaL m - 1) * (i.val + 1) ≤
              2 ^ (smaL m - 1) * 2 ^ (m - smaL m + 1) :=
            Nat.mul_le_mul_left _ i.isLt
          exact lt_of_lt_of_le h1 (h2.trans_eq (two_pow_sma_split hm))⟩)
    else .const 0

/-- `smaEncodeCircuit` uses $0$ multiplication gates. -/
@[simp, grind =]
theorem smaEncodeCircuit_mulCount (m : ℕ) (hm : 1 ≤ m) :
    (smaEncodeCircuit m hm).mulCount = 0 := by
  simp [smaEncodeCircuit]

/-- `smaEncodeCircuit` uses $0$ addition gates. -/
@[simp, grind =]
theorem smaEncodeCircuit_addCount (m : ℕ) (hm : 1 ≤ m) :
    (smaEncodeCircuit m hm).addCount = 0 := by
  simp [smaEncodeCircuit]

/-- `smaEncodeCircuit` uses $0$ total bit gates. -/
@[simp, grind =]
theorem smaEncodeCircuit_totalCount (m : ℕ) (hm : 1 ≤ m) :
    (smaEncodeCircuit m hm).totalCount = 0 := by
  simp [smaEncodeCircuit]

/-- Evaluation of `smaEncodeCircuit` on `(f, g)` produces the exact power-basis coordinates of
$A_i = F_i(\beta_{2^L})$ and $B_i = G_i(\beta_{2^L})$. -/
theorem smaEncodeCircuit_eval {m : ℕ} (hm : 1 ≤ m) {β : Fin (2 ^ smaL m) → GF2Pow (smaL m)}
    (hβ : IsCantorBasis (smaL m) β) (f g : Fin (2 ^ m) → ZMod 2)
    (p : (Fin (2 ^ (m - smaL m + 1)) ⊕ Fin (2 ^ (m - smaL m + 1))) × Fin (2 ^ smaL m)) :
    let F_c : Fin (2 ^ (m - smaL m + 1)) → Polynomial (ZMod 2) := fun i ↦
      ∑ j : Fin (2 ^ (smaL m - 1)),
        Polynomial.C ((polyOfVec f).coeff (2 ^ (smaL m - 1) * i.val + j.val)) *
          Polynomial.X ^ j.val
    let G_c : Fin (2 ^ (m - smaL m + 1)) → Polynomial (ZMod 2) := fun i ↦
      ∑ j : Fin (2 ^ (smaL m - 1)),
        Polynomial.C ((polyOfVec g).coeff (2 ^ (smaL m - 1) * i.val + j.val)) *
          Polynomial.X ^ j.val
    let A : Fin (2 ^ (m - smaL m + 1)) → GF2Pow (smaL m) := fun i ↦
      Polynomial.aeval (cantorTop β) (F_c i)
    let B : Fin (2 ^ (m - smaL m + 1)) → GF2Pow (smaL m) := fun i ↦
      Polynomial.aeval (cantorTop β) (G_c i)
    (smaEncodeCircuit m hm).eval (Sum.elim f g) p =
      hβ.powerBasis.repr (Sum.elim A B p.1) p.2 := by
  dsimp only
  have hs_le : 2 ^ (smaL m - 1) ≤ 2 ^ smaL m :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le (smaL m) 1)
  have hrepr : ∀ (u : Fin (2 ^ m) → ZMod 2) (i : Fin (2 ^ (m - smaL m + 1)))
      (j : Fin (2 ^ smaL m)),
      hβ.powerBasis.repr
        (Polynomial.aeval (cantorTop β)
          (∑ k : Fin (2 ^ (smaL m - 1)),
            Polynomial.C ((polyOfVec u).coeff (2 ^ (smaL m - 1) * i.val + k.val)) *
              Polynomial.X ^ k.val)) j =
      if hj : j.val < 2 ^ (smaL m - 1) then
        u ⟨2 ^ (smaL m - 1) * i.val + j.val, by
          have h1 : 2 ^ (smaL m - 1) * i.val + j.val < 2 ^ (smaL m - 1) * (i.val + 1) := by
            rw [mul_add, mul_one]; omega
          have h2 : 2 ^ (smaL m - 1) * (i.val + 1) ≤
              2 ^ (smaL m - 1) * 2 ^ (m - smaL m + 1) :=
            Nat.mul_le_mul_left _ i.isLt
          exact lt_of_lt_of_le h1 (h2.trans_eq (two_pow_sma_split hm))⟩
      else 0 := by
    intro u i j
    let c : Fin (2 ^ smaL m) → ZMod 2 := fun r ↦
      if r.val < 2 ^ (smaL m - 1) then
        (polyOfVec u).coeff (2 ^ (smaL m - 1) * i.val + r.val)
      else 0
    have hsum : Polynomial.aeval (cantorTop β)
        (∑ k : Fin (2 ^ (smaL m - 1)),
          Polynomial.C ((polyOfVec u).coeff (2 ^ (smaL m - 1) * i.val + k.val)) *
            Polynomial.X ^ k.val) =
        ∑ r : Fin (2 ^ smaL m), c r • hβ.powerBasis r := by
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin (2 ^ smaL m) ↦ r.val < 2 ^ (smaL m - 1))]
      have hhi : ∑ r ∈ Finset.univ.filter
            (fun r : Fin (2 ^ smaL m) ↦ ¬ r.val < 2 ^ (smaL m - 1)),
          c r • hβ.powerBasis r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hn := (Finset.mem_filter.mp hr).2
        simp [c, hn]
      rw [hhi, add_zero]
      refine Finset.sum_bij (fun k _ ↦ ⟨k.val, lt_of_lt_of_le k.isLt hs_le⟩)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 2 ^ smaL m)) h))
        (fun r hr ↦ ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ ?_)
      simp only [c, ite_eq_left k.isLt, Algebra.smul_def, hβ.powerBasis_apply]
    rw [hsum, hβ.powerBasis.repr_sum_self]
    dsimp only [c]
    by_cases hj : j.val < 2 ^ (smaL m - 1)
    · rw [ite_eq_left hj, dite_eq_left hj, coeff_polyOfVec, dite_eq_left]
    · rw [ite_eq_right hj, dite_eq_right hj]
  rcases p with ⟨i | i, j⟩
  · rw [smaEncodeCircuit, ArithCircuit.eval_constWire, Sum.elim_inl, hrepr f i j]
    by_cases hj : j.val < 2 ^ (smaL m - 1)
    · rw [dite_eq_left hj, dite_eq_left hj]; rfl
    · rw [dite_eq_right hj, dite_eq_right hj]; rfl
  · rw [smaEncodeCircuit, ArithCircuit.eval_constWire, Sum.elim_inr, hrepr g i j]
    by_cases hj : j.val < 2 ^ (smaL m - 1)
    · rw [dite_eq_left hj, dite_eq_left hj]; rfl
    · rw [dite_eq_right hj, dite_eq_right hj]; rfl

/-- Overlap-add reassembly bit circuit combining the power-basis bits $h_{i, j}$ of the product
polynomial $H = FG$ into the $2^{m + 1}$ output coefficients of $f g$. -/
def smaReassembleCircuit (m : ℕ) (hm : 1 ≤ m) :
    ArithCircuit (ZMod 2) (Fin (2 ^ (m - smaL m + 2)) × Fin (2 ^ smaL m)) (Fin (2 ^ (m + 1))) :=
  let s := 2 ^ (smaL m - 1)
  ArithCircuit.concatFinVec fun t : Fin (2 ^ (m + 1)) ↦
    let q := t.val / s
    let r := t.val % s
    have hq : q < 2 ^ (m - smaL m + 2) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (two_pow_sma_split_double hm).symm)
    have hr_lt_s : r < s := Nat.mod_lt t.val (Nat.two_pow_pos (smaL m - 1))
    have h2L : 2 ^ smaL m = s + s := by
      dsimp only [s]; conv_lhs => rw [← Nat.sub_add_cancel (smaL_pos hm), pow_succ, mul_two]
    have hr : r < 2 ^ smaL m := by omega
    if hq0 : 0 < q then
      ArithCircuit.singleAdd
        (.input (⟨q, hq⟩, ⟨r, hr⟩))
        (.input (⟨q - 1, lt_of_le_of_lt (Nat.sub_le q 1) hq⟩, ⟨s + r, by omega⟩))
    else
      ArithCircuit.var (⟨0, Nat.two_pow_pos _⟩, ⟨r, hr⟩)

/-- `smaReassembleCircuit` uses $0$ multiplication gates. -/
@[simp, grind =]
theorem smaReassembleCircuit_mulCount (m : ℕ) (hm : 1 ≤ m) :
    (smaReassembleCircuit m hm).mulCount = 0 := by
  simp only [smaReassembleCircuit, ArithCircuit.mulCount_concatFinVec]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs <;> simp

/-- `smaReassembleCircuit` uses at most $2^{m + 1}$ addition gates. -/
theorem smaReassembleCircuit_addCount_le (m : ℕ) (hm : 1 ≤ m) :
    (smaReassembleCircuit m hm).addCount ≤ 2 ^ (m + 1) := by
  simp only [smaReassembleCircuit, ArithCircuit.addCount_concatFinVec]
  calc
    (∑ t : Fin (2 ^ (m + 1)), _) ≤ ∑ _t : Fin (2 ^ (m + 1)), 1 := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs <;> simp
    _ = 2 ^ (m + 1) := by simp

/-- `smaReassembleCircuit` uses at most $2^{m + 1}$ total bit gates. -/
theorem smaReassembleCircuit_totalCount_le (m : ℕ) (hm : 1 ≤ m) :
    (smaReassembleCircuit m hm).totalCount ≤ 2 ^ (m + 1) := by
  rw [ArithCircuit.totalCount_def, smaReassembleCircuit_mulCount, add_zero]
  exact smaReassembleCircuit_addCount_le m hm

/-- Evaluation of `smaReassembleCircuit` implements the exact overlap-add formula of Lemma 5.1. -/
theorem smaReassembleCircuit_eval (m : ℕ) (hm : 1 ≤ m)
    (v : Fin (2 ^ (m - smaL m + 2)) × Fin (2 ^ smaL m) → ZMod 2) (t : Fin (2 ^ (m + 1))) :
    let s := 2 ^ (smaL m - 1)
    let q := t.val / s
    let r := t.val % s
    have hq : q < 2 ^ (m - smaL m + 2) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (two_pow_sma_split_double hm).symm)
    have hr : r < 2 ^ smaL m :=
      lt_of_lt_of_le (Nat.mod_lt t.val (Nat.two_pow_pos (smaL m - 1)))
        (Nat.pow_le_pow_right two_pos (Nat.sub_le (smaL m) 1))
    (smaReassembleCircuit m hm).eval v t =
      v (⟨q, hq⟩, ⟨r, hr⟩) +
        if 0 < q then
          v (⟨q - 1, lt_of_le_of_lt (Nat.sub_le q 1) hq⟩,
            ⟨s + r, by
              have h1 : r < s := Nat.mod_lt t.val (Nat.two_pow_pos (smaL m - 1))
              have h2L : 2 ^ smaL m = s + s := by
                dsimp only [s]
                conv_lhs => rw [← Nat.sub_add_cancel (smaL_pos hm), pow_succ, mul_two]
              omega⟩)
        else 0 := by
  dsimp only
  simp only [smaReassembleCircuit, ArithCircuit.eval_concatFinVec]
  split_ifs with hq0
  · simp
  · have hq_eq : t.val / 2 ^ (smaL m - 1) = 0 := Nat.eq_zero_of_not_pos hq0
    simp only [ArithCircuit.eval_var, add_zero]
    congr 1
    exact Prod.ext (Fin.ext hq_eq.symm) rfl

/-- Constructive bit-level circuit for $\mathrm{SMA}(f, g, m)$ ($m \ge 1$) parameterized by a
Cantor basis $\beta$ of $\mathrm{GF}(2^{2^L})$ and a bit-level multiplication gadget `mulGadget`
for $\mathrm{GF}(2^{2^L})$ in the power basis `hβ.powerBasis`. -/
noncomputable def smaBitCircuitWith {m : ℕ} (hm : 1 ≤ m)
    {β : Fin (2 ^ smaL m) → GF2Pow (smaL m)} (hβ : IsCantorBasis (smaL m) β)
    (mulGadget : ArithCircuit (ZMod 2) (Fin (2 ^ smaL m) ⊕ Fin (2 ^ smaL m))
      (Fin (2 ^ smaL m))) :
    ArithCircuit (ZMod 2) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ (m + 1))) :=
  ArithCircuit.compose
    (ArithCircuit.compose (smaEncodeCircuit m hm)
      (lowerToBitCircuit hβ.powerBasis mulGadget
        (mulCircuit (smaL m) β (m - smaL m + 1))))
    (smaReassembleCircuit m hm)

/-- Definitional unfolding of `smaBitCircuitWith`. -/
theorem smaBitCircuitWith_def {m : ℕ} (hm : 1 ≤ m)
    {β : Fin (2 ^ smaL m) → GF2Pow (smaL m)} (hβ : IsCantorBasis (smaL m) β)
    (mulGadget : ArithCircuit (ZMod 2) (Fin (2 ^ smaL m) ⊕ Fin (2 ^ smaL m))
      (Fin (2 ^ smaL m))) :
    smaBitCircuitWith hm hβ mulGadget =
      ArithCircuit.compose
        (ArithCircuit.compose (smaEncodeCircuit m hm)
          (lowerToBitCircuit hβ.powerBasis mulGadget
            (mulCircuit (smaL m) β (m - smaL m + 1))))
        (smaReassembleCircuit m hm) := by
  rw [smaBitCircuitWith]

/-- Coefficient-wise correctness of `smaBitCircuitWith`: whenever `mulGadget` implements
multiplication in `hβ.powerBasis`, `smaBitCircuitWith` computes every coefficient of
`polyOfVec f * polyOfVec g`. -/
theorem smaBitCircuitWith_eval {m : ℕ} (hm : 1 ≤ m)
    {β : Fin (2 ^ smaL m) → GF2Pow (smaL m)} (hβ : IsCantorBasis (smaL m) β)
    (mulGadget : ArithCircuit (ZMod 2) (Fin (2 ^ smaL m) ⊕ Fin (2 ^ smaL m))
      (Fin (2 ^ smaL m)))
    (hmul : ∀ (x y : Fin (2 ^ smaL m) → ZMod 2) (j : Fin (2 ^ smaL m)),
      mulGadget.eval (Sum.elim x y) j =
        hβ.powerBasis.repr
          ((∑ i, x i • hβ.powerBasis i) * (∑ i, y i • hβ.powerBasis i)) j)
    (f g : Fin (2 ^ m) → ZMod 2) (k : Fin (2 ^ (m + 1))) :
    (smaBitCircuitWith hm hβ mulGadget).eval (Sum.elim f g) k =
      (polyOfVec f * polyOfVec g).coeff k.val := by
  let F_c : Fin (2 ^ (m - smaL m + 1)) → Polynomial (ZMod 2) := fun i ↦
    ∑ j : Fin (2 ^ (smaL m - 1)),
      Polynomial.C ((polyOfVec f).coeff (2 ^ (smaL m - 1) * i.val + j.val)) *
        Polynomial.X ^ j.val
  let G_c : Fin (2 ^ (m - smaL m + 1)) → Polynomial (ZMod 2) := fun i ↦
    ∑ j : Fin (2 ^ (smaL m - 1)),
      Polynomial.C ((polyOfVec g).coeff (2 ^ (smaL m - 1) * i.val + j.val)) *
        Polynomial.X ^ j.val
  let A : Fin (2 ^ (m - smaL m + 1)) → GF2Pow (smaL m) := fun i ↦
    Polynomial.aeval (cantorTop β) (F_c i)
  let B : Fin (2 ^ (m - smaL m + 1)) → GF2Pow (smaL m) := fun i ↦
    Polynomial.aeval (cantorTop β) (G_c i)
  have henc : (smaEncodeCircuit m hm).eval (Sum.elim f g) =
      fun p ↦ hβ.powerBasis.repr (Sum.elim A B p.1) p.2 := by
    funext p
    exact smaEncodeCircuit_eval hm hβ f g p
  have hlow : (lowerToBitCircuit hβ.powerBasis mulGadget
        (mulCircuit (smaL m) β (m - smaL m + 1))).eval
          ((smaEncodeCircuit m hm).eval (Sum.elim f g)) =
      fun p : Fin (2 ^ (m - smaL m + 2)) × Fin (2 ^ smaL m) ↦
        hβ.powerBasis.repr ((polyOfVec A * polyOfVec B).coeff p.1.val) p.2 := by
    funext p
    rw [henc, lowerToBitCircuit_eval hβ.powerBasis mulGadget hmul,
      mulCircuit_eval hβ (sma_mul_cond hm) A B p.1]
  rw [smaBitCircuitWith_def, ArithCircuit.eval_compose, ArithCircuit.eval_compose, hlow,
    smaReassembleCircuit_eval m hm]
  exact (special_mul_mechanism_coeff (smaL_pos hm) (smaL_sub_one_le hm) hβ
    (degree_polyOfVec_lt f) (degree_polyOfVec_lt g) k).symm

/-- Polynomial correctness of `smaBitCircuitWith`. -/
theorem smaBitCircuitWith_eval_poly {m : ℕ} (hm : 1 ≤ m)
    {β : Fin (2 ^ smaL m) → GF2Pow (smaL m)} (hβ : IsCantorBasis (smaL m) β)
    (mulGadget : ArithCircuit (ZMod 2) (Fin (2 ^ smaL m) ⊕ Fin (2 ^ smaL m))
      (Fin (2 ^ smaL m)))
    (hmul : ∀ (x y : Fin (2 ^ smaL m) → ZMod 2) (j : Fin (2 ^ smaL m)),
      mulGadget.eval (Sum.elim x y) j =
        hβ.powerBasis.repr
          ((∑ i, x i • hβ.powerBasis i) * (∑ i, y i • hβ.powerBasis i)) j)
    (f g : Fin (2 ^ m) → ZMod 2) :
    polyOfVec ((smaBitCircuitWith hm hβ mulGadget).eval (Sum.elim f g)) =
      polyOfVec f * polyOfVec g := by
  have hfun : (smaBitCircuitWith hm hβ mulGadget).eval (Sum.elim f g) =
      fun k : Fin (2 ^ (m + 1)) ↦ (polyOfVec f * polyOfVec g).coeff k.val :=
    funext (smaBitCircuitWith_eval hm hβ mulGadget hmul f g)
  rw [hfun]
  refine polyOfVec_coeff_eq_self _ fun n hn ↦ coeff_polyOfVec_mul_ge f g ?_
  rwa [pow_succ, mul_comm] at hn

/-! ### 4. Lemma 5.2: Multiplication and Addition Cost of `SMA` -/

/-- Lemma 5.2 (multiplications in $\mathrm{GF}(2^{2^L})$): for $m \ge 1$ and
$L = \mathrm{smaL}\, m$, the $\mathrm{GF}(2^{2^L})$ multiplication subcircuit uses at most
$2^{m - L + 1}(3m + 9)$ multiplications. -/
theorem sma_gf2Pow_mulCount_le {m : ℕ} (hm : 1 ≤ m)
    (β : Fin (2 ^ smaL m) → GF2Pow (smaL m)) :
    (mulCircuit (smaL m) β (m - smaL m + 1)).mulCount ≤
      2 ^ (m - smaL m + 1) * (3 * m + 9) := by
  have hL : 1 ≤ smaL m := smaL_pos hm
  have hle : smaL m ≤ m := smaL_le hm
  calc
    (mulCircuit (smaL m) β (m - smaL m + 1)).mulCount
      ≤ 2 ^ (m - smaL m + 1) * (3 * (m - smaL m + 1) + 5) :=
        mulCircuit_mulCount_le (smaL m) β (m - smaL m + 1)
    _ ≤ 2 ^ (m - smaL m + 1) * (3 * m + 9) :=
        Nat.mul_le_mul_left _ (by omega)

/-- Lemma 5.2 (additions in $\mathrm{GF}(2^{2^L})$): for $m \ge 1$ and $L = \mathrm{smaL}\, m$,
the $\mathrm{GF}(2^{2^L})$ additions plus $2^{m - L + 2}$ reassembly additions are bounded by
$2^{m - L + 2} (3m + 7) (1 + \log_2 (m + 2))$. -/
theorem sma_gf2Pow_addCount_le {m : ℕ} (hm : 1 ≤ m)
    (β : Fin (2 ^ smaL m) → GF2Pow (smaL m)) :
    ((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ) + (2 ^ (m - smaL m + 2) : ℝ) ≤
      (2 ^ (m - smaL m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) := by
  have hL : 1 ≤ smaL m := smaL_pos hm
  have hle : smaL m ≤ m := smaL_le hm
  have hma := mulCircuit_addCount_le (smaL m) β (m - smaL m + 1)
  have hk_pos : (0 : ℝ) < ((m - smaL m + 2 : ℕ) : ℝ) := by positivity
  have hk_le : ((m - smaL m + 2 : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
    have : m - smaL m + 2 ≤ m + 2 := by omega
    exact_mod_cast this
  have hlog_le : Real.logb 2 ((m - smaL m + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hk_pos hk_le
  have hlog_k_nonneg : (0 : ℝ) ≤ Real.logb 2 ((m - smaL m + 2 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 ≤ m - smaL m + 2))
  have hlog_nonneg : (0 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have h3k : 3 * ((m - smaL m + 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) + 6 := by
    have : 3 * (m - smaL m + 2) ≤ 3 * m + 6 := by omega
    exact_mod_cast this
  have h2pow_nonneg : (0 : ℝ) ≤ (2 ^ (m - smaL m + 2) : ℝ) := by positivity
  have hma' : ((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ) ≤
      (2 ^ (m - smaL m + 2) : ℝ) * (3 * (m : ℝ) + 6) * (1 + Real.logb 2 ((m : ℝ) + 2)) := by
    calc
      ((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ)
        ≤ 3 * (2 ^ (m - smaL m + 2) : ℝ) * ((m - smaL m + 2 : ℕ) : ℝ) *
            (1 + Real.logb 2 ((m - smaL m + 2 : ℕ) : ℝ)) := by
          have h11 : ((m - smaL m : ℕ) : ℝ) + 1 + 1 = ((m - smaL m : ℕ) : ℝ) + 2 := by ring
          have hma2 : ((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ) ≤
              3 * (2 ^ (m - smaL m + 2) : ℝ) * (((m - smaL m : ℕ) : ℝ) + 2) *
                (1 + Real.logb 2 (((m - smaL m : ℕ) : ℝ) + 2)) := by
            simpa [Nat.cast_add, Nat.cast_one, h11] using hma
          simpa [Nat.cast_add] using hma2
      _ = (2 ^ (m - smaL m + 2) : ℝ) * (3 * ((m - smaL m + 2 : ℕ) : ℝ)) *
            (1 + Real.logb 2 ((m - smaL m + 2 : ℕ) : ℝ)) := by ring
      _ ≤ (2 ^ (m - smaL m + 2) : ℝ) * (3 * (m : ℝ) + 6) *
            (1 + Real.logb 2 ((m : ℝ) + 2)) := by
          refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left h3k h2pow_nonneg
  have hre : (2 ^ (m - smaL m + 2) : ℝ) ≤
      (2 ^ (m - smaL m + 2) : ℝ) * 1 * (1 + Real.logb 2 ((m : ℝ) + 2)) := by
    nlinarith
  linarith

/-- Lowered bit-gate count of `smaBitCircuitWith` in terms of `mulGadget.totalCount`
(Lemma 5.2 lowered to bit operations). -/
theorem smaBitCircuitWith_totalCount_le {m : ℕ} (hm : 1 ≤ m)
    {β : Fin (2 ^ smaL m) → GF2Pow (smaL m)} (hβ : IsCantorBasis (smaL m) β)
    (mulGadget : ArithCircuit (ZMod 2) (Fin (2 ^ smaL m) ⊕ Fin (2 ^ smaL m))
      (Fin (2 ^ smaL m))) :
    ((smaBitCircuitWith hm hβ mulGadget).totalCount : ℝ) ≤
      (2 ^ (m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) +
        (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (mulGadget.totalCount : ℝ) := by
  have hle : smaL m ≤ m := smaL_le hm
  have hpow_m2 : 2 ^ (m - smaL m + 2) * 2 ^ smaL m = 2 ^ (m + 2) := by
    rw [← pow_add]; congr 1; omega
  have hreasm : (smaReassembleCircuit m hm).totalCount ≤ 2 ^ (m - smaL m + 2) * 2 ^ smaL m := by
    calc
      (smaReassembleCircuit m hm).totalCount ≤ 2 ^ (m + 1) :=
        smaReassembleCircuit_totalCount_le m hm
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (Nat.le_succ (m + 1))
      _ = 2 ^ (m - smaL m + 2) * 2 ^ smaL m := hpow_m2.symm
  have htot_nat : (smaBitCircuitWith hm hβ mulGadget).totalCount ≤
      ((mulCircuit (smaL m) β (m - smaL m + 1)).addCount + 2 ^ (m - smaL m + 2)) * 2 ^ smaL m +
        (mulCircuit (smaL m) β (m - smaL m + 1)).mulCount * mulGadget.totalCount := by
    rw [smaBitCircuitWith_def, ArithCircuit.totalCount_compose, ArithCircuit.totalCount_compose,
      smaEncodeCircuit_totalCount, zero_add, lowerToBitCircuit_totalCount, Nat.add_mul]
    omega
  have htot_real : ((smaBitCircuitWith hm hβ mulGadget).totalCount : ℝ) ≤
      (((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ) + (2 ^ (m - smaL m + 2) : ℝ)) *
          (2 ^ smaL m : ℝ) +
        ((mulCircuit (smaL m) β (m - smaL m + 1)).mulCount : ℝ) * (mulGadget.totalCount : ℝ) := by
    exact_mod_cast htot_nat
  have hadd := sma_gf2Pow_addCount_le hm β
  have hmul : ((mulCircuit (smaL m) β (m - smaL m + 1)).mulCount : ℝ) ≤
      (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) := by
    exact_mod_cast sma_gf2Pow_mulCount_le hm β
  have hpow_real : (2 ^ (m - smaL m + 2) : ℝ) * (2 ^ smaL m : ℝ) = (2 ^ (m + 2) : ℝ) := by
    exact_mod_cast hpow_m2
  have h1 : (((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ) +
        (2 ^ (m - smaL m + 2) : ℝ)) * (2 ^ smaL m : ℝ) ≤
      (2 ^ (m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) := by
    calc
      (((mulCircuit (smaL m) β (m - smaL m + 1)).addCount : ℝ) + (2 ^ (m - smaL m + 2) : ℝ)) *
          (2 ^ smaL m : ℝ)
        ≤ ((2 ^ (m - smaL m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2))) *
            (2 ^ smaL m : ℝ) :=
          mul_le_mul_of_nonneg_right hadd (by positivity)
      _ = ((2 ^ (m - smaL m + 2) : ℝ) * (2 ^ smaL m : ℝ)) * (3 * m + 7) *
            (1 + Real.logb 2 (m + 2)) := by ring
      _ = (2 ^ (m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) := by rw [hpow_real]
  have h2 : ((mulCircuit (smaL m) β (m - smaL m + 1)).mulCount : ℝ) * (mulGadget.totalCount : ℝ) ≤
      (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (mulGadget.totalCount : ℝ) :=
    mul_le_mul_of_nonneg_right hmul (by positivity)
  linarith

/-! ### 5. Lemma 5.3: Coarse Cost in Bit Operations -/

/-- A fixed Cantor basis of $\mathrm{GF}(2^{2^L})$ chosen via `exists_cantorBasis`. -/
noncomputable def chosenCantorBasis (L : ℕ) : Fin (2 ^ L) → GF2Pow L :=
  Classical.choose (exists_cantorBasis L)

/-- `chosenCantorBasis L` is a Cantor basis of $\mathrm{GF}(2^{2^L})$. -/
theorem chosenCantorBasis_isCantorBasis (L : ℕ) : IsCantorBasis L (chosenCantorBasis L) :=
  Classical.choose_spec (exists_cantorBasis L)

/-- Constructive bit-level circuit for $\mathrm{SMA}(f, g, m)$ instantiated with schoolbook
modular multiplication in $\mathrm{GF}(2^{2^L})$ (Lemma 5.3). -/
noncomputable def coarseSMACircuit :
    (m : ℕ) → ArithCircuit (ZMod 2) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ (m + 1)))
  | 0 => smaBase0Circuit
  | n + 1 =>
    let L := smaL (n + 1)
    let β := chosenCantorBasis L
    let hβ := chosenCantorBasis_isCantorBasis L
    let μ := minpoly (ZMod 2) (cantorTop β)
    let mulGadget :=
      schoolbookModMulGadget μ hβ.natDegree_minpoly_cantorTop (monic_minpoly_cantorTop β)
    smaBitCircuitWith (Nat.succ_pos n) hβ mulGadget

/-- Polynomial correctness of `coarseSMACircuit`: computes the exact product
`polyOfVec f * polyOfVec g` over $\mathbb{F}_2[X]$ for every $m \in \mathbb{N}$. -/
theorem coarseSMACircuit_eval_poly (m : ℕ) (f g : Fin (2 ^ m) → ZMod 2) :
    polyOfVec ((coarseSMACircuit m).eval (Sum.elim f g)) = polyOfVec f * polyOfVec g := by
  cases m with
  | zero => exact smaBase0Circuit_eval_poly f g
  | succ n =>
    dsimp only [coarseSMACircuit]
    let β := chosenCantorBasis (smaL (n + 1))
    let hβ := chosenCantorBasis_isCantorBasis (smaL (n + 1))
    let μ := minpoly (ZMod 2) (cantorTop β)
    refine smaBitCircuitWith_eval_poly (Nat.succ_pos n) hβ _ ?_ f g
    intro x y j
    exact mulGadget_of_modMulGadget hβ.powerBasis (cantorTop β) hβ.powerBasis_apply μ
      hβ.natDegree_minpoly_cantorTop (monic_minpoly_cantorTop β)
      (minpoly.aeval (ZMod 2) (cantorTop β)) _
      (schoolbookModMulGadget_eval μ hβ.natDegree_minpoly_cantorTop (monic_minpoly_cantorTop β))
      x y j

/-- Coefficient-wise correctness of `coarseSMACircuit`. -/
theorem coarseSMACircuit_eval (m : ℕ) (f g : Fin (2 ^ m) → ZMod 2) (k : Fin (2 ^ (m + 1))) :
    (coarseSMACircuit m).eval (Sum.elim f g) k = (polyOfVec f * polyOfVec g).coeff k.val := by
  rw [← coarseSMACircuit_eval_poly m f g, coeff_polyOfVec, dite_eq_left k.isLt]

/-- Lemma 5.3 (coarse cost in bit operations): for every $m \in \mathbb{N}$, `coarseSMACircuit m`
uses at most $2^{m + 2} (3m + 9) (4m + 3 + \log_2 (m + 2))$ total bit operations. -/
theorem coarseSMACircuit_totalCount_le (m : ℕ) :
    ((coarseSMACircuit m).totalCount : ℝ) ≤
      (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (4 * m + 3 + Real.logb 2 (m + 2)) := by
  cases m with
  | zero =>
    change (smaBase0Circuit.totalCount : ℝ) ≤
      (2 ^ (0 + 2) : ℝ) * (3 * (0 : ℕ) + 9) * (4 * (0 : ℕ) + 3 + Real.logb 2 ((0 : ℕ) + 2))
    rw [smaBase0Circuit_totalCount]
    push_cast
    norm_num
  | succ n =>
    let m := n + 1
    have hm : 1 ≤ m := Nat.succ_pos n
    have hle : smaL m ≤ m := smaL_le hm
    let β := chosenCantorBasis (smaL m)
    let hβ := chosenCantorBasis_isCantorBasis (smaL m)
    let μ := minpoly (ZMod 2) (cantorTop β)
    let mulGadget :=
      schoolbookModMulGadget μ hβ.natDegree_minpoly_cantorTop (monic_minpoly_cantorTop β)
    have hbase : ((coarseSMACircuit m).totalCount : ℝ) ≤
        (2 ^ (m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) +
          (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (mulGadget.totalCount : ℝ) :=
      smaBitCircuitWith_totalCount_le hm hβ mulGadget
    have hgad_nat : mulGadget.totalCount ≤ 4 * (2 ^ smaL m) ^ 2 := by
      have h3 : mulGadget.totalCount ≤ 3 * (2 ^ smaL m) ^ 2 :=
        schoolbookModMulGadget_totalCount_le μ hβ.natDegree_minpoly_cantorTop
          (monic_minpoly_cantorTop β)
      omega
    have hgad : (mulGadget.totalCount : ℝ) ≤ 4 * ((2 ^ smaL m : ℝ) ^ 2) := by
      exact_mod_cast hgad_nat
    have hpow_m1 : 2 ^ (m - smaL m + 1) * 2 ^ smaL m = 2 ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_m1_real : (2 ^ (m - smaL m + 1) : ℝ) * (2 ^ smaL m : ℝ) = (2 ^ (m + 1) : ℝ) := by
      exact_mod_cast hpow_m1
    have h2L_le : (2 ^ smaL m : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      exact_mod_cast two_pow_smaL_le m
    have hlog_nonneg : (0 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)
    have hterm1 : (2 ^ (m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) ≤
        (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (1 + Real.logb 2 (m + 2)) := by
      have hnonneg1 : (0 : ℝ) ≤ (2 ^ (m + 2) : ℝ) := by positivity
      have hnonneg2 : (0 : ℝ) ≤ 1 + Real.logb 2 ((m : ℝ) + 2) := by linarith
      nlinarith
    have hterm2 : (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (mulGadget.totalCount : ℝ) ≤
        (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (4 * m + 2) := by
      calc
        (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (mulGadget.totalCount : ℝ)
          ≤ (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (4 * (2 ^ smaL m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hgad (by positivity)
        _ = (2 * ((2 ^ (m - smaL m + 1) : ℝ) * (2 ^ smaL m : ℝ))) * (3 * m + 9) *
              (2 * (2 ^ smaL m : ℝ)) := by ring
        _ = (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (2 * (2 ^ smaL m : ℝ)) := by
            rw [hpow_m1_real]; ring
        _ ≤ (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (4 * m + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      ((coarseSMACircuit m).totalCount : ℝ)
        ≤ (2 ^ (m + 2) : ℝ) * (3 * m + 7) * (1 + Real.logb 2 (m + 2)) +
            (2 ^ (m - smaL m + 1) : ℝ) * (3 * m + 9) * (mulGadget.totalCount : ℝ) := hbase
      _ ≤ (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (1 + Real.logb 2 (m + 2)) +
            (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (4 * m + 2) := add_le_add hterm1 hterm2
      _ = (2 ^ (m + 2) : ℝ) * (3 * m + 9) * (4 * m + 3 + Real.logb 2 (m + 2)) := by ring

end Papers.arxiv_2505_03101

end
