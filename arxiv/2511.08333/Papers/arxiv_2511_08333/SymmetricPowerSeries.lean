module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_08333.Defs
public import Papers.arxiv_2511_08333.SymmetricPolyMod

import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Papers.arxiv_2511_08333.Basic
import Papers.arxiv_2511_08333.GraphWalks
import Papers.arxiv_2511_08333.PowerSums

/-!
# Generating-Series Congruence Modulo $4$ for Symmetric $\{\pm 1\}$-Matrices

Mod-$2$ walk-sum divisor congruence via Harary–Schwenk Burnside, mod-$4$ squaring of truncated
geometric factors, substitution $X \mapsto X^2$, and the Greaves–Yatsyna power-series identity
`E^2 ≡ C_poly * W_poly (mod 4)` up to degree $r$ (`\label{thm:symUB}`, `paper.tex:90-102`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».walkSum_div_two_modEq`: congruence modulo $2$ relating
  `walkSum A k / 2` to $\sum_{j \mid k} b_{2j}$.
- `Papers.«arxiv-2511.08333».geomFactor_sq_modEq_four`: mod-$4$ squaring identity for
  `geomFactor m d r`.
- `Papers.«arxiv-2511.08333».prod_one_add_two_mul_b_eq_W_poly`: mod-$4$ identification of the
  auxiliary product $\prod_{k=1}^r (1 + 2 b_{2k} \sum_{j=1}^r X^{jk})$ with the walk-sum
  generating polynomial $W_{\mathrm{poly}}$.
- `Papers.«arxiv-2511.08333».E_sq_coeff_eq_C_poly_mul_W_poly`: congruence
  $(E^2).\mathrm{coeff}\ k \equiv (C_{\mathrm{poly}} W_{\mathrm{poly}}).\mathrm{coeff}\ k \pmod 4$
  for all $k \le r$.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 1 (`paper.tex:90-102`, `\label{thm:symUB}`): mod-$4$ generating-series identity for
    the odd-order Greaves–Yatsyna upper bound.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Walk-sum divisor parity from Harary–Schwenk Burnside -/

/-- Congruence modulo $2$ expressing `walkSum A k / 2` as $\sum_{j \mid k} b_{2j}$ for $1 \le k
\le r$. -/
theorem walkSum_div_two_modEq {n r : ℕ} (G : SimpleGraph (Fin n)) :
    let A := G.toDigraph.adjMatrix ℤ
    let cA : ℕ → ℤ := fun k ↦ polyTopCoeff A.charpoly k
    let b : ℕ → ℤ := (bPair cA (2 * r) (2 * r)).1
    ∀ k ∈ Icc 1 r, walkSum A k / 2 ≡ ∑ j ∈ k.divisors, b (2 * j) [ZMOD 2] := by
  intro A cA b k hk
  rw [mem_Icc] at hk
  rcases eq_or_lt_of_le hk.1 with rfl | hk2
  · have htr1 : intPolyPowerSum A.charpoly 1 = 0 := by
      classical
      rw [intPolyPowerSum_charpoly_eq_trace_pow, pow_one]
      change ∑ i : Fin n, A i i = 0
      refine sum_eq_zero fun i _ ↦ ?_
      dsimp [A]
      rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (G.loopless.irrefl i))]
    have hb1 : b 1 = 0 := by
      have h1 := intPolyPowerSum_eq_sum_divisors_b G (r := r) 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
      change intPolyPowerSum A.charpoly 1 = ∑ m ∈ (1 : ℕ).divisors, (m : ℤ) * b m at h1
      simpa [htr1] using h1.symm
    have hw1 : walkSum A 1 = (A ^ 2).trace := by
      classical
      rw [walkSum_eq_sum, Matrix.trace, sq]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun v _ ↦ ?_
      dsimp [A]
      rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
      by_cases huv : G.Adj u v
      · simp [huv, G.adj_symm huv]
      · simp [huv, show ¬ G.Adj v u from fun h ↦ huv (G.adj_symm h)]
    have h2 := intPolyPowerSum_eq_sum_divisors_b G (r := r) 2 (mem_Icc.mpr ⟨by omega, by omega⟩)
    change intPolyPowerSum A.charpoly 2 = ∑ m ∈ (2 : ℕ).divisors, (m : ℤ) * b m at h2
    rw [intPolyPowerSum_charpoly_eq_trace_pow, ← hw1,
      show (2 : ℕ).divisors = {1, 2} by decide, sum_pair (by decide), hb1] at h2
    simp only [Nat.cast_one, mul_zero, zero_add, Nat.cast_ofNat] at h2
    rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
    simp
  · have hburn := burnside_trace_congruence G (by omega : 3 ≤ 2 * k)
    have hnotodd : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotodd, Nat.mul_div_cancel_left _ (by norm_num)]
      at hburn
    have hsum_d :
        ∑ d ∈ (2 * k).divisors,
            (Nat.totient (2 * k / d) : ℤ) * (A ^ d).trace =
          2 * (k : ℤ) * ∑ m ∈ (2 * k).divisors, b m := by
      have hterm : ∀ d ∈ (2 * k).divisors,
          (Nat.totient (2 * k / d) : ℤ) * (A ^ d).trace =
            (Nat.totient (2 * k / d) : ℤ) * ∑ m ∈ d.divisors, (m : ℤ) * b m := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
        have hd2r : d ≤ 2 * r := (Nat.le_of_dvd (by omega) hd.1).trans (by omega)
        congr 1
        rw [← intPolyPowerSum_charpoly_eq_trace_pow]
        exact intPolyPowerSum_eq_sum_divisors_b G (r := r) d (mem_Icc.mpr ⟨hd1, hd2r⟩)
      rw [sum_congr rfl hterm, sum_divisors_totient_mul_sum_divisors (2 * k) (by omega) b]
      push_cast; rfl
    rw [hsum_d] at hburn
    rcases two_dvd_walkSum_adjMatrix G (by omega : 1 ≤ k) with ⟨q, hq⟩
    have hq' : walkSum A k / 2 = q := by
      change walkSum A k = 2 * q at hq
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hq']
    have hdvd_burn :
        2 * (2 * (k : ℤ)) ∣ 2 * (k : ℤ) * ((∑ m ∈ (2 * k).divisors, b m) + q) := by
      have h1 := Int.ModEq.dvd hburn.symm
      change 2 * ((2 * k : ℕ) : ℤ) ∣ 2 * (k : ℤ) * ∑ m ∈ (2 * k).divisors, b m -
        -(k : ℤ) * walkSum A k at h1
      change walkSum A k = 2 * q at hq
      rw [hq] at h1
      have heq1 : 2 * (k : ℤ) * ∑ m ∈ (2 * k).divisors, b m - -(k : ℤ) * (2 * q) =
          2 * (k : ℤ) * ((∑ m ∈ (2 * k).divisors, b m) + q) := by ring
      have heq2 : 2 * ((2 * k : ℕ) : ℤ) = 2 * (2 * (k : ℤ)) := by push_cast; ring
      rwa [heq1, heq2] at h1
    have hdvd2 : (2 : ℤ) ∣ (∑ m ∈ (2 * k).divisors, b m) + q := by
      rw [show 2 * (2 * (k : ℤ)) = (2 * (k : ℤ)) * 2 by ring] at hdvd_burn
      exact (mul_dvd_mul_iff_left (by positivity : (2 * (k : ℤ)) ≠ 0)).mp hdvd_burn
    have hmod_all : q ≡ ∑ m ∈ (2 * k).divisors, b m [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      rcases hdvd2 with ⟨t, ht⟩
      refine ⟨∑ m ∈ (2 * k).divisors, b m - t, ?_⟩
      linarith
    have hsplit : ∑ m ∈ (2 * k).divisors, b m ≡ ∑ j ∈ k.divisors, b (2 * j) [ZMOD 2] := by
      rw [← sum_filter_add_sum_filter_not (2 * k).divisors Even]
      have hodd_sum : ∑ m ∈ (2 * k).divisors.filter (fun m ↦ ¬ Even m), b m ≡ 0 [ZMOD 2] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum fun m hm ↦ ?_
        rw [mem_filter, Nat.mem_divisors] at hm
        have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.1.1 (by omega)
        have hm2r : m ≤ 2 * r := (Nat.le_of_dvd (by omega) hm.1.1).trans (by omega)
        exact even_iff_two_dvd.mp
          (even_b_of_odd G m (mem_Icc.mpr ⟨hm1, hm2r⟩) (Nat.not_even_iff_odd.mp hm.2))
      have heven_sum :
          ∑ m ∈ (2 * k).divisors.filter Even, b m = ∑ j ∈ k.divisors, b (2 * j) := by
        refine sum_bij (fun m _ ↦ m / 2)
          (fun m hm ↦ by
            rw [mem_filter, Nat.mem_divisors] at hm
            rcases hm.2 with ⟨j, hj⟩
            exact Nat.mem_divisors.mpr ⟨by
              have : 2 * (m / 2) ∣ 2 * k := by
                rw [show 2 * (m / 2) = m by omega]; exact hm.1.1
              exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp this, by omega⟩)
          (fun m₁ hm₁ m₂ hm₂ heq ↦ by
            rw [mem_filter] at hm₁ hm₂
            rcases hm₁.2 with ⟨j₁, hj₁⟩
            rcases hm₂.2 with ⟨j₂, hj₂⟩
            omega)
          (fun j hj ↦ by
            rw [Nat.mem_divisors] at hj
            exact ⟨2 * j, mem_filter.mpr ⟨Nat.mem_divisors.mpr
              ⟨Nat.mul_dvd_mul_left 2 hj.1, by omega⟩, even_two_mul j⟩, by omega⟩)
          (fun m hm ↦ by
            rw [mem_filter] at hm
            rcases hm.2 with ⟨j, hj⟩
            rw [show 2 * (m / 2) = m by omega])
      rw [heven_sum]
      exact (Int.ModEq.add_left (∑ j ∈ k.divisors, b (2 * j)) hodd_sum).trans (by simp)
    exact hmod_all.trans hsplit

/-! ### Mod-$4$ squaring of geometric factors and $W_{\mathrm{poly}}$ identification -/

private lemma one_sub_mul_geom_sum_Icc (m r : ℕ) :
    (1 - X ^ (2 * m) : ℤ[X]) * ∑ j ∈ Icc 1 r, X ^ (j * m) =
      X ^ m + X ^ (2 * m) - X ^ ((r + 1) * m) - X ^ ((r + 2) * m) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) by
          ext j; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), mul_add, ih, sub_mul, one_mul, ← pow_add,
        show 2 * m + (r + 1) * m = (r + 3) * m by ring,
        show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega]
      ring

private lemma two_mul_natAbs_zmod4 (d : ℤ) :
    ((2 * d : ℤ) : ZMod 4) = ((2 * (d.natAbs : ℤ) : ℤ) : ZMod 4) := by
  by_cases hd : 0 ≤ d
  · rw [Int.natAbs_of_nonneg hd]
  · rw [Int.ofNat_natAbs_of_nonpos (by omega), ZMod.intCast_eq_intCast_iff]
    exact Int.modEq_iff_dvd.mpr ⟨-d, by ring⟩

private lemma one_add_two_mul_mul_zmod4 (A B : (ZMod 4)[X]) :
    (1 + C (2 : ZMod 4) * A) * (1 + C (2 : ZMod 4) * B) = 1 + C (2 : ZMod 4) * (A + B) := by
  calc
    (1 + C (2 : ZMod 4) * A) * (1 + C (2 : ZMod 4) * B)
        = 1 + C (2 : ZMod 4) * (A + B) + C ((2 : ZMod 4) * 2) * (A * B) := by
          rw [map_mul]; ring
    _ = 1 + C (2 : ZMod 4) * (A + B) := by
          rw [show (2 : ZMod 4) * 2 = 0 by decide, map_zero, zero_mul, add_zero]

private lemma one_add_two_mul_sq_zmod4 (A : (ZMod 4)[X]) :
    (1 + C (2 : ZMod 4) * A) ^ 2 = 1 := by
  rw [sq, one_add_two_mul_mul_zmod4, ← two_mul,
    show C (2 : ZMod 4) * (2 * A) = C ((2 : ZMod 4) * 2) * A by rw [map_mul, map_ofNat]; ring,
    show (2 : ZMod 4) * 2 = 0 by decide, map_zero, zero_mul, add_zero]

private lemma one_add_two_mul_pow_zmod4 (A : (ZMod 4)[X]) (a : ℕ) :
    (1 + C (2 : ZMod 4) * A) ^ a = 1 + C ((2 * (a : ℤ) : ℤ) : ZMod 4) * A := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ, ih, show ((2 * (a : ℤ) : ℤ) : ZMod 4) = (2 : ZMod 4) * (a : ZMod 4) by
          push_cast; ring,
        show C ((2 : ZMod 4) * (a : ZMod 4)) * A = C (2 : ZMod 4) * (C (a : ZMod 4) * A) by
          rw [map_mul, mul_assoc],
        one_add_two_mul_mul_zmod4,
        show ((2 * ((a + 1 : ℕ) : ℤ) : ℤ) : ZMod 4) = (2 : ZMod 4) * ((a : ZMod 4) + 1) by
          push_cast; ring]
      simp only [map_mul, map_add, map_one]
      ring

private lemma prod_one_add_two_mul_zmod4 {ι : Type*} (s : Finset ι) (f : ι → (ZMod 4)[X]) :
    ∏ i ∈ s, (1 + C (2 : ZMod 4) * f i) = 1 + C (2 : ZMod 4) * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [prod_insert ha, ih, sum_insert ha, one_add_two_mul_mul_zmod4]

/-- Mod-$4$ squaring identity for `geomFactor m d r` up to degree `r`. -/
theorem geomFactor_sq_modEq_four {m r : ℕ} (hm : 1 ≤ m) (d : ℤ) :
    PolyModEq r ((geomFactor m d r).map (Int.castRingHom (ZMod 4)) ^ 2)
      ((geomFactor (2 * m) d r * (1 + C (2 * d) * ∑ j ∈ Icc 1 r, X ^ (j * m))).map
        (Int.castRingHom (ZMod 4))) := by
  let f4 : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  let L : ℤ[X] := ∑ j ∈ Icc 1 r, X ^ (j * m)
  let L4 : (ZMod 4)[X] := L.map f4
  have h1 : PolyModEq r (((1 - X ^ m : ℤ[X]).map f4) ^ 2)
      (((1 - X ^ (2 * m) : ℤ[X]) * (1 + C 2 * L)).map f4) := by
    have hZ : (1 - X ^ (2 * m) : ℤ[X]) * (1 + C 2 * L) =
        (1 + C 2 * X ^ m + X ^ (2 * m)) - C 2 * X ^ ((r + 1) * m) -
          C 2 * X ^ ((r + 2) * m) := by
      have hmul : (1 - X ^ (2 * m) : ℤ[X]) * (1 + C 2 * L) =
          1 - X ^ (2 * m) + C 2 * ((1 - X ^ (2 * m)) * L) := by ring
      rw [hmul, one_sub_mul_geom_sum_Icc m r, show 2 * m = m * 2 by ring, map_ofNat]
      ring
    have h4eq : ((1 - X ^ m : ℤ[X]).map f4) ^ 2 =
        (1 + C 2 * X ^ m + X ^ (2 * m) : ℤ[X]).map f4 := by
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_C]
      have h2 : (f4 2 : ZMod 4) = -(f4 2 : ZMod 4) := by decide
      rw [show f4 2 = (2 : ZMod 4) by simp [f4]] at h2 ⊢
      calc
        ((1 - X ^ m : (ZMod 4)[X]) ^ 2) = 1 - C (2 : ZMod 4) * X ^ m + X ^ (2 * m) := by
          rw [show 2 * m = m + m by omega, pow_add, map_ofNat]; ring
        _ = 1 + C (2 : ZMod 4) * X ^ m + X ^ (2 * m) := by
          rw [sub_eq_add_neg, show -(C (2 : ZMod 4) * X ^ m) = C (-(2 : ZMod 4)) * X ^ m by
            rw [map_neg, neg_mul], show -(2 : ZMod 4) = 2 by decide]
    have hz1 : PolyModEq r ((C 2 * X ^ ((r + 1) * m) : ℤ[X]).map f4) 0 := by
      rw [polyModEq_iff]
      intro k hk
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
      rw [ite_eq_right_iff.mpr (by intro heq; nlinarith), mul_zero]
    have hz2 : PolyModEq r ((C 2 * X ^ ((r + 2) * m) : ℤ[X]).map f4) 0 := by
      rw [polyModEq_iff]
      intro k hk
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
      rw [ite_eq_right_iff.mpr (by intro heq; nlinarith), mul_zero]
    have hsub := polyModEq_sub
      (polyModEq_sub (polyModEq_refl r (((1 - X ^ m : ℤ[X]).map f4) ^ 2)) hz1) hz2
    rw [h4eq, ← Polynomial.map_sub, ← Polynomial.map_sub, ← hZ, sub_zero, sub_zero,
      ← h4eq] at hsub
    exact polyModEq_symm hsub
  have hL_eq : (1 + C (2 * d) * L).map f4 =
      1 + C ((2 * (d.natAbs : ℤ) : ℤ) : ZMod 4) * L4 := by
    rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C]
    rw [show f4 (2 * d) = ((2 * d : ℤ) : ZMod 4) from rfl, two_mul_natAbs_zmod4]
  have hL1 : (1 + C 2 * L).map f4 = 1 + C (2 : ZMod 4) * L4 := by
    rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      show f4 2 = (2 : ZMod 4) by simp [f4]]
  rw [geomFactor_def, geomFactor_def]
  split_ifs with hd
  · have hpow := polyModEq_pow h1 d.natAbs
    rw [Polynomial.map_mul, hL1, mul_pow, one_add_two_mul_pow_zmod4, ← pow_mul, mul_comm 2 d.natAbs,
      pow_mul, ← hL_eq] at hpow
    change PolyModEq r _ (Polynomial.map f4 (_ * _))
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
    exact hpow
  · let H : ℤ[X] := ∑ j ∈ range (r + 1), X ^ (j * m)
    let H₂ : ℤ[X] := ∑ j ∈ range (r + 1), X ^ (j * (2 * m))
    have hH : PolyModEq r (((1 - X ^ m : ℤ[X]) * H).map f4) 1 := by
      have h' := polyModEq_one_sub_mul_geom_sum (s := 1) (m := m) (K := r) hm
      have hH_eq : H = ∑ j ∈ range (r + 1), (C (1 : ℤ) * X ^ m) ^ j := by
        refine sum_congr rfl fun j _ ↦ by rw [map_one, one_mul, ← pow_mul, mul_comm j m]
      rw [← hH_eq, map_one, one_mul] at h'
      simpa using polyModEq_map f4 h'
    have hH2 : PolyModEq r (((1 - X ^ (2 * m) : ℤ[X]) * H₂).map f4) 1 := by
      have h' := polyModEq_one_sub_mul_geom_sum (s := 1) (m := 2 * m) (K := r) (by omega)
      have hH_eq : H₂ = ∑ j ∈ range (r + 1), (C (1 : ℤ) * X ^ (2 * m)) ^ j := by
        refine sum_congr rfl fun j _ ↦ by rw [map_one, one_mul, ← pow_mul, mul_comm j (2 * m)]
      rw [← hH_eq, map_one, one_mul] at h'
      simpa using polyModEq_map f4 h'
    have hm1 : PolyModEq r (H.map f4 ^ 2) ((H₂ * (1 + C 2 * L)).map f4) := by
      let mult : (ZMod 4)[X] := H.map f4 ^ 2 * H₂.map f4 * (1 + C (2 : ZMod 4) * L4)
      have hmul := polyModEq_mul (polyModEq_refl r mult) h1
      have hLHS : PolyModEq r (mult * ((1 - X ^ m : ℤ[X]).map f4) ^ 2)
          ((H₂ * (1 + C 2 * L)).map f4) := by
        have hsq : mult * ((1 - X ^ m : ℤ[X]).map f4) ^ 2 =
            (((1 - X ^ m : ℤ[X]) * H).map f4) ^ 2 * ((H₂ * (1 + C 2 * L)).map f4) := by
          simp only [mult, Polynomial.map_mul, hL1]; ring
        rw [hsq]
        have h := polyModEq_mul (polyModEq_pow hH 2)
          (polyModEq_refl r ((H₂ * (1 + C 2 * L)).map f4))
        simpa using h
      have hRHS : PolyModEq r (mult * ((1 - X ^ (2 * m) : ℤ[X]) * (1 + C 2 * L)).map f4)
          (H.map f4 ^ 2) := by
        have hsq : mult * ((1 - X ^ (2 * m) : ℤ[X]) * (1 + C 2 * L)).map f4 =
            (((1 - X ^ (2 * m) : ℤ[X]) * H₂).map f4) * ((1 + C (2 : ZMod 4) * L4) ^ 2) *
              (H.map f4 ^ 2) := by
          simp only [mult, Polynomial.map_mul, hL1]; ring
        rw [hsq, one_add_two_mul_sq_zmod4, mul_one]
        have h := polyModEq_mul hH2 (polyModEq_refl r (H.map f4 ^ 2))
        simpa using h
      exact polyModEq_trans (polyModEq_symm hRHS) (polyModEq_trans (polyModEq_symm hmul) hLHS)
    have hpow := polyModEq_pow hm1 d.natAbs
    dsimp only [H, H₂] at hpow
    rw [Polynomial.map_mul, hL1, mul_pow, one_add_two_mul_pow_zmod4, ← pow_mul, mul_comm 2 d.natAbs,
      pow_mul, ← hL_eq] at hpow
    change PolyModEq r _ (Polynomial.map f4 (_ * _))
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
    exact hpow

/-- Mod-$4$ identification of the auxiliary product $\prod_{k=1}^r (1 + 2 b_{2k} \sum_{j=1}^r
X^{jk})$ with the walk-sum generating polynomial $W_{\mathrm{poly}}$. -/
theorem prod_one_add_two_mul_b_eq_W_poly {n r : ℕ} (G : SimpleGraph (Fin n)) :
    let A := G.toDigraph.adjMatrix ℤ
    let cA : ℕ → ℤ := fun k ↦ polyTopCoeff A.charpoly k
    let b : ℕ → ℤ := (bPair cA (2 * r) (2 * r)).1
    let W_poly : ℤ[X] := 1 + ∑ j ∈ Icc 1 r, C (walkSum A j) * X ^ j
    PolyModEq r
      (∏ k ∈ Icc 1 r, (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k)).map
        (Int.castRingHom (ZMod 4)))
      (W_poly.map (Int.castRingHom (ZMod 4))) := by
  intro A cA b W_poly
  let f4 : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  have hprod :
      (∏ k ∈ Icc 1 r, (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k)).map f4) =
        1 + C (2 : ZMod 4) *
          ∑ k ∈ Icc 1 r, C (f4 (b (2 * k))) * ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X]) := by
    have heq :
        (∏ k ∈ Icc 1 r, (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k)).map f4) =
          ∏ k ∈ Icc 1 r, (1 + C (2 : ZMod 4) *
            (C (f4 (b (2 * k))) * ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X]))) := by
      refine prod_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, map_mul, mul_assoc]
      rw [show f4 2 = (2 : ZMod 4) by simp [f4]]
    rw [heq, prod_one_add_two_mul_zmod4]
  rw [hprod, polyModEq_iff]
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · change (1 + C (2 : ZMod 4) * ∑ k ∈ Icc 1 r, _).coeff 0 = (W_poly.map f4).coeff 0
    have h0L :
        (∑ k ∈ Icc 1 r, C (f4 (b (2 * k))) *
          ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X])).coeff 0 = 0 := by
      change (Polynomial.lcoeff (ZMod 4) 0) _ = 0
      rw [map_sum]
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_Icc] at hk
      change (C (f4 (b (2 * k))) * ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X])).coeff 0 = 0
      rw [Polynomial.coeff_C_mul]
      change f4 (b (2 * k)) * (Polynomial.lcoeff (ZMod 4) 0) _ = 0
      rw [map_sum, sum_eq_zero (fun j hj ↦ by
        rw [mem_Icc] at hj; simp [show (0 : ℕ) ≠ j * k by nlinarith]), mul_zero]
    have h0R : (∑ j ∈ Icc 1 r, (C (walkSum A j) * X ^ j).map f4).coeff 0 = 0 := by
      change (Polynomial.lcoeff (ZMod 4) 0) _ = 0
      rw [map_sum]
      refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_Icc] at hj
      simp [show (0 : ℕ) ≠ j by omega]
    simp only [W_poly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, h0L, mul_zero, add_zero]
    rw [h0R, add_zero]
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hL :
        (1 + C (2 : ZMod 4) * ∑ k ∈ Icc 1 r, C (f4 (b (2 * k))) *
            ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X])).coeff s =
          (2 : ZMod 4) * ∑ k ∈ s.divisors, f4 (b (2 * k)) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
        Polynomial.coeff_C_mul]
      congr 1
      change (Polynomial.lcoeff (ZMod 4) s) _ = _
      rw [map_sum]
      have hterm : ∀ k ∈ Icc 1 r,
          (Polynomial.lcoeff (ZMod 4) s)
            (C (f4 (b (2 * k))) * ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X])) =
            if k ∣ s then f4 (b (2 * k)) else 0 := by
        intro k hk
        rw [mem_Icc] at hk
        change (C (f4 (b (2 * k))) * ∑ j ∈ Icc 1 r, (X ^ (j * k) : (ZMod 4)[X])).coeff s = _
        rw [Polynomial.coeff_C_mul]
        change f4 (b (2 * k)) * (Polynomial.lcoeff (ZMod 4) s) _ = _
        rw [map_sum]
        by_cases hkd : k ∣ s
        · rcases hkd with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by nlinarith
          have hqr : q ≤ r := by nlinarith
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q, hq⟩ h), sum_eq_single q]
          · simp [hq, mul_comm q k]
          · intro j _ hne
            simp [show s ≠ j * k by intro heq; apply hne; nlinarith]
          · intro hnot
            exact absurd (mem_Icc.mpr ⟨hq1, hqr⟩) hnot
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkd),
            sum_eq_zero (fun j _ ↦ by
              simp [show s ≠ j * k by intro heq; exact hkd ⟨j, heq.trans (mul_comm j k)⟩]),
            mul_zero]
      rw [sum_congr rfl hterm, ← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hkd⟩; exact ⟨hkd, by omega⟩
      · rintro ⟨hkd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hkd hs1, (Nat.le_of_dvd hs1 hkd).trans hs⟩, hkd⟩
    have hR : (W_poly.map f4).coeff s = f4 (walkSum A s) := by
      dsimp [W_poly]
      rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.coeff_add,
        Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add]
      change (Polynomial.lcoeff (ZMod 4) s) (∑ j ∈ Icc 1 r, (C (walkSum A j) * X ^ j).map f4) = _
      rw [map_sum, sum_eq_single s]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact absurd (mem_Icc.mpr ⟨hs1, hs⟩) hnot
    rw [hL, hR]
    have hmod := walkSum_div_two_modEq G (r := r) s (mem_Icc.mpr ⟨hs1, hs⟩)
    rcases two_dvd_walkSum_adjMatrix G hs1 with ⟨q, hq⟩
    change walkSum A s = 2 * q at hq
    have hq_eq : walkSum A s / 2 = q := by rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hq_eq] at hmod
    rcases Int.ModEq.dvd hmod.symm with ⟨t, ht⟩
    have hZ : walkSum A s = 2 * ∑ k ∈ s.divisors, b (2 * k) + 4 * t := by
      have : q - ∑ k ∈ s.divisors, b (2 * k) = 2 * t := by exact ht
      linarith
    have h4 : f4 (4 * t) = 0 := by
      change ((4 * t : ℤ) : ZMod 4) = 0
      rw [Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
    rw [hZ, map_add, h4, add_zero, map_mul, show f4 2 = 2 from rfl, map_sum]

/-! ### Substitution $X \mapsto X^2$ and the $E^2 \equiv CW \pmod 4$ law -/

/-- Even-degree coefficient of $p(X^2)$. -/
theorem coeff_comp_X_sq_two_mul {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * k) = p.coeff k := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, Polynomial.sum_comp]
  change (Polynomial.lcoeff R (2 * k))
    (∑ i ∈ range (p.natDegree + 1), (C (p.coeff i) * X ^ i).comp (X ^ 2)) = p.coeff k
  rw [map_sum]
  have hterm : ∀ i : ℕ, (Polynomial.lcoeff R (2 * k)) ((C (p.coeff i) * X ^ i).comp (X ^ 2)) =
      if i = k then p.coeff i else 0 := fun i ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases h : i = k
    · subst h; simp [mul_comm 2 i]
    · rw [ite_eq_right_iff.mpr (by intro heq; omega), ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  rw [sum_congr rfl fun i _ ↦ hterm i]
  by_cases hk : k ≤ p.natDegree
  · rw [sum_eq_single k (fun i _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [sum_eq_zero (fun i hi ↦ by
        rw [mem_range] at hi; exact ite_eq_right_iff.mpr (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)]

/-- Vanishing of odd-degree coefficients of $p(X^2)$. -/
theorem coeff_comp_X_sq_two_mul_add_one {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * k + 1) = 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, Polynomial.sum_comp]
  change (Polynomial.lcoeff R (2 * k + 1))
    (∑ i ∈ range (p.natDegree + 1), (C (p.coeff i) * X ^ i).comp (X ^ 2)) = 0
  rw [map_sum, sum_eq_zero]
  intro i _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← pow_mul, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
    ite_eq_right_iff.mpr (by omega)]

/-- Preservation of `PolyModEq` under substitution $X \mapsto X^2$. -/
theorem polyModEq_comp_X_sq {R : Type*} [CommSemiring R] {r : ℕ} {p q : R[X]}
    (h : PolyModEq r p q) :
    PolyModEq (2 * r) (p.comp (X ^ 2)) (q.comp (X ^ 2)) := by
  rw [polyModEq_iff]
  intro j hj
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [coeff_comp_X_sq_two_mul, coeff_comp_X_sq_two_mul, polyModEq_iff.mp h k (by omega)]
  · rw [coeff_comp_X_sq_two_mul_add_one, coeff_comp_X_sq_two_mul_add_one]

/-- Key mod-$4$ generating-series identity: the $k$-th coefficient ($k \le r$) of $E(x)^2$ is
congruent modulo $4$ to the $k$-th coefficient of $C_{\mathrm{poly}}(x) W_{\mathrm{poly}}(x)$,
where $E(x) = \sum_{j=0}^r c_{2j} x^j$, $C_{\mathrm{poly}}(x) = \sum_{j=0}^{2r} c_j x^j$, and
$W_{\mathrm{poly}}(x) = 1 + \sum_{j=1}^r w_j x^j$. -/
theorem E_sq_coeff_eq_C_poly_mul_W_poly {n r : ℕ} (G : SimpleGraph (Fin n)) :
    let A := G.toDigraph.adjMatrix ℤ
    let cA : ℕ → ℤ := fun k ↦ polyTopCoeff A.charpoly k
    let w : ℕ → ℤ := walkSum A
    let E : ℤ[X] := ∑ j ∈ range (r + 1), C (cA (2 * j)) * X ^ j
    let C_poly : ℤ[X] := ∑ j ∈ range (2 * r + 1), C (cA j) * X ^ j
    let W_poly : ℤ[X] := 1 + ∑ j ∈ Icc 1 r, C (w j) * X ^ j
    ∀ k ≤ r, (((E * E).coeff k : ℤ) : ZMod 4) = (((C_poly * W_poly).coeff k : ℤ) : ZMod 4) := by
  intro A cA w E C_poly W_poly k hk
  let K := 2 * r
  let f4 : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  let b : ℕ → ℤ := (bPair cA K K).1
  let P : ℤ[X] := ∏ m ∈ Icc 1 K, geomFactor m (b m) K
  have hc0 : cA 0 = 1 := polyTopCoeff_monic_zero (Matrix.charpoly_monic A)
  have hPC : PolyModEq K P C_poly := by
    rw [polyModEq_iff]
    intro j hj
    have hP_eq : P = (bPair cA K K).2 := by
      rcases bPair_snd_eq_prod cA K K with h | hgt
      · exact h.symm
      · omega
    rw [hP_eq, bPair_snd_coeff_eq cA hc0 K le_rfl j hj]
    symm
    dsimp [C_poly]
    change (Polynomial.lcoeff ℤ j) (∑ i ∈ range (K + 1), C (cA i) * X ^ i) = cA j
    rw [map_sum, sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  have hE_coeff : ∀ j, (E.comp (X ^ 2)).coeff j =
      if Even j then (if j ≤ K then cA j else 0) else 0 := by
    intro j
    rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul a) h), coeff_comp_X_sq_two_mul]
      dsimp [E]
      change (Polynomial.lcoeff ℤ a) (∑ i ∈ range (r + 1), C (cA (2 * i)) * X ^ i) = _
      rw [map_sum]
      by_cases ha : a ≤ r
      · rw [ite_eq_left_iff.mpr (by omega), sum_eq_single a]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right_iff.mpr (by omega), sum_eq_zero]
        intro i hi; rw [mem_range] at hi; simp [show a ≠ i by omega]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨a, rfl⟩)),
        coeff_comp_X_sq_two_mul_add_one]
  have hC_coeff : ∀ j, C_poly.coeff j = if j ≤ K then cA j else 0 := by
    intro j
    dsimp [C_poly]
    change (Polynomial.lcoeff ℤ j) (∑ i ∈ range (K + 1), C (cA i) * X ^ i) = _
    rw [map_sum]
    by_cases hj : j ≤ K
    · rw [ite_eq_left_iff.mpr (by omega), sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr (by omega), sum_eq_zero]
      intro i hi; rw [mem_range] at hi; simp [show j ≠ i by omega]
  have hC_sq_eq_E : (C_poly.map f4) ^ 2 = ((E.comp (X ^ 2)).map f4) ^ 2 := by
    have hdvd_sub : ∀ j, (2 : ℤ) ∣ (C_poly - E.comp (X ^ 2)).coeff j := by
      intro j
      rw [Polynomial.coeff_sub, hC_coeff j, hE_coeff j]
      by_cases hj : j ≤ K
      · rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
        · simp [hj, even_two_mul a]
        · rw [ite_eq_left_iff.mpr (by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨a, rfl⟩)), sub_zero]
          exact even_polyTopCoeff_charpoly_adjMatrix_of_odd G ⟨a, rfl⟩
      · simp [hj]
    have hdvd_add : ∀ j, (2 : ℤ) ∣ (C_poly + E.comp (X ^ 2)).coeff j := by
      intro j
      have : (C_poly + E.comp (X ^ 2)).coeff j =
          (C_poly - E.comp (X ^ 2)).coeff j + 2 * (E.comp (X ^ 2)).coeff j := by
        rw [Polynomial.coeff_add, Polynomial.coeff_sub]; ring
      rw [this]
      exact dvd_add (hdvd_sub j) (dvd_mul_right _ _)
    have hdvd_sq : ∀ j, (4 : ℤ) ∣ (C_poly ^ 2 - (E.comp (X ^ 2)) ^ 2).coeff j := by
      intro j
      rw [sq, sq, show C_poly * C_poly - E.comp (X ^ 2) * E.comp (X ^ 2) =
        (C_poly - E.comp (X ^ 2)) * (C_poly + E.comp (X ^ 2)) by ring, Polynomial.coeff_mul]
      refine Finset.dvd_sum fun x _ ↦ ?_
      rcases hdvd_sub x.1 with ⟨a, ha⟩
      rcases hdvd_add x.2 with ⟨b', hb⟩
      exact ⟨a * b', by rw [ha, hb]; ring⟩
    ext j
    have hj : f4 ((C_poly ^ 2 - (E.comp (X ^ 2)) ^ 2).coeff j) = 0 := by
      rcases hdvd_sq j with ⟨q, hq⟩
      change ((_ : ℤ) : ZMod 4) = 0
      rw [hq, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
    rw [Polynomial.coeff_sub, map_sub] at hj
    rw [← Polynomial.map_pow, ← Polynomial.map_pow, Polynomial.coeff_map, Polynomial.coeff_map]
    exact sub_eq_zero.mp hj
  have hC_sq_P : PolyModEq K (C_poly.map f4 ^ 2) (P.map f4 ^ 2) :=
    polyModEq_pow (polyModEq_map f4 (polyModEq_symm hPC)) 2
  have hP_split : (P.map f4 ^ 2) =
      (∏ m ∈ (Icc 1 K).filter (fun m ↦ ¬ Even m), (geomFactor m (b m) K).map f4 ^ 2) *
      (∏ m ∈ (Icc 1 K).filter Even, (geomFactor m (b m) K).map f4 ^ 2) := by
    dsimp [P]
    rw [Polynomial.map_prod, ← Finset.prod_filter_mul_prod_filter_not (Icc 1 K) Even, mul_pow,
      prod_pow, prod_pow, mul_comm]
  have hodd_fac : ∀ m ∈ (Icc 1 K).filter (fun m ↦ ¬ Even m),
      PolyModEq K ((geomFactor m (b m) K).map f4 ^ 2)
        (((geomFactor m (b m) r).comp (X ^ 2)).map f4) := by
    intro m hm
    rw [mem_filter, mem_Icc] at hm
    have hmodd : Odd m := Nat.not_even_iff_odd.mp hm.2
    rcases even_b_of_odd G (r := r) m (mem_Icc.mpr hm.1) hmodd with ⟨q, hq⟩
    have hq_eq : b m = 2 * q := by change b m = q + q at hq; omega
    rw [hq_eq, geomFactor_def, geomFactor_def]
    have hfour : ((1 - X ^ m : (ZMod 4)[X]) ^ 4) = (1 - X ^ (2 * m) : (ZMod 4)[X]) ^ 2 := by
      have h4 : (4 : ZMod 4) = 0 := by decide
      have h6 : (6 : ZMod 4) = -(2 : ZMod 4) := by decide
      calc
        (1 - X ^ m : (ZMod 4)[X]) ^ 4
            = 1 - C (4 : ZMod 4) * X ^ m + C (6 : ZMod 4) * X ^ (2 * m) -
                C (4 : ZMod 4) * X ^ (3 * m) + X ^ (4 * m) := by
              rw [show 2 * m = m + m by omega, show 3 * m = m + m + m by omega,
                show 4 * m = m + m + m + m by omega, pow_add, pow_add, pow_add]
              simp only [map_ofNat]; ring
        _ = 1 - C (2 : ZMod 4) * X ^ (2 * m) + X ^ (4 * m) := by
              rw [h4, h6, map_zero, map_neg, map_ofNat]; ring
        _ = (1 - X ^ (2 * m) : (ZMod 4)[X]) ^ 2 := by
              rw [show 4 * m = 2 * m + 2 * m by omega, pow_add, map_ofNat]; ring
    have hcomp_one_sub : ((1 - X ^ m : ℤ[X]).comp (X ^ 2)) = 1 - X ^ (2 * m) := by
      simp [Polynomial.sub_comp, Polynomial.pow_comp, ← pow_mul]
    split_ifs with h2q
    · have hqn : (2 * q).natAbs = 2 * q.natAbs := by omega
      rw [hqn, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
        Polynomial.map_X, ← pow_mul, show 2 * q.natAbs * 2 = 4 * q.natAbs by ring,
        pow_mul, hfour, ← pow_mul]
      have hrhs : (((1 - X ^ m : ℤ[X]) ^ (2 * q.natAbs)).comp (X ^ 2)).map f4 =
          (1 - X ^ (2 * m) : (ZMod 4)[X]) ^ (2 * q.natAbs) := by
        rw [Polynomial.pow_comp, hcomp_one_sub, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
      rw [hrhs]
      exact polyModEq_refl K _
    · have hqn : (2 * q).natAbs = 2 * q.natAbs := by omega
      let H_K : ℤ[X] := ∑ j ∈ range (K + 1), X ^ (j * m)
      let H_r : ℤ[X] := ∑ j ∈ range (r + 1), X ^ (j * m)
      have hH_K : PolyModEq K (((1 - X ^ m : ℤ[X]) * H_K).map f4) 1 := by
        have h' := polyModEq_one_sub_mul_geom_sum (s := 1) (m := m) (K := K) hm.1.1
        have hH_eq : H_K = ∑ j ∈ range (K + 1), (C (1 : ℤ) * X ^ m) ^ j := by
          refine sum_congr rfl fun j _ ↦ by rw [map_one, one_mul, ← pow_mul, mul_comm j m]
        rw [← hH_eq, map_one, one_mul] at h'
        simpa using polyModEq_map f4 h'
      have hH_r : PolyModEq K (((1 - X ^ (2 * m) : ℤ[X]) * H_r.comp (X ^ 2)).map f4) 1 := by
        have h' := polyModEq_one_sub_mul_geom_sum (s := 1) (m := m) (K := r) hm.1.1
        have hH_eq : H_r = ∑ j ∈ range (r + 1), (C (1 : ℤ) * X ^ m) ^ j := by
          refine sum_congr rfl fun j _ ↦ by rw [map_one, one_mul, ← pow_mul, mul_comm j m]
        rw [← hH_eq, map_one, one_mul] at h'
        have hcomp := polyModEq_comp_X_sq (polyModEq_map f4 h')
        have hX2 : (X ^ 2 : (ZMod 4)[X]) = (X ^ 2 : ℤ[X]).map f4 := by simp
        rw [Polynomial.map_mul, Polynomial.mul_comp, Polynomial.map_one, Polynomial.one_comp,
          hX2, ← Polynomial.map_comp, ← Polynomial.map_comp, hcomp_one_sub,
          ← Polynomial.map_mul] at hcomp
        exact hcomp
      have hbase : PolyModEq K ((H_K.map f4) ^ 4) ((H_r.comp (X ^ 2)).map f4 ^ 2) := by
        have h1 := polyModEq_mul (polyModEq_refl K (H_K.map f4 ^ 4)) (polyModEq_pow hH_r 2)
        have h2 := polyModEq_mul (polyModEq_pow hH_K 4)
          (polyModEq_refl K ((H_r.comp (X ^ 2)).map f4 ^ 2))
        have heq_mid :
            H_K.map f4 ^ 4 * (((1 - X ^ (2 * m) : ℤ[X]) * H_r.comp (X ^ 2)).map f4) ^ 2 =
              (((1 - X ^ m : ℤ[X]) * H_K).map f4) ^ 4 * ((H_r.comp (X ^ 2)).map f4) ^ 2 := by
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
            Polynomial.map_X, mul_pow]
          rw [← hfour]
          ring
        rw [one_pow, mul_one] at h1; rw [one_pow, one_mul] at h2
        rw [heq_mid] at h1
        exact polyModEq_trans (polyModEq_symm h1) h2
      have hpow := polyModEq_pow hbase q.natAbs
      dsimp only [H_K, H_r] at hpow
      rw [hqn, Polynomial.map_pow, ← pow_mul, show 2 * q.natAbs * 2 = 4 * q.natAbs by ring, pow_mul]
      rw [← pow_mul] at hpow
      simpa only [Polynomial.pow_comp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        ← pow_mul, mul_comm 2 q.natAbs] using hpow
  have heven_bij :
      (∏ m ∈ (Icc 1 K).filter Even, (geomFactor m (b m) K).map f4 ^ 2) =
        ∏ k ∈ Icc 1 r, (geomFactor (2 * k) (b (2 * k)) K).map f4 ^ 2 := by
    symm
    refine prod_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ by
        rw [mem_Icc] at hk
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by
        rw [mem_filter, mem_Icc] at hm
        rcases hm.2 with ⟨j, hj⟩
        exact ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have heven_fac : ∀ k ∈ Icc 1 r,
      PolyModEq K ((geomFactor (2 * k) (b (2 * k)) K).map f4 ^ 2)
        (((geomFactor (2 * k) (b (2 * k)) r *
            (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k))).comp (X ^ 2)).map f4) := by
    intro k hk
    rw [mem_Icc] at hk
    have hcomp_fac : PolyModEq K ((geomFactor (2 * k) (b (2 * k)) K).map f4)
        (((geomFactor k (b (2 * k)) r).comp (X ^ 2)).map f4) := by
      rw [geomFactor_def, geomFactor_def]
      split_ifs with hb
      · have heq : ((1 - X ^ (2 * k) : ℤ[X]) ^ (b (2 * k)).natAbs) =
            ((1 - X ^ k : ℤ[X]) ^ (b (2 * k)).natAbs).comp (X ^ 2) := by
          simp [Polynomial.pow_comp, Polynomial.sub_comp, ← pow_mul]
        rw [heq]; exact polyModEq_refl K _
      · have hsum_mod : PolyModEq K (∑ j ∈ range (K + 1), (X ^ (j * (2 * k)) : ℤ[X]))
            ((∑ j ∈ range (r + 1), (X ^ (j * k) : ℤ[X])).comp (X ^ 2)) := by
          have hsplit : range (K + 1) = range (r + 1) ∪ Icc (r + 1) K := by
            ext j; simp only [mem_range, mem_union, mem_Icc]; omega
          have hdisj : Disjoint (range (r + 1)) (Icc (r + 1) K) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            rw [mem_range] at hj1; rw [mem_Icc] at hj2; omega
          rw [hsplit, sum_union hdisj, Polynomial.sum_comp]
          have hcomp_sum :
              ∑ j ∈ range (r + 1), (X ^ (j * k) : ℤ[X]).comp (X ^ 2) =
                ∑ j ∈ range (r + 1), X ^ (j * (2 * k)) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
              show 2 * (j * k) = j * (2 * k) by ring]
          rw [hcomp_sum]
          have htail : PolyModEq K (∑ j ∈ Icc (r + 1) K, (X ^ (j * (2 * k)) : ℤ[X])) 0 := by
            rw [polyModEq_iff]
            intro s hs
            have hK : K = 2 * r := rfl
            rw [hK] at hs
            change (Polynomial.lcoeff ℤ s) _ = 0
            rw [map_sum, sum_eq_zero]
            intro j hj
            rw [mem_Icc] at hj
            simp [show s ≠ j * (2 * k) by intro heq; nlinarith]
          simpa using polyModEq_add
            (polyModEq_refl K (∑ j ∈ range (r + 1), (X ^ (j * (2 * k)) : ℤ[X]))) htail
        have hpow := polyModEq_pow hsum_mod (b (2 * k)).natAbs
        rw [← Polynomial.pow_comp] at hpow
        exact polyModEq_map f4 hpow
    have hsq := polyModEq_pow hcomp_fac 2
    have hcomp_sq := polyModEq_comp_X_sq (geomFactor_sq_modEq_four (r := r) hk.1 (b (2 * k)))
    have hlhs_eq :
        ((((geomFactor k (b (2 * k)) r).comp (X ^ 2)).map f4) ^ 2) =
          ((geomFactor k (b (2 * k)) r).map f4 ^ 2).comp (X ^ 2) := by
      simp [Polynomial.map_comp, Polynomial.pow_comp]
    have hrhs_eq :
        (((geomFactor (2 * k) (b (2 * k)) r *
            (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k))).map f4).comp (X ^ 2)) =
          (((geomFactor (2 * k) (b (2 * k)) r *
            (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k))).comp (X ^ 2)).map f4) := by
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [hlhs_eq] at hsq
    rw [hrhs_eq] at hcomp_sq
    exact polyModEq_trans hsq hcomp_sq
  have hP_sq_Q :
      PolyModEq K (P.map f4 ^ 2)
        ((((∏ m ∈ (Icc 1 K).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r) *
          (∏ k ∈ Icc 1 r, geomFactor (2 * k) (b (2 * k)) r) *
          (∏ k ∈ Icc 1 r,
            (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k)))).comp (X ^ 2)).map
          f4) := by
    rw [hP_split, heven_bij]
    have hprod1 := polyModEq_prod ((Icc 1 K).filter (fun m ↦ ¬ Even m)) hodd_fac
    have hprod2 := polyModEq_prod (Icc 1 r) heven_fac
    have hmul := polyModEq_mul hprod1 hprod2
    refine polyModEq_trans hmul ?_
    simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.mul_comp, Polynomial.prod_comp, ← prod_mul_distrib, mul_assoc]
    exact polyModEq_refl K _
  have hgeom_gt_one : ∀ m d K', r < m → PolyModEq r (geomFactor m d K') 1 := by
    intro m d K' hm
    rw [geomFactor_def]
    have hXm : PolyModEq r (X ^ m : ℤ[X]) 0 := polyModEq_X_pow_zero hm
    split_ifs with hd
    · simpa using polyModEq_pow (polyModEq_sub (polyModEq_refl r (1 : ℤ[X])) hXm) d.natAbs
    · have hsum : PolyModEq r (∑ j ∈ range (K' + 1), (X ^ (j * m) : ℤ[X])) 1 := by
        rw [show range (K' + 1) = insert 0 (Icc 1 K') by
            ext j; simp only [mem_range, mem_insert, mem_Icc]; omega,
          sum_insert (by simp), zero_mul, pow_zero]
        have htail : PolyModEq r (∑ j ∈ Icc 1 K', (X ^ (j * m) : ℤ[X])) 0 := by
          rw [polyModEq_iff]
          intro s hs
          change (Polynomial.lcoeff ℤ s) _ = 0
          rw [map_sum, sum_eq_zero]
          intro j hj; rw [mem_Icc] at hj
          simp [show s ≠ j * m by nlinarith]
        simpa using polyModEq_add (polyModEq_refl r (1 : ℤ[X])) htail
      simpa using polyModEq_pow hsum d.natAbs
  have hgeom_trunc : ∀ m d, 1 ≤ m → PolyModEq r (geomFactor m d r) (geomFactor m d K) := by
    intro m d hm
    rw [geomFactor_def, geomFactor_def]
    split_ifs with hd
    · exact polyModEq_refl r _
    · have hsplit : range (K + 1) = range (r + 1) ∪ Icc (r + 1) K := by
        ext j; simp only [mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (range (r + 1)) (Icc (r + 1) K) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [mem_range] at hj1; rw [mem_Icc] at hj2; omega
      have hsum : PolyModEq r (∑ j ∈ range (r + 1), (X ^ (j * m) : ℤ[X]))
          (∑ j ∈ range (K + 1), (X ^ (j * m) : ℤ[X])) := by
        rw [hsplit, sum_union hdisj]
        have htail : PolyModEq r (∑ j ∈ Icc (r + 1) K, (X ^ (j * m) : ℤ[X])) 0 := by
          rw [polyModEq_iff]
          intro s hs
          change (Polynomial.lcoeff ℤ s) _ = 0
          rw [map_sum, sum_eq_zero]
          intro j hj; rw [mem_Icc] at hj
          simp [show s ≠ j * m by nlinarith]
        simpa only [add_zero] using polyModEq_add
          (polyModEq_refl r (∑ j ∈ range (r + 1), (X ^ (j * m) : ℤ[X]))) (polyModEq_symm htail)
      exact polyModEq_pow hsum d.natAbs
  have hodd_prod : PolyModEq r
      (∏ m ∈ (Icc 1 K).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r)
      (∏ m ∈ (Icc 1 r).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r) := by
    have hsplit : (Icc 1 K).filter (fun m ↦ ¬ Even m) =
        (Icc 1 r).filter (fun m ↦ ¬ Even m) ∪ (Icc (r + 1) K).filter (fun m ↦ ¬ Even m) := by
      ext m
      by_cases hm_ev : Even m <;>
        simp only [mem_filter, mem_Icc, mem_union, hm_ev, not_true_eq_false,
          not_false_eq_true, and_true, and_false, or_self]
      omega
    have hdisj : Disjoint ((Icc 1 r).filter (fun m ↦ ¬ Even m))
        ((Icc (r + 1) K).filter (fun m ↦ ¬ Even m)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [mem_filter, mem_Icc] at hm1 hm2; omega
    rw [hsplit, prod_union hdisj]
    have htail : PolyModEq r
        (∏ m ∈ (Icc (r + 1) K).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r) 1 := by
      have h := polyModEq_prod ((Icc (r + 1) K).filter (fun m ↦ ¬ Even m)) fun m hm ↦ by
        simp only [mem_filter, mem_Icc] at hm
        exact hgeom_gt_one m (b m) r (by omega)
      rwa [Finset.prod_const_one] at h
    simpa only [mul_one] using polyModEq_mul
      (polyModEq_refl r (∏ m ∈ (Icc 1 r).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r)) htail
  have heven_prod : PolyModEq r
      (∏ k ∈ Icc 1 r, geomFactor (2 * k) (b (2 * k)) r)
      (∏ m ∈ (Icc 1 r).filter Even, geomFactor m (b m) r) := by
    have heq : (∏ m ∈ (Icc 1 r).filter Even, geomFactor m (b m) r) =
        ∏ k ∈ Icc 1 (r / 2), geomFactor (2 * k) (b (2 * k)) r := by
      symm
      refine prod_bij (fun k _ ↦ 2 * k)
        (fun k hk ↦ by rw [mem_Icc] at hk; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
          even_two_mul k⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          rw [mem_filter, mem_Icc] at hm
          rcases hm.2 with ⟨j, hj⟩
          exact ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hsplit : Icc 1 r = Icc 1 (r / 2) ∪ Icc (r / 2 + 1) r := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (r / 2)) (Icc (r / 2 + 1) r) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [mem_Icc] at hk1 hk2; omega
    rw [heq, hsplit, prod_union hdisj]
    have htail : PolyModEq r (∏ k ∈ Icc (r / 2 + 1) r, geomFactor (2 * k) (b (2 * k)) r) 1 := by
      have h := polyModEq_prod (Icc (r / 2 + 1) r) fun k hk ↦ by
        rw [mem_Icc] at hk; exact hgeom_gt_one (2 * k) (b (2 * k)) r (by omega)
      rwa [Finset.prod_const_one] at h
    simpa only [mul_one] using polyModEq_mul
      (polyModEq_refl r (∏ k ∈ Icc 1 (r / 2), geomFactor (2 * k) (b (2 * k)) r)) htail
  have hP_r : PolyModEq r (∏ m ∈ Icc 1 r, geomFactor m (b m) r) C_poly := by
    have h1 : PolyModEq r (∏ m ∈ Icc 1 r, geomFactor m (b m) r)
        (∏ m ∈ Icc 1 r, geomFactor m (b m) K) :=
      polyModEq_prod (Icc 1 r) fun m hm ↦ by rw [mem_Icc] at hm; exact hgeom_trunc m (b m) hm.1
    have hsplit : Icc 1 K = Icc 1 r ∪ Icc (r + 1) K := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) K) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; rw [mem_Icc] at hm1 hm2; omega
    have htail : PolyModEq r (∏ m ∈ Icc (r + 1) K, geomFactor m (b m) K) 1 := by
      have h := polyModEq_prod (Icc (r + 1) K) fun m hm ↦ by
        rw [mem_Icc] at hm; exact hgeom_gt_one m (b m) K (by omega)
      rwa [Finset.prod_const_one] at h
    have h2 : PolyModEq r (∏ m ∈ Icc 1 r, geomFactor m (b m) K) P := by
      dsimp [P]
      rw [hsplit, prod_union hdisj]
      simpa only [mul_one] using polyModEq_mul
        (polyModEq_refl r (∏ m ∈ Icc 1 r, geomFactor m (b m) K)) (polyModEq_symm htail)
    exact polyModEq_trans h1 (polyModEq_trans h2 (polyModEq_mono (by omega) hPC))
  have hQ_r : PolyModEq r
      (((∏ m ∈ (Icc 1 K).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r) *
        (∏ k ∈ Icc 1 r, geomFactor (2 * k) (b (2 * k)) r) *
        (∏ k ∈ Icc 1 r, (1 + C (2 * b (2 * k)) * ∑ j ∈ Icc 1 r, X ^ (j * k)))).map f4)
      ((C_poly * W_poly).map f4) := by
    have hfac1 : PolyModEq r
        ((∏ m ∈ (Icc 1 K).filter (fun m ↦ ¬ Even m), geomFactor m (b m) r) *
          (∏ k ∈ Icc 1 r, geomFactor (2 * k) (b (2 * k)) r)) C_poly := by
      refine polyModEq_trans (polyModEq_mul hodd_prod heven_prod) ?_
      rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
      exact hP_r
    have hmul :=
      polyModEq_mul (polyModEq_map f4 hfac1) (prod_one_add_two_mul_b_eq_W_poly G (r := r))
    conv_lhs => rw [Polynomial.map_mul, Polynomial.map_prod]
    conv_rhs => rw [Polynomial.map_mul]
    dsimp only [b, f4] at hmul ⊢
    exact hmul
  have hQ_comp : PolyModEq K ((E.comp (X ^ 2)).map f4 ^ 2)
      ((((C_poly * W_poly).comp (X ^ 2)).map f4)) := by
    have hcomp := polyModEq_comp_X_sq hQ_r
    have heq_LHS : (E.comp (X ^ 2)).map f4 ^ 2 = C_poly.map f4 ^ 2 := hC_sq_eq_E.symm
    rw [heq_LHS, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    refine polyModEq_trans hC_sq_P (polyModEq_trans hP_sq_Q ?_)
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    exact hcomp
  have hk2 := polyModEq_iff.mp hQ_comp (2 * k) (by omega)
  have hE_sq_comp : ((E.comp (X ^ 2)).map f4 ^ 2).coeff (2 * k) = ((E * E).coeff k : ZMod 4) := by
    rw [← Polynomial.map_pow, Polynomial.coeff_map, sq, ← Polynomial.mul_comp,
      coeff_comp_X_sq_two_mul]
    rfl
  have hCW_comp : (((C_poly * W_poly).comp (X ^ 2)).map f4).coeff (2 * k) =
      ((C_poly * W_poly).coeff k : ZMod 4) := by
    rw [Polynomial.coeff_map, coeff_comp_X_sq_two_mul]
    rfl
  rw [hE_sq_comp, hCW_comp] at hk2
  exact hk2

end Papers.arxiv_2511_08333
