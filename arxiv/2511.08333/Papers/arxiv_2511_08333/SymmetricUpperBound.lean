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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_08333.Defs

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2511_08333.Basic
import Papers.arxiv_2511_08333.CoefficientLink
import Papers.arxiv_2511_08333.GraphWalks
import Papers.arxiv_2511_08333.SymmetricPowerSeries

/-!
# Greaves–Yatsyna Upper Bound for Symmetric $\{\pm 1\}$-Matrices

Proof of the Greaves–Yatsyna upper bound on $|\mathcal{C}_e(\mathsf{S}_n)|$ and on the number of
congruence classes of $\det(xI - S) \bmod 2^e$ for $S \in \mathsf{S}_n$ (`\label{thm:symUB}`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order`,
  `Papers.«arxiv-2511.08333».two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_idx`: $2^k$
  divisibility of descending characteristic-polynomial coefficients of $J - 2A(\Gamma)$ when
  $|V(\Gamma)|$ is even or $k$ is even.
- `Papers.«arxiv-2511.08333».card_charpolyModSet_symm_le`,
  `Papers.«arxiv-2511.08333».card_charpoly_zmod_symm_le`: Greaves–Yatsyna upper bound
  $|\mathcal{C}_e(\mathsf{S}_n)| \le 2^{\binom{e-2}{2}}$ (for even $n$) and
  $\le 2^{\binom{e-2}{2}+1}$ (for odd $n$) for $e \ge 3$ (`\label{thm:symUB}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 1 (`paper.tex:90-102`, `\label{thm:symUB}`): `card_charpolyModSet_symm_le`,
    `card_charpoly_zmod_symm_le`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Parity and $2^k$ divisibility for symmetric $\{\pm 1\}$-matrices -/

/-- For a simple graph $G$ on an even number of vertices, $2^k$ divides
$\mathsf{c}_k(\mathrm{Char}_{J - 2A(G)})$ for every $k \ge 1$. -/
theorem two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order {n : ℕ} (hn : Even n)
    (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ^ k ∣ polyTopCoeff (pmOneMatrixOfGraph G).charpoly k := by
  rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph G hk]
  refine dvd_add ?_ ?_
  · rw [show (-2 : ℤ) = 2 * (-1 : ℤ) by norm_num, mul_pow, mul_assoc]
    exact dvd_mul_right _ _
  · have hsum : (2 : ℤ) ∣ ∑ i ∈ Icc 1 k,
        polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i) *
          walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) := by
      refine Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right ?_ _
      rcases eq_or_lt_of_le (mem_Icc.mp hi).1 with rfl | hi1
      · simp only [Nat.sub_self, walkSum_zero, Fintype.card_fin]
        exact even_iff_two_dvd.mp (by exact_mod_cast hn)
      · exact two_dvd_walkSum_adjMatrix G (by omega)
    rcases hsum with ⟨s, hs⟩
    have hpow : (2 : ℤ) ^ (k - 1) * 2 = (2 : ℤ) ^ k := by rw [← pow_succ]; congr 1; omega
    refine ⟨(-1 : ℤ) ^ k * s, ?_⟩
    rw [hs, show (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (2 * s) =
      ((2 : ℤ) ^ (k - 1) * 2) * ((-1 : ℤ) ^ k * s) by ring, hpow]

/-- For any simple graph $G$ and even index $k \ge 1$, $2^k$ divides
$\mathsf{c}_k(\mathrm{Char}_{J - 2A(G)})$. -/
theorem two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_idx {n : ℕ}
    (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 1 ≤ k) (hkeven : Even k) :
    (2 : ℤ) ^ k ∣ polyTopCoeff (pmOneMatrixOfGraph G).charpoly k := by
  rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph G hk]
  refine dvd_add ?_ ?_
  · rw [show (-2 : ℤ) = 2 * (-1 : ℤ) by norm_num, mul_pow, mul_assoc]
    exact dvd_mul_right _ _
  · have hsum : (2 : ℤ) ∣ ∑ i ∈ Icc 1 k,
        polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i) *
          walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rcases eq_or_lt_of_le (mem_Icc.mp hi).1 with rfl | hi1
      · refine dvd_mul_of_dvd_left (even_polyTopCoeff_charpoly_adjMatrix_of_odd G ?_) _
        rcases hkeven with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      · exact dvd_mul_of_dvd_right (two_dvd_walkSum_adjMatrix G (by omega)) _
    rcases hsum with ⟨s, hs⟩
    have hpow : (2 : ℤ) ^ (k - 1) * 2 = (2 : ℤ) ^ k := by rw [← pow_succ]; congr 1; omega
    refine ⟨(-1 : ℤ) ^ k * s, ?_⟩
    rw [hs, show (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (2 * s) =
      ((2 : ℤ) ^ (k - 1) * 2) * ((-1 : ℤ) ^ k * s) by ring, hpow]

/-! ### Even-order upper bound -/

private lemma two_pow_dvd_zmod_val {e k : ℕ} (hke : k ≤ e) {c : ℤ}
    (hdvd : (2 : ℤ) ^ k ∣ c) :
    2 ^ k ∣ ((c : ZMod (2 ^ e)).val) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have hmod : (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hmod' : (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD (2 : ℤ) ^ e] := by
    simpa using hmod
  have hdvd_diff : (2 : ℤ) ^ k ∣ (((c : ZMod (2 ^ e)).val : ℤ) - c) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hke) (Int.ModEq.dvd hmod'.symm)
  have hdvd_val : (2 : ℤ) ^ k ∣ ((c : ZMod (2 ^ e)).val : ℤ) := by
    have := dvd_add hdvd_diff hdvd
    simpa using this
  exact_mod_cast hdvd_val

private lemma zmod_val_div_lt {e k : ℕ} (hke : k ≤ e) (z : ZMod (2 ^ e)) :
    z.val / 2 ^ k < 2 ^ (e - k) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have hz : z.val < 2 ^ e := ZMod.val_lt z
  have hpow : 2 ^ k * 2 ^ (e - k) = 2 ^ e := by
    rw [← pow_add]; congr 1; omega
  exact Nat.div_lt_of_lt_mul (by rw [hpow]; exact hz)

private lemma zmod_eq_of_div_two_pow_eq {e k : ℕ} (hke : k ≤ e) {c₁ c₂ : ℤ}
    (h1 : (2 : ℤ) ^ k ∣ c₁) (h2 : (2 : ℤ) ^ k ∣ c₂)
    (hdiv : (c₁ : ZMod (2 ^ e)).val / 2 ^ k = (c₂ : ZMod (2 ^ e)).val / 2 ^ k) :
    (c₁ : ZMod (2 ^ e)) = (c₂ : ZMod (2 ^ e)) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have d1 := two_pow_dvd_zmod_val hke h1
  have d2 := two_pow_dvd_zmod_val hke h2
  apply ZMod.val_injective (2 ^ e)
  rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, hdiv]

private lemma prod_Icc_two_pow_even {e : ℕ} (he : 3 ≤ e) :
    (∏ i : Icc 3 (e - 1), 2 ^ (e - (i : ℕ))) = 2 ^ (e - 2).choose 2 := by
  rw [Finset.prod_coe_sort (Icc 3 (e - 1)) (fun i ↦ 2 ^ (e - i)), Finset.prod_pow_eq_pow_sum]
  congr 1
  have hbij : ∑ i ∈ Icc 3 (e - 1), (e - i) = ∑ j ∈ range (e - 2), j := by
    rw [show range (e - 2) = insert 0 (Icc 1 (e - 3)) by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp), zero_add]
    exact sum_bij (fun i _ ↦ e - i)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by
        rw [mem_Icc] at hj; exact ⟨e - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_range_id, Nat.choose_two_right]

private theorem card_charpolyModFinset_symm_even_le {e : ℕ} (he : 3 ≤ e) {n : ℕ} (hn : Even n) :
    (charpolyModFinset e (symmUnitDiagPmOneFinset n)).card ≤ 2 ^ (e - 2).choose 2 := by
  classical
  let T : Finset (Icc 3 (e - 1) → ℕ) :=
    Fintype.piFinset fun i : Icc 3 (e - 1) ↦ Finset.range (2 ^ (e - (i : ℕ)))
  let f : (Icc 2 e → ZMod (2 ^ e)) → (Icc 3 (e - 1) → ℕ) :=
    fun t i ↦ (t ⟨(i : ℕ), mem_Icc.mpr ⟨by have hi := (mem_Icc.mp i.2); omega,
      by have hi := (mem_Icc.mp i.2); omega⟩⟩).val / 2 ^ (i : ℕ)
  have hmap : ∀ t ∈ charpolyModFinset e (symmUnitDiagPmOneFinset n), f t ∈ T := by
    intro t _
    rw [Fintype.mem_piFinset]
    intro i
    have hi := mem_Icc.mp i.2
    exact mem_range.mpr (zmod_val_div_lt (by omega) _)
  have hinj : Set.InjOn f (charpolyModFinset e (symmUnitDiagPmOneFinset n) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rw [mem_coe, mem_charpolyModFinset] at ht₁ ht₂
    rcases ht₁ with ⟨M₁, hM₁, rfl⟩
    rcases ht₂ with ⟨M₂, hM₂, rfl⟩
    rw [mem_symmUnitDiagPmOneFinset] at hM₁ hM₂
    rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM₁ with ⟨G₁, rfl⟩
    rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM₂ with ⟨G₂, rfl⟩
    ext k
    have hk := mem_Icc.mp k.2
    rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply]
    rcases eq_or_lt_of_le hk.1 with hk2 | hk3
    · have hk2' : (k : ℕ) = 2 := hk2.symm
      simp only [hk2']
      rw [polyTopCoeff_charpoly_symm_two hM₁, polyTopCoeff_charpoly_symm_two hM₂]
    · rcases eq_or_lt_of_le hk.2 with hke | hklt
      · have hke' : (k : ℕ) = e := hke
        have hd1 :=
          two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order hn G₁ (by omega : 1 ≤ e)
        have hd2 :=
          two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order hn G₂ (by omega : 1 ≤ e)
        simp only [hke']
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2]
      · have hk_mem : (k : ℕ) ∈ Icc 3 (e - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hfk := congrFun hfeq ⟨(k : ℕ), hk_mem⟩
        dsimp [f] at hfk
        rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at hfk
        have hd1 :=
          two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order hn G₁ (by omega : 1 ≤ (k : ℕ))
        have hd2 :=
          two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order hn G₂ (by omega : 1 ≤ (k : ℕ))
        exact zmod_eq_of_div_two_pow_eq hk.2 hd1 hd2 hfk
  have hle := Finset.card_le_card_of_injOn f hmap hinj
  have hcardT : T.card = 2 ^ (e - 2).choose 2 := by
    dsimp [T]
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ ↦ Finset.card_range _,
      prod_Icc_two_pow_even he]
  exact hle.trans hcardT.le

/-! ### Odd-order upper bound via mod-$4$ coefficient propagation -/

private lemma coeff_C_poly_mul_W_poly {n e : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ}
    (hk : k ≤ e) :
    let A := G.toDigraph.adjMatrix ℤ
    let c : ℕ → ℤ := fun j ↦ polyTopCoeff A.charpoly j
    let w : ℕ → ℤ := walkSum A
    let C_poly : ℤ[X] := ∑ j ∈ range (2 * e + 1), C (c j) * X ^ j
    let W_poly : ℤ[X] := 1 + ∑ j ∈ Icc 1 e, C (w j) * X ^ j
    (C_poly * W_poly).coeff k = c k + ∑ j ∈ Icc 1 k, c (k - j) * w j := by
  intro A c w C_poly W_poly
  have hC : ∀ i ≤ 2 * e, C_poly.coeff i = c i := fun i hi ↦ by
    dsimp [C_poly]
    change (Polynomial.lcoeff ℤ i) (∑ j ∈ range (2 * e + 1), C (c j) * X ^ j) = c i
    rw [map_sum, sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  have hW0 : W_poly.coeff 0 = 1 := by
    change (1 + ∑ j ∈ Icc 1 e, C (w j) * X ^ j).coeff 0 = 1
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    change 1 + (Polynomial.lcoeff ℤ 0) (∑ j ∈ Icc 1 e, C (w j) * X ^ j) = 1
    rw [map_sum, sum_eq_zero (fun j hj ↦ by
      rw [mem_Icc] at hj; simp [show (0 : ℕ) ≠ j by omega]), add_zero]
  have hWj : ∀ j ∈ Icc 1 e, W_poly.coeff j = w j := fun j hj ↦ by
    rw [mem_Icc] at hj
    change (1 + ∑ j ∈ Icc 1 e, C (w j) * X ^ j).coeff j = w j
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add]
    change (Polynomial.lcoeff ℤ j) (∑ i ∈ Icc 1 e, C (w i) * X ^ i) = w j
    rw [map_sum, sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_Icc.mpr hj) hnot
  rw [Polynomial.coeff_mul]
  have hbij :
      ∑ x ∈ antidiagonal k, C_poly.coeff x.1 * W_poly.coeff x.2 =
        ∑ j ∈ range (k + 1), C_poly.coeff (k - j) * W_poly.coeff j := by
    refine sum_bij (fun x _ ↦ x.2)
      (fun x hx ↦ by rw [mem_antidiagonal] at hx; exact mem_range.mpr (by omega))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [mem_antidiagonal] at hx₁ hx₂; ext <;> omega)
      (fun j hj ↦ by
        rw [mem_range] at hj; exact ⟨(k - j, j), mem_antidiagonal.mpr (by omega), rfl⟩)
      (fun x hx ↦ by rw [mem_antidiagonal] at hx; rw [show k - x.2 = x.1 by omega])
  rw [hbij, show range (k + 1) = insert 0 (Icc 1 k) by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega,
    sum_insert (by simp), Nat.sub_zero, hC k (by omega), hW0, mul_one]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_Icc] at hj
  rw [hC (k - j) (by omega), hWj j (mem_Icc.mpr ⟨hj.1, hj.2.trans hk⟩)]

private lemma polyTopCoeff_pmOneMatrixOfGraph_succ_eq_CW {n e : ℕ} (G : SimpleGraph (Fin n))
    {k : ℕ} (hk : k ≤ e) :
    let A := G.toDigraph.adjMatrix ℤ
    let c : ℕ → ℤ := fun j ↦ polyTopCoeff A.charpoly j
    let w : ℕ → ℤ := walkSum A
    let C_poly : ℤ[X] := ∑ j ∈ range (2 * e + 1), C (c j) * X ^ j
    let W_poly : ℤ[X] := 1 + ∑ j ∈ Icc 1 e, C (w j) * X ^ j
    polyTopCoeff (pmOneMatrixOfGraph G).charpoly (k + 1) =
      (-2 : ℤ) ^ (k + 1) * c (k + 1) +
        (-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ k *
          (((n : ℤ) - 1) * c k + (C_poly * W_poly).coeff k) := by
  intro A c w C_poly W_poly
  rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph G (by omega : 1 ≤ k + 1),
    show (k + 1 : ℕ) - 1 = k by omega]
  have hsplit : Icc 1 (k + 1) = insert 1 (Icc 2 (k + 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hsum_eq :
      ∑ i ∈ Icc 1 (k + 1), c (k + 1 - i) * w (i - 1) =
        (n : ℤ) * c k + ∑ j ∈ Icc 1 k, c (k - j) * w j := by
    rw [hsplit, sum_insert (by simp), Nat.add_sub_cancel, Nat.sub_self]
    have hw0 : w 0 = n := by simp [w, walkSum_zero]
    rw [hw0, mul_comm (c k) (n : ℤ)]
    congr 1
    refine sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by
        rw [mem_Icc] at hi; rw [show k + 1 - i = k - (i - 1) by omega])
  have hCW := coeff_C_poly_mul_W_poly G hk
  change (C_poly * W_poly).coeff k = c k + ∑ j ∈ Icc 1 k, c (k - j) * w j at hCW
  rw [show ∑ i ∈ Icc 1 (k + 1), polyTopCoeff A.charpoly (k + 1 - i) * walkSum A (i - 1) =
      (n : ℤ) * c k + ∑ j ∈ Icc 1 k, c (k - j) * w j from hsum_eq]
  rw [show ((n : ℤ) - 1) * c k + (C_poly * W_poly).coeff k =
      (n : ℤ) * c k + ∑ j ∈ Icc 1 k, c (k - j) * w j by rw [hCW]; ring]

private lemma zmod_val_div_two_pow_mod_two {r e : ℕ} (hre : r + 1 ≤ e) {a q : ℤ}
    (ha : a = (2 : ℤ) ^ r * q) :
    (((a : ZMod (2 ^ e)).val / 2 ^ r : ℕ) : ℤ) ≡ q [ZMOD 2] := by
  have hdvd : (2 : ℤ) ^ r ∣ a := ⟨q, ha⟩
  have hdvd_val : 2 ^ r ∣ (a : ZMod (2 ^ e)).val := two_pow_dvd_zmod_val (by omega) hdvd
  have hmod : (((a : ZMod (2 ^ e)).val : ℤ)) ≡ a [ZMOD (2 : ℤ) ^ e] := by
    have h : (((a : ZMod (2 ^ e)).val : ℤ)) ≡ a [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    simpa using h
  have hdvd_e : (2 : ℤ) ^ (r + 1) ∣ ((a : ZMod (2 ^ e)).val : ℤ) - a :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hre) (Int.ModEq.dvd hmod.symm)
  have hval_mul : ((a : ZMod (2 ^ e)).val : ℤ) =
      (2 : ℤ) ^ r * (((a : ZMod (2 ^ e)).val / 2 ^ r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd_val).symm
  have hdiff : ((a : ZMod (2 ^ e)).val : ℤ) - a =
      (2 : ℤ) ^ r * ((((a : ZMod (2 ^ e)).val / 2 ^ r : ℕ) : ℤ) - q) := by
    rw [hval_mul]
    nth_rw 2 [ha]
    ring
  rw [hdiff, pow_succ] at hdvd_e
  exact (Int.modEq_iff_dvd.mpr
    ((mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ r ≠ 0)).mp hdvd_e)).symm

private lemma zmod_val_div_two_pow_mod_four {r e : ℕ} (hre : r + 2 ≤ e) {a₁ a₂ q₁ q₂ : ℤ}
    (h1 : a₁ = (2 : ℤ) ^ r * q₁) (h2 : a₂ = (2 : ℤ) ^ r * q₂)
    (heq : (a₁ : ZMod (2 ^ e)) = (a₂ : ZMod (2 ^ e))) :
    (q₁ : ZMod 4) = (q₂ : ZMod 4) := by
  rw [ZMod.intCast_eq_intCast_iff] at heq ⊢
  have hdvd : (2 : ℤ) ^ (r + 2) ∣ a₁ - a₂ :=
    dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 hre) (Int.ModEq.dvd heq.symm)
  rw [h1, h2, show (2 : ℤ) ^ (r + 2) = (2 : ℤ) ^ r * 4 by rw [pow_add]; ring,
    show (2 : ℤ) ^ r * q₁ - (2 : ℤ) ^ r * q₂ = (2 : ℤ) ^ r * (q₁ - q₂) by ring] at hdvd
  exact (Int.modEq_iff_dvd.mpr
    ((mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ r ≠ 0)).mp hdvd)).symm

private lemma odd_idx_div_modEq_two {n e m : ℕ} (hn : Odd n) (G : SimpleGraph (Fin n))
    (hm : 1 ≤ m) (hme : 2 * m + 1 ≤ e) :
    let a : ℕ → ℤ := fun k ↦ polyTopCoeff (pmOneMatrixOfGraph G).charpoly k
    let c : ℕ → ℤ := fun k ↦ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k
    (((a (2 * m + 1) : ZMod (2 ^ e)).val / 2 ^ (2 * m) : ℕ) : ℤ) ≡ c (2 * m) [ZMOD 2] := by
  intro a c
  have hlink := polyTopCoeff_charpoly_pmOneMatrixOfGraph G (by omega : 1 ≤ 2 * m + 1)
  change a (2 * m + 1) = (-2 : ℤ) ^ (2 * m + 1) * c (2 * m + 1) +
      (-1 : ℤ) ^ (2 * m + 1) * (2 : ℤ) ^ (2 * m) *
        ∑ i ∈ Icc 1 (2 * m + 1), c (2 * m + 1 - i) * walkSum (G.toDigraph.adjMatrix ℤ) (i - 1)
    at hlink
  rcases even_polyTopCoeff_charpoly_adjMatrix_of_odd G ⟨m, rfl⟩ with ⟨u, hu⟩
  change c (2 * m + 1) = 2 * u at hu
  have htail_dvd : (2 : ℤ) ∣ ∑ i ∈ Icc 2 (2 * m + 1),
      c (2 * m + 1 - i) * walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [mem_Icc] at hi
    exact dvd_mul_of_dvd_right (two_dvd_walkSum_adjMatrix G (by omega)) _
  rcases htail_dvd with ⟨v, hv⟩
  have hsplit : Icc 1 (2 * m + 1) = insert 1 (Icc 2 (2 * m + 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), Nat.add_sub_cancel, Nat.sub_self, walkSum_zero,
    Fintype.card_fin, hv] at hlink
  have hneg1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hneg2 : (-2 : ℤ) ^ (2 * m + 1) = -((2 : ℤ) ^ (2 * m) * 2) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, hneg1, pow_succ]; ring
  rw [hneg1, hneg2, hu] at hlink
  set q : ℤ := -4 * u - (n : ℤ) * c (2 * m) - 2 * v
  have ha : a (2 * m + 1) = (2 : ℤ) ^ (2 * m) * q := by
    rw [hlink]; dsimp [q]; ring
  have hmod1 := zmod_val_div_two_pow_mod_two hme ha
  rcases hn with ⟨r, rfl⟩
  have hmod2 : q ≡ c (2 * m) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨2 * u + ((r + 1 : ℕ) : ℤ) * c (2 * m) + v, ?_⟩
    dsimp [q]; ring
  exact hmod1.trans hmod2

private lemma coeff_E_sq {n e k : ℕ} (G : SimpleGraph (Fin n)) (hk : k ≤ e) :
    let c : ℕ → ℤ := fun j ↦ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j
    let E : ℤ[X] := ∑ j ∈ range (e + 1), C (c (2 * j)) * X ^ j
    (E * E).coeff k = ∑ i ∈ range (k + 1), c (2 * i) * c (2 * (k - i)) := by
  intro c E
  have hE : ∀ j ≤ e, E.coeff j = c (2 * j) := fun j hj ↦ by
    dsimp [E]
    change (Polynomial.lcoeff ℤ j) (∑ i ∈ range (e + 1), C (c (2 * i)) * X ^ i) = c (2 * j)
    rw [map_sum, sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  rw [Polynomial.coeff_mul]
  have hbij :
      ∑ x ∈ antidiagonal k, E.coeff x.1 * E.coeff x.2 =
        ∑ i ∈ range (k + 1), E.coeff i * E.coeff (k - i) := by
    refine sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ by rw [mem_antidiagonal] at hx; exact mem_range.mpr (by omega))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [mem_antidiagonal] at hx₁ hx₂; ext <;> omega)
      (fun i hi ↦ by
        rw [mem_range] at hi; exact ⟨(i, k - i), mem_antidiagonal.mpr (by omega), rfl⟩)
      (fun x hx ↦ by rw [mem_antidiagonal] at hx; rw [show k - x.1 = x.2 by omega])
  rw [hbij]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [hE i (by omega), hE (k - i) (by omega)]

private lemma coeff_E_sq_even {n e s : ℕ} (G : SimpleGraph (Fin n)) (hs : 1 ≤ s)
    (hse : 2 * s ≤ e) :
    let c : ℕ → ℤ := fun j ↦ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j
    let E : ℤ[X] := ∑ j ∈ range (e + 1), C (c (2 * j)) * X ^ j
    (E * E).coeff (2 * s) =
      2 * c (4 * s) + c (2 * s) ^ 2 +
        2 * ∑ i ∈ Icc 1 (s - 1), c (2 * i) * c (4 * s - 2 * i) := by
  intro c E
  rw [coeff_E_sq G hse]
  have hsplit : range (2 * s + 1) = (range s ∪ {s}) ∪ Icc (s + 1) (2 * s) := by
    ext i; simp only [mem_range, mem_union, mem_singleton, mem_Icc]; omega
  have hdisj1 : Disjoint (range s) {s} := by simp
  have hdisj2 : Disjoint (range s ∪ {s}) (Icc (s + 1) (2 * s)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [mem_union, mem_range, mem_singleton] at hi1; rw [mem_Icc] at hi2; omega
  rw [hsplit, sum_union hdisj2, sum_union hdisj1, sum_singleton]
  have hsym :
      ∑ i ∈ Icc (s + 1) (2 * s), c (2 * i) * c (2 * (2 * s - i)) =
        ∑ i ∈ range s, c (2 * i) * c (2 * (2 * s - i)) := by
    refine sum_bij (fun i _ ↦ 2 * s - i)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by rw [mem_range] at hj; exact ⟨2 * s - j, mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega⟩)
      (fun i hi ↦ by
        rw [mem_Icc] at hi
        rw [show 2 * s - (2 * s - i) = i by omega, mul_comm])
  rw [hsym]
  have hrange_s : range s = insert 0 (Icc 1 (s - 1)) := by
    ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange_s, sum_insert (by simp), mul_zero, Nat.sub_zero]
  have hc0 : c 0 = 1 := polyTopCoeff_monic_zero (Matrix.charpoly_monic (G.toDigraph.adjMatrix ℤ))
  have hterms :
      ∑ i ∈ Icc 1 (s - 1), c (2 * i) * c (2 * (2 * s - i)) =
        ∑ i ∈ Icc 1 (s - 1), c (2 * i) * c (4 * s - 2 * i) :=
    sum_congr rfl fun i _ ↦ by rw [show 2 * (2 * s - i) = 4 * s - 2 * i by omega]
  dsimp only [c] at hc0 ⊢
  rw [hc0, one_mul, hterms, show 2 * (2 * s) = 4 * s by omega,
    show 2 * (2 * s - s) = 2 * s by omega, ← sq]
  ring

private lemma coeff_E_sq_odd {n e s : ℕ} (G : SimpleGraph (Fin n)) (hse : 2 * s + 1 ≤ e) :
    let c : ℕ → ℤ := fun j ↦ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j
    let E : ℤ[X] := ∑ j ∈ range (e + 1), C (c (2 * j)) * X ^ j
    (E * E).coeff (2 * s + 1) =
      2 * c (4 * s + 2) + 2 * ∑ i ∈ Icc 1 s, c (2 * i) * c (4 * s + 2 - 2 * i) := by
  intro c E
  rw [coeff_E_sq G hse]
  have hsplit : range (2 * s + 2) = range (s + 1) ∪ Icc (s + 1) (2 * s + 1) := by
    ext i; simp only [mem_range, mem_union, mem_Icc]; omega
  have hdisj : Disjoint (range (s + 1)) (Icc (s + 1) (2 * s + 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [mem_range] at hi1; rw [mem_Icc] at hi2; omega
  rw [hsplit, sum_union hdisj]
  have hsym :
      ∑ i ∈ Icc (s + 1) (2 * s + 1), c (2 * i) * c (2 * (2 * s + 1 - i)) =
        ∑ i ∈ range (s + 1), c (2 * i) * c (2 * (2 * s + 1 - i)) := by
    refine sum_bij (fun i _ ↦ 2 * s + 1 - i)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by
        rw [mem_range] at hj; exact ⟨2 * s + 1 - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by
        rw [mem_Icc] at hi; rw [show 2 * s + 1 - (2 * s + 1 - i) = i by omega, mul_comm])
  rw [hsym, show range (s + 1) = insert 0 (Icc 1 s) by
    ext i; simp only [mem_range, mem_insert, mem_Icc]; omega,
    sum_insert (by simp), mul_zero, Nat.sub_zero]
  have hc0 : c 0 = 1 := polyTopCoeff_monic_zero (Matrix.charpoly_monic (G.toDigraph.adjMatrix ℤ))
  have hterms :
      ∑ i ∈ Icc 1 s, c (2 * i) * c (2 * (2 * s + 1 - i)) =
        ∑ i ∈ Icc 1 s, c (2 * i) * c (4 * s + 2 - 2 * i) :=
    sum_congr rfl fun i _ ↦ by rw [show 2 * (2 * s + 1 - i) = 4 * s + 2 - 2 * i by omega]
  dsimp only [c] at hc0 ⊢
  rw [hc0, one_mul, hterms, show 2 * (2 * s + 1) = 4 * s + 2 by omega]
  ring

private lemma two_mul_zmod4_eq_iff (x y : ℤ) :
    ((2 : ZMod 4) * (x : ZMod 4) = (2 : ZMod 4) * (y : ZMod 4)) ↔ x ≡ y [ZMOD 2] := by
  have heq : (2 : ZMod 4) * (x : ZMod 4) = ((2 * x : ℤ) : ZMod 4) := by push_cast; rfl
  have heq' : (2 : ZMod 4) * (y : ZMod 4) = ((2 * y : ℤ) : ZMod 4) := by push_cast; rfl
  rw [heq, heq', ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd,
    show 2 * y - 2 * x = 2 * (y - x) by ring, show ((4 : ℕ) : ℤ) = 2 * 2 by norm_num,
    mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)]

private lemma two_mul_mul_zmod4_congr {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ ≡ a₂ [ZMOD 2])
    (hb : b₁ ≡ b₂ [ZMOD 2]) :
    (2 : ZMod 4) * ((a₁ * b₁ : ℤ) : ZMod 4) = (2 : ZMod 4) * ((a₂ * b₂ : ℤ) : ZMod 4) :=
  (two_mul_zmod4_eq_iff _ _).mpr (ha.mul hb)

private lemma odd_sub_one_mul_add_sq_zmod4 {n : ℕ} (hn : Odd n) {x y : ℤ}
    (hxy : x ≡ y [ZMOD 2]) :
    ((((n : ℤ) - 1) * x + x ^ 2 : ℤ) : ZMod 4) =
      ((((n : ℤ) - 1) * y + y ^ 2 : ℤ) : ZMod 4) := by
  rcases hn with ⟨r, rfl⟩
  rcases Int.ModEq.dvd hxy.symm with ⟨d, hd⟩
  have hx : x = y + 2 * d := by linarith
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  refine ⟨-(r * d + y * d + d ^ 2), ?_⟩
  push_cast
  rw [hx]
  ring

private lemma c_four_mul_modEq_two {n e s : ℕ} (hn : Odd n) (hs : 1 ≤ s) (hse : 4 * s + 1 ≤ e)
    (G₁ G₂ : SimpleGraph (Fin n))
    (ha : ((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly (2 * s + 1) : ℤ) : ZMod (2 ^ e)) =
      ((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly (2 * s + 1) : ℤ) : ZMod (2 ^ e)))
    (hc_mid : polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (2 * s) ≡
      polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (2 * s) [ZMOD 2])
    (hc_lt : ∀ i ∈ Icc 1 (s - 1),
      polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (2 * i) ≡
        polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (2 * i) [ZMOD 2] ∧
      polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (4 * s - 2 * i) ≡
        polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (4 * s - 2 * i) [ZMOD 2]) :
    polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (4 * s) ≡
      polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (4 * s) [ZMOD 2] := by
  let q_of : SimpleGraph (Fin n) → ℤ := fun G ↦
    let A := G.toDigraph.adjMatrix ℤ
    let c := fun j ↦ polyTopCoeff A.charpoly j
    let C_poly : ℤ[X] := ∑ j ∈ range (2 * e + 1), C (c j) * X ^ j
    let W_poly : ℤ[X] := 1 + ∑ j ∈ Icc 1 e, C (walkSum A j) * X ^ j
    let u : ℤ := c (2 * s + 1) / 2
    (-4 : ℤ) * u - (((n : ℤ) - 1) * c (2 * s) + (C_poly * W_poly).coeff (2 * s))
  have hdiv : ∀ G : SimpleGraph (Fin n),
      polyTopCoeff (pmOneMatrixOfGraph G).charpoly (2 * s + 1) = (2 : ℤ) ^ (2 * s) * q_of G := by
    intro G
    have hlink := polyTopCoeff_pmOneMatrixOfGraph_succ_eq_CW G (by omega : 2 * s ≤ e)
    rcases even_polyTopCoeff_charpoly_adjMatrix_of_odd G ⟨s, rfl⟩ with ⟨u₀, hu₀⟩
    have hu : polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s + 1) / 2 = u₀ := by
      rw [hu₀, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hneg1 : (-1 : ℤ) ^ (2 * s + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hneg2 : (-2 : ℤ) ^ (2 * s + 1) = -((2 : ℤ) ^ (2 * s) * 2) := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, hneg1, pow_succ]; ring
    rw [hlink, hneg1, hneg2]
    dsimp [q_of]
    rw [hu, hu₀]
    ring
  have hq_eq : ((q_of G₁ : ℤ) : ZMod 4) = ((q_of G₂ : ℤ) : ZMod 4) :=
    zmod_val_div_two_pow_mod_four (by omega : 2 * s + 2 ≤ e) (hdiv G₁) (hdiv G₂) ha
  have hq_val : ∀ G : SimpleGraph (Fin n),
      -((q_of G : ℤ) : ZMod 4) =
        ((((n : ℤ) - 1) * polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s) +
            polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s) ^ 2 : ℤ) : ZMod 4) +
          (2 : ZMod 4) *
            ((polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (4 * s) : ℤ) : ZMod 4) +
          ∑ i ∈ Icc 1 (s - 1), (2 : ZMod 4) *
            ((polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * i) *
              polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (4 * s - 2 * i) : ℤ) : ZMod 4) := by
    intro G
    dsimp [q_of]
    have hE := E_sq_coeff_eq_C_poly_mul_W_poly G (r := e) (2 * s) (by omega)
    have hE' := coeff_E_sq_even G hs (by omega : 2 * s ≤ e)
    dsimp only at hE hE'
    have h4u : ((-4 * (polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s + 1) / 2) : ℤ) :
        ZMod 4) = 0 := by
      rw [Int.cast_mul, show ((-4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
    rw [Int.cast_sub, h4u, zero_sub, neg_neg, Int.cast_add, ← hE, hE']
    push_cast
    rw [Finset.mul_sum]
    ring
  have hmid4 := odd_sub_one_mul_add_sq_zmod4 hn hc_mid
  have hsum4 :
      (∑ i ∈ Icc 1 (s - 1), (2 : ZMod 4) *
        ((polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (2 * i) *
          polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (4 * s - 2 * i) : ℤ) : ZMod 4)) =
      ∑ i ∈ Icc 1 (s - 1), (2 : ZMod 4) *
        ((polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (2 * i) *
          polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (4 * s - 2 * i) : ℤ) : ZMod 4) :=
    sum_congr rfl fun i hi ↦ two_mul_mul_zmod4_congr (hc_lt i hi).1 (hc_lt i hi).2
  have hneg := congrArg Neg.neg hq_eq
  rw [hq_val G₁, hq_val G₂, hmid4, hsum4] at hneg
  exact (two_mul_zmod4_eq_iff _ _).mp (by linear_combination hneg)

private lemma c_four_mul_add_two_modEq_two {n e s : ℕ} (hs : 1 ≤ s) (hse : 4 * s + 3 ≤ e)
    (hn : Odd n) (G₁ G₂ : SimpleGraph (Fin n))
    (ha : ((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly (2 * s + 2) : ℤ) : ZMod (2 ^ e)) =
      ((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly (2 * s + 2) : ℤ) : ZMod (2 ^ e)))
    (hc_mid : polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (2 * s + 2) ≡
      polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (2 * s + 2) [ZMOD 2])
    (hc_lt : ∀ i ∈ Icc 1 s,
      polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (2 * i) ≡
        polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (2 * i) [ZMOD 2] ∧
      polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2 - 2 * i) ≡
        polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2 - 2 * i) [ZMOD 2]) :
    polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2) ≡
      polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2) [ZMOD 2] := by
  let q_of : SimpleGraph (Fin n) → ℤ := fun G ↦
    let A := G.toDigraph.adjMatrix ℤ
    let c := fun j ↦ polyTopCoeff A.charpoly j
    let C_poly : ℤ[X] := ∑ j ∈ range (2 * e + 1), C (c j) * X ^ j
    let W_poly : ℤ[X] := 1 + ∑ j ∈ Icc 1 e, C (walkSum A j) * X ^ j
    2 * c (2 * s + 2) + (((n : ℤ) - 1) * c (2 * s + 1) + (C_poly * W_poly).coeff (2 * s + 1))
  have hdiv : ∀ G : SimpleGraph (Fin n),
      polyTopCoeff (pmOneMatrixOfGraph G).charpoly (2 * s + 2) =
        (2 : ℤ) ^ (2 * s + 1) * q_of G := by
    intro G
    have hlink := polyTopCoeff_pmOneMatrixOfGraph_succ_eq_CW G (by omega : 2 * s + 1 ≤ e)
    have hneg1 : (-1 : ℤ) ^ (2 * s + 2) = 1 := by
      rw [show 2 * s + 2 = 2 * (s + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hneg2 : (-2 : ℤ) ^ (2 * s + 2) = (2 : ℤ) ^ (2 * s + 1) * 2 := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, hneg1, one_mul, pow_succ]
    rw [hlink, hneg1, hneg2]
    dsimp [q_of]
    ring
  have hq_eq : ((q_of G₁ : ℤ) : ZMod 4) = ((q_of G₂ : ℤ) : ZMod 4) :=
    zmod_val_div_two_pow_mod_four (by omega : (2 * s + 1) + 2 ≤ e) (hdiv G₁) (hdiv G₂) ha
  have hq_val : ∀ G : SimpleGraph (Fin n),
      ((q_of G : ℤ) : ZMod 4) =
        (2 : ZMod 4) *
            ((polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s + 2) : ℤ) : ZMod 4) +
          (2 : ZMod 4) *
            ((polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2) : ℤ) : ZMod 4) +
          ∑ i ∈ Icc 1 s, (2 : ZMod 4) *
            ((polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * i) *
              polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2 - 2 * i) : ℤ) :
                ZMod 4) := by
    intro G
    dsimp [q_of]
    have hE := E_sq_coeff_eq_C_poly_mul_W_poly G (r := e) (2 * s + 1) (by omega)
    have hE' := coeff_E_sq_odd G (by omega : 2 * s + 1 ≤ e)
    dsimp only at hE hE'
    rcases hn with ⟨r, hr⟩
    rcases even_polyTopCoeff_charpoly_adjMatrix_of_odd G ⟨s, rfl⟩ with ⟨v, hv⟩
    have h4rv : ((((n : ℤ) - 1) *
        polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s + 1) : ℤ) : ZMod 4) = 0 := by
      have heq4 : ((n : ℤ) - 1) *
          polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (2 * s + 1) = 4 * (r * v) := by
        rw [show (n : ℤ) - 1 = 2 * (r : ℤ) by omega, hv]; ring
      rw [heq4, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
    rw [Int.cast_add, Int.cast_add, h4rv, zero_add, ← hE, hE']
    push_cast
    rw [Finset.mul_sum]
    ring
  have hsum4 :
      (∑ i ∈ Icc 1 s, (2 : ZMod 4) *
        ((polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (2 * i) *
          polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2 - 2 * i) : ℤ) : ZMod 4)) =
      ∑ i ∈ Icc 1 s, (2 : ZMod 4) *
        ((polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (2 * i) *
          polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly (4 * s + 2 - 2 * i) : ℤ) :
            ZMod 4) :=
    sum_congr rfl fun i hi ↦ two_mul_mul_zmod4_congr (hc_lt i hi).1 (hc_lt i hi).2
  rw [hq_val G₁, hq_val G₂, (two_mul_zmod4_eq_iff _ _).mpr hc_mid, hsum4] at hq_eq
  exact (two_mul_zmod4_eq_iff _ _).mp (by linear_combination hq_eq)

private theorem card_charpolyModFinset_symm_odd_le {e : ℕ} (he : 3 ≤ e) {n : ℕ} (hn : Odd n) :
    (charpolyModFinset e (symmUnitDiagPmOneFinset n)).card ≤ 2 ^ ((e - 2).choose 2 + 1) := by
  classical
  let T : Finset (Fin 2 × (Icc 3 (e - 1) → ℕ)) :=
    (Finset.univ : Finset (Fin 2)) ×ˢ
      Fintype.piFinset fun i : Icc 3 (e - 1) ↦ Finset.range (2 ^ (e - (i : ℕ)))
  let f : (Icc 2 e → ZMod (2 ^ e)) → Fin 2 × (Icc 3 (e - 1) → ℕ) :=
    fun t ↦
      (⟨((t ⟨3, mem_Icc.mpr ⟨by omega, he⟩⟩).val / 4) % 2, Nat.mod_lt _ (by decide)⟩,
       fun i ↦ (t ⟨(i : ℕ), mem_Icc.mpr ⟨by have hi := mem_Icc.mp i.2; omega,
         by have hi := mem_Icc.mp i.2; omega⟩⟩).val / 2 ^ (i : ℕ))
  have hmap : ∀ t ∈ charpolyModFinset e (symmUnitDiagPmOneFinset n), f t ∈ T := by
    intro t _
    rw [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    have hi := mem_Icc.mp i.2
    exact mem_range.mpr (zmod_val_div_lt (by omega) _)
  have hinj : Set.InjOn f (charpolyModFinset e (symmUnitDiagPmOneFinset n) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rw [mem_coe, mem_charpolyModFinset] at ht₁ ht₂
    rcases ht₁ with ⟨M₁, hM₁, rfl⟩
    rcases ht₂ with ⟨M₂, hM₂, rfl⟩
    rw [mem_symmUnitDiagPmOneFinset] at hM₁ hM₂
    rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM₁ with ⟨G₁, rfl⟩
    rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM₂ with ⟨G₂, rfl⟩
    let c₁ : ℕ → ℤ := fun j ↦ polyTopCoeff (G₁.toDigraph.adjMatrix ℤ).charpoly j
    let c₂ : ℕ → ℤ := fun j ↦ polyTopCoeff (G₂.toDigraph.adjMatrix ℤ).charpoly j
    have hind : ∀ k : ℕ, k ≤ e →
        (∀ hk : k ∈ Icc 2 e,
          charpolyResidueTuple e (pmOneMatrixOfGraph G₁) ⟨k, hk⟩ =
            charpolyResidueTuple e (pmOneMatrixOfGraph G₂) ⟨k, hk⟩) ∧
        (3 ≤ k → Odd k → c₁ (k - 1) ≡ c₂ (k - 1) [ZMOD 2]) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro hke
          have hodd_step : 3 ≤ k → Odd k → c₁ (k - 1) ≡ c₂ (k - 1) [ZMOD 2] := by
            intro hk3 hkodd
            rcases eq_or_lt_of_le hk3 with rfl | hk4
            · have hf1 := congrArg (fun p : Fin 2 × _ ↦ (p.1 : ℕ)) hfeq
              dsimp [f] at hf1
              rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at hf1
              have hmod1 := odd_idx_div_modEq_two hn G₁ (le_refl 1) he
              have hmod2 := odd_idx_div_modEq_two hn G₂ (le_refl 1) he
              have hdiv_mod :
                  ((((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly 3 : ℤ) : ZMod (2 ^ e)).val /
                      4 : ℕ) : ℤ) ≡
                    ((((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly 3 : ℤ) : ZMod (2 ^ e)).val /
                      4 : ℕ) : ℤ) [ZMOD 2] := by
                rw [Int.ModEq]
                exact_mod_cast hf1
              exact hmod1.symm.trans (hdiv_mod.trans hmod2)
            · rcases hkodd with ⟨m, rfl⟩
              rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
              · have hs1 : 1 ≤ s := by omega
                have h2s1_eq := (ih (2 * s + 1) (by omega) (by omega)).1
                  (mem_Icc.mpr ⟨by omega, by omega⟩)
                rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at h2s1_eq
                have hc_mid := (ih (2 * s + 1) (by omega) (by omega)).2 (by omega) ⟨s, rfl⟩
                rw [show 2 * s + 1 - 1 = 2 * s by omega] at hc_mid
                have hc_lt : ∀ i ∈ Icc 1 (s - 1),
                    c₁ (2 * i) ≡ c₂ (2 * i) [ZMOD 2] ∧
                      c₁ (4 * s - 2 * i) ≡ c₂ (4 * s - 2 * i) [ZMOD 2] := by
                  intro i hi
                  rw [mem_Icc] at hi
                  have hleft := (ih (2 * i + 1) (by omega) (by omega)).2 (by omega) ⟨i, rfl⟩
                  have hright := (ih (4 * s - 2 * i + 1) (by omega) (by omega)).2 (by omega)
                    ⟨2 * s - i, by omega⟩
                  rw [show 2 * i + 1 - 1 = 2 * i by omega] at hleft
                  rw [show 4 * s - 2 * i + 1 - 1 = 4 * s - 2 * i by omega] at hright
                  exact ⟨hleft, hright⟩
                rw [show 2 * (2 * s) + 1 - 1 = 4 * s by omega]
                exact c_four_mul_modEq_two hn hs1 (by omega) G₁ G₂ h2s1_eq hc_mid hc_lt
              · have hs1 : 1 ≤ s := by omega
                have h2s2_eq := (ih (2 * s + 2) (by omega) (by omega)).1
                  (mem_Icc.mpr ⟨by omega, by omega⟩)
                rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at h2s2_eq
                have hc_mid := (ih (2 * s + 3) (by omega) (by omega)).2 (by omega) ⟨s + 1, rfl⟩
                rw [show 2 * s + 3 - 1 = 2 * s + 2 by omega] at hc_mid
                have hc_lt : ∀ i ∈ Icc 1 s,
                    c₁ (2 * i) ≡ c₂ (2 * i) [ZMOD 2] ∧
                      c₁ (4 * s + 2 - 2 * i) ≡ c₂ (4 * s + 2 - 2 * i) [ZMOD 2] := by
                  intro i hi
                  rw [mem_Icc] at hi
                  have hleft := (ih (2 * i + 1) (by omega) (by omega)).2 (by omega) ⟨i, rfl⟩
                  have hright := (ih (4 * s + 2 - 2 * i + 1) (by omega) (by omega)).2 (by omega)
                    ⟨2 * s + 1 - i, by omega⟩
                  rw [show 2 * i + 1 - 1 = 2 * i by omega] at hleft
                  rw [show 4 * s + 2 - 2 * i + 1 - 1 = 4 * s + 2 - 2 * i by omega] at hright
                  exact ⟨hleft, hright⟩
                rw [show 2 * (2 * s + 1) + 1 - 1 = 4 * s + 2 by omega]
                exact c_four_mul_add_two_modEq_two hs1 (by omega) hn G₁ G₂ h2s2_eq hc_mid hc_lt
          refine ⟨fun hk_mem ↦ ?_, hodd_step⟩
          have hk := mem_Icc.mp hk_mem
          rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply]
          rcases eq_or_lt_of_le hk.1 with rfl | hk3
          · rw [polyTopCoeff_charpoly_symm_two hM₁, polyTopCoeff_charpoly_symm_two hM₂]
          · have hdiv_k :
                ((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly k : ℤ) : ZMod (2 ^ e)).val /
                    2 ^ k =
                  ((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly k : ℤ) : ZMod (2 ^ e)).val /
                    2 ^ k := by
              rcases eq_or_lt_of_le hk.2 with hkeq | hklt
              · have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
                rw [hkeq, Nat.div_eq_of_lt (ZMod.val_lt _), Nat.div_eq_of_lt (ZMod.val_lt _)]
              · have hk_sub : k ∈ Icc 3 (e - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
                have hfk := congrFun (congrArg Prod.snd hfeq) ⟨k, hk_sub⟩
                dsimp [f] at hfk
                rwa [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at hfk
            rcases Nat.even_or_odd k with hkeven | hkodd
            · have hd1 := two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_idx G₁ (by omega) hkeven
              have hd2 := two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_idx G₂ (by omega) hkeven
              exact zmod_eq_of_div_two_pow_eq hke hd1 hd2 hdiv_k
            · rcases hkodd with ⟨m, rfl⟩
              have hm1 : 1 ≤ m := by omega
              have hc_prev := hodd_step (by omega) ⟨m, rfl⟩
              rw [show 2 * m + 1 - 1 = 2 * m by omega] at hc_prev
              have hmod1 := odd_idx_div_modEq_two hn G₁ hm1 hke
              have hmod2 := odd_idx_div_modEq_two hn G₂ hm1 hke
              have hmod_nat :
                  (((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly (2 * m + 1) : ℤ) :
                      ZMod (2 ^ e)).val / 2 ^ (2 * m)) % 2 =
                    (((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly (2 * m + 1) : ℤ) :
                      ZMod (2 ^ e)).val / 2 ^ (2 * m)) % 2 := by
                have h12 := hmod1.trans (hc_prev.trans hmod2.symm)
                rw [Int.ModEq] at h12
                exact_mod_cast h12
              have hdiv_prev :
                  ((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly (2 * m + 1) : ℤ) :
                      ZMod (2 ^ e)).val / 2 ^ (2 * m) =
                    ((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly (2 * m + 1) : ℤ) :
                      ZMod (2 ^ e)).val / 2 ^ (2 * m) := by
                set q₁ := ((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly (2 * m + 1) : ℤ) :
                  ZMod (2 ^ e)).val / 2 ^ (2 * m)
                set q₂ := ((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly (2 * m + 1) : ℤ) :
                  ZMod (2 ^ e)).val / 2 ^ (2 * m)
                have hdiv2 : q₁ / 2 = q₂ / 2 := by
                  simpa [q₁, q₂, Nat.div_div_eq_div_mul, ← pow_succ] using hdiv_k
                exact (Nat.div_add_mod q₁ 2).symm.trans (by rw [hdiv2, hmod_nat, Nat.div_add_mod])
              have hd1 := two_pow_dvd_polyTopCoeff_charpoly_unitDiag
                (mem_unitDiagPmOneMatrices.mpr (mem_symmUnitDiagPmOneMatrices.mp hM₁).1)
                (by omega : 1 ≤ 2 * m + 1)
              have hd2 := two_pow_dvd_polyTopCoeff_charpoly_unitDiag
                (mem_unitDiagPmOneMatrices.mpr (mem_symmUnitDiagPmOneMatrices.mp hM₂).1)
                (by omega : 1 ≤ 2 * m + 1)
              rw [show 2 * m + 1 - 1 = 2 * m by omega] at hd1 hd2
              exact zmod_eq_of_div_two_pow_eq (by omega) hd1 hd2 hdiv_prev
    ext k
    exact (hind k.1 (mem_Icc.mp k.2).2).1 k.2
  have hle := Finset.card_le_card_of_injOn f hmap hinj
  have hcardT : T.card = 2 ^ ((e - 2).choose 2 + 1) := by
    dsimp [T]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset,
      prod_congr rfl fun i _ ↦ Finset.card_range _, prod_Icc_two_pow_even he, pow_succ']
  exact hle.trans hcardT.le

/-! ### Greaves–Yatsyna upper bound -/

/-- Greaves–Yatsyna upper bound on the residue-tuple cardinality
$|\mathcal{C}_e(\mathsf{S}_n)|$ for $e \ge 3$ and all $n \in \mathbb{N}$. -/
theorem card_charpolyModSet_symm_le {e : ℕ} (he : 3 ≤ e) (n : ℕ) :
    (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard ≤
      if Even n then 2 ^ (e - 2).choose 2 else 2 ^ ((e - 2).choose 2 + 1) := by
  rw [ncard_charpolyModSet_symm]
  split_ifs with hn
  · exact card_charpolyModFinset_symm_even_le he hn
  · exact card_charpolyModFinset_symm_odd_le he (Nat.not_even_iff_odd.mp hn)

/-- Greaves–Yatsyna upper bound on the number of congruence classes of
$\det(xI - S) \bmod 2^e$ for $S \in \mathsf{S}_n$, for $e \ge 3$ and all $n \in \mathbb{N}$. -/
theorem card_charpoly_zmod_symm_le {e : ℕ} (he : 3 ≤ e) (n : ℕ) :
    ((fun M : Matrix (Fin n) (Fin n) ℤ ↦
        M.charpoly.map (Int.castRingHom (ZMod (2 ^ e)))) ''
      symmUnitDiagPmOneMatrices n).ncard ≤
      if Even n then 2 ^ (e - 2).choose 2 else 2 ^ ((e - 2).choose 2 + 1) := by
  let φ : ℤ →+* ZMod (2 ^ e) := Int.castRingHom (ZMod (2 ^ e))
  let ψ : (ZMod (2 ^ e))[X] → (Icc 2 e → ZMod (2 ^ e)) :=
    fun p i ↦ polyTopCoeff p (i : ℕ)
  have : Fact (1 < 2 ^ e) := ⟨lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) he)⟩
  have hdeg : ∀ M : Matrix (Fin n) (Fin n) ℤ, (M.charpoly.map φ).natDegree = n := fun M ↦ by
    rw [(Matrix.charpoly_monic M).natDegree_map φ, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hpm : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (j : ℕ),
      polyTopCoeff (M.charpoly.map φ) j = φ (polyTopCoeff M.charpoly j) := fun M j ↦
    polyTopCoeff_map_of_natDegree_eq φ M.charpoly ((Matrix.charpoly_monic M).natDegree_map φ) j
  have hmaps : Set.MapsTo ψ
      ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) '' symmUnitDiagPmOneMatrices n)
      (charpolyModSet e (symmUnitDiagPmOneMatrices n)) := by
    rintro p ⟨M, hM, rfl⟩
    rw [mem_charpolyModSet]
    refine ⟨M, hM, ?_⟩
    ext i
    dsimp [ψ]
    rw [hpm M, charpolyResidueTuple_apply]
    rfl
  have hinj : Set.InjOn ψ
      ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) '' symmUnitDiagPmOneMatrices n) := by
    rintro p₁ ⟨M₁, hM₁, rfl⟩ p₂ ⟨M₂, hM₂, rfl⟩ hψ
    have hU₁ : M₁ ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_symmUnitDiagPmOneMatrices.mp hM₁).1
    have hU₂ : M₂ ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_symmUnitDiagPmOneMatrices.mp hM₂).1
    ext d
    rcases lt_or_ge n d with hnd | hdn
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg M₁).symm ▸ hnd),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg M₂).symm ▸ hnd)]
    · set k := n - d
      have hdk : d = n - k := by omega
      have hk1 : k ≤ (M₁.charpoly.map φ).natDegree := by rw [hdeg M₁]; omega
      have hk2 : k ≤ (M₂.charpoly.map φ).natDegree := by rw [hdeg M₂]; omega
      have hcoeff : ∀ M : Matrix (Fin n) (Fin n) ℤ,
          k ≤ (M.charpoly.map φ).natDegree →
          (M.charpoly.map φ).coeff (n - k) = polyTopCoeff (M.charpoly.map φ) k :=
        fun M hk ↦ by rw [polyTopCoeff_of_le hk, hdeg M]
      rw [hdk, hcoeff M₁ hk1, hcoeff M₂ hk2]
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, hpm M₁, hpm M₂, polyTopCoeff_charpoly_unitDiag_zero hU₁,
          polyTopCoeff_charpoly_unitDiag_zero hU₂]
      · rcases eq_or_ne k 1 with hk1' | hk1'
        · rw [hk1', hpm M₁, hpm M₂, polyTopCoeff_charpoly_unitDiag_one hU₁,
            polyTopCoeff_charpoly_unitDiag_one hU₂]
        · rcases le_or_gt k e with hke | hke
          · exact congrFun hψ ⟨k, mem_Icc.mpr ⟨by omega, hke⟩⟩
          · have hd : ∀ M ∈ unitDiagPmOneMatrices n, (2 : ℤ) ^ e ∣ polyTopCoeff M.charpoly k :=
              fun M hU ↦ dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e ≤ k - 1))
                (two_pow_dvd_polyTopCoeff_charpoly_unitDiag hU (by omega))
            rw [hpm M₁, hpm M₂]
            change ((polyTopCoeff M₁.charpoly k : ℤ) : ZMod (2 ^ e)) =
              ((polyTopCoeff M₂.charpoly k : ℤ) : ZMod (2 ^ e))
            rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd M₁ hU₁),
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd M₂ hU₂)]
  have hfin : (charpolyModSet e (symmUnitDiagPmOneMatrices n)).Finite := by
    rw [← coe_symmUnitDiagPmOneFinset, ← coe_charpolyModFinset]
    exact Finset.finite_toSet _
  exact (Set.ncard_le_ncard_of_injOn ψ hmaps hinj hfin).trans (card_charpolyModSet_symm_le he n)

end Papers.arxiv_2511_08333
