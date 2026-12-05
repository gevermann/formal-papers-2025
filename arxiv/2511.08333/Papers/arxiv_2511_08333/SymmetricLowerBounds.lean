module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333,
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.Defs

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2511_08333.CoefficientLink
import Papers.arxiv_2511_08333.GraphWalks
import Papers.arxiv_2511_08333.LiftGraphs

/-!
# Symmetric $\{\pm 1\}$-Matrices (`S_n`): Lower Bounds and Lifting Constructions

Lower-bound lifting constructions and inductive cardinality bounds for $\mathcal{C}_e(\mathsf{S}_n)$
for the formalization of `arXiv:2511.08333v1` under standard Lean axioms.

## Main declarations

- Shift lemmas for type-I and type-II lift graphs (`polyTopCoeff_charpoly_sum_liftGraphTypeI_modEq`,
  `walkSum_sum_liftGraphTypeI_modEq`, `polyTopCoeff_charpoly_sum_liftGraphTypeII_modEq`,
  `walkSum_sum_liftGraphTypeII_modEq`, and `graphCopies` variants).
- `isLiftGraphTypeI_two_pow_P2` .. `ex_P2P2`: the $2^{e-2} P_2$ lifting example.
- `charpolyModSet_symm_subset_add_two_pow`, `charpolyModSet_symm_subset_add_mul_two_pow`:
  vertex-lifting inclusions.
- `card_charpolyModSet_symm_lift_odd_ge`, `card_charpolyModSet_symm_lift_even_ge`: inductive
  $2^{e-3}$ lower-bound steps.
- `card_charpolyModSet_symm_odd_three_ge`, `card_charpolyModSet_symm_odd_ge`,
  `card_charpolyModSet_symm_even_three_ge`, `card_charpolyModSet_symm_even_four_ge`,
  `card_charpolyModSet_symm_even_ge`: lower bounds for $|\mathcal{C}_e(\mathsf{S}_n)|$.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 3.2 (`paper.tex:457-507`, `\label{ex:P2P2}`): `isLiftGraphTypeI_two_pow_P2` ..
    `ex_P2P2`.
  - Section 5 (`paper.tex:870-998`, `\label{pro:lifting_vertices}`, `\label{lem:shift_graph}`,
    `\label{lem:2em3below}`, `\label{thm:m2odd}`): `charpolyModSet_symm_subset_add_two_pow`, type-I
    shift lemmas, `card_charpolyModSet_symm_lift_odd_ge`, `card_charpolyModSet_symm_odd_three_ge`,
    `card_charpolyModSet_symm_odd_ge`.
  - Section 5 (`paper.tex:1002-1110`, `\label{lem:shift_graphII}`, `\label{lem:2em3belowEven}`,
    `\label{thm:m2even}`): type-II shift lemmas, `card_charpolyModSet_symm_lift_even_ge`,
    `card_charpolyModSet_symm_even_three_ge`, `card_charpolyModSet_symm_even_four_ge`,
    `card_charpolyModSet_symm_even_ge`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Private modular-arithmetic and polynomial-shift helpers -/

private lemma int_modEq_mul_two_pow {a b c : ℤ} {r s : ℕ}
    (h : a ≡ b [ZMOD (2 : ℤ) ^ s]) (hc : (2 : ℤ) ^ r ∣ c) :
    c * a ≡ c * b [ZMOD (2 : ℤ) ^ (r + s)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [pow_add, show c * b - c * a = c * (b - a) by ring]; exact mul_dvd_mul hc h

private lemma neg_one_pow_mul_two_pow_pred {k e : ℕ} (he : 1 ≤ e) (c : ℤ) :
    (-1 : ℤ) ^ k * (2 : ℤ) ^ (e - 1) * c ≡ (2 : ℤ) ^ (e - 1) * c [ZMOD (2 : ℤ) ^ e] := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · simp [pow_mul]
  · simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul]
    rw [Int.modEq_iff_dvd, show (2 : ℤ) ^ (e - 1) * c - -((2 : ℤ) ^ (e - 1) * c) =
      2 * (2 : ℤ) ^ (e - 1) * c by ring, ← pow_succ', show e - 1 + 1 = e by omega]
    exact dvd_mul_right _ _

private lemma odd_mul_two_pow_pred {n : ℤ} (hn : Odd n) {e : ℕ} (he : 1 ≤ e) :
    n * (2 : ℤ) ^ (e - 1) ≡ (2 : ℤ) ^ (e - 1) [ZMOD (2 : ℤ) ^ e] := by
  rcases hn with ⟨m, rfl⟩
  rw [Int.modEq_iff_dvd, show (2 : ℤ) ^ (e - 1) - (2 * m + 1) * (2 : ℤ) ^ (e - 1) =
    -(2 * (2 : ℤ) ^ (e - 1) * m) by ring, dvd_neg, ← pow_succ', show e - 1 + 1 = e by omega]
  exact dvd_mul_right _ _

private lemma negTwoPow_mul_modEq {a b m : ℤ} {k E : ℕ} (hE : 1 ≤ E) (hk : k ≤ E - 1)
    (h : a ≡ b + m * (2 : ℤ) ^ (E - k - 1) [ZMOD (2 : ℤ) ^ (E - k)]) :
    (-2 : ℤ) ^ k * a ≡ (-2 : ℤ) ^ k * b + m * (2 : ℤ) ^ (E - 1) [ZMOD (2 : ℤ) ^ E] := by
  have hdvd : (2 : ℤ) ^ k ∣ (-2 : ℤ) ^ k := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow]; exact dvd_mul_left _ _
  have hmul := int_modEq_mul_two_pow h hdvd
  rw [show k + (E - k) = E by omega] at hmul
  refine hmul.trans ?_
  have hexp : (-2 : ℤ) ^ k * (m * (2 : ℤ) ^ (E - k - 1)) =
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (E - 1) * m := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow,
      show (-1 : ℤ) ^ k * (2 : ℤ) ^ k * (m * (2 : ℤ) ^ (E - k - 1)) =
        (-1 : ℤ) ^ k * ((2 : ℤ) ^ k * (2 : ℤ) ^ (E - k - 1)) * m by ring,
      ← pow_add, show k + (E - k - 1) = E - 1 by omega]
  rw [mul_add, hexp, mul_comm m ((2 : ℤ) ^ (E - 1))]
  exact Int.ModEq.add_left _ (neg_one_pow_mul_two_pow_pred hE m)

private lemma dvd_sub_of_modEq_add_mul {a b s : ℤ} {m n : ℕ} (hmn : m ≤ n)
    (h : a ≡ b + s * (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ n]) : (2 : ℤ) ^ m ∣ a - b := by
  have hd := Int.ModEq.dvd (h.of_dvd (pow_dvd_pow (2 : ℤ) hmn))
  rw [show a - b = s * (2 : ℤ) ^ m - ((b + s * (2 : ℤ) ^ m) - a) by ring]
  exact dvd_sub (dvd_mul_left _ _) hd

private lemma polyTopCoeff_mul_modEq {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    {k m : ℕ} (hk : 1 ≤ k) (hdiv : ∀ j ∈ Icc 1 (k - 1), (2 : ℤ) ^ m ∣ polyTopCoeff q j) :
    polyTopCoeff (p * q) k ≡ polyTopCoeff p k + polyTopCoeff q k [ZMOD (2 : ℤ) ^ m] := by
  rw [polyTopCoeff_mul_of_natDegree_add (hp.natDegree_mul hq) k]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show range 2 = {0, 1} by decide, sum_insert (by decide), sum_singleton,
      polyTopCoeff_monic_zero hp, polyTopCoeff_monic_zero hq]; ring_nf; rfl
  · have hrange : range (k + 1) = insert 0 (insert k (Icc 1 (k - 1))) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp only [mem_insert, mem_Icc, not_or]; omega),
      sum_insert (by simp only [mem_Icc]; omega), Nat.sub_zero, Nat.sub_self,
      polyTopCoeff_monic_zero hp, polyTopCoeff_monic_zero hq, one_mul, mul_one, ← add_assoc]
    have hmid : (2 : ℤ) ^ m ∣ ∑ j ∈ Icc 1 (k - 1), polyTopCoeff p j * polyTopCoeff q (k - j) :=
      Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (hdiv (k - j) (mem_Icc.mpr
        ⟨by have := (mem_Icc.mp hj).2; omega, by have := (mem_Icc.mp hj).1; omega⟩)) _
    rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hmid using 1; ring

private lemma polyTopCoeff_mul_shift_modEq {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    {E : ℕ} (g : ℕ → ℤ)
    (hq_mod : ∀ j ∈ Icc 1 (E - 1), polyTopCoeff q j ≡ g j [ZMOD (2 : ℤ) ^ (E - j)])
    (hg_dvd : ∀ j ∈ Icc 1 (E - 1), (2 : ℤ) ^ (E - j - 1) ∣ g j)
    {k : ℕ} (hk : k ∈ Icc 1 (E - 1)) :
    polyTopCoeff (p * q) k ≡ polyTopCoeff p k + g k [ZMOD (2 : ℤ) ^ (E - k)] := by
  have hk_mem := mem_Icc.mp hk
  have hdiv : ∀ j ∈ Icc 1 (k - 1), (2 : ℤ) ^ (E - k) ∣ polyTopCoeff q j := fun j hj ↦ by
    have hj_mem := mem_Icc.mp hj
    have hj_icc : j ∈ Icc 1 (E - 1) := mem_Icc.mpr ⟨hj_mem.1, by omega⟩
    have hsub := (hq_mod j hj_icc).of_dvd (pow_dvd_pow (2 : ℤ) (by omega : E - j - 1 ≤ E - j))
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : E - k ≤ E - j - 1))
      ((Int.ModEq.dvd_iff hsub).mpr (hg_dvd j hj_icc))
  exact (polyTopCoeff_mul_modEq hp hq hk_mem.1 hdiv).trans (Int.ModEq.add_left _ (hq_mod k hk))

private lemma polyTopCoeff_charpoly_sum_shift_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph U) (H : SimpleGraph V) {E : ℕ} (g : ℕ → ℤ)
    (hH : ∀ j ∈ Icc 1 (E - 1),
      polyTopCoeff (H.toDigraph.adjMatrix ℤ).charpoly j ≡ g j [ZMOD (2 : ℤ) ^ (E - j)])
    (hg_dvd : ∀ j ∈ Icc 1 (E - 1), (2 : ℤ) ^ (E - j - 1) ∣ g j)
    {k : ℕ} (hk : k ∈ Icc 1 (E - 1)) :
    polyTopCoeff ((G ⊕g H).toDigraph.adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k + g k [ZMOD (2 : ℤ) ^ (E - k)] := by
  rw [charpoly_adjMatrix_sum]
  exact polyTopCoeff_mul_shift_modEq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    g hH hg_dvd hk

private lemma polyTopCoeff_graphCopies_shift_modEq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {E : ℕ} (g : ℕ → ℤ)
    (hH : ∀ j ∈ Icc 1 (E - 1),
      polyTopCoeff (H.toDigraph.adjMatrix ℤ).charpoly j ≡ g j [ZMOD (2 : ℤ) ^ (E - j)])
    (hg_dvd : ∀ j ∈ Icc 1 (E - 1), (2 : ℤ) ^ (E - j - 1) ∣ g j) (d : ℕ) :
    ∀ k ∈ Icc 1 (E - 1),
      polyTopCoeff ((graphCopies d H).toDigraph.adjMatrix ℤ).charpoly k ≡
        (d : ℤ) * g k [ZMOD (2 : ℤ) ^ (E - k)] := by
  induction d with
  | zero =>
    intro k hk; rw [mem_Icc] at hk
    rw [charpoly_graphCopies, pow_zero, polyTopCoeff_of_gt (by simp; omega)]; simp
  | succ d ih =>
    intro k hk; rw [charpoly_graphCopies, pow_succ]
    have hmul := polyTopCoeff_mul_shift_modEq
      ((Matrix.charpoly_monic (H.toDigraph.adjMatrix ℤ)).pow d)
      (Matrix.charpoly_monic (H.toDigraph.adjMatrix ℤ)) g hH hg_dvd hk
    have ih' : polyTopCoeff ((H.toDigraph.adjMatrix ℤ).charpoly ^ d) k ≡
        (d : ℤ) * g k [ZMOD (2 : ℤ) ^ (E - k)] := by simpa [charpoly_graphCopies] using ih k hk
    refine hmul.trans ((ih'.add_right _).trans ?_); push_cast; rw [add_mul, one_mul]


/-! ### Private base-graph and coefficient-link helpers -/

private lemma polyTopCoeff_charpoly_pmOneMatrixOfGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : polyTopCoeff (pmOneMatrixOfGraph G).charpoly 2 = 0 := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap φ.symm G
  have hmat : Matrix.reindex φ φ (pmOneMatrixOfGraph G) = pmOneMatrixOfGraph G' := by
    classical
    ext u v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← pmOneMatrixOfDigraph_toDigraph,
      ← pmOneMatrixOfDigraph_toDigraph, pmOneMatrixOfDigraph_apply, pmOneMatrixOfDigraph_apply]
    simp [G']
  rw [← Matrix.charpoly_reindex φ (pmOneMatrixOfGraph G), hmat]
  exact polyTopCoeff_charpoly_symm_two (pmOneMatrixOfGraph_mem_symmUnitDiagPmOneMatrices G')

private lemma adjMatrix_bot (V : Type*) : (⊥ : SimpleGraph V).toDigraph.adjMatrix ℤ = 0 := by
  classical ext u v; rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply]; simp

private lemma charpoly_zero_fin (m : ℕ) : (0 : Matrix (Fin m) (Fin m) ℤ).charpoly = X ^ m := by
  rw [Matrix.charpoly, show Matrix.charmatrix (0 : Matrix (Fin m) (Fin m) ℤ) =
    Matrix.diagonal fun _ : Fin m ↦ (X : ℤ[X]) by ext i j; by_cases h : i = j <;> simp [h],
    Matrix.det_diagonal, prod_const, card_fin]

private lemma charpoly_bot_fin (m : ℕ) :
    ((⊥ : SimpleGraph (Fin m)).toDigraph.adjMatrix ℤ).charpoly = X ^ m := by
  rw [adjMatrix_bot, charpoly_zero_fin]

private lemma walkSum_bot_fin (m k : ℕ) :
    walkSum ((⊥ : SimpleGraph (Fin m)).toDigraph.adjMatrix ℤ) k =
      if k = 0 then (m : ℤ) else 0 := by
  rw [adjMatrix_bot]; rcases eq_or_ne k 0 with rfl | hk
  · simp [walkSum_zero]
  · simp [hk, walkSum_zero_matrix (Nat.pos_of_ne_zero hk)]

private lemma polyTopCoeff_pmOneMatrixOfGraph_bot (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    polyTopCoeff (pmOneMatrixOfGraph (⊥ : SimpleGraph (Fin n))).charpoly k = 0 := by
  rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph _ (by omega : 1 ≤ k)]
  have hch : ∀ j : ℕ, 1 ≤ j →
      polyTopCoeff ((⊥ : SimpleGraph (Fin n)).toDigraph.adjMatrix ℤ).charpoly j = 0 := by
    intro j hj; rw [charpoly_bot_fin]
    by_cases hjn : j ≤ n
    · rw [polyTopCoeff_of_le (by simp [hjn]), natDegree_X_pow, coeff_X_pow,
        ite_eq_right_iff.mpr (by omega)]
    · exact polyTopCoeff_of_gt (by simp; omega)
  have hsum : ∑ i ∈ Icc 1 k,
      polyTopCoeff ((⊥ : SimpleGraph (Fin n)).toDigraph.adjMatrix ℤ).charpoly (k - i) *
        walkSum ((⊥ : SimpleGraph (Fin n)).toDigraph.adjMatrix ℤ) (i - 1) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_; rw [mem_Icc] at hi
    rcases eq_or_lt_of_le hi.2 with rfl | hilt
    · rw [walkSum_bot_fin, ite_eq_right_iff.mpr (by omega), mul_zero]
    · rw [hch (k - i) (by omega), zero_mul]
  rw [hch k (by omega), hsum, mul_zero, mul_zero, add_zero]

private lemma adjMatrix_pathGraph_one : (SimpleGraph.pathGraph 1).toDigraph.adjMatrix ℤ = 0 := by
  classical ext u v; fin_cases u; fin_cases v
  rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply]; simp

private lemma polyTopCoeff_pmOneMatrixOfGraph_pad_P1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m e k : ℕ} (he : 2 ≤ e) (hm : (2 : ℤ) ^ (e - 2) ∣ (m : ℤ))
    (hk2 : 2 ≤ k) :
    polyTopCoeff
        (pmOneMatrixOfGraph (G ⊕g graphCopies m (SimpleGraph.pathGraph 1))).charpoly k ≡
      polyTopCoeff (pmOneMatrixOfGraph G).charpoly k [ZMOD (2 : ℤ) ^ e] := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph_two, polyTopCoeff_charpoly_pmOneMatrixOfGraph_two]
  · have hc : ∀ j, polyTopCoeff ((G ⊕g graphCopies m
        (SimpleGraph.pathGraph 1)).toDigraph.adjMatrix ℤ).charpoly j =
        polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j := fun j ↦ by
      rw [charpoly_adjMatrix_sum, charpoly_graphCopies, adjMatrix_pathGraph_one,
        charpoly_zero_fin 1, ← pow_mul, one_mul]
      exact polyTopCoeff_mul_X_pow (Matrix.charpoly_monic _).ne_zero m j
    have hw : ∀ j, walkSum ((graphCopies m (SimpleGraph.pathGraph 1)).toDigraph.adjMatrix ℤ) j =
        if j = 0 then (m : ℤ) else 0 := fun j ↦ by
      rw [walkSum_graphCopies, adjMatrix_pathGraph_one]
      rcases eq_or_ne j 0 with rfl | hj
      · simp [walkSum_zero]
      · simp [hj, walkSum_zero_matrix (Nat.pos_of_ne_zero hj)]
    rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph _ (by omega : 1 ≤ k),
      polyTopCoeff_charpoly_pmOneMatrixOfGraph G (by omega : 1 ≤ k), hc k]
    refine Int.ModEq.add_left _ ?_
    have hIcc : Icc 1 k = insert 1 (Icc 2 k) := by ext i; simp only [mem_Icc, mem_insert]; omega
    have hsum : ∑ i ∈ Icc 1 k, polyTopCoeff ((G ⊕g graphCopies m
          (SimpleGraph.pathGraph 1)).toDigraph.adjMatrix ℤ).charpoly (k - i) *
          walkSum ((G ⊕g graphCopies m (SimpleGraph.pathGraph 1)).toDigraph.adjMatrix ℤ) (i - 1) =
        (∑ i ∈ Icc 1 k, polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i) *
          walkSum (G.toDigraph.adjMatrix ℤ) (i - 1)) +
          polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - 1) * (m : ℤ) := by
      rw [hIcc, sum_insert (by simp), sum_insert (by simp)]
      simp only [hc, walkSum_adjMatrix_sum, hw, Nat.sub_self, ite_true]
      rw [sum_congr rfl fun i hi ↦ by
        rw [ite_eq_right_iff.mpr (by have := (mem_Icc.mp hi).1; omega), add_zero]]
      ring
    rw [hsum, mul_add, Int.modEq_iff_dvd, show ∀ a b : ℤ, a - (a + b) = -b by intros; ring,
      dvd_neg, show (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
        (polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - 1) * (m : ℤ)) =
        ((2 : ℤ) ^ (k - 1) * (m : ℤ)) *
          ((-1 : ℤ) ^ k * polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - 1)) by ring]
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e ≤ (k - 1) + (e - 2)))
      (by rw [pow_add]; exact mul_dvd_mul_left _ hm)) _

private lemma modEq_mul_shift_two_pow {cΓ cG wΓ wG s : ℤ} {k E : ℕ} (hE : 1 ≤ E)
    (hk : 1 ≤ k) (hke : k ≤ E)
    (hc : cΓ ≡ cG + s * (2 : ℤ) ^ (E - k) [ZMOD (2 : ℤ) ^ (E - (k - 1))])
    (hw : wΓ ≡ wG [ZMOD (2 : ℤ) ^ (E - (k - 1))]) :
    (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (cΓ * wΓ) ≡
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (cG * wG) + (wG * s) * (2 : ℤ) ^ (E - 1)
        [ZMOD (2 : ℤ) ^ E] := by
  have hw' := (int_modEq_mul_two_pow hw (dvd_refl ((2 : ℤ) ^ (k - 1)))).mul_left
    ((-1 : ℤ) ^ k * cΓ)
  have hc' := (int_modEq_mul_two_pow hc (dvd_refl ((2 : ℤ) ^ (k - 1)))).mul_left
    ((-1 : ℤ) ^ k * wG)
  rw [show (k - 1) + (E - (k - 1)) = E by omega] at hw' hc'
  have h1 : (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (cΓ * wΓ) ≡
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (cΓ * wG) [ZMOD (2 : ℤ) ^ E] := by
    convert hw' using 1 <;> ring
  have hexp : (-1 : ℤ) ^ k * wG * ((2 : ℤ) ^ (k - 1) * (s * (2 : ℤ) ^ (E - k))) =
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (E - 1) * (wG * s) := by
    rw [show (2 : ℤ) ^ (k - 1) * (s * (2 : ℤ) ^ (E - k)) =
      ((2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (E - k)) * s by ring, ← pow_add,
      show (k - 1) + (E - k) = E - 1 by omega]; ring
  have h2 : (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (cΓ * wG) ≡
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) * (cG * wG) +
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (E - 1) * (wG * s) [ZMOD (2 : ℤ) ^ E] := by
    convert hc' using 1
    · ring
    · rw [mul_add, mul_add, hexp]; ring
  exact h1.trans (h2.trans (Int.ModEq.add_left _
    (by rw [mul_comm (wG * s)]; exact neg_one_pow_mul_two_pow_pred hE _)))

private lemma pmOne_charpoly_prefix_link_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph U) (Γ : SimpleGraph V)
    {E k r : ℕ} (hk3 : 3 ≤ k) (hke : k ≤ E - 1) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (shift : ℕ → ℤ)
    (hc : ∀ j ∈ Icc 1 (E - 1),
      polyTopCoeff (Γ.toDigraph.adjMatrix ℤ).charpoly j ≡
        polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j +
          shift j * (2 : ℤ) ^ (E - j - 1) [ZMOD (2 : ℤ) ^ (E - j)])
    (hw : ∀ j ∈ Icc 0 (r - 1),
      walkSum (Γ.toDigraph.adjMatrix ℤ) j ≡
        walkSum (G.toDigraph.adjMatrix ℤ) j [ZMOD (2 : ℤ) ^ (E - (k - 1))]) :
    (-2 : ℤ) ^ k * polyTopCoeff (Γ.toDigraph.adjMatrix ℤ).charpoly k +
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 r,
            polyTopCoeff (Γ.toDigraph.adjMatrix ℤ).charpoly (k - i) *
              walkSum (Γ.toDigraph.adjMatrix ℤ) (i - 1) ≡
      (-2 : ℤ) ^ k * polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k +
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 r,
            polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i) *
              walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) +
        (shift k + walkSum (G.toDigraph.adjMatrix ℤ) 0 * shift (k - 1)) * (2 : ℤ) ^ (E - 1)
      [ZMOD (2 : ℤ) ^ E] := by
  have hE : 1 ≤ E := by omega
  have hlead := negTwoPow_mul_modEq hE hke (hc k (mem_Icc.mpr ⟨by omega, hke⟩))
  have hIcc : Icc 1 r = insert 1 (Icc 2 r) := by ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, sum_insert (by simp), sum_insert (by simp), mul_add, mul_add]
  have htail : (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
      ∑ i ∈ Icc 2 r, polyTopCoeff (Γ.toDigraph.adjMatrix ℤ).charpoly (k - i) *
        walkSum (Γ.toDigraph.adjMatrix ℤ) (i - 1) ≡
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
        ∑ i ∈ Icc 2 r, polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i) *
          walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) [ZMOD (2 : ℤ) ^ E] := by
    rw [Int.modEq_iff_dvd, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
    refine dvd_mul_of_dvd_right ?_ _; rw [Finset.mul_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_; rw [mem_Icc] at hi; have hik : i ≤ k := hi.2.trans hrk
    set cΓ := polyTopCoeff (Γ.toDigraph.adjMatrix ℤ).charpoly (k - i)
    set cG := polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i)
    set wΓ := walkSum (Γ.toDigraph.adjMatrix ℤ) (i - 1)
    set wG := walkSum (G.toDigraph.adjMatrix ℤ) (i - 1)
    rw [show (2 : ℤ) ^ (k - 1) * (cG * wG - cΓ * wΓ) =
        (2 : ℤ) ^ (k - 1) * (cG - cΓ) * wΓ + (2 : ℤ) ^ (k - 1) * cG * (wG - wΓ) by ring]
    refine dvd_add ?_ ?_
    · rcases eq_or_lt_of_le hik with rfl | hilt
      · simp [cΓ, cG, polyTopCoeff_monic_zero (Matrix.charpoly_monic _)]
      · have hc_dvd : (2 : ℤ) ^ (E - (k - i) - 1) ∣ cG - cΓ := by
          rw [show cG - cΓ = -(cΓ - cG) by ring, dvd_neg]
          exact dvd_sub_of_modEq_add_mul (by omega) (hc (k - i) (mem_Icc.mpr ⟨by omega, by omega⟩))
        have hw_dvd : (2 : ℤ) ∣ wΓ := two_dvd_walkSum_adjMatrix Γ (by omega)
        rw [mul_assoc]
        exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : E ≤ (k - 1) + (E - (k - i) - 1 + 1)))
          (by rw [pow_add, pow_add, pow_one]; exact mul_dvd_mul_left _ (mul_dvd_mul hc_dvd hw_dvd))
    · have hw_dvd := Int.ModEq.dvd (hw (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [show (2 : ℤ) ^ (k - 1) * cG * (wG - wΓ) = cG * ((2 : ℤ) ^ (k - 1) * (wG - wΓ)) by ring,
        show E = (k - 1) + (E - (k - 1)) by omega, pow_add]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hw_dvd) _
  have hc1 := hc (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [show E - (k - 1) - 1 = E - k by omega] at hc1
  have h1 := modEq_mul_shift_two_pow hE (by omega) (by omega) hc1
    (hw 0 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  refine (hlead.add (h1.add htail)).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
  simp only [Nat.sub_self]; ring

/-! ### Shift lemmas (`lem:shift_graph` & `lem:shift_graphII`) -/

/-- Adjoining an `(e, f)`-lift graph of type I shifts `c_k(A(G))` by `2^(e - f - 1)` when `k = f`
and `0` otherwise modulo `2^(e - k)`. -/
theorem polyTopCoeff_charpoly_sum_liftGraphTypeI_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph U) {Λ : SimpleGraph V} {e f : ℕ}
    (hΛ : IsLiftGraphTypeI Λ e f) {k : ℕ} (hk : k ∈ Icc 1 (e - 1)) :
    polyTopCoeff ((G ⊕g Λ).toDigraph.adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k +
        (if k = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)] := by
  rw [isLiftGraphTypeI_def] at hΛ
  exact polyTopCoeff_charpoly_sum_shift_modEq G Λ _ hΛ.2.2.2.2 (fun j _ ↦ by
    split_ifs with hjf <;> [exact (hjf ▸ dvd_refl _); exact dvd_zero _]) hk

/-- Adjoining an `(e, f)`-lift graph of type I preserves walk sums modulo `2^(e - 2)`. -/
theorem walkSum_sum_liftGraphTypeI_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph U) {Λ : SimpleGraph V} {e f : ℕ}
    (hΛ : IsLiftGraphTypeI Λ e f) (k : ℕ) :
    walkSum ((G ⊕g Λ).toDigraph.adjMatrix ℤ) k ≡
      walkSum (G.toDigraph.adjMatrix ℤ) k [ZMOD (2 : ℤ) ^ (e - 2)] := by
  rw [isLiftGraphTypeI_def] at hΛ; rw [walkSum_adjMatrix_sum, Int.modEq_iff_dvd]
  simpa using dvd_neg.mpr (hΛ.2.2.2.1 k)

/-- Adjoining `d` disjoint copies of an `(e, f)`-lift graph of type I shifts `c_k(A(G))` by
`d * (if k = f then 2^(e - f - 1) else 0)` modulo `2^(e - k)`. -/
theorem polyTopCoeff_charpoly_sum_graphCopies_liftGraphTypeI_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph U) {Λ : SimpleGraph V} {e f : ℕ} (hΛ : IsLiftGraphTypeI Λ e f)
    (d : ℕ) {k : ℕ} (hk : k ∈ Icc 1 (e - 1)) :
    polyTopCoeff ((G ⊕g graphCopies d Λ).toDigraph.adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k +
        (if k = f then (d : ℤ) * (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)] := by
  have h1b := (isLiftGraphTypeI_def Λ e f).mp hΛ |>.2.2.2.2
  have hg : ∀ j ∈ Icc 1 (e - 1),
      (2 : ℤ) ^ (e - j - 1) ∣ (if j = f then (2 : ℤ) ^ (e - f - 1) else 0) :=
    fun j _ ↦ by split_ifs with hjf <;> [exact (hjf ▸ dvd_refl _); exact dvd_zero _]
  have hcop := polyTopCoeff_graphCopies_shift_modEq Λ _ h1b hg d
  simpa [mul_ite, mul_zero] using polyTopCoeff_charpoly_sum_shift_modEq G (graphCopies d Λ) _
    hcop (fun j hj ↦ dvd_mul_of_dvd_right (hg j hj) _) hk

/-- Adjoining `d` disjoint copies of an `(e, f)`-lift graph of type I preserves walk sums modulo
`2^(e - 2)`. -/
theorem walkSum_sum_graphCopies_liftGraphTypeI_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph U) {Λ : SimpleGraph V} {e f : ℕ} (hΛ : IsLiftGraphTypeI Λ e f)
    (d k : ℕ) :
    walkSum ((G ⊕g graphCopies d Λ).toDigraph.adjMatrix ℤ) k ≡
      walkSum (G.toDigraph.adjMatrix ℤ) k [ZMOD (2 : ℤ) ^ (e - 2)] := by
  rw [isLiftGraphTypeI_def] at hΛ
  rw [walkSum_adjMatrix_sum, walkSum_graphCopies, Int.modEq_iff_dvd]
  simpa using dvd_neg.mpr (dvd_mul_of_dvd_right (hΛ.2.2.2.1 k) (d : ℤ))

/-- Adjoining an `e`-lift graph of type II preserves `c_k(A(G))` modulo `2^(e + 2 - k)` for
`k ∈ Icc 1 (e + 1)`. -/
theorem polyTopCoeff_charpoly_sum_liftGraphTypeII_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph U) {Λ : SimpleGraph V} {e : ℕ}
    (_he : 1 ≤ e) (hΛ : IsLiftGraphTypeII Λ e) {k : ℕ} (hk : k ∈ Icc 1 (e + 1)) :
    polyTopCoeff ((G ⊕g Λ).toDigraph.adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k [ZMOD (2 : ℤ) ^ (e + 2 - k)] := by
  rw [isLiftGraphTypeII_def] at hΛ
  simpa using polyTopCoeff_charpoly_sum_shift_modEq G Λ (E := e + 2) (fun _ ↦ 0)
    (fun j hj ↦ Int.modEq_zero_iff_dvd.mpr (hΛ.2 j hj)) (fun _ _ ↦ dvd_zero _) hk

/-- Adjoining an `e`-lift graph of type II shifts the `k`-step walk sum of `A(G)` by `2` when
`k = e` and `0` otherwise, modulo `2^(e + 2 - k)` for `k ∈ Icc 0 e`. -/
theorem walkSum_sum_liftGraphTypeII_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (G : SimpleGraph U) {Λ : SimpleGraph V} {e : ℕ}
    (_he : 1 ≤ e) (hΛ : IsLiftGraphTypeII Λ e) {k : ℕ} (hk : k ∈ Icc 0 e) :
    walkSum ((G ⊕g Λ).toDigraph.adjMatrix ℤ) k ≡
      walkSum (G.toDigraph.adjMatrix ℤ) k +
        (if k = e then 2 else 0) [ZMOD (2 : ℤ) ^ (e + 2 - k)] := by
  rw [isLiftGraphTypeII_def] at hΛ; rw [walkSum_adjMatrix_sum]
  exact Int.ModEq.add_left _ (hΛ.1 k hk)

/-- Adjoining `d` disjoint copies of an `e`-lift graph of type II preserves `c_k(A(G))` modulo
`2^(e + 2 - k)` for `k ∈ Icc 1 (e + 1)`. -/
theorem polyTopCoeff_charpoly_sum_graphCopies_liftGraphTypeII_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph U) {Λ : SimpleGraph V} {e : ℕ} (_he : 1 ≤ e)
    (hΛ : IsLiftGraphTypeII Λ e) (d : ℕ) {k : ℕ} (hk : k ∈ Icc 1 (e + 1)) :
    polyTopCoeff ((G ⊕g graphCopies d Λ).toDigraph.adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k [ZMOD (2 : ℤ) ^ (e + 2 - k)] := by
  rw [isLiftGraphTypeII_def] at hΛ
  have hcop := polyTopCoeff_graphCopies_shift_modEq Λ (E := e + 2) (fun _ ↦ 0)
    (fun j hj ↦ Int.modEq_zero_iff_dvd.mpr (hΛ.2 j hj)) (fun _ _ ↦ dvd_zero _) d
  simpa using polyTopCoeff_charpoly_sum_shift_modEq G (graphCopies d Λ) (E := e + 2)
    (fun _ ↦ 0) (fun j hj ↦ by simpa using hcop j hj) (fun _ _ ↦ dvd_zero _) hk

/-- Adjoining `d` disjoint copies of an `e`-lift graph of type II shifts the `k`-step walk sum by
`(if k = e then 2 * d else 0)` modulo `2^(e + 2 - k)` for `k ∈ Icc 0 e`. -/
theorem walkSum_sum_graphCopies_liftGraphTypeII_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph U) {Λ : SimpleGraph V} {e : ℕ} (_he : 1 ≤ e)
    (hΛ : IsLiftGraphTypeII Λ e) (d : ℕ) {k : ℕ} (hk : k ∈ Icc 0 e) :
    walkSum ((G ⊕g graphCopies d Λ).toDigraph.adjMatrix ℤ) k ≡
      walkSum (G.toDigraph.adjMatrix ℤ) k +
        (if k = e then 2 * (d : ℤ) else 0) [ZMOD (2 : ℤ) ^ (e + 2 - k)] := by
  rw [isLiftGraphTypeII_def] at hΛ; rw [walkSum_adjMatrix_sum, walkSum_graphCopies]
  refine Int.ModEq.add_left _ ?_; have hmod := (hΛ.1 k hk).mul_left (d : ℤ)
  by_cases hke : k = e
  · subst hke; simpa [mul_comm] using hmod
  · simpa [hke] using hmod

/-! ### Example `2^(e - 2) P_2` and vertex lifting (`ex:P2P2` & `pro:lifting_vertices`) -/

private def graphCopies_two_mul_iso {V : Type*} {t : ℕ} (ht : 0 < t) (G : SimpleGraph V) :
    graphCopies (2 * t) G ≃g graphCopies 2 (graphCopies t G) where
  toFun := fun ⟨i, v⟩ ↦ ⟨⟨i.1 / t, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
    ⟨⟨i.1 % t, Nat.mod_lt _ ht⟩, v⟩⟩
  invFun := fun ⟨a, b, v⟩ ↦ ⟨⟨a.1 * t + b.1, by nlinarith [a.isLt, b.isLt]⟩, v⟩
  left_inv := fun ⟨i, v⟩ ↦ by
    dsimp; congr 1; ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod i.1 t
  right_inv := fun ⟨a, b, v⟩ ↦ by
    dsimp
    have ha : (a.1 * t + b.1) / t = a.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt b.isLt, zero_add]
    have hb : (a.1 * t + b.1) % t = b.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    simp [ha, hb]
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [graphCopies_def, SimpleGraph.disjointUnion_adj, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨h1, h2, hadj⟩
      have hdiv : i.1 / t = j.1 / t := congrArg Fin.val h1
      have hmod : i.1 % t = j.1 % t := by simpa [eqRec_eq_cast] using congrArg Fin.val h2
      have hij : i = j := Fin.ext
        (by rw [← Nat.div_add_mod i.1 t, ← Nat.div_add_mod j.1 t, hdiv, hmod])
      subst hij; exact ⟨rfl, by simpa [eqRec_eq_cast] using hadj⟩
    · rintro ⟨hij, hadj⟩; subst hij; exact ⟨rfl, rfl, by simpa using hadj⟩

/-- For `e ≥ 3`, `2^(e - 2) P_2` is an `(e + 1, 2)`-lift graph of type I. -/
theorem isLiftGraphTypeI_two_pow_P2 {e : ℕ} (he : 3 ≤ e) :
    IsLiftGraphTypeI (graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)) (e + 1) 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' he; clear he
  rw [show t + 3 - 2 = t + 1 by omega, show t + 3 + 1 = t + 4 by omega]
  induction t with
  | zero => simpa using isLiftGraphTypeI_two_copies_P2
  | succ t ih =>
    rw [pow_succ']
    exact isLiftGraphTypeI_of_iso (graphCopies_two_mul_iso (Nat.two_pow_pos _) _).symm
      (isLiftGraphTypeI_two_copies ih)

private lemma adjMatrix_pathGraph_two :
    (SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ = !![0, 1; 1, 0] := by
  classical ext i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

private lemma walkSum_pathGraph_two_aux (k : ℕ) :
    walkSum ((SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ) k = 2 := by
  have hmul : (SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ *ᵥ onesVec (Fin 2) =
      onesVec (Fin 2) := by
    rw [adjMatrix_pathGraph_two]; ext v; fin_cases v <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply]
  have hpow : ((SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin 2) =
      onesVec (Fin 2) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hmul, ih]
  rw [walkSum_def, hpow, dotProduct, Fin.sum_univ_two]; simp

/-- For `e ≥ 3` and `k : ℕ`, the `k`-step walk sum of `2^(e - 2) P_2` equals `2^(e - 1)`. -/
theorem walkSum_two_pow_P2 {e : ℕ} (he : 3 ≤ e) (k : ℕ) :
    walkSum ((graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)).toDigraph.adjMatrix ℤ) k =
      (2 : ℤ) ^ (e - 1) := by
  rw [walkSum_graphCopies, walkSum_pathGraph_two_aux]; push_cast; rw [← pow_succ]; congr 1; omega

/-- For `e ≥ 3` and `k ∈ Icc 1 e`, `c_k(A(2^(e - 2) P_2))` is `2^(e - 2)` if `k = 2` and `0`
otherwise modulo `2^(e + 1 - k)`. -/
theorem polyTopCoeff_two_pow_P2_modEq {e : ℕ} (he : 3 ≤ e) {k : ℕ} (hk : k ∈ Icc 1 e) :
    polyTopCoeff ((graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)).toDigraph.adjMatrix
        ℤ).charpoly k ≡
      (if k = 2 then (2 : ℤ) ^ (e - 2) else 0) [ZMOD (2 : ℤ) ^ (e + 1 - k)] := by
  have hΛ := (isLiftGraphTypeI_def _ _ _).mp (isLiftGraphTypeI_two_pow_P2 he)
  have hk_mem := mem_Icc.mp hk
  have hmod := hΛ.2.2.2.2 k (mem_Icc.mpr ⟨hk_mem.1, by omega⟩)
  rwa [show e + 1 - 2 - 1 = e - 2 by omega] at hmod

/-- Padding `G` by `2^e` copies of `P_1` yields a tuple in `C_{e+1}(S_{n + 2^e})` matching
`c_k(J - 2 A(G))` for `k ∈ Icc 2 e` (with `0` at `k = 2`). -/
theorem charpolyResidue_sum_two_pow_P1_mem {e n : ℕ} (he : 3 ≤ e) (G : SimpleGraph (Fin n)) :
    ∃ c_last : ℤ,
      (fun i : Icc 2 (e + 1) ↦
        if (i : ℕ) = 2 then (0 : ZMod (2 ^ (e + 1)))
        else if (i : ℕ) ≤ e then
          ((polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ (e + 1)))
        else (c_last : ZMod (2 ^ (e + 1)))) ∈
        charpolyModSet (e + 1) (symmUnitDiagPmOneMatrices (n + 2 ^ e)) := by
  let Γ₀ := G ⊕g graphCopies (2 ^ e) (SimpleGraph.pathGraph 1)
  have hcard : Fintype.card (Fin n ⊕ Σ _ : Fin (2 ^ e), Fin 1) = n + 2 ^ e := by simp
  refine ⟨polyTopCoeff (pmOneMatrixOfGraph Γ₀).charpoly (e + 1), ?_⟩
  convert charpolyResidue_of_graph_mem_charpolyModSet Γ₀ hcard (e + 1) using 1
  ext i; have hi := mem_Icc.mp i.2
  by_cases hi2 : (i : ℕ) = 2
  · simp [hi2, polyTopCoeff_charpoly_pmOneMatrixOfGraph_two Γ₀]
  · have hpad := polyTopCoeff_pmOneMatrixOfGraph_pad_P1 G (e := e + 1) (m := 2 ^ e)
      (by omega) (pow_dvd_pow (2 : ℤ) (by omega)) hi.1
    by_cases hie : (i : ℕ) ≤ e
    · simp only [hi2, ↓reduceIte, hie]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa using hpad.symm)
    · simp only [hi2, hie, ↓reduceIte]; rw [show (i : ℕ) = e + 1 by omega]

/-- Walk-sum formula for `G ⊕g 2^(e - 2) P_2`. -/
theorem walkSum_sum_two_pow_P2 {e n : ℕ} (he : 3 ≤ e) (G : SimpleGraph (Fin n)) (k : ℕ) :
    walkSum ((G ⊕g graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)).toDigraph.adjMatrix ℤ) k =
      walkSum (G.toDigraph.adjMatrix ℤ) k + (2 : ℤ) ^ (e - 1) := by
  rw [walkSum_adjMatrix_sum, walkSum_two_pow_P2 he k]

/-- Adjacency characteristic-polynomial congruence for `G ⊕g 2^(e - 2) P_2` modulo `2^(e + 1)`. -/
theorem two_mul_polyTopCoeff_adjMatrix_sum_two_pow_P2_modEq {e n : ℕ} (he : 3 ≤ e)
    (G : SimpleGraph (Fin n)) {k : ℕ} (hk : k ∈ Icc 1 e) :
    (-2 : ℤ) ^ k *
        polyTopCoeff ((G ⊕g graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)).toDigraph.adjMatrix
          ℤ).charpoly k ≡
      (-2 : ℤ) ^ k * polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k +
        (if k = 2 then (2 : ℤ) ^ e else 0) [ZMOD (2 : ℤ) ^ (e + 1)] := by
  have hk_mem := mem_Icc.mp hk
  have hshift := polyTopCoeff_charpoly_sum_liftGraphTypeI_modEq G (isLiftGraphTypeI_two_pow_P2 he)
    (mem_Icc.mpr ⟨hk_mem.1, by omega⟩)
  by_cases hk2 : k = 2
  · subst hk2; simp only [↓reduceIte] at hshift ⊢
    rw [← one_mul ((2 : ℤ) ^ (e + 1 - 2 - 1))] at hshift
    have hmul := negTwoPow_mul_modEq (E := e + 1) (k := 2) (m := 1) (by omega) (by omega) hshift
    rw [one_mul, show e + 1 - 1 = e by omega] at hmul; exact hmul
  · simp only [hk2, ↓reduceIte] at hshift ⊢
    have hmul := negTwoPow_mul_modEq (E := e + 1) (k := k) (m := (0 : ℤ)) (by omega) hk_mem.2
      (by simpa using hshift)
    simpa using hmul

/-- Coefficient-link congruence for `G ⊕g 2^(e - 2) P_2` modulo `2^(e + 1)` when `n` is odd and
`k ∈ Icc 2 e`. -/
theorem polyTopCoeff_pmOneMatrixOfGraph_sum_two_pow_P2_modEq {e n : ℕ} (he : 3 ≤ e)
    (hn : Odd n) (G : SimpleGraph (Fin n)) {k : ℕ} (hk : k ∈ Icc 2 e) :
    polyTopCoeff (pmOneMatrixOfGraph
        (G ⊕g graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2))).charpoly k ≡
      polyTopCoeff (pmOneMatrixOfGraph G).charpoly k +
        (if k = 3 then (2 : ℤ) ^ e else 0) [ZMOD (2 : ℤ) ^ (e + 1)] := by
  let Γ' := G ⊕g graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)
  have hk_mem := mem_Icc.mp hk
  rcases eq_or_lt_of_le hk_mem.1 with rfl | hk3
  · rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph_two Γ',
      polyTopCoeff_charpoly_pmOneMatrixOfGraph_two G]; simp
  · rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph Γ' (by omega : 1 ≤ k),
      polyTopCoeff_charpoly_pmOneMatrixOfGraph G (by omega : 1 ≤ k)]
    have hc : ∀ j ∈ Icc 1 e,
        polyTopCoeff (Γ'.toDigraph.adjMatrix ℤ).charpoly j ≡
          polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j +
            (if j = 2 then (1 : ℤ) else 0) * (2 : ℤ) ^ (e + 1 - j - 1)
            [ZMOD (2 : ℤ) ^ (e + 1 - j)] := fun j hj ↦ by
      have hj_mem := mem_Icc.mp hj
      have hsh := polyTopCoeff_charpoly_sum_liftGraphTypeI_modEq G
        (isLiftGraphTypeI_two_pow_P2 he) (mem_Icc.mpr ⟨hj_mem.1, by omega⟩)
      dsimp [Γ']; by_cases hj2 : j = 2
      · subst hj2; simpa using hsh
      · simpa [hj2] using hsh
    have hlink := pmOne_charpoly_prefix_link_modEq G Γ' (E := e + 1) (k := k) (r := k)
      hk3 hk_mem.2 (by omega) le_rfl (fun j ↦ if j = 2 then 1 else 0) hc
      (fun j _ ↦ (walkSum_sum_liftGraphTypeI_modEq G (isLiftGraphTypeI_two_pow_P2 he) j).of_dvd
        (pow_dvd_pow (2 : ℤ) (by omega : e + 1 - (k - 1) ≤ e + 1 - 2)))
    refine hlink.trans (Int.ModEq.add_left _ ?_)
    rw [walkSum_zero, Fintype.card_fin, ite_eq_right_iff.mpr (by omega), zero_add]
    by_cases hk3eq : k = 3
    · subst hk3eq; simpa using odd_mul_two_pow_pred (by exact_mod_cast hn) (by omega : 1 ≤ e + 1)
    · simp [hk3eq, show k - 1 ≠ 2 by omega, Int.ModEq.refl]

/-- Realizing the `3`-shifted residue tuple in `C_{e+1}(S_{n + 2^(e - 1)})` via
`G ⊕g 2^(e - 2) P_2`. -/
theorem charpolyResidue_shifted_three_mem_half {e n : ℕ} (he : 3 ≤ e) (hn : Odd n)
    (G : SimpleGraph (Fin n)) :
    ∃ c_last : ℤ,
      (fun i : Icc 2 (e + 1) ↦
        if (i : ℕ) = 2 then (0 : ZMod (2 ^ (e + 1)))
        else if (i : ℕ) ≤ e then
          ((polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ) +
            (if (i : ℕ) = 3 then (2 : ℤ) ^ e else 0) : ℤ) : ZMod (2 ^ (e + 1)))
        else (c_last : ZMod (2 ^ (e + 1)))) ∈
        charpolyModSet (e + 1) (symmUnitDiagPmOneMatrices (n + 2 ^ (e - 1))) := by
  let Γ' := G ⊕g graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 2)
  have hcard : Fintype.card (Fin n ⊕ Σ _ : Fin (2 ^ (e - 2)), Fin 2) = n + 2 ^ (e - 1) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_fin,
      smul_eq_mul]
    rw [show 2 ^ (e - 2) * 2 = 2 ^ (e - 1) by rw [← pow_succ]; congr 1; omega]
  refine ⟨polyTopCoeff (pmOneMatrixOfGraph Γ').charpoly (e + 1), ?_⟩
  convert charpolyResidue_of_graph_mem_charpolyModSet Γ' hcard (e + 1) using 1
  ext i; have hi := mem_Icc.mp i.2
  by_cases hi2 : (i : ℕ) = 2
  · simp [hi2, polyTopCoeff_charpoly_pmOneMatrixOfGraph_two Γ']
  · by_cases hie : (i : ℕ) ≤ e
    · simp only [hi2, ↓reduceIte, hie]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (by simpa using (polyTopCoeff_pmOneMatrixOfGraph_sum_two_pow_P2_modEq he hn G
          (mem_Icc.mpr ⟨hi.1, hie⟩)).symm)
    · simp only [hi2, hie, ↓reduceIte]; rw [show (i : ℕ) = e + 1 by omega]

/-- Inclusion `C_e(S_n) ⊆ C_e(S_{n + 2^(e - 2)})` for all `n, e : ℕ`. -/
theorem charpolyModSet_symm_subset_add_two_pow (n e : ℕ) :
    charpolyModSet e (symmUnitDiagPmOneMatrices n) ⊆
      charpolyModSet e (symmUnitDiagPmOneMatrices (n + 2 ^ (e - 2))) := by
  intro t ht
  have hJ : ∀ m, allOnesMatrix (Fin m) ∈ symmUnitDiagPmOneMatrices m := fun m ↦ by
    rw [mem_symmUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff]
    exact ⟨⟨fun _ ↦ by simp, fun _ _ ↦ Or.inl (by simp)⟩, transpose_allOnesMatrix _⟩
  rcases le_or_gt e 1 with he1 | he2
  · refine mem_charpolyModSet.mpr ⟨allOnesMatrix _, hJ _, ?_⟩
    ext i; have hi := mem_Icc.mp i.2; omega
  · rcases eq_or_lt_of_le (by omega : 2 ≤ e) with rfl | he3
    · rw [mem_charpolyModSet] at ht; rcases ht with ⟨M, hM, rfl⟩
      refine mem_charpolyModSet.mpr ⟨allOnesMatrix _, hJ _, ?_⟩
      ext i; have hi := mem_Icc.mp i.2; have hi2 : (i : ℕ) = 2 := by omega
      simp [hi2, polyTopCoeff_charpoly_symm_two hM, polyTopCoeff_charpoly_symm_two (hJ _)]
    · rw [mem_charpolyModSet] at ht; rcases ht with ⟨M, hM, rfl⟩
      rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM with ⟨G, rfl⟩
      let Γ' := G ⊕g graphCopies (2 ^ (e - 2)) (SimpleGraph.pathGraph 1)
      have hcard : Fintype.card (Fin n ⊕ Σ _ : Fin (2 ^ (e - 2)), Fin 1) = n + 2 ^ (e - 2) := by
        simp
      convert charpolyResidue_of_graph_mem_charpolyModSet Γ' hcard e using 1
      ext i; have hi := mem_Icc.mp i.2; simp only [charpolyResidueTuple_apply]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (by simpa using (polyTopCoeff_pmOneMatrixOfGraph_pad_P1 G (e := e) (m := 2 ^ (e - 2))
          (by omega) (dvd_refl _) hi.1).symm)

/-- Iterated inclusion `C_e(S_n) ⊆ C_e(S_{n + q * 2^(e - 2)})` for all `n, e, q : ℕ`. -/
theorem charpolyModSet_symm_subset_add_mul_two_pow (n e q : ℕ) :
    charpolyModSet e (symmUnitDiagPmOneMatrices n) ⊆
      charpolyModSet e (symmUnitDiagPmOneMatrices (n + q * 2 ^ (e - 2))) := by
  induction q with
  | zero => rw [zero_mul, add_zero]
  | succ q ih =>
    rw [show n + (q + 1) * 2 ^ (e - 2) = (n + q * 2 ^ (e - 2)) + 2 ^ (e - 2) by ring]
    exact ih.trans (charpolyModSet_symm_subset_add_two_pow _ e)

/-- Realizing the `3`-shifted residue tuple in `C_{e+1}(S_{n + 2^e})`. -/
theorem charpolyResidue_shifted_three_mem {e n : ℕ} (he : 3 ≤ e) (hn : Odd n)
    (G : SimpleGraph (Fin n)) :
    ∃ c_last : ℤ,
      (fun i : Icc 2 (e + 1) ↦
        if (i : ℕ) = 2 then (0 : ZMod (2 ^ (e + 1)))
        else if (i : ℕ) ≤ e then
          ((polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ) +
            (if (i : ℕ) = 3 then (2 : ℤ) ^ e else 0) : ℤ) : ZMod (2 ^ (e + 1)))
        else (c_last : ZMod (2 ^ (e + 1)))) ∈
        charpolyModSet (e + 1) (symmUnitDiagPmOneMatrices (n + 2 ^ e)) := by
  rcases charpolyResidue_shifted_three_mem_half he hn G with ⟨c_last, hc⟩
  refine ⟨c_last, ?_⟩
  have hsub := charpolyModSet_symm_subset_add_two_pow (n + 2 ^ (e - 1)) (e + 1)
  have heq : n + 2 ^ (e - 1) + 2 ^ (e + 1 - 2) = n + 2 ^ e := by
    rw [show e + 1 - 2 = e - 1 by omega, add_assoc,
      show 2 ^ (e - 1) + 2 ^ (e - 1) = 2 * 2 ^ (e - 1) by ring, ← pow_succ',
      show e - 1 + 1 = e by omega]
  rw [heq] at hsub; exact hsub hc

/-- Any tuple in `C_e(S_n)` (`e ≥ 3`, `n` odd) admits a realizing graph `G` whose unshifted and
`3`-shifted lifts both lie in `C_{e+1}(S_{n + 2^e})`. -/
theorem ex_P2P2 {e n : ℕ} (he : 3 ≤ e) (hn : Odd n)
    {t : Icc 2 e → ZMod (2 ^ e)} (ht : t ∈ charpolyModSet e (symmUnitDiagPmOneMatrices n)) :
    ∃ G : SimpleGraph (Fin n),
      charpolyResidueTuple e (pmOneMatrixOfGraph G) = t ∧
      (∃ c₁ : ℤ,
        (fun i : Icc 2 (e + 1) ↦
          if (i : ℕ) = 2 then (0 : ZMod (2 ^ (e + 1)))
          else if (i : ℕ) ≤ e then
            ((polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ (e + 1)))
          else (c₁ : ZMod (2 ^ (e + 1)))) ∈
          charpolyModSet (e + 1) (symmUnitDiagPmOneMatrices (n + 2 ^ e))) ∧
      (∃ c₂ : ℤ,
        (fun i : Icc 2 (e + 1) ↦
          if (i : ℕ) = 2 then (0 : ZMod (2 ^ (e + 1)))
          else if (i : ℕ) ≤ e then
            ((polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ) +
              (if (i : ℕ) = 3 then (2 : ℤ) ^ e else 0) : ℤ) : ZMod (2 ^ (e + 1)))
          else (c₂ : ZMod (2 ^ (e + 1)))) ∈
          charpolyModSet (e + 1) (symmUnitDiagPmOneMatrices (n + 2 ^ e))) := by
  rw [mem_charpolyModSet] at ht; rcases ht with ⟨M, hM, rfl⟩
  rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM with ⟨G, rfl⟩
  exact ⟨G, rfl, charpolyResidue_sum_two_pow_P1_mem he G, charpolyResidue_shifted_three_mem he hn G⟩

/-! ### Inductive $2^{e-3}$ lower-bound steps (`lem:2em3below` & `lem:2em3belowEven`) -/

private def LiftVert (nf m : ℕ → ℕ) (lo : ℕ) : ℕ → Type
  | 0 => PEmpty
  | len + 1 => LiftVert nf m lo len ⊕ (Σ _ : Fin (m (lo + len)), Fin (nf (lo + len)))

private instance instFintypeLiftVert (nf m : ℕ → ℕ) (lo : ℕ) :
    ∀ len : ℕ, Fintype (LiftVert nf m lo len)
  | 0 => inferInstanceAs (Fintype PEmpty)
  | len + 1 =>
    let _ := instFintypeLiftVert nf m lo len
    inferInstanceAs (Fintype (LiftVert nf m lo len ⊕ _))

private instance instDecidableEqLiftVert (nf m : ℕ → ℕ) (lo : ℕ) :
    ∀ len : ℕ, DecidableEq (LiftVert nf m lo len)
  | 0 => inferInstanceAs (DecidableEq PEmpty)
  | len + 1 =>
    let _ := instDecidableEqLiftVert nf m lo len
    inferInstanceAs (DecidableEq (LiftVert nf m lo len ⊕ _))

private def liftGraphSum (nf : ℕ → ℕ) (Λ : ∀ f, SimpleGraph (Fin (nf f)))
    (m : ℕ → ℕ) (lo : ℕ) : (len : ℕ) → SimpleGraph (LiftVert nf m lo len)
  | 0 => ⊥
  | len + 1 =>
    (liftGraphSum nf Λ m lo len) ⊕g graphCopies (m (lo + len)) (Λ (lo + len))

private lemma card_liftVert (nf m : ℕ → ℕ) (lo len : ℕ) :
    Fintype.card (LiftVert nf m lo len) = ∑ j ∈ range len, m (lo + j) * nf (lo + j) := by
  induction len with
  | zero => exact @Fintype.card_eq_zero _ _ (inferInstanceAs (IsEmpty PEmpty))
  | succ len ih =>
    let _ := instFintypeLiftVert nf m lo len
    change Fintype.card (LiftVert nf m lo len ⊕ (Σ _ : Fin (m (lo + len)), Fin (nf (lo + len)))) = _
    rw [Fintype.card_sum, ih, Fintype.card_sigma, sum_const, card_fin, smul_eq_mul,
      sum_range_succ, Fintype.card_fin]

private lemma sum_range_add_eq_sum_Icc (f : ℕ → ℕ) (lo len : ℕ) (hlen : 1 ≤ len) :
    ∑ j ∈ range len, f (lo + j) = ∑ i ∈ Icc lo (lo + len - 1), f i :=
  sum_bij (fun j _ ↦ lo + j) (fun _ hj ↦ mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - lo, mem_range.mpr (by rw [mem_Icc] at hi; omega),
      by rw [mem_Icc] at hi; omega⟩) (fun _ _ ↦ rfl)

private lemma walkSum_liftGraphSum (nf : ℕ → ℕ) (Λ : ∀ f, SimpleGraph (Fin (nf f)))
    (m : ℕ → ℕ) (lo len k : ℕ) :
    walkSum ((liftGraphSum nf Λ m lo len).toDigraph.adjMatrix ℤ) k =
      ∑ j ∈ range len, (m (lo + j) : ℤ) * walkSum ((Λ (lo + j)).toDigraph.adjMatrix ℤ) k := by
  induction len with
  | zero => rw [range_zero, sum_empty, walkSum_eq_sum]; exact sum_eq_zero fun v _ ↦ PEmpty.elim v
  | succ len ih =>
    let _ := instFintypeLiftVert nf m lo len; let _ := instDecidableEqLiftVert nf m lo len
    change walkSum (((liftGraphSum nf Λ m lo len) ⊕g
      graphCopies (m (lo + len)) (Λ (lo + len))).toDigraph.adjMatrix ℤ) k = _
    rw [walkSum_adjMatrix_sum, ih, walkSum_graphCopies, sum_range_succ]

private lemma two_pow_dvd_walkSum_liftGraphSum {e : ℕ} (nf : ℕ → ℕ)
    (Λ : ∀ f, SimpleGraph (Fin (nf f))) (m : ℕ → ℕ) (lo len : ℕ)
    (hΛ : ∀ j ∈ range len, IsLiftGraphTypeI (Λ (lo + j)) e (lo + j)) (k : ℕ) :
    (2 : ℤ) ^ (e - 2) ∣ walkSum ((liftGraphSum nf Λ m lo len).toDigraph.adjMatrix ℤ) k := by
  rw [walkSum_liftGraphSum]
  exact Finset.dvd_sum fun j hj ↦
    dvd_mul_of_dvd_right (((isLiftGraphTypeI_def _ _ _).mp (hΛ j hj)).2.2.2.1 k) _

private lemma two_pow_dvd_nf_of_liftTypeI {e f m : ℕ} {Λ : SimpleGraph (Fin m)}
    (hΛ : IsLiftGraphTypeI Λ e f) : (2 : ℤ) ^ (e - 2) ∣ (m : ℤ) := by
  simpa [walkSum_zero, Fintype.card_fin] using ((isLiftGraphTypeI_def _ _ _).mp hΛ).2.2.2.1 0

private lemma polyTopCoeff_liftGraphSum_modEq {e : ℕ} (nf : ℕ → ℕ)
    (Λ : ∀ f, SimpleGraph (Fin (nf f))) (m : ℕ → ℕ) (lo len : ℕ)
    (hΛ : ∀ j ∈ range len, IsLiftGraphTypeI (Λ (lo + j)) e (lo + j)) :
    ∀ k ∈ Icc 1 (e - 1),
      polyTopCoeff ((liftGraphSum nf Λ m lo len).toDigraph.adjMatrix ℤ).charpoly k ≡
        (if lo ≤ k ∧ k < lo + len then (m k : ℤ) * (2 : ℤ) ^ (e - k - 1) else 0)
          [ZMOD (2 : ℤ) ^ (e - k)] := by
  induction len with
  | zero =>
    intro k hk; rw [mem_Icc] at hk
    have hch : ((liftGraphSum nf Λ m lo 0).toDigraph.adjMatrix ℤ).charpoly = 1 := by
      have : IsEmpty (LiftVert nf m lo 0) := inferInstanceAs (IsEmpty PEmpty)
      exact Matrix.det_isEmpty
    rw [hch, polyTopCoeff_of_gt (by simp; omega), ite_eq_right_iff.mpr (by omega)]
  | succ len ih =>
    intro k hk
    let _ := instFintypeLiftVert nf m lo len; let _ := instDecidableEqLiftVert nf m lo len
    have hΛ_pre : ∀ j ∈ range len, IsLiftGraphTypeI (Λ (lo + j)) e (lo + j) :=
      fun j hj ↦ hΛ j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self len)))
    have h1b := (isLiftGraphTypeI_def _ _ _).mp (hΛ len (mem_range.mpr (Nat.lt_succ_self len)))
      |>.2.2.2.2
    have hg : ∀ j ∈ Icc 1 (e - 1), (2 : ℤ) ^ (e - j - 1) ∣
        (if j = lo + len then (m (lo + len) : ℤ) * (2 : ℤ) ^ (e - (lo + len) - 1) else 0) :=
      fun j _ ↦ by split_ifs with hjf <;> [exact (hjf ▸ dvd_mul_left _ _); exact dvd_zero _]
    have hlast_copies : ∀ j ∈ Icc 1 (e - 1),
        polyTopCoeff ((graphCopies (m (lo + len)) (Λ (lo + len))).toDigraph.adjMatrix
          ℤ).charpoly j ≡
          (if j = lo + len then (m (lo + len) : ℤ) * (2 : ℤ) ^ (e - (lo + len) - 1) else 0)
          [ZMOD (2 : ℤ) ^ (e - j)] := fun j hj ↦ by
      simpa [mul_ite, mul_zero] using polyTopCoeff_graphCopies_shift_modEq (Λ (lo + len)) _ h1b
        (fun j _ ↦ by split_ifs with hjf <;> [exact (hjf ▸ dvd_refl _); exact dvd_zero _])
        (m (lo + len)) j hj
    change polyTopCoeff (((liftGraphSum nf Λ m lo len) ⊕g
      graphCopies (m (lo + len)) (Λ (lo + len))).toDigraph.adjMatrix ℤ).charpoly k ≡ _
      [ZMOD (2 : ℤ) ^ (e - k)]
    refine ((polyTopCoeff_charpoly_sum_shift_modEq _ _ _ hlast_copies hg hk).trans
      ((ih hΛ_pre k hk).add_right _)).trans ?_
    by_cases hk_lt : lo ≤ k ∧ k < lo + len
    · simp [hk_lt, show lo ≤ k ∧ k < lo + (len + 1) by omega, show k ≠ lo + len by omega]
    · by_cases hk_eq : k = lo + len
      · subst hk_eq; simp [show lo ≤ lo + len ∧ lo + len < lo + (len + 1) by omega]
      · simp [hk_lt, hk_eq, show ¬ (lo ≤ k ∧ k < lo + (len + 1)) by omega]

private lemma polyTopCoeff_sum_liftGraphSum_modEq {U : Type*} [Fintype U] [DecidableEq U]
    {e lo len : ℕ} (hle : lo + len = e - 1) (G : SimpleGraph U) (nf : ℕ → ℕ)
    (Λ : ∀ f, SimpleGraph (Fin (nf f))) (m : ℕ → ℕ)
    (hΛ : ∀ f ∈ Icc lo (e - 2), IsLiftGraphTypeI (Λ f) e f) :
    ∀ k ∈ Icc 1 (e - 1),
      polyTopCoeff ((G ⊕g liftGraphSum nf Λ m lo len).toDigraph.adjMatrix ℤ).charpoly k ≡
        polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k +
          (if lo ≤ k ∧ k ≤ e - 2 then (m k : ℤ) else 0) * (2 : ℤ) ^ (e - k - 1)
          [ZMOD (2 : ℤ) ^ (e - k)] := fun k hk ↦ by
  have hΛ_range : ∀ j ∈ range len, IsLiftGraphTypeI (Λ (lo + j)) e (lo + j) := fun j hj ↦
    hΛ (lo + j) (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
  have hL : ∀ j ∈ Icc 1 (e - 1),
      polyTopCoeff ((liftGraphSum nf Λ m lo len).toDigraph.adjMatrix ℤ).charpoly j ≡
        (if lo ≤ j ∧ j ≤ e - 2 then (m j : ℤ) * (2 : ℤ) ^ (e - j - 1) else 0)
          [ZMOD (2 : ℤ) ^ (e - j)] := fun j hj ↦ by
    have hj_mem := mem_Icc.mp hj
    have hbase := polyTopCoeff_liftGraphSum_modEq nf Λ m lo len hΛ_range j hj
    simp only [hle, show (lo ≤ j ∧ j < e - 1) ↔ (lo ≤ j ∧ j ≤ e - 2) by omega] at hbase
    exact hbase
  have hg : ∀ j ∈ Icc 1 (e - 1), (2 : ℤ) ^ (e - j - 1) ∣
      (if lo ≤ j ∧ j ≤ e - 2 then (m j : ℤ) * (2 : ℤ) ^ (e - j - 1) else 0) :=
    fun j _ ↦ by split_ifs <;> [exact dvd_mul_left _ _; exact dvd_zero _]
  simpa [ite_mul, zero_mul] using
    polyTopCoeff_charpoly_sum_shift_modEq G (liftGraphSum nf Λ m lo len) _ hL hg hk

private noncomputable def chooseGraph (n e : ℕ) (c : Icc 2 e → ZMod (2 ^ e)) :
    SimpleGraph (Fin n) :=
  if h : c ∈ charpolyModFinset e (symmUnitDiagPmOneFinset n) then
    (exists_graph_of_mem_symmUnitDiagPmOneMatrices (mem_symmUnitDiagPmOneFinset.mp
      (mem_charpolyModFinset.mp h).choose_spec.1)).choose
  else ⊥

private lemma chooseGraph_spec {n e : ℕ} {c : Icc 2 e → ZMod (2 ^ e)}
    (hc : c ∈ charpolyModFinset e (symmUnitDiagPmOneFinset n)) :
    charpolyResidueTuple e (pmOneMatrixOfGraph (chooseGraph n e c)) = c := by
  classical
  have hM := (mem_charpolyModFinset.mp hc).choose_spec
  have hG := (exists_graph_of_mem_symmUnitDiagPmOneMatrices
    (mem_symmUnitDiagPmOneFinset.mp hM.1)).choose_spec
  have hdef : chooseGraph n e c = (exists_graph_of_mem_symmUnitDiagPmOneMatrices
      (mem_symmUnitDiagPmOneFinset.mp hM.1)).choose := by dsimp [chooseGraph]; split_ifs; rfl
  rw [hdef, hG]; exact hM.2

private def dExt (e : ℕ) (d : Icc 3 (e - 1) → ℕ) (i : ℕ) : ℕ :=
  if h : i ∈ Icc 3 (e - 1) then d ⟨i, h⟩ else 0

private lemma card_lift_injOn {n N e : ℕ} (he : 4 ≤ e)
    (V_Γ : (Icc 3 (e - 1) → ℕ) → Type) [∀ d, Fintype (V_Γ d)] [∀ d, DecidableEq (V_Γ d)]
    (Γ : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (d : Icc 3 (e - 1) → ℕ) → SimpleGraph (V_Γ d))
    (hcard : ∀ d ∈ Fintype.piFinset (fun _ : Icc 3 (e - 1) ↦ ({0, 1} : Finset ℕ)),
      Fintype.card (V_Γ d) ≤ N ∧ 2 ^ (e - 2) ∣ N - Fintype.card (V_Γ d))
    (hlink : ∀ c ∈ charpolyModFinset (e - 1) (symmUnitDiagPmOneFinset n),
      ∀ d ∈ Fintype.piFinset (fun _ : Icc 3 (e - 1) ↦ ({0, 1} : Finset ℕ)),
      ∀ k ∈ Icc 3 (e - 1),
        polyTopCoeff (pmOneMatrixOfGraph (Γ c d)).charpoly k ≡
          polyTopCoeff (pmOneMatrixOfGraph (chooseGraph n (e - 1) c)).charpoly k +
            (dExt e d k : ℤ) * (2 : ℤ) ^ (e - 1) [ZMOD (2 : ℤ) ^ e]) :
    2 ^ (e - 3) * (charpolyModSet (e - 1) (symmUnitDiagPmOneMatrices n)).ncard ≤
      (charpolyModSet e (symmUnitDiagPmOneMatrices N)).ncard := by
  classical
  rw [ncard_charpolyModSet_symm, ncard_charpolyModSet_symm]
  let D : Finset (Icc 3 (e - 1) → ℕ) :=
    Fintype.piFinset fun _ : Icc 3 (e - 1) ↦ ({0, 1} : Finset ℕ)
  let S := charpolyModFinset (e - 1) (symmUnitDiagPmOneFinset n) ×ˢ D
  let build : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (Icc 3 (e - 1) → ℕ) →
      Icc 2 e → ZMod (2 ^ e) := fun c d i ↦
    ((polyTopCoeff (pmOneMatrixOfGraph (Γ c d)).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e))
  have hD_card : D.card = 2 ^ (e - 3) := by
    rw [Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show e - 1 + 1 - 3 = e - 3 by omega, show ({0, 1} : Finset ℕ).card = 2 by decide]
  rw [← show S.card = 2 ^ (e - 3) * (charpolyModFinset (e - 1) (symmUnitDiagPmOneFinset n)).card
    by rw [Finset.card_product, hD_card, mul_comm]]
  refine Finset.card_le_card_of_injOn (fun p ↦ build p.1 p.2) ?_ ?_
  · rintro ⟨c, d⟩ hp; rw [mem_coe, mem_product] at hp; rcases hcard d hp.2 with ⟨_, q, hq⟩
    have hN_eq : N = Fintype.card (V_Γ d) + q * 2 ^ (e - 2) := by rw [mul_comm q]; omega
    have hmem := charpolyModSet_symm_subset_add_mul_two_pow (Fintype.card (V_Γ d)) e q
      (charpolyResidue_of_graph_mem_charpolyModSet (Γ c d) rfl e)
    rwa [← hN_eq, ← coe_symmUnitDiagPmOneFinset, ← coe_charpolyModFinset] at hmem
  · rintro ⟨c₁, d₁⟩ hp₁ ⟨c₂, d₂⟩ hp₂ heq; rw [mem_coe, mem_product] at hp₁ hp₂
    have hcast : ∀ c ∈ charpolyModFinset (e - 1) (symmUnitDiagPmOneFinset n),
        ∀ d ∈ D, ∀ i : Icc 2 (e - 1),
          ZMod.castHom (pow_dvd_pow 2 (by omega : e - 1 ≤ e)) (ZMod (2 ^ (e - 1)))
            (build c d ⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1, by
              have := (mem_Icc.mp i.2).2; omega⟩⟩) = c i := by
      intro c hc d hd i; have hi := mem_Icc.mp i.2
      have hG_i := congrFun (chooseGraph_spec hc) i
      rw [charpolyResidueTuple_apply] at hG_i; rw [map_intCast]
      rcases eq_or_lt_of_le hi.1 with hi2 | hi3
      · have hi2' : (i : ℕ) = 2 := hi2.symm
        simp only [hi2', polyTopCoeff_charpoly_pmOneMatrixOfGraph_two, Int.cast_zero]
        rw [← hG_i]; simp [hi2', polyTopCoeff_charpoly_pmOneMatrixOfGraph_two]
      · have hlk := (hlink c hc d hd (i : ℕ) (mem_Icc.mpr ⟨by omega, hi.2⟩)).of_dvd
          (pow_dvd_pow (2 : ℤ) (by omega : e - 1 ≤ e))
        have hlk' : polyTopCoeff (pmOneMatrixOfGraph (Γ c d)).charpoly (i : ℕ) ≡
            polyTopCoeff (pmOneMatrixOfGraph (chooseGraph n (e - 1) c)).charpoly (i : ℕ)
              [ZMOD (2 : ℤ) ^ (e - 1)] := hlk.trans (by rw [Int.modEq_iff_dvd]; simp)
        rw [← hG_i]; exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa using hlk')
    have hc : c₁ = c₂ := by
      ext i; have hi := mem_Icc.mp i.2
      have heqi := congrArg (fun f : Icc 2 e → ZMod (2 ^ e) ↦
        ZMod.castHom (pow_dvd_pow 2 (by omega : e - 1 ≤ e)) (ZMod (2 ^ (e - 1)))
          (f ⟨i.1, mem_Icc.mpr ⟨hi.1, by omega⟩⟩)) heq
      rwa [← hcast c₁ hp₁.1 d₁ hp₁.2 i, ← hcast c₂ hp₂.1 d₂ hp₂.2 i]
    subst hc; congr 1; ext i; have hi := mem_Icc.mp i.2
    have heqi := congrFun heq ⟨i.1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hl₁ := hlink c₁ hp₁.1 d₁ hp₁.2 (i : ℕ) i.2
    have hl₂ := hlink c₁ hp₁.1 d₂ hp₂.2 (i : ℕ) i.2
    simp only [dExt, i.2, ↓reduceDIte] at hl₁ hl₂; rw [ZMod.intCast_eq_intCast_iff] at heqi
    have hdiff' : ((d₁ i : ℤ) * (2 : ℤ) ^ (e - 1)) ≡ ((d₂ i : ℤ) * (2 : ℤ) ^ (e - 1))
        [ZMOD (2 : ℤ) ^ e] := by
      simpa [add_assoc, add_left_comm, add_comm] using
        ((hl₁.symm.trans (by simpa [build] using heqi)).trans hl₂).add_left
          (-polyTopCoeff (pmOneMatrixOfGraph (chooseGraph n (e - 1) c₁)).charpoly (i : ℕ))
    have hd1 : d₁ i = 0 ∨ d₁ i = 1 := by simpa using Fintype.mem_piFinset.mp hp₁.2 i
    have hd2 : d₂ i = 0 ∨ d₂ i = 1 := by simpa using Fintype.mem_piFinset.mp hp₂.2 i
    have hlt : (2 : ℤ) ^ (e - 1) < (2 : ℤ) ^ e := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hnot : ∀ a b : ℕ, a = 0 → b = 1 →
        ¬ ((a : ℤ) * (2 : ℤ) ^ (e - 1) ≡ (b : ℤ) * (2 : ℤ) ^ (e - 1) [ZMOD (2 : ℤ) ^ e]) := by
      rintro a b rfl rfl h
      have := Int.le_of_dvd (by positivity : (0 : ℤ) < (2 : ℤ) ^ (e - 1))
        (by simpa using Int.ModEq.dvd h)
      omega
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
    · rw [h1, h2]
    · exact False.elim (hnot _ _ h1 h2 hdiff')
    · exact False.elim (hnot _ _ h2 h1 hdiff'.symm)
    · rw [h1, h2]

/-- Inductive lower-bound step for odd orders `n` and `e ≥ 4`: adjoining `(e, f)`-lift graphs of
type I (`f ∈ Icc 2 (e - 2)`) yields `|C_e(S_N)| ≥ 2^(e - 3) |C_{e-1}(S_n)|`. -/
theorem card_charpolyModSet_symm_lift_odd_ge {n e : ℕ} (hn : Odd n) (he : 4 ≤ e)
    (nf : ℕ → ℕ) (Λ : ∀ f, SimpleGraph (Fin (nf f)))
    (hΛ : ∀ f ∈ Icc 2 (e - 2), IsLiftGraphTypeI (Λ f) e f) :
    2 ^ (e - 3) * (charpolyModSet (e - 1) (symmUnitDiagPmOneMatrices n)).ncard ≤
      (charpolyModSet e (symmUnitDiagPmOneMatrices
        (n + ∑ f ∈ Icc 2 (e - 2), (e - f - 1) * nf f))).ncard := by
  classical
  let N : ℕ := n + ∑ f ∈ Icc 2 (e - 2), (e - f - 1) * nf f
  let mult : (Icc 3 (e - 1) → ℕ) → ℕ → ℕ := fun d f ↦ ∑ i ∈ Icc (f + 1) (e - 1), dExt e d i
  let V_Γ : (Icc 3 (e - 1) → ℕ) → Type := fun d ↦ Fin n ⊕ LiftVert nf (mult d) 2 (e - 3)
  let Γ' : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (d : Icc 3 (e - 1) → ℕ) →
      SimpleGraph (V_Γ d) := fun c d ↦
    chooseGraph n (e - 1) c ⊕g liftGraphSum nf Λ (mult d) 2 (e - 3)
  have hΛ_range : ∀ j ∈ range (e - 3), IsLiftGraphTypeI (Λ (2 + j)) e (2 + j) := fun j hj ↦
    hΛ (2 + j) (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
  refine card_lift_injOn he V_Γ Γ' ?_ ?_
  · intro d hd
    have hmult_bound : ∀ f ∈ Icc 2 (e - 2), mult d f ≤ e - f - 1 := fun f hf ↦ by
      have hf_mem := mem_Icc.mp hf
      calc ∑ i ∈ Icc (f + 1) (e - 1), dExt e d i
          ≤ ∑ _i ∈ Icc (f + 1) (e - 1), 1 := sum_le_sum fun i _ ↦ by
            dsimp [dExt]; split_ifs with him
            · have hi := Fintype.mem_piFinset.mp hd ⟨i, him⟩
              simp only [mem_insert, mem_singleton] at hi; omega
            · omega
        _ = e - f - 1 := by simp [Nat.card_Icc]; omega
    have hcard_eq : Fintype.card (V_Γ d) = n + ∑ f ∈ Icc 2 (e - 2), mult d f * nf f := by
      simp only [V_Γ, Fintype.card_sum, Fintype.card_fin, card_liftVert]
      rw [sum_range_add_eq_sum_Icc (fun f ↦ mult d f * nf f) 2 (e - 3) (by omega),
        show 2 + (e - 3) - 1 = e - 2 by omega]
    have hle : Fintype.card (V_Γ d) ≤ N := by
      rw [hcard_eq]
      exact Nat.add_le_add_left (sum_le_sum fun f hf ↦ Nat.mul_le_mul_right _ (hmult_bound f hf)) n
    have hdiff : N - Fintype.card (V_Γ d) =
        ∑ f ∈ Icc 2 (e - 2), (e - f - 1 - mult d f) * nf f := by
      have hsum_eq : (∑ f ∈ Icc 2 (e - 2), (e - f - 1 - mult d f) * nf f) +
            ∑ f ∈ Icc 2 (e - 2), mult d f * nf f = ∑ f ∈ Icc 2 (e - 2), (e - f - 1) * nf f := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun f hf ↦ by rw [← add_mul, Nat.sub_add_cancel (hmult_bound f hf)]
      omega
    refine ⟨hle, ?_⟩; rw [hdiff]
    exact Finset.dvd_sum fun f hf ↦
      dvd_mul_of_dvd_right (by exact_mod_cast two_pow_dvd_nf_of_liftTypeI (hΛ f hf)) _
  · intro c _ d _ k hk; have hk_mem := mem_Icc.mp hk
    let G := chooseGraph n (e - 1) c
    have hΓ_coeff := polyTopCoeff_sum_liftGraphSum_modEq (show 2 + (e - 3) = e - 1 by omega)
      G nf Λ (mult d) hΛ
    have hΓ_walk : ∀ j, walkSum ((Γ' c d).toDigraph.adjMatrix ℤ) j ≡
        walkSum (G.toDigraph.adjMatrix ℤ) j [ZMOD (2 : ℤ) ^ (e - 2)] := fun j ↦ by
      dsimp [Γ', G]; rw [walkSum_adjMatrix_sum, Int.modEq_iff_dvd]
      simpa using dvd_neg.mpr
        (two_pow_dvd_walkSum_liftGraphSum nf Λ (mult d) 2 (e - 3) hΛ_range j)
    rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph (Γ' c d) (by omega : 1 ≤ k),
      polyTopCoeff_charpoly_pmOneMatrixOfGraph G (by omega : 1 ≤ k)]
    refine (pmOne_charpoly_prefix_link_modEq G (Γ' c d) (E := e) (k := k) (r := k)
      hk_mem.1 hk_mem.2 (by omega) le_rfl (fun j ↦ if 2 ≤ j ∧ j ≤ e - 2 then (mult d j : ℤ) else 0)
      hΓ_coeff (fun j _ ↦ (hΓ_walk j).of_dvd (pow_dvd_pow (2 : ℤ)
        (by omega : e - (k - 1) ≤ e - 2)))).trans (Int.ModEq.add_left _ ?_)
    rw [walkSum_zero, Fintype.card_fin]
    have hsplit_mult : mult d (k - 1) =
        dExt e d k + (if 2 ≤ k ∧ k ≤ e - 2 then mult d k else 0) := by
      dsimp [mult]
      rw [show Icc (k - 1 + 1) (e - 1) = insert k (Icc (k + 1) (e - 1)) by
        ext i; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
      by_cases hkr : 2 ≤ k ∧ k ≤ e - 2
      · simp [hkr]
      · have heq : k = e - 1 := by omega
        subst heq; rw [Icc_eq_empty (by omega), sum_empty]; simp [show ¬ (e - 1 ≤ e - 2) by omega]
    have hk_r : 2 ≤ k - 1 ∧ k - 1 ≤ e - 2 := by omega
    have hodd_step : ((n : ℤ) * (if 2 ≤ k - 1 ∧ k - 1 ≤ e - 2 then (mult d (k - 1) : ℤ) else 0)) *
        (2 : ℤ) ^ (e - 1) ≡ (mult d (k - 1) : ℤ) * (2 : ℤ) ^ (e - 1) [ZMOD (2 : ℤ) ^ e] := by
      simp only [hk_r.1, hk_r.2, and_self, ↓reduceIte]; rw [mul_comm (n : ℤ), mul_assoc]
      exact (odd_mul_two_pow_pred (by exact_mod_cast hn) (by omega : 1 ≤ e)).mul_left _
    have hadd := (Int.ModEq.refl ((if 2 ≤ k ∧ k ≤ e - 2 then (mult d k : ℤ) else 0) *
      (2 : ℤ) ^ (e - 1))).add hodd_step
    rw [← add_mul, ← add_mul] at hadd; refine hadd.trans ?_; rw [hsplit_mult]; push_cast
    by_cases hkr : 2 ≤ k ∧ k ≤ e - 2
    · simp only [hkr.1, hkr.2, and_self, ↓reduceIte]
      rw [Int.modEq_iff_dvd, show (2 : ℤ) ^ e = 2 * (2 : ℤ) ^ (e - 1) by
        rw [← pow_succ']; congr 1; omega]
      exact ⟨-(mult d k : ℤ), by ring⟩
    · simp only [hkr, ↓reduceIte, zero_add]; exact Int.ModEq.refl _

/-- Inductive lower-bound step for even orders `n` and `e ≥ 5`: adjoining `(e, f)`-lift graphs of
type I (`f ∈ Icc 3 (e - 2)`) and an `(e - 2)`-lift graph of type II yields
`|C_e(S_N)| ≥ 2^(e - 3) |C_{e-1}(S_n)|`. -/
theorem card_charpolyModSet_symm_lift_even_ge {n e : ℕ} (hn : Even n) (he : 5 ≤ e)
    (nf : ℕ → ℕ) (Λ : ∀ f, SimpleGraph (Fin (nf f)))
    (hΛ : ∀ f ∈ Icc 3 (e - 2), IsLiftGraphTypeI (Λ f) e f)
    {m : ℕ} (Λ_last : SimpleGraph (Fin m)) (hΛ_last : IsLiftGraphTypeII Λ_last (e - 2)) :
    2 ^ (e - 3) * (charpolyModSet (e - 1) (symmUnitDiagPmOneMatrices n)).ncard ≤
      (charpolyModSet e (symmUnitDiagPmOneMatrices
        (n + ∑ f ∈ Icc 3 (e - 2), nf f + m))).ncard := by
  classical
  let N : ℕ := n + ∑ f ∈ Icc 3 (e - 2), nf f + m
  let V_Γ : (Icc 3 (e - 1) → ℕ) → Type := fun d ↦
    (Fin n ⊕ LiftVert nf (dExt e d) 3 (e - 4)) ⊕ (Σ _ : Fin (dExt e d (e - 1)), Fin m)
  let Γ' : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (d : Icc 3 (e - 1) → ℕ) →
      SimpleGraph (V_Γ d) := fun c d ↦
    (chooseGraph n (e - 1) c ⊕g liftGraphSum nf Λ (dExt e d) 3 (e - 4)) ⊕g
      graphCopies (dExt e d (e - 1)) Λ_last
  have hΛ_range : ∀ j ∈ range (e - 4), IsLiftGraphTypeI (Λ (3 + j)) e (3 + j) := fun j hj ↦
    hΛ (3 + j) (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
  refine card_lift_injOn (by omega : 4 ≤ e) V_Γ Γ' ?_ ?_
  · intro d hd
    have hdExt_bound : ∀ f : ℕ, dExt e d f ≤ 1 := fun f ↦ by
      dsimp [dExt]; split_ifs with hf
      · have hi := Fintype.mem_piFinset.mp hd ⟨f, hf⟩
        simp only [mem_insert, mem_singleton] at hi; omega
      · exact Nat.zero_le 1
    have hcard_eq : Fintype.card (V_Γ d) =
        n + ∑ f ∈ Icc 3 (e - 2), dExt e d f * nf f + dExt e d (e - 1) * m := by
      simp only [V_Γ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const,
        card_fin, smul_eq_mul, card_liftVert]
      rw [sum_range_add_eq_sum_Icc (fun f ↦ dExt e d f * nf f) 3 (e - 4) (by omega),
        show 3 + (e - 4) - 1 = e - 2 by omega]
    have hle : Fintype.card (V_Γ d) ≤ N := by
      rw [hcard_eq]
      exact Nat.add_le_add (Nat.add_le_add_left (sum_le_sum fun f _ ↦ by
        simpa using Nat.mul_le_mul_right (nf f) (hdExt_bound f)) n)
        (by simpa using Nat.mul_le_mul_right m (hdExt_bound (e - 1)))
    have hdiff : N - Fintype.card (V_Γ d) =
        (∑ f ∈ Icc 3 (e - 2), (1 - dExt e d f) * nf f) + (1 - dExt e d (e - 1)) * m := by
      have hsum_eq : (∑ f ∈ Icc 3 (e - 2), (1 - dExt e d f) * nf f) +
            ∑ f ∈ Icc 3 (e - 2), dExt e d f * nf f = ∑ f ∈ Icc 3 (e - 2), nf f := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun f _ ↦ by rw [← add_mul, Nat.sub_add_cancel (hdExt_bound f), one_mul]
      have hm_eq : (1 - dExt e d (e - 1)) * m + dExt e d (e - 1) * m = m := by
        rw [← add_mul, Nat.sub_add_cancel (hdExt_bound (e - 1)), one_mul]
      omega
    refine ⟨hle, ?_⟩; rw [hdiff]
    refine dvd_add (Finset.dvd_sum fun f hf ↦
      dvd_mul_of_dvd_right (by exact_mod_cast two_pow_dvd_nf_of_liftTypeI (hΛ f hf)) _) ?_
    have h2a := (isLiftGraphTypeII_def _ _).mp hΛ_last |>.1 0 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [walkSum_zero, Fintype.card_fin, ite_eq_right_iff.mpr (by omega),
      Int.modEq_zero_iff_dvd] at h2a
    exact dvd_mul_of_dvd_right (by
      exact_mod_cast dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - 2 ≤ e - 2 + 2 - 0)) h2a) _
  · intro c _ d _ k hk; have hk_mem := mem_Icc.mp hk
    let G := chooseGraph n (e - 1) c
    have hΓ_coeff : ∀ j ∈ Icc 1 (e - 1),
        polyTopCoeff ((Γ' c d).toDigraph.adjMatrix ℤ).charpoly j ≡
          polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly j +
            (if 3 ≤ j ∧ j ≤ e - 2 then (dExt e d j : ℤ) else 0) * (2 : ℤ) ^ (e - j - 1)
            [ZMOD (2 : ℤ) ^ (e - j)] := fun j hj ↦ by
      have hj_mem := mem_Icc.mp hj
      have hsh := polyTopCoeff_charpoly_sum_graphCopies_liftGraphTypeII_modEq
        (G ⊕g liftGraphSum nf Λ (dExt e d) 3 (e - 4)) (by omega : 1 ≤ e - 2) hΛ_last
        (dExt e d (e - 1)) (mem_Icc.mpr ⟨hj_mem.1, by omega⟩)
      rw [show e - 2 + 2 - j = e - j by omega] at hsh
      exact hsh.trans (polyTopCoeff_sum_liftGraphSum_modEq (show 3 + (e - 4) = e - 1 by omega)
        G nf Λ (dExt e d) hΛ j hj)
    have hΓ_walk_pre : ∀ j r, 3 ≤ r → j ≤ r - 1 → r ≤ e - 1 → j ≤ e - 3 →
        walkSum ((Γ' c d).toDigraph.adjMatrix ℤ) j ≡
          walkSum (G.toDigraph.adjMatrix ℤ) j [ZMOD (2 : ℤ) ^ (e - (r - 1))] :=
      fun j r hr3 hjr hre hj3 ↦ by
        have hsh2 := walkSum_sum_graphCopies_liftGraphTypeII_modEq
          (G ⊕g liftGraphSum nf Λ (dExt e d) 3 (e - 4)) (by omega : 1 ≤ e - 2) hΛ_last
          (dExt e d (e - 1)) (k := j) (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        simp only [show j ≠ e - 2 by omega, ↓reduceIte, add_zero] at hsh2
        have hsh1 : walkSum ((G ⊕g liftGraphSum nf Λ (dExt e d) 3 (e - 4)).toDigraph.adjMatrix ℤ) j
            ≡ walkSum (G.toDigraph.adjMatrix ℤ) j [ZMOD (2 : ℤ) ^ (e - (r - 1))] := by
          rw [walkSum_adjMatrix_sum, Int.modEq_iff_dvd, sub_add_cancel_left]
          exact dvd_neg.mpr (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - (r - 1) ≤ e - 2))
            (two_pow_dvd_walkSum_liftGraphSum nf Λ (dExt e d) 3 (e - 4) hΛ_range j))
        exact (hsh2.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : e - (r - 1) ≤ e - 2 + 2 - j))).trans
          hsh1
    have hw0_even : (2 : ℤ) ∣ walkSum (G.toDigraph.adjMatrix ℤ) 0 := by
      rw [walkSum_zero, Fintype.card_fin]; rcases hn with ⟨t, rfl⟩; exact ⟨t, by push_cast; ring⟩
    have he_eq : (2 : ℤ) ^ e = 2 * (2 : ℤ) ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
    rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph (Γ' c d) (by omega : 1 ≤ k),
      polyTopCoeff_charpoly_pmOneMatrixOfGraph G (by omega : 1 ≤ k)]
    rcases lt_or_eq_of_le hk_mem.2 with hk_lt | rfl
    · have hlink := pmOne_charpoly_prefix_link_modEq G (Γ' c d) (E := e) (k := k) (r := k)
        hk_mem.1 hk_mem.2 (by omega) le_rfl
        (fun j ↦ if 3 ≤ j ∧ j ≤ e - 2 then (dExt e d j : ℤ) else 0) hΓ_coeff
        (fun j hj ↦ hΓ_walk_pre j k hk_mem.1 (mem_Icc.mp hj).2 hk_mem.2
          (by have := (mem_Icc.mp hj).2; omega))
      refine hlink.trans (Int.ModEq.add_left _ ?_)
      have hk_range : 3 ≤ k ∧ k ≤ e - 2 := ⟨hk_mem.1, by omega⟩
      simp only [hk_range.1, hk_range.2, and_self, ↓reduceIte]
      rw [Int.modEq_iff_dvd, show (dExt e d k : ℤ) * (2 : ℤ) ^ (e - 1) -
          ((dExt e d k : ℤ) + walkSum (G.toDigraph.adjMatrix ℤ) 0 *
            (if 3 ≤ k - 1 ∧ k - 1 ≤ e - 2 then (dExt e d (k - 1) : ℤ) else 0)) *
            (2 : ℤ) ^ (e - 1) =
          -(walkSum (G.toDigraph.adjMatrix ℤ) 0 *
            (if 3 ≤ k - 1 ∧ k - 1 ≤ e - 2 then (dExt e d (k - 1) : ℤ) else 0) *
            (2 : ℤ) ^ (e - 1)) by ring, dvd_neg, he_eq]
      exact mul_dvd_mul (dvd_mul_of_dvd_left hw0_even _) (dvd_refl _)
    · have hIcc : Icc 1 (e - 1) = insert (e - 1) (Icc 1 (e - 2)) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega), mul_add, mul_add]
      have hpre : (-2 : ℤ) ^ (e - 1) * polyTopCoeff ((Γ' c d).toDigraph.adjMatrix ℤ).charpoly
          (e - 1) + (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 1 - 1) * ∑ i ∈ Icc 1 (e - 2),
            polyTopCoeff ((Γ' c d).toDigraph.adjMatrix ℤ).charpoly (e - 1 - i) *
              walkSum ((Γ' c d).toDigraph.adjMatrix ℤ) (i - 1) ≡
          (-2 : ℤ) ^ (e - 1) * polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (e - 1) +
            (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 1 - 1) * ∑ i ∈ Icc 1 (e - 2),
              polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (e - 1 - i) *
                walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) [ZMOD (2 : ℤ) ^ e] := by
        refine (pmOne_charpoly_prefix_link_modEq G (Γ' c d) (E := e) (k := e - 1) (r := e - 2)
          hk_mem.1 le_rfl (by omega) (by omega)
          (fun j ↦ if 3 ≤ j ∧ j ≤ e - 2 then (dExt e d j : ℤ) else 0) hΓ_coeff
          (fun j hj ↦ hΓ_walk_pre j (e - 1) hk_mem.1 (by have := (mem_Icc.mp hj).2; omega) le_rfl
            (by have := (mem_Icc.mp hj).2; omega))).trans ?_
        rw [Int.modEq_iff_dvd, ite_eq_right_iff.mpr (by omega), zero_add,
          show ∀ a b : ℤ, a - (a + b) = -b by intros; ring, dvd_neg, he_eq]
        exact mul_dvd_mul (dvd_mul_of_dvd_left hw0_even _) (dvd_refl _)
      have hΓ_walk_last : walkSum ((Γ' c d).toDigraph.adjMatrix ℤ) (e - 2) ≡
          walkSum (G.toDigraph.adjMatrix ℤ) (e - 2) + 2 * (dExt e d (e - 1) : ℤ)
          [ZMOD (2 : ℤ) ^ 2] := by
        have hsh2 := walkSum_sum_graphCopies_liftGraphTypeII_modEq
          (G ⊕g liftGraphSum nf Λ (dExt e d) 3 (e - 4)) (by omega : 1 ≤ e - 2) hΛ_last
          (dExt e d (e - 1)) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
        simp only [↓reduceIte, show e - 2 + 2 - (e - 2) = 2 by omega] at hsh2
        have hsh1 : walkSum ((G ⊕g liftGraphSum nf Λ (dExt e d) 3 (e - 4)).toDigraph.adjMatrix ℤ)
            (e - 2) ≡ walkSum (G.toDigraph.adjMatrix ℤ) (e - 2) [ZMOD (2 : ℤ) ^ 2] := by
          rw [walkSum_adjMatrix_sum, Int.modEq_iff_dvd, sub_add_cancel_left]
          exact dvd_neg.mpr (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ e - 2))
            (two_pow_dvd_walkSum_liftGraphSum nf Λ (dExt e d) 3 (e - 4) hΛ_range (e - 2)))
        exact hsh2.trans (hsh1.add_right _)
      have hlast : (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 1 - 1) *
          (polyTopCoeff ((Γ' c d).toDigraph.adjMatrix ℤ).charpoly (e - 1 - (e - 1)) *
            walkSum ((Γ' c d).toDigraph.adjMatrix ℤ) (e - 1 - 1)) ≡
          (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 1 - 1) *
            (polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (e - 1 - (e - 1)) *
              walkSum (G.toDigraph.adjMatrix ℤ) (e - 1 - 1)) +
            (dExt e d (e - 1) : ℤ) * (2 : ℤ) ^ (e - 1) [ZMOD (2 : ℤ) ^ e] := by
        simp only [Nat.sub_self, polyTopCoeff_monic_zero (Matrix.charpoly_monic _), one_mul,
          show e - 1 - 1 = e - 2 by omega]
        have hmul := (int_modEq_mul_two_pow hΓ_walk_last (dvd_refl ((2 : ℤ) ^ (e - 2)))).mul_left
          ((-1 : ℤ) ^ (e - 1))
        rw [show (e - 2) + 2 = e by omega] at hmul
        have hmul' : (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 2) *
            walkSum ((Γ' c d).toDigraph.adjMatrix ℤ) (e - 2) ≡
            (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 2) *
              (walkSum (G.toDigraph.adjMatrix ℤ) (e - 2) + 2 * (dExt e d (e - 1) : ℤ))
              [ZMOD (2 : ℤ) ^ e] := by convert hmul using 1 <;> ring
        refine hmul'.trans (by rw [mul_add]; exact Int.ModEq.add_left _ (by
          rw [show (-1 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (e - 2) * (2 * (dExt e d (e - 1) : ℤ)) =
            (-1 : ℤ) ^ (e - 1) * (2 * (2 : ℤ) ^ (e - 2)) * (dExt e d (e - 1) : ℤ) by ring,
            ← pow_succ', show e - 2 + 1 = e - 1 by omega]
          simpa [mul_comm] using neg_one_pow_mul_two_pow_pred (by omega : 1 ≤ e)
            (dExt e d (e - 1) : ℤ)))
      convert hpre.add hlast using 1 <;> ring

/-! ### Lower bounds for `|C_e(S_n)|` (`thm:m2odd` & `thm:m2even`) -/

private lemma two_le_ncard_charpolyModSet_symm_of_graphs {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {n e : ℕ} (he : 3 ≤ e) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h1 : Fintype.card V₁ = n) (h2 : Fintype.card V₂ = n)
    (hne : ¬ polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly 3 ≡
      polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly 3 [ZMOD (2 : ℤ) ^ e]) :
    2 ≤ (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard := by
  classical
  rw [ncard_charpolyModSet_symm]
  let t₁ : Icc 2 e → ZMod (2 ^ e) := fun i ↦
    ((polyTopCoeff (pmOneMatrixOfGraph G₁).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e))
  let t₂ : Icc 2 e → ZMod (2 ^ e) := fun i ↦
    ((polyTopCoeff (pmOneMatrixOfGraph G₂).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e))
  have ht₁ : t₁ ∈ charpolyModFinset e (symmUnitDiagPmOneFinset n) := by
    rw [← mem_coe, coe_charpolyModFinset, coe_symmUnitDiagPmOneFinset]
    exact charpolyResidue_of_graph_mem_charpolyModSet G₁ h1 e
  have ht₂ : t₂ ∈ charpolyModFinset e (symmUnitDiagPmOneFinset n) := by
    rw [← mem_coe, coe_charpolyModFinset, coe_symmUnitDiagPmOneFinset]
    exact charpolyResidue_of_graph_mem_charpolyModSet G₂ h2 e
  have htne : t₁ ≠ t₂ := fun heq ↦ hne <|
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun heq ⟨3, mem_Icc.mpr ⟨by omega, he⟩⟩)
  simpa [htne] using Finset.card_le_card (show ({t₁, t₂} : Finset _) ⊆
    charpolyModFinset e (symmUnitDiagPmOneFinset n) from fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)

private lemma exists_liftGraphTypeI_family (lo hi e : ℕ) (hlo : 2 ≤ lo) (hhi : hi + 2 ≤ e) :
    ∃ (nf : ℕ → ℕ) (Λ : ∀ f, SimpleGraph (Fin (nf f))),
      (∀ f ∈ Icc lo hi, IsLiftGraphTypeI (Λ f) e f) ∧ (∀ f ∈ Icc lo hi, 2 ∣ nf f) := by
  have hex : ∀ f, ∃ (n : ℕ) (Λ : SimpleGraph (Fin n)),
      (2 ≤ f ∧ f + 2 ≤ e) → IsLiftGraphTypeI Λ e f := fun f ↦ by
    by_cases hf : 2 ≤ f ∧ f + 2 ≤ e
    · rcases exists_liftGraphTypeI hf.1 hf.2 with ⟨n, Λ, hΛ⟩; exact ⟨n, Λ, fun _ ↦ hΛ⟩
    · exact ⟨0, ⊥, fun h ↦ False.elim (hf h)⟩
  refine ⟨fun f ↦ (hex f).choose, fun f ↦ (hex f).choose_spec.choose,
    fun f hf ↦ (hex f).choose_spec.choose_spec (by have := mem_Icc.mp hf; omega),
    fun f hf ↦ ?_⟩
  have := mem_Icc.mp hf
  exact_mod_cast dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e - 2))
    (two_pow_dvd_nf_of_liftTypeI ((hex f).choose_spec.choose_spec ⟨by omega, by omega⟩))

private lemma choose_two_succ (m : ℕ) : m + m.choose 2 = (m + 1).choose 2 := by
  conv_rhs => rw [Nat.choose_succ_succ, Nat.choose_one_right]

private lemma polyTopCoeff_pmOne_sum_bot_three {r n : ℕ} (H : SimpleGraph (Fin r))
    (hr : r ≤ n) {p : ℤ[X]} (hp : (H.toDigraph.adjMatrix ℤ).charpoly = p) (hp_ne : p ≠ 0) :
    polyTopCoeff (pmOneMatrixOfGraph (H ⊕g (⊥ : SimpleGraph (Fin (n - r))))).charpoly 3 =
      -8 * polyTopCoeff p 3 - 4 * (n : ℤ) * polyTopCoeff p 2 -
        4 * walkSum (H.toDigraph.adjMatrix ℤ) 1 * polyTopCoeff p 1 -
        4 * walkSum (H.toDigraph.adjMatrix ℤ) 2 := by
  let Γ := H ⊕g (⊥ : SimpleGraph (Fin (n - r)))
  have hcard : Fintype.card (Fin r ⊕ Fin (n - r)) = n := by simp; omega
  have hch : (Γ.toDigraph.adjMatrix ℤ).charpoly = p * X ^ (n - r) := by
    dsimp [Γ]; rw [charpoly_adjMatrix_sum, hp, charpoly_bot_fin]
  have hc : ∀ j, polyTopCoeff (Γ.toDigraph.adjMatrix ℤ).charpoly j = polyTopCoeff p j :=
    fun j ↦ by rw [hch]; exact polyTopCoeff_mul_X_pow hp_ne (n - r) j
  rw [polyTopCoeff_charpoly_pmOneMatrixOfGraph Γ (by decide : 1 ≤ 3),
    show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, hc 3, hc 2, hc 1, polyTopCoeff_monic_zero (Matrix.charpoly_monic _),
    walkSum_zero, hcard]
  have hw1 : walkSum (Γ.toDigraph.adjMatrix ℤ) 1 = walkSum (H.toDigraph.adjMatrix ℤ) 1 := by
    dsimp [Γ]; rw [walkSum_adjMatrix_sum, walkSum_bot_fin]; simp
  have hw2 : walkSum (Γ.toDigraph.adjMatrix ℤ) 2 = walkSum (H.toDigraph.adjMatrix ℤ) 2 := by
    dsimp [Γ]; rw [walkSum_adjMatrix_sum, walkSum_bot_fin]; simp
  rw [hw1, hw2]; ring

/-- Base case `e = 3` (`N_3 = 3`) for odd orders: `|C_3(S_n)| ≥ 2` for every odd `n ≥ 3`. -/
theorem card_charpolyModSet_symm_odd_three_ge {n : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) :
    2 ≤ (charpolyModSet 3 (symmUnitDiagPmOneMatrices n)).ncard := by
  let Γ₁ : SimpleGraph (Fin n) := ⊥
  let Γ₂ : SimpleGraph (Fin 2 ⊕ Fin (n - 2)) :=
    SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin (n - 2)))
  have hch_p2 : ((SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ).charpoly = X ^ 2 - 1 := by
    rw [adjMatrix_pathGraph_two, Matrix.charpoly_fin_two, show !![(0 : ℤ), 1; 1, 0].trace = 0 by
      decide, show !![(0 : ℤ), 1; 1, 0].det = -1 by decide]; simp [sub_eq_add_neg]
  have hdeg : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hc1 : polyTopCoeff (X ^ 2 - 1 : ℤ[X]) 1 = 0 := by
    rw [polyTopCoeff_of_le (by omega), hdeg]; simp [coeff_X_pow, coeff_one]
  have hc2 : polyTopCoeff (X ^ 2 - 1 : ℤ[X]) 2 = -1 := by
    rw [polyTopCoeff_of_le (by omega), hdeg]; simp [coeff_X_pow]
  have hΓ2_c3 : polyTopCoeff (pmOneMatrixOfGraph Γ₂).charpoly 3 = 4 * ((n : ℤ) - 2) := by
    rw [polyTopCoeff_pmOne_sum_bot_three (SimpleGraph.pathGraph 2) (by omega) hch_p2
      (by rw [← hch_p2]; exact (Matrix.charpoly_monic _).ne_zero), polyTopCoeff_of_gt (by omega),
      hc2, hc1, walkSum_pathGraph_two_aux 1, walkSum_pathGraph_two_aux 2]; ring
  refine two_le_ncard_charpolyModSet_symm_of_graphs (le_refl 3) Γ₁ Γ₂ (Fintype.card_fin n)
    (by simp; omega) ?_
  rw [polyTopCoeff_pmOneMatrixOfGraph_bot n (by decide), hΓ2_c3, Int.modEq_comm,
    Int.modEq_zero_iff_dvd]
  rcases hn with ⟨m, rfl⟩
  rw [show (4 : ℤ) * (((2 * m + 1 : ℕ) : ℤ) - 2) = 8 * (m : ℤ) - 4 by push_cast; ring]; omega

/-- For every `e ≥ 3`, there exists `N_e` such that `|C_e(S_n)| ≥ 2^((e - 2).choose 2 + 1)` for
all odd `n ≥ N_e`. -/
theorem card_charpolyModSet_symm_odd_ge (e : ℕ) (he : 3 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Odd n →
      2 ^ ((e - 2).choose 2 + 1) ≤ (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' he; clear he
  induction t with
  | zero => exact ⟨3, fun n hn3 hn ↦ by simpa using card_charpolyModSet_symm_odd_three_ge hn3 hn⟩
  | succ t ih =>
    rcases ih with ⟨N_prev, hN_prev⟩
    rcases exists_liftGraphTypeI_family 2 (t + 1 + 3 - 2) (t + 1 + 3) (by omega) (by omega) with
      ⟨nf, Λ, hΛ, hnf_even⟩
    let S_off : ℕ := ∑ f ∈ Icc 2 (t + 1 + 3 - 2), (t + 1 + 3 - f - 1) * nf f
    have hS_dvd : 2 ∣ S_off := Finset.dvd_sum fun f hf ↦ dvd_mul_of_dvd_right (hnf_even f hf) _
    refine ⟨N_prev + S_off, fun n hn hn_odd ↦ ?_⟩
    have hn_sub_odd : Odd (n - S_off) := by
      rcases hS_dvd with ⟨a, ha⟩; rcases hn_odd with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
    have hstep := card_charpolyModSet_symm_lift_odd_ge hn_sub_odd (by omega : 4 ≤ t + 1 + 3) nf Λ hΛ
    rw [show t + 1 + 3 - 1 = t + 3 by omega, show (n - S_off) + S_off = n by omega] at hstep
    have hcomb := (Nat.mul_le_mul_left (2 ^ (t + 1 + 3 - 3))
      (hN_prev (n - S_off) (by omega) hn_sub_odd)).trans hstep
    rw [← pow_add, show t + 1 + 3 - 3 = t + 1 by omega, show t + 3 - 2 = t + 1 by omega,
      ← add_assoc, choose_two_succ (t + 1)] at hcomb
    rwa [show t + 1 + 3 - 2 = t + 1 + 1 by omega]

/-- Base case `e = 3`: `|C_3(S_n)| ≥ 1` for every `n : ℕ`. -/
theorem card_charpolyModSet_symm_even_three_ge (n : ℕ) :
    1 ≤ (charpolyModSet 3 (symmUnitDiagPmOneMatrices n)).ncard := by
  rw [ncard_charpolyModSet_symm, Finset.one_le_card]
  have hJ : allOnesMatrix (Fin n) ∈ symmUnitDiagPmOneFinset n := by
    rw [mem_symmUnitDiagPmOneFinset, mem_symmUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff]
    exact ⟨⟨fun _ ↦ by simp, fun _ _ ↦ Or.inl (by simp)⟩, transpose_allOnesMatrix _⟩
  exact ⟨charpolyResidueTuple 3 (allOnesMatrix (Fin n)), mem_charpolyModFinset.mpr ⟨_, hJ, rfl⟩⟩

private lemma adjMatrix_pathGraph_three :
    (SimpleGraph.pathGraph 3).toDigraph.adjMatrix ℤ = !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
  classical ext i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

private lemma charpoly_pathGraph_three :
    ((SimpleGraph.pathGraph 3).toDigraph.adjMatrix ℤ).charpoly = X ^ 3 - C 2 * X := by
  have hmat : Matrix.charmatrix !![(0 : ℤ), 1, 0; 1, 0, 1; 0, 1, 0] =
      !![X, -1, 0; -1, X, -1; 0, -1, X] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [adjMatrix_pathGraph_three, Matrix.charpoly, hmat, Matrix.det_fin_three]; simp; ring

/-- Base case `e = 4` (`N_4 = 4`) for even orders: `|C_4(S_n)| ≥ 2` for every even `n ≥ 4`. -/
theorem card_charpolyModSet_symm_even_four_ge {n : ℕ} (hn4 : 4 ≤ n) (hn : Even n) :
    2 ≤ (charpolyModSet 4 (symmUnitDiagPmOneMatrices n)).ncard := by
  let Γ₁ : SimpleGraph (Fin n) := ⊥
  let Γ₂ : SimpleGraph (Fin 3 ⊕ Fin (n - 3)) :=
    SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))
  have hdeg : (X ^ 3 - C 2 * X : ℤ[X]).natDegree = 3 := by compute_degree!
  have hc1 : polyTopCoeff (X ^ 3 - C 2 * X : ℤ[X]) 1 = 0 := by
    rw [polyTopCoeff_of_le (by omega), hdeg]; simp [coeff_X_pow, coeff_X]
  have hc2 : polyTopCoeff (X ^ 3 - C 2 * X : ℤ[X]) 2 = -2 := by
    rw [polyTopCoeff_of_le (by omega), hdeg]; simp [coeff_X_pow, coeff_X]
  have hc3 : polyTopCoeff (X ^ 3 - C 2 * X : ℤ[X]) 3 = 0 := by
    rw [polyTopCoeff_of_le (by omega), hdeg]; simp [coeff_X_pow, coeff_X]
  have hp1 : walkSum ((SimpleGraph.pathGraph 3).toDigraph.adjMatrix ℤ) 1 = 4 := by
    rw [walkSum_eq_sum, adjMatrix_pathGraph_three, pow_one]; decide
  have hp2 : walkSum ((SimpleGraph.pathGraph 3).toDigraph.adjMatrix ℤ) 2 = 6 := by
    rw [walkSum_eq_sum, adjMatrix_pathGraph_three, sq]; decide
  have hΓ2_c3 : polyTopCoeff (pmOneMatrixOfGraph Γ₂).charpoly 3 = 8 * (n : ℤ) - 24 := by
    rw [polyTopCoeff_pmOne_sum_bot_three (SimpleGraph.pathGraph 3) (by omega)
      charpoly_pathGraph_three
      (by rw [← charpoly_pathGraph_three]; exact (Matrix.charpoly_monic _).ne_zero),
      hc3, hc2, hc1, hp1, hp2]; ring
  refine two_le_ncard_charpolyModSet_symm_of_graphs (by decide : 3 ≤ 4)
    Γ₁ Γ₂ (Fintype.card_fin n) (by simp; omega) ?_
  rw [polyTopCoeff_pmOneMatrixOfGraph_bot n (by decide), hΓ2_c3, Int.modEq_comm,
    Int.modEq_zero_iff_dvd]
  rcases hn with ⟨m, rfl⟩
  rw [show (8 : ℤ) * ((m + m : ℕ) : ℤ) - 24 = 16 * (m : ℤ) - 24 by push_cast; ring]; omega

/-- For every `e ≥ 3`, there exists `N_e` such that `|C_e(S_n)| ≥ 2^(e - 2).choose 2` for all
even `n ≥ N_e`. -/
theorem card_charpolyModSet_symm_even_ge (e : ℕ) (he : 3 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Even n →
      2 ^ (e - 2).choose 2 ≤ (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases eq_or_lt_of_le he with rfl | he4
    · exact ⟨0, fun n _ _ ↦ by simpa using card_charpolyModSet_symm_even_three_ge n⟩
    · rcases eq_or_lt_of_le (by omega : 4 ≤ e) with rfl | he5
      · exact ⟨4, fun n hn4 hn ↦ by simpa using card_charpolyModSet_symm_even_four_ge hn4 hn⟩
      · rcases ih (e - 1) (by omega) (by omega) with ⟨N_prev, hN_prev⟩
        rcases exists_liftGraphTypeI_family 3 (e - 2) e (by omega) (by omega) with
          ⟨nf, Λ, hΛ, hnf_even⟩
        rcases exists_liftGraphTypeII (by omega : 3 ≤ e - 2) with ⟨m, Λ_last, hΛ_last⟩
        let S_off : ℕ := ∑ f ∈ Icc 3 (e - 2), nf f + m
        have hS_dvd : 2 ∣ S_off := by
          refine dvd_add (Finset.dvd_sum fun f hf ↦ hnf_even f hf) ?_
          have h2a := (isLiftGraphTypeII_def _ _).mp hΛ_last |>.1 0
            (mem_Icc.mpr ⟨le_rfl, by omega⟩)
          rw [walkSum_zero, Fintype.card_fin, ite_eq_right_iff.mpr (by omega),
            Int.modEq_zero_iff_dvd] at h2a
          exact_mod_cast dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e - 2 + 2 - 0)) h2a
        refine ⟨N_prev + S_off, fun n hn hn_even ↦ ?_⟩
        have hn_sub_even : Even (n - S_off) := by
          rcases hS_dvd with ⟨a, ha⟩; rcases hn_even with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        have hstep := card_charpolyModSet_symm_lift_even_ge hn_sub_even he5 nf Λ hΛ Λ_last hΛ_last
        rw [show (n - S_off) + ∑ f ∈ Icc 3 (e - 2), nf f + m = n by omega] at hstep
        have hcomb := (Nat.mul_le_mul_left (2 ^ (e - 3))
          (hN_prev (n - S_off) (by omega) hn_sub_even)).trans hstep
        rw [← pow_add, show e - 1 - 2 = e - 3 by omega, choose_two_succ (e - 3)] at hcomb
        rwa [show e - 2 = e - 3 + 1 by omega]

end Papers.arxiv_2511_08333
