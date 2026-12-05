module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Emily McMillon, JD Nir,
   Amanda Redlich, "Long paths need not minimize $H$-colorings among trees", arXiv:2510.18770v1,
   https://arxiv.org/abs/2510.18770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2510_18770.AutomorphicSimilarity
public import Papers.arxiv_2510_18770.TxyzOrbits

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strongly Leontovich Target Graphs and Asymptotic Tree-to-Path Homomorphism Ratios

This module establishes the strongly Leontovich property for the root-looped spherically symmetric
tree $\widehat{T}(400, 3, 800)$ and for the loopless simple double tree `doubleTxyz 400 3 800` from
`arXiv:2510.18770v1`, via the four-orbit similarity matrix of $\widehat{T}(x, y, z)$, the
Vandermonde (`coeff_sub_eq_vandermonde`) and Vieta (`coeff_sub_eq_vieta`) leading-coefficient
formulas, interval root isolation, and cubic positivity (`coeff_lt_of_cubic_pos`), together with
the asymptotic upper bound `< 99994 / 100000` on $\hom(E_n, H) / \hom(P_n, H)$, under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open Filter SimpleGraph
open scoped Matrix

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3]

/-! ### Four-Orbit Identification and Path-Family Matrix Formulas for $\widehat{T}(x, y, z)$ -/

section TxyzHatBridge

/-- Equivalence between the automorphic similarity classes of `TxyzHat x y z` and `Fin 4` induced
by `txyzDepth` when `1 ≤ x`, `1 ≤ y`, and `1 ≤ z`. -/
noncomputable def txyzHatOrbitEquiv {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    AutomorphicOrbit (TxyzHat x y z) ≃ Fin 4 :=
  automorphicOrbitEquiv (TxyzHat x y z) txyzDepth (surjective_txyzDepth hx hy hz)
    fun _ _ ↦ automorphicallySimilar_iff.trans exists_iso_TxyzHat_iff_txyzDepth_eq
/-- Definitional unfolding of `txyzHatOrbitEquiv`. -/
theorem txyzHatOrbitEquiv_def {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzHatOrbitEquiv hx hy hz =
      automorphicOrbitEquiv (TxyzHat x y z) txyzDepth (surjective_txyzDepth hx hy hz)
        fun _ _ ↦ automorphicallySimilar_iff.trans exists_iso_TxyzHat_iff_txyzDepth_eq := by rfl
/-- `txyzHatOrbitEquiv` sends the automorphic orbit of `u` to `txyzDepth u`. -/
@[simp] theorem txyzHatOrbitEquiv_orbitProj {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (u : TxyzVertex x y z) :
    txyzHatOrbitEquiv hx hy hz (orbitProj (TxyzHat x y z) u) = txyzDepth u := by
  rw [txyzHatOrbitEquiv_def, automorphicOrbitEquiv_orbitProj]
/-- `(txyzHatOrbitEquiv hx hy hz).symm i` is the automorphic orbit of `txyzRep hx hy hz i`. -/
@[simp] theorem txyzHatOrbitEquiv_symm_apply {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (i : Fin 4) : (txyzHatOrbitEquiv hx hy hz).symm i =
      orbitProj (TxyzHat x y z) (txyzRep hx hy hz i) := by
  apply (txyzHatOrbitEquiv hx hy hz).injective; simp

private lemma orbitProj_TxyzHat_eq_rep_iff {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (w : TxyzVertex x y z) (i : Fin 4) :
    orbitProj (TxyzHat x y z) w = orbitProj (TxyzHat x y z) (txyzRep hx hy hz i) ↔
      txyzDepth w = i := by
  rw [orbitProj_eq_iff, automorphicallySimilar_iff, exists_iso_TxyzHat_iff_txyzDepth_eq,
    txyzDepth_txyzRep]
/-- Under `txyzHatOrbitEquiv`, `orbitSizeVec (TxyzHat x y z)` transports to `txyzSizeVec x y z`. -/
theorem orbitSizeVec_comp_txyzHatOrbitEquiv_symm {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    orbitSizeVec (TxyzHat x y z) ∘ (txyzHatOrbitEquiv hx hy hz).symm = txyzSizeVec x y z := by
  funext i; simp only [Function.comp_apply, txyzHatOrbitEquiv_symm_apply, orbitSizeVec_apply,
    ← natCard_txyzDepth_eq x y z i]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ orbitProj_TxyzHat_eq_rep_iff hx hy hz w i)
/-- Reindexing `automorphicMatrix (TxyzHat x y z)` along `txyzHatOrbitEquiv` yields
`txyzHatMatrix x y z`. -/
theorem reindex_txyzHatOrbitEquiv_automorphicMatrix {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    Matrix.reindex (txyzHatOrbitEquiv hx hy hz) (txyzHatOrbitEquiv hx hy hz)
        (automorphicMatrix (TxyzHat x y z)) = txyzHatMatrix x y z := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, txyzHatOrbitEquiv_symm_apply,
    automorphicMatrix_orbitProj]
  have heq := natCard_adj_TxyzHat_txyzDepth_eq x y z (txyzRep hx hy hz i) j
  rw [txyzDepth_txyzRep] at heq; rw [← heq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦
    and_congr_right' (orbitProj_TxyzHat_eq_rep_iff hx hy hz w j))
/-- Under `txyzHatOrbitEquiv`, the $P_4$ leaf-pinned orbit vector of `TxyzHat x y z` equals
`txyzHatLeafSeed x y z`. -/
theorem orbitPinnedVec_pathGraph_four_zero_TxyzHat {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) : orbitPinnedVec (SimpleGraph.pathGraph 4) 0 (TxyzHat x y z) ∘
      (txyzHatOrbitEquiv hx hy hz).symm = txyzHatLeafSeed x y z := by
  funext i; simp [pinnedHomCount_pathGraph_four_zero_TxyzHat]
/-- Under `txyzHatOrbitEquiv`, the $P_4$ interior-pinned orbit vector of `TxyzHat x y z` equals
`txyzHatNonleafSeed x y z`. -/
theorem orbitPinnedVec_pathGraph_four_one_TxyzHat {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) : orbitPinnedVec (SimpleGraph.pathGraph 4) 1 (TxyzHat x y z) ∘
      (txyzHatOrbitEquiv hx hy hz).symm = txyzHatNonleafSeed x y z := by
  funext i; simp [pinnedHomCount_pathGraph_four_one_TxyzHat]

/-- Matrix-power formula for $\hom(P_{n + 4}, \widehat{T}(x, y, z))$ when `1 ≤ x, y, z`. -/
theorem homCount_pathGraph_add_four_TxyzHat {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (n : ℕ) : homCount (SimpleGraph.pathGraph (n + 4)) (TxyzHat x y z) =
      txyzSizeVec x y z ⬝ᵥ ((txyzHatMatrix x y z ^ n) *ᵥ txyzHatLeafSeed x y z) := by
  have : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  rw [← homCount_congr_left (pathAppendPathFourLeafIso n),
    homCount_pathAppend_eq_of_orbitEquiv _ _ (isSymmetric_TxyzHat x y z)
      (txyzHatOrbitEquiv hx hy hz) n,
    orbitSizeVec_comp_txyzHatOrbitEquiv_symm, reindex_txyzHatOrbitEquiv_automorphicMatrix,
    orbitPinnedVec_pathGraph_four_zero_TxyzHat]
/-- Matrix-power formula for $\hom(E_{n + 4}, \widehat{T}(x, y, z))$ when `1 ≤ x, y, z`. -/
theorem homCount_enGraph_add_four_TxyzHat {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (n : ℕ) : homCount (enGraph (n + 4)) (TxyzHat x y z) =
      txyzSizeVec x y z ⬝ᵥ ((txyzHatMatrix x y z ^ n) *ᵥ txyzHatNonleafSeed x y z) := by
  have : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  rw [← homCount_congr_left (pathAppendPathFourNonleafIso n),
    homCount_pathAppend_eq_of_orbitEquiv _ _ (isSymmetric_TxyzHat x y z)
      (txyzHatOrbitEquiv hx hy hz) n,
    orbitSizeVec_comp_txyzHatOrbitEquiv_symm, reindex_txyzHatOrbitEquiv_automorphicMatrix,
    orbitPinnedVec_pathGraph_four_one_TxyzHat]
/-- Exponential expansion of $\hom(P_{n + 4}, \widehat{T}(x, y, z))$ and
$\hom(E_{n + 4}, \widehat{T}(x, y, z))$ along four distinct real roots of the characteristic
polynomial of `txyzHatMatrix x y z`. -/
theorem exists_spectral_coeffs_TxyzHat {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    {lam : Fin 4 → ℝ} (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i)) :
    ∃ c c' : Fin 4 → ℝ,
      (∀ n : ℕ, (homCount (SimpleGraph.pathGraph (n + 4)) (TxyzHat x y z) : ℝ) =
        ∑ i : Fin 4, c i * (lam i) ^ n) ∧
      (∀ n : ℕ, (homCount (enGraph (n + 4)) (TxyzHat x y z) : ℝ) =
        ∑ i : Fin 4, c' i * (lam i) ^ n) := by
  have : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  have hroot' : ∀ i : Fin 4,
      ((Matrix.reindex (txyzHatOrbitEquiv hx hy hz) (txyzHatOrbitEquiv hx hy hz)
        (automorphicMatrix (TxyzHat x y z))).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i) := by
    rw [reindex_txyzHatOrbitEquiv_automorphicMatrix]; exact hlam_root
  obtain ⟨c, hc⟩ := exists_coeffs_of_orbitEquiv_roots (isSymmetric_TxyzHat x y z)
    (txyzHatOrbitEquiv hx hy hz) hlam_inj hroot' (SimpleGraph.pathGraph 4) 0
  obtain ⟨c', hc'⟩ := exists_coeffs_of_orbitEquiv_roots (isSymmetric_TxyzHat x y z)
    (txyzHatOrbitEquiv hx hy hz) hlam_inj hroot' (SimpleGraph.pathGraph 4) 1
  exact ⟨c, c', fun n ↦ by rw [← homCount_congr_left (pathAppendPathFourLeafIso n), hc n],
    fun n ↦ by rw [← homCount_congr_left (pathAppendPathFourNonleafIso n), hc' n]⟩

end TxyzHatBridge

/-! ### Asymptotic Dominance, Vandermonde Leading Coefficient, and Vieta Reductions -/

section VandermondeAndVieta

private lemma tendsto_sum_exp_div_pow_dominant {c lam : Fin 4 → ℝ} (hpos : 0 < lam 0)
    (hdom : ∀ j : Fin 4, j ≠ 0 → |lam j| < lam 0) :
    Tendsto (fun n : ℕ ↦ (∑ i : Fin 4, c i * (lam i) ^ n) / (lam 0) ^ n) atTop (nhds (c 0)) := by
  have hterm : ∀ j : Fin 4, j ≠ 0 →
      Tendsto (fun n : ℕ ↦ c j * (lam j / lam 0) ^ n) atTop (nhds 0) := fun j hj ↦ by
    have habs : |lam j / lam 0| < 1 := by
      rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; exact hdom j hj
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul (c j)
  have hsum : Tendsto
      (fun n : ℕ ↦ c 0 + c 1 * (lam 1 / lam 0) ^ n +
        c 2 * (lam 2 / lam 0) ^ n + c 3 * (lam 3 / lam 0) ^ n) atTop (nhds (c 0)) := by
    simpa using
      ((tendsto_const_nhds.add (hterm 1 (by decide))).add (hterm 2 (by decide))).add
        (hterm 3 (by decide))
  refine hsum.congr fun n ↦ ?_
  have hne : (lam 0) ^ n ≠ 0 := pow_ne_zero n hpos.ne'
  rw [Fin.sum_univ_four, div_pow, div_pow, div_pow]; field_simp
/-- If `lam 0 > 0` strictly dominates `|lam j|` for `j ≠ 0` and `c' 0 < c 0`, then eventually
`e n < p n`. -/
theorem eventually_lt_of_dominant_root {p e : ℕ → ℝ} {c c' lam : Fin 4 → ℝ}
    (hp : ∀ n : ℕ, p n = ∑ i : Fin 4, c i * (lam i) ^ n)
    (he : ∀ n : ℕ, e n = ∑ i : Fin 4, c' i * (lam i) ^ n)
    (hpos : 0 < lam 0) (hdom : ∀ j : Fin 4, j ≠ 0 → |lam j| < lam 0) (hc : c' 0 < c 0) :
    ∀ᶠ n in atTop, e n < p n := by
  have htp := (tendsto_sum_exp_div_pow_dominant (c := c) hpos hdom).congr fun n ↦ by rw [← hp n]
  have hte := (tendsto_sum_exp_div_pow_dominant (c := c') hpos hdom).congr fun n ↦ by rw [← he n]
  filter_upwards [(htp.sub hte).eventually (lt_mem_nhds (sub_pos.mpr hc))] with n hn
  rw [← sub_div, div_pos_iff_of_pos_right (pow_pos hpos n)] at hn; linarith
/-- If `lam 0 > 0` strictly dominates `|lam j|` for `j ≠ 0` and `c 0 ≠ 0`, then `e n / p n`
converges to `c' 0 / c 0` as `n → ∞`. -/
theorem tendsto_div_of_dominant_root {p e : ℕ → ℝ} {c c' lam : Fin 4 → ℝ}
    (hp : ∀ n : ℕ, p n = ∑ i : Fin 4, c i * (lam i) ^ n)
    (he : ∀ n : ℕ, e n = ∑ i : Fin 4, c' i * (lam i) ^ n)
    (hpos : 0 < lam 0) (hdom : ∀ j : Fin 4, j ≠ 0 → |lam j| < lam 0) (hc0 : c 0 ≠ 0) :
    Tendsto (fun n ↦ e n / p n) atTop (nhds (c' 0 / c 0)) := by
  have htp := (tendsto_sum_exp_div_pow_dominant (c := c) hpos hdom).congr fun n ↦ by rw [← hp n]
  have hte := (tendsto_sum_exp_div_pow_dominant (c := c') hpos hdom).congr fun n ↦ by rw [← he n]
  exact (hte.div htp hc0).congr fun n ↦
    div_div_div_cancel_right₀ (pow_ne_zero n hpos.ne') (e n) (p n)

/-- Lagrange-Vandermonde formula expressing the leading coefficient `c 0` of a four-term
exponential sequence `s n = ∑ i, c i * (lam i) ^ n` in terms of `s 0, s 1, s 2, s 3`. -/
theorem leading_coeff_eq_lagrange {s : ℕ → ℝ} {c lam : Fin 4 → ℝ}
    (hlam : Function.Injective lam) (hs : ∀ n : ℕ, s n = ∑ i : Fin 4, c i * (lam i) ^ n) :
    c 0 = (-(s 0) * (lam 1 * lam 2 * lam 3) +
        s 1 * (lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3) -
        s 2 * (lam 1 + lam 2 + lam 3) + s 3) /
      ((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3)) := by
  have hden : (lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr fun h ↦ absurd (hlam h) (by decide))
      (sub_ne_zero.mpr fun h ↦ absurd (hlam h) (by decide)))
      (sub_ne_zero.mpr fun h ↦ absurd (hlam h) (by decide))
  have hs0 := hs 0; rw [Fin.sum_univ_four] at hs0
  have hs1 := hs 1; rw [Fin.sum_univ_four] at hs1
  have hs2 := hs 2; rw [Fin.sum_univ_four] at hs2
  have hs3 := hs 3; rw [Fin.sum_univ_four] at hs3
  refine eq_div_of_mul_eq hden ?_; rw [hs0, hs1, hs2, hs3]; ring
/-- Vandermonde row-0 formula for the difference `c 0 - c' 0` between leading exponential
coefficients of two sequences `p` and `e`. -/
theorem coeff_sub_eq_vandermonde {p e : ℕ → ℝ} {c c' lam : Fin 4 → ℝ}
    (hlam : Function.Injective lam)
    (hp : ∀ n : ℕ, p n = ∑ i : Fin 4, c i * (lam i) ^ n)
    (he : ∀ n : ℕ, e n = ∑ i : Fin 4, c' i * (lam i) ^ n) :
    c 0 - c' 0 = (-(p 0 - e 0) * (lam 1 * lam 2 * lam 3) +
        (p 1 - e 1) * (lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3) -
        (p 2 - e 2) * (lam 1 + lam 2 + lam 3) + (p 3 - e 3)) /
      ((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3)) := by
  rw [leading_coeff_eq_lagrange hlam hp, leading_coeff_eq_lagrange hlam he]; ring

private lemma eq_zero_of_cubic_eq_zero_four {d3 d2 d1 d0 l0 l1 l2 l3 : ℝ}
    (h01 : l0 ≠ l1) (h02 : l0 ≠ l2) (h03 : l0 ≠ l3)
    (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3)
    (e0 : d3 * l0 ^ 3 + d2 * l0 ^ 2 + d1 * l0 + d0 = 0)
    (e1 : d3 * l1 ^ 3 + d2 * l1 ^ 2 + d1 * l1 + d0 = 0)
    (e2 : d3 * l2 ^ 3 + d2 * l2 ^ 2 + d1 * l2 + d0 = 0)
    (e3 : d3 * l3 ^ 3 + d2 * l3 ^ 2 + d1 * l3 + d0 = 0) :
    d3 = 0 ∧ d2 = 0 ∧ d1 = 0 ∧ d0 = 0 := by
  have q1 : d3 * (l1 ^ 2 + l1 * l0 + l0 ^ 2) + d2 * (l1 + l0) + d1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h01.symm) (by linear_combination e1 - e0)
  have q2 : d3 * (l2 ^ 2 + l2 * l0 + l0 ^ 2) + d2 * (l2 + l0) + d1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h02.symm) (by linear_combination e2 - e0)
  have q3 : d3 * (l3 ^ 2 + l3 * l0 + l0 ^ 2) + d2 * (l3 + l0) + d1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h03.symm) (by linear_combination e3 - e0)
  have r2 : d3 * (l2 + l1 + l0) + d2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12.symm) (by linear_combination q2 - q1)
  have r3 : d3 * (l3 + l1 + l0) + d2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h13.symm) (by linear_combination q3 - q1)
  have hd3 : d3 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h23.symm) (by linear_combination r3 - r2)
  have hd2 : d2 = 0 := by linear_combination r2 - (l2 + l1 + l0) * hd3
  have hd1 : d1 = 0 := by
    linear_combination q1 - (l1 ^ 2 + l1 * l0 + l0 ^ 2) * hd3 - (l1 + l0) * hd2
  have hd0 : d0 = 0 := by linear_combination e0 - l0 ^ 3 * hd3 - l0 ^ 2 * hd2 - l0 * hd1
  exact ⟨hd3, hd2, hd1, hd0⟩

/-- Vieta's elementary symmetric identities for four distinct real roots of the characteristic
polynomial of `txyzHatMatrix x y z`. -/
theorem vieta_txyzHat_roots {x y z : ℕ} {lam : Fin 4 → ℝ}
    (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i)) :
    lam 0 * lam 1 * lam 2 * lam 3 = (x : ℝ) * (z : ℝ) ∧
      lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 +
        lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3 = -((y : ℝ) + (z : ℝ)) ∧
      lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
        lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3 = -((x : ℝ) + (y : ℝ) + (z : ℝ)) ∧
      lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
  have heval : ∀ i : Fin 4,
      (lam i) ^ 4 - (lam i) ^ 3 - ((x : ℝ) + (y : ℝ) + (z : ℝ)) * (lam i) ^ 2 +
        ((y : ℝ) + (z : ℝ)) * (lam i) + (x : ℝ) * (z : ℝ) = 0 := fun i ↦ by
    have hr := hlam_root i; rw [charpoly_txyzHatMatrix] at hr
    simpa [Polynomial.IsRoot.def, Nat.cast_add, Nat.cast_mul, add_assoc] using hr
  let s1 := lam 0 + lam 1 + lam 2 + lam 3
  let s2 := lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
    lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3
  let s3 := lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 +
    lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3
  let s4 := lam 0 * lam 1 * lam 2 * lam 3
  have hprod : ∀ i : Fin 4,
      (lam i - lam 0) * (lam i - lam 1) * (lam i - lam 2) * (lam i - lam 3) = 0 :=
    forall_fin_four (by ring) (by ring) (by ring) (by ring)
  have hcub : ∀ i : Fin 4,
      (s1 - 1) * (lam i) ^ 3 + (-s2 - ((x : ℝ) + (y : ℝ) + (z : ℝ))) * (lam i) ^ 2 +
        (s3 + ((y : ℝ) + (z : ℝ))) * (lam i) + (-s4 + (x : ℝ) * (z : ℝ)) = 0 := fun i ↦ by
    linear_combination heval i - hprod i
  obtain ⟨hd3, hd2, hd1, hd0⟩ := eq_zero_of_cubic_eq_zero_four
    (fun h ↦ absurd (hlam_inj h) (by decide)) (fun h ↦ absurd (hlam_inj h) (by decide))
    (fun h ↦ absurd (hlam_inj h) (by decide)) (fun h ↦ absurd (hlam_inj h) (by decide))
    (fun h ↦ absurd (hlam_inj h) (by decide)) (fun h ↦ absurd (hlam_inj h) (by decide))
    (hcub 0) (hcub 1) (hcub 2) (hcub 3)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Elementary symmetric polynomials of `lam 1, lam 2, lam 3` expressed in terms of a nonzero root
`lam 0` of `txyzHatMatrix x y z`. -/
theorem vieta_txyzHat_minor_syms {x y z : ℕ} {lam : Fin 4 → ℝ}
    (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i))
    (hlam0 : lam 0 ≠ 0) :
    lam 1 * lam 2 * lam 3 = ((x : ℝ) * (z : ℝ)) / lam 0 ∧
      lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3 =
        (-((y : ℝ) + (z : ℝ))) / lam 0 - ((x : ℝ) * (z : ℝ)) / lam 0 ^ 2 ∧
      lam 1 + lam 2 + lam 3 = 1 - lam 0 := by
  obtain ⟨hv4, hv3, _, hv1⟩ := vieta_txyzHat_roots hlam_inj hlam_root
  refine ⟨eq_div_of_mul_eq hlam0 (by linear_combination hv4), ?_, by linarith⟩
  apply eq_of_sub_eq_zero; field_simp [hlam0]; linear_combination lam 0 * hv3 - hv4

/-- Vieta-reduced formula for `c 0 - c' 0` in terms of `lam 0` and `(lam 0 - lam 1) * ...`. -/
theorem coeff_sub_eq_vieta {x y z : ℕ} {p e : ℕ → ℝ} {c c' lam : Fin 4 → ℝ}
    (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i))
    (hlam0 : lam 0 ≠ 0)
    (hp : ∀ n : ℕ, p n = ∑ i : Fin 4, c i * (lam i) ^ n)
    (he : ∀ n : ℕ, e n = ∑ i : Fin 4, c' i * (lam i) ^ n) :
    c 0 - c' 0 = (-((p 0 - e 0) * (x : ℝ) * (z : ℝ)) / lam 0 -
        (p 1 - e 1) * (((y : ℝ) + (z : ℝ)) / lam 0 + ((x : ℝ) * (z : ℝ)) / lam 0 ^ 2) -
        (p 2 - e 2) * (1 - lam 0) + (p 3 - e 3)) /
      ((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3)) := by
  obtain ⟨hm3, hm2, hm1⟩ := vieta_txyzHat_minor_syms hlam_inj hlam_root hlam0
  rw [coeff_sub_eq_vandermonde hlam_inj hp he, hm3, hm2, hm1]
  congr 1; field_simp [hlam0]; ring

/-- Cubic positivity criterion ensuring `c' 0 < c 0` when `lam 0 > 0` is the dominant real root of
`txyzHatMatrix x y z`. -/
theorem coeff_lt_of_cubic_pos {x y z : ℕ} {p e : ℕ → ℝ} {c c' lam : Fin 4 → ℝ}
    (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i))
    (hpos : 0 < lam 0) (hdom : ∀ j : Fin 4, j ≠ 0 → |lam j| < lam 0)
    (hp : ∀ n : ℕ, p n = ∑ i : Fin 4, c i * (lam i) ^ n)
    (he : ∀ n : ℕ, e n = ∑ i : Fin 4, c' i * (lam i) ^ n)
    (hcub : 0 < (p 2 - e 2) * lam 0 ^ 3 + ((p 3 - e 3) - (p 2 - e 2)) * lam 0 ^ 2 -
      ((p 0 - e 0) * (x : ℝ) * (z : ℝ) + (p 1 - e 1) * ((y : ℝ) + (z : ℝ))) * lam 0 -
      (p 1 - e 1) * (x : ℝ) * (z : ℝ)) :
    c' 0 < c 0 := by
  have hlt : ∀ j : Fin 4, j ≠ 0 → 0 < lam 0 - lam j := fun j hj ↦
    sub_pos.mpr ((le_abs_self (lam j)).trans_lt (hdom j hj))
  have hden : 0 < (lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3) :=
    mul_pos (mul_pos (hlt 1 (by decide)) (hlt 2 (by decide))) (hlt 3 (by decide))
  have hnum : 0 < -((p 0 - e 0) * (x : ℝ) * (z : ℝ)) / lam 0 -
      (p 1 - e 1) * (((y : ℝ) + (z : ℝ)) / lam 0 + ((x : ℝ) * (z : ℝ)) / lam 0 ^ 2) -
      (p 2 - e 2) * (1 - lam 0) + (p 3 - e 3) := by
    have hsq : 0 < lam 0 ^ 2 := sq_pos_of_pos hpos
    have hid : (-((p 0 - e 0) * (x : ℝ) * (z : ℝ)) / lam 0 -
        (p 1 - e 1) * (((y : ℝ) + (z : ℝ)) / lam 0 + ((x : ℝ) * (z : ℝ)) / lam 0 ^ 2) -
        (p 2 - e 2) * (1 - lam 0) + (p 3 - e 3)) * lam 0 ^ 2 =
        (p 2 - e 2) * lam 0 ^ 3 + ((p 3 - e 3) - (p 2 - e 2)) * lam 0 ^ 2 -
          ((p 0 - e 0) * (x : ℝ) * (z : ℝ) + (p 1 - e 1) * ((y : ℝ) + (z : ℝ))) * lam 0 -
          (p 1 - e 1) * (x : ℝ) * (z : ℝ) := by field_simp [hpos.ne']; ring
    nlinarith
  have hpos_sub : 0 < c 0 - c' 0 := by
    rw [coeff_sub_eq_vieta hlam_inj hlam_root hpos.ne' hp he]; exact div_pos hnum hden
  linarith

/-- Closed-form expression for `c 0` solely in terms of `lam 0` and `s 0, s 1, s 2, s 3` via
polynomial Vieta elimination. -/
theorem leading_coeff_eq_cubic_div {x y z : ℕ} {s : ℕ → ℝ} {c lam : Fin 4 → ℝ}
    (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i))
    (hs : ∀ n : ℕ, s n = ∑ i : Fin 4, c i * (lam i) ^ n) :
    c 0 = (s 0 * lam 0 ^ 3 + (s 1 - s 0) * lam 0 ^ 2 -
        (((x : ℝ) + (y : ℝ) + (z : ℝ)) * s 0 + s 1 - s 2) * lam 0 +
        (((y : ℝ) + (z : ℝ)) * s 0 - ((x : ℝ) + (y : ℝ) + (z : ℝ)) * s 1 - s 2 + s 3)) /
      (4 * lam 0 ^ 3 - 3 * lam 0 ^ 2 - 2 * ((x : ℝ) + (y : ℝ) + (z : ℝ)) * lam 0 +
        ((y : ℝ) + (z : ℝ))) := by
  obtain ⟨_, hv3, hv2, hv1⟩ := vieta_txyzHat_roots hlam_inj hlam_root
  have hm1 : lam 1 + lam 2 + lam 3 = 1 - lam 0 := by linarith
  have hm2 : lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3 =
      -((x : ℝ) + (y : ℝ) + (z : ℝ)) - lam 0 + lam 0 ^ 2 := by
    linear_combination hv2 - lam 0 * hm1
  have hm3 : lam 1 * lam 2 * lam 3 =
      -((y : ℝ) + (z : ℝ)) + ((x : ℝ) + (y : ℝ) + (z : ℝ)) * lam 0 +
        lam 0 ^ 2 - lam 0 ^ 3 := by linear_combination hv3 - lam 0 * hm2
  have hden : (lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3) =
      4 * lam 0 ^ 3 - 3 * lam 0 ^ 2 - 2 * ((x : ℝ) + (y : ℝ) + (z : ℝ)) * lam 0 +
        ((y : ℝ) + (z : ℝ)) := by linear_combination -lam 0 ^ 2 * hm1 + lam 0 * hm2 - hm3
  rw [leading_coeff_eq_lagrange hlam_inj hs, hden, hm3, hm2, hm1]; ring

end VandermondeAndVieta

/-! ### Specialization to $\widehat{T}(400, 3, 800)$, Simple Double Tree, and Ratio $< 0.99994$ -/

section TxyzHat400_3_800

/-- The target graph `TxyzHat 400 3 800` has exactly `961601` vertices. -/
theorem natCard_txyzVertex_400_3_800 : Nat.card (TxyzVertex 400 3 800) = 961601 :=
  natCard_txyzVertex 400 3 800

/-- Characteristic polynomial $t^4 - t^3 - 1203 t^2 + 803 t + 320000$ of
`txyzHatMatrix 400 3 800`. -/
theorem charpoly_txyzHatMatrix_400_3_800 :
    ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.C 1203 * Polynomial.X ^ 2 +
        Polynomial.C 803 * Polynomial.X + Polynomial.C 320000 := by
  rw [charpoly_txyzHatMatrix]; norm_num

private def fHatFn (t : ℝ) : ℝ := t ^ 4 - t ^ 3 - 1203 * t ^ 2 + 803 * t + 320000
private lemma continuous_fHatFn : Continuous fHatFn :=
  ((((continuous_id.pow 4).sub (continuous_id.pow 3)).sub
    (continuous_const.mul (continuous_id.pow 2))).add
    (continuous_const.mul continuous_id)).add continuous_const
private lemma isRoot_charpoly_400_3_800_iff {t : ℝ} :
    ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot t ↔ fHatFn t = 0 := by
  rw [charpoly_txyzHatMatrix_400_3_800, Polynomial.IsRoot.def]; simp [fHatFn]

private lemma exists_root_fHatFn_of_neg_pos {a b : ℝ} (hab : a < b)
    (ha : fHatFn a < 0) (hb : 0 < fHatFn b) :
    ∃ r : ℝ, ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot r ∧
      a < r ∧ r < b := by
  obtain ⟨r, ⟨har, hrb⟩, hr0⟩ :=
    intermediate_value_Icc hab.le continuous_fHatFn.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨r, isRoot_charpoly_400_3_800_iff.mpr hr0,
    lt_of_le_of_ne har fun h ↦ ha.ne (h ▸ hr0), lt_of_le_of_ne hrb fun h ↦ hb.ne' (h ▸ hr0)⟩
private lemma exists_root_fHatFn_of_pos_neg {a b : ℝ} (hab : a < b)
    (ha : 0 < fHatFn a) (hb : fHatFn b < 0) :
    ∃ r : ℝ, ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot r ∧
      a < r ∧ r < b := by
  obtain ⟨r, ⟨har, hrb⟩, hr0⟩ :=
    intermediate_value_Icc' hab.le continuous_fHatFn.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨r, isRoot_charpoly_400_3_800_iff.mpr hr0,
    lt_of_le_of_ne har fun h ↦ ha.ne' (h ▸ hr0), lt_of_le_of_ne hrb fun h ↦ hb.ne (h ▸ hr0)⟩

/-- Existence of four distinct real roots of `charpoly (txyzHatMatrix 400 3 800)` isolated in the
intervals `(28393/1000, 28394/1000)`, `(20428/1000, 20429/1000)`, `(-19436/1000, -19435/1000)`,
and `(-28386/1000, -28385/1000)`. -/
theorem exists_roots_charpoly_txyzHat_400_3_800 :
    ∃ lam : Fin 4 → ℝ, Function.Injective lam ∧
      (∀ i : Fin 4, ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i)) ∧
      (28393 / 1000 < lam 0 ∧ lam 0 < 28394 / 1000) ∧
      (20428 / 1000 < lam 1 ∧ lam 1 < 20429 / 1000) ∧
      (-19436 / 1000 < lam 2 ∧ lam 2 < -19435 / 1000) ∧
      (-28386 / 1000 < lam 3 ∧ lam 3 < -28385 / 1000) := by
  obtain ⟨r0, hr0, h0a, h0b⟩ := exists_root_fHatFn_of_neg_pos (a := 28393 / 1000)
    (b := 28394 / 1000) (by norm_num) (by simp only [fHatFn]; norm_num)
    (by simp only [fHatFn]; norm_num)
  obtain ⟨r1, hr1, h1a, h1b⟩ := exists_root_fHatFn_of_pos_neg (a := 20428 / 1000)
    (b := 20429 / 1000) (by norm_num) (by simp only [fHatFn]; norm_num)
    (by simp only [fHatFn]; norm_num)
  obtain ⟨r2, hr2, h2a, h2b⟩ := exists_root_fHatFn_of_neg_pos (a := -19436 / 1000)
    (b := -19435 / 1000) (by norm_num) (by simp only [fHatFn]; norm_num)
    (by simp only [fHatFn]; norm_num)
  obtain ⟨r3, hr3, h3a, h3b⟩ := exists_root_fHatFn_of_pos_neg (a := -28386 / 1000)
    (b := -28385 / 1000) (by norm_num) (by simp only [fHatFn]; norm_num)
    (by simp only [fHatFn]; norm_num)
  refine ⟨![r0, r1, r2, r3], ?_, forall_fin_four hr0 hr1 hr2 hr3,
    ⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
  exact forall_fin_four
    (forall_fin_four (fun _ ↦ rfl) (fun h ↦ by simp at h; linarith)
      (fun h ↦ by simp at h; linarith) (fun h ↦ by simp at h; linarith))
    (forall_fin_four (fun h ↦ by simp at h; linarith) (fun _ ↦ rfl)
      (fun h ↦ by simp at h; linarith) (fun h ↦ by simp at h; linarith))
    (forall_fin_four (fun h ↦ by simp at h; linarith) (fun h ↦ by simp at h; linarith)
      (fun _ ↦ rfl) (fun h ↦ by simp at h; linarith))
    (forall_fin_four (fun h ↦ by simp at h; linarith) (fun h ↦ by simp at h; linarith)
      (fun h ↦ by simp at h; linarith) (fun _ ↦ rfl))

private lemma txyzHatMatrix_mulVec_vec4 (x y z a b c d : ℕ) :
    txyzHatMatrix x y z *ᵥ ![a, b, c, d] = ![a + x * b, a + y * c, b + z * d, c] :=
  funext (forall_fin_four (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (by simp [Matrix.mulVec, dotProduct]))
private lemma txyzSizeVec_dotProduct_vec4 (x y z a b c d : ℕ) :
    txyzSizeVec x y z ⬝ᵥ ![a, b, c, d] = a + x * b + x * y * c + x * y * z * d := by
  simp [dotProduct, Fin.sum_univ_four]

/-- Exact homomorphism counts $p_0, p_1, p_2, p_3$ and $e_0, e_1, e_2, e_3$ into
`TxyzHat 400 3 800` for $n \in \{4, 5, 6, 7\}$. -/
theorem homCount_initial_values_TxyzHat_400_3_800 :
    homCount (SimpleGraph.pathGraph 4) (TxyzHat 400 3 800) = 1547053601 ∧
      homCount (SimpleGraph.pathGraph 5) (TxyzHat 400 3 800) = 619861629601 ∧
      homCount (SimpleGraph.pathGraph 6) (TxyzHat 400 3 800) = 1246390925601 ∧
      homCount (SimpleGraph.pathGraph 7) (TxyzHat 400 3 800) = 498962158974001 ∧
      homCount (enGraph 4) (TxyzHat 400 3 800) = 1547053601 ∧
      homCount (enGraph 5) (TxyzHat 400 3 800) = 620125313201 ∧
      homCount (enGraph 6) (TxyzHat 400 3 800) = 1251457489201 ∧
      homCount (enGraph 7) (TxyzHat 400 3 800) = 498919881388401 := by
  have hleaf : txyzHatLeafSeed 400 3 800 = ![1123601, 4413, 643604, 804] :=
    funext (forall_fin_four (by simp) (by simp) (by simp) (by simp))
  have hnonleaf : txyzHatNonleafSeed 400 3 800 = ![802401, 11216, 644004, 801] :=
    funext (forall_fin_four (by simp) (by simp) (by simp) (by simp))
  have hp := fun k ↦ homCount_pathGraph_add_four_TxyzHat (x := 400) (y := 3) (z := 800)
    (by decide) (by decide) (by decide) k
  have he := fun k ↦ homCount_enGraph_add_four_TxyzHat (x := 400) (y := 3) (z := 800)
    (by decide) (by decide) (by decide) k
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have he0 := he 0; have he1 := he 1; have he2 := he 2; have he3 := he 3
  simp only [pow_zero, pow_succ', Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hleaf, hnonleaf,
    txyzHatMatrix_mulVec_vec4, txyzSizeVec_dotProduct_vec4] at hp0 hp1 hp2 hp3 he0 he1 he2 he3
  norm_num at hp0 hp1 hp2 hp3 he0 he1 he2 he3
  exact ⟨hp0, hp1, hp2, hp3, he0, he1, he2, he3⟩
/-- Exact values of $p_k - e_k$ for $k = 0, 1, 2, 3$ at `TxyzHat 400 3 800`. -/
theorem homCount_sub_initial_values_TxyzHat_400_3_800 :
    (homCount (SimpleGraph.pathGraph 4) (TxyzHat 400 3 800) : ℝ) -
        (homCount (enGraph 4) (TxyzHat 400 3 800) : ℝ) = 0 ∧
      (homCount (SimpleGraph.pathGraph 5) (TxyzHat 400 3 800) : ℝ) -
        (homCount (enGraph 5) (TxyzHat 400 3 800) : ℝ) = -263683600 ∧
      (homCount (SimpleGraph.pathGraph 6) (TxyzHat 400 3 800) : ℝ) -
        (homCount (enGraph 6) (TxyzHat 400 3 800) : ℝ) = -5066563600 ∧
      (homCount (SimpleGraph.pathGraph 7) (TxyzHat 400 3 800) : ℝ) -
        (homCount (enGraph 7) (TxyzHat 400 3 800) : ℝ) = 42277585600 := by
  obtain ⟨hp0, hp1, hp2, hp3, he0, he1, he2, he3⟩ := homCount_initial_values_TxyzHat_400_3_800
  rw [hp0, hp1, hp2, hp3, he0, he1, he2, he3]; norm_num

/-- The auxiliary cubic $h(t) = -5066563600 t^3 + 47344149200 t^2 + 211737930800 t +
84378752000000$ is strictly positive for all $t \le 28394 / 1000$. -/
theorem cubic_pos_of_le_28394_div_1000 {t : ℝ} (ht : t ≤ 28394 / 1000) :
    0 < -5066563600 * t ^ 3 + 47344149200 * t ^ 2 + 211737930800 * t + 84378752000000 := by
  have hq : 0 < 5066563600 * t ^ 2 + (482579288292 / 5) * t + 1580458332220381 / 625 := by
    nlinarith [sq_nonneg (2 * 5066563600 * t + 482579288292 / 5)]
  have hid : -5066563600 * t ^ 3 + 47344149200 * t ^ 2 + 211737930800 * t + 84378752000000 =
      3930593057467250943 / 312500 + (28394 / 1000 - t) *
        (5066563600 * t ^ 2 + (482579288292 / 5) * t + 1580458332220381 / 625) := by ring
  nlinarith

private lemma fHatFn_strictMono_above_28 {u v : ℝ} (hu : 28 ≤ u) (huv : u < v) :
    fHatFn u < fHatFn v := by
  simp only [fHatFn]
  have hid : (v ^ 4 - v ^ 3 - 1203 * v ^ 2 + 803 * v + 320000) -
      (u ^ 4 - u ^ 3 - 1203 * u ^ 2 + 803 * u + 320000) =
      (v - u) * ((v + u) * (v ^ 2 + u ^ 2) - (v ^ 2 + v * u + u ^ 2) - 1203 * (v + u) + 803) := by
    ring
  have hfac : 0 < (v + u) * (v ^ 2 + u ^ 2) - (v ^ 2 + v * u + u ^ 2) - 1203 * (v + u) + 803 := by
    nlinarith [sq_nonneg (v - 28), sq_nonneg (u - 28), sq_nonneg (v - u)]
  nlinarith
private lemma refined_bounds_of_root_txyzHat_400_3_800 {r : ℝ}
    (hr : ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot r)
    (hlow : 28393 / 1000 < r) : 4069462 / 143325 < r ∧ r < 4976683 / 175277 := by
  have heval0 : fHatFn r = 0 := isRoot_charpoly_400_3_800_iff.mp hr
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hval : fHatFn (4069462 / 143325) < 0 := by simp only [fHatFn]; norm_num
    rcases eq_or_lt_of_le hle with rfl | hlt <;>
      [linarith; linarith [fHatFn_strictMono_above_28 (by linarith) hlt]]
  · by_contra hge; push Not at hge
    have hval : 0 < fHatFn (4976683 / 175277) := by simp only [fHatFn]; norm_num
    rcases eq_or_lt_of_le hge with rfl | hlt <;>
      [linarith; linarith [fHatFn_strictMono_above_28 (by norm_num) hlt]]
private lemma cubic_lt_of_lt {a b c d u v : ℝ} (huv : u < v)
    (hpos : 0 < a * (v ^ 2 + v * u + u ^ 2) + b * (v + u) + c) :
    a * u ^ 3 + b * u ^ 2 + c * u + d < a * v ^ 3 + b * v ^ 2 + c * v + d := by
  have hid : (a * v ^ 3 + b * v ^ 2 + c * v + d) - (a * u ^ 3 + b * u ^ 2 + c * u + d) =
      (v - u) * (a * (v ^ 2 + v * u + u ^ 2) + b * (v + u) + c) := by ring
  nlinarith
/-- Numerical bounds `c' 0 < 11653988859 < 11654710565 < c 0` on the leading exponential
coefficients of $\hom(E_{n + 4}, \widehat{T}(400, 3, 800))$ and
$\hom(P_{n + 4}, \widehat{T}(400, 3, 800))$. -/
theorem leading_coeff_bounds_TxyzHat_400_3_800 {c c' lam : Fin 4 → ℝ}
    (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ i : Fin 4,
      ((txyzHatMatrix 400 3 800).map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam i))
    (h0 : 28393 / 1000 < lam 0 ∧ lam 0 < 28394 / 1000)
    (hp : ∀ n : ℕ, (homCount (SimpleGraph.pathGraph (n + 4)) (TxyzHat 400 3 800) : ℝ) =
      ∑ i : Fin 4, c i * (lam i) ^ n)
    (he : ∀ n : ℕ, (homCount (enGraph (n + 4)) (TxyzHat 400 3 800) : ℝ) =
      ∑ i : Fin 4, c' i * (lam i) ^ n) :
    c' 0 < 11653988859 ∧ 11654710565 < c 0 := by
  obtain ⟨ha, hb⟩ := refined_bounds_of_root_txyzHat_400_3_800 (hlam_root 0) h0.1
  obtain ⟨hp0, hp1, hp2, hp3, he0, he1, he2, he3⟩ := homCount_initial_values_TxyzHat_400_3_800
  have hc0 := leading_coeff_eq_cubic_div hlam_inj hlam_root hp
  have hc0' := leading_coeff_eq_cubic_div hlam_inj hlam_root he
  rw [hp0, hp1, hp2, hp3] at hc0; rw [he0, he1, he2, he3] at hc0'
  norm_num at hc0 hc0'
  set t := lam 0
  have hQ_pos : 0 < 4 * t ^ 3 - 3 * t ^ 2 - 2406 * t + 803 := by nlinarith [sq_nonneg (t - 28)]
  have hQ_low := cubic_lt_of_lt (a := 4) (b := -3) (c := -2406) (d := 803) ha (by nlinarith)
  have hQ_high := cubic_lt_of_lt (a := 4) (b := -3) (c := -2406) (d := 803) hb (by nlinarith)
  have hPp_low := cubic_lt_of_lt (a := 1547053601) (b := 618314576000) (c := -1234576186003)
    (d := -246735488320000) ha (by nlinarith)
  have hPe_high := cubic_lt_of_lt (a := 1547053601) (b := 618578259600) (c := -1229773306003)
    (d := -247100043840000) hb (by nlinarith)
  refine ⟨?_, ?_⟩
  · rw [hc0', div_lt_iff₀ hQ_pos]
    have hcmp : 1547053601 * (4976683 / 175277 : ℝ) ^ 3 +
        618578259600 * (4976683 / 175277 : ℝ) ^ 2 + -1229773306003 * (4976683 / 175277 : ℝ) +
        -247100043840000 <
        11653988859 * (4 * (4069462 / 143325 : ℝ) ^ 3 + -3 * (4069462 / 143325 : ℝ) ^ 2 +
          -2406 * (4069462 / 143325 : ℝ) + 803) := by norm_num
    linarith
  · rw [hc0, lt_div_iff₀ hQ_pos]
    have hcmp : 11654710565 * (4 * (4976683 / 175277 : ℝ) ^ 3 +
        -3 * (4976683 / 175277 : ℝ) ^ 2 + -2406 * (4976683 / 175277 : ℝ) + 803) <
        1547053601 * (4069462 / 143325 : ℝ) ^ 3 + 618314576000 * (4069462 / 143325 : ℝ) ^ 2 +
          -1234576186003 * (4069462 / 143325 : ℝ) + -246735488320000 := by norm_num
    linarith

private lemma dom_roots_of_brackets {lam : Fin 4 → ℝ}
    (h0 : 28393 / 1000 < lam 0 ∧ lam 0 < 28394 / 1000)
    (h1 : 20428 / 1000 < lam 1 ∧ lam 1 < 20429 / 1000)
    (h2 : -19436 / 1000 < lam 2 ∧ lam 2 < -19435 / 1000)
    (h3 : -28386 / 1000 < lam 3 ∧ lam 3 < -28385 / 1000) :
    ∀ j : Fin 4, j ≠ 0 → |lam j| < lam 0 :=
  forall_fin_four (fun h ↦ absurd rfl h) (fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩)
    (fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩) (fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩)
/-- For all sufficiently large `n`, $\hom(E_n, \widehat{T}(400, 3, 800)) <
\hom(P_n, \widehat{T}(400, 3, 800))$ (proved via the cubic positivity criterion). -/
theorem eventually_homCount_enGraph_lt_pathGraph_TxyzHat_400_3_800 :
    ∀ᶠ n in atTop, homCount (enGraph n) (TxyzHat 400 3 800) <
      homCount (SimpleGraph.pathGraph n) (TxyzHat 400 3 800) := by
  obtain ⟨lam, hlam_inj, hlam_root, h0, h1, h2, h3⟩ := exists_roots_charpoly_txyzHat_400_3_800
  obtain ⟨c, c', hp, he⟩ := exists_spectral_coeffs_TxyzHat (x := 400) (y := 3) (z := 800)
    (by decide) (by decide) (by decide) hlam_inj hlam_root
  have hpos : 0 < lam 0 := by linarith [h0.1]
  have hdom := dom_roots_of_brackets h0 h1 h2 h3
  obtain ⟨hd0, hd1, hd2, hd3⟩ := homCount_sub_initial_values_TxyzHat_400_3_800
  have hc_lt : c' 0 < c 0 := coeff_lt_of_cubic_pos hlam_inj hlam_root hpos hdom hp he (by
    rw [hd0, hd1, hd2, hd3]; push_cast; linarith [cubic_pos_of_le_28394_div_1000 h0.2.le])
  have hev4 := eventually_lt_of_dominant_root hp he hpos hdom hc_lt
  rw [Filter.eventually_atTop] at hev4 ⊢
  obtain ⟨N, hN⟩ := hev4
  refine ⟨N + 4, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact Nat.cast_lt.mp (hN k (by omega))
/-- The root-looped target graph $\widehat{T}(400, 3, 800)$ is strongly Leontovich. -/
theorem stronglyLeontovich_TxyzHat_400_3_800 : StronglyLeontovich (TxyzHat 400 3 800) := by
  rw [stronglyLeontovich_def]
  filter_upwards [eventually_homCount_enGraph_lt_pathGraph_TxyzHat_400_3_800,
    Filter.eventually_ge_atTop 1] with n hlt hn1
  exact isLeontovichAt_iff.mpr ⟨enGraph n, isTree_enGraph hn1, hlt⟩
/-- For all sufficiently large `n`, $\hom(E_n, \mathrm{doubleTxyz}(400, 3, 800)) <
\hom(P_n, \mathrm{doubleTxyz}(400, 3, 800))$. -/
theorem eventually_homCount_enGraph_lt_pathGraph_doubleTxyz_400_3_800 :
    ∀ᶠ n in atTop, homCount (enGraph n) (doubleTxyz 400 3 800).toDigraph <
      homCount (SimpleGraph.pathGraph n) (doubleTxyz 400 3 800).toDigraph := by
  filter_upwards [eventually_homCount_enGraph_lt_pathGraph_TxyzHat_400_3_800,
    Filter.eventually_ge_atTop 1] with n hlt hn1
  rw [homCount_doubleTxyz_eq_two_mul (isTree_enGraph hn1) 400 3 800,
    homCount_doubleTxyz_eq_two_mul (SimpleGraph.isTree_pathGraph.mpr (by omega)) 400 3 800]
  omega
/-- The connected loopless simple graph `doubleTxyz 400 3 800` is strongly Leontovich. -/
theorem stronglyLeontovich_doubleTxyz_400_3_800 :
    StronglyLeontovich (doubleTxyz 400 3 800).toDigraph := by
  rw [stronglyLeontovich_def]
  filter_upwards [eventually_homCount_enGraph_lt_pathGraph_doubleTxyz_400_3_800,
    Filter.eventually_ge_atTop 1] with n hlt hn1
  exact isLeontovichAt_iff.mpr ⟨enGraph n, isTree_enGraph hn1, hlt⟩
/-- The asymptotic ratio $\hom(E_n, \widehat{T}(400, 3, 800)) /
\hom(P_n, \widehat{T}(400, 3, 800))$ converges to a limit strictly smaller than
`99994 / 100000`. -/
theorem exists_tendsto_homCount_enGraph_div_pathGraph_TxyzHat_400_3_800 :
    ∃ r : ℝ, r < 99994 / 100000 ∧
      Tendsto (fun n ↦ (homCount (enGraph n) (TxyzHat 400 3 800) : ℝ) /
        (homCount (SimpleGraph.pathGraph n) (TxyzHat 400 3 800) : ℝ)) atTop (nhds r) := by
  obtain ⟨lam, hlam_inj, hlam_root, h0, h1, h2, h3⟩ := exists_roots_charpoly_txyzHat_400_3_800
  obtain ⟨c, c', hp, he⟩ := exists_spectral_coeffs_TxyzHat (x := 400) (y := 3) (z := 800)
    (by decide) (by decide) (by decide) hlam_inj hlam_root
  obtain ⟨hc'_high, hc_low⟩ := leading_coeff_bounds_TxyzHat_400_3_800 hlam_inj hlam_root h0 hp he
  have hc_pos : 0 < c 0 := by linarith
  refine ⟨c' 0 / c 0, by rw [div_lt_iff₀ hc_pos]; linarith, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 4]
  exact tendsto_div_of_dominant_root hp he (by linarith [h0.1])
    (dom_roots_of_brackets h0 h1 h2 h3) hc_pos.ne'
/-- For the connected loopless simple graph `doubleTxyz 400 3 800`, the asymptotic ratio
$\hom(E_n, H) / \hom(P_n, H)$ converges to a limit strictly smaller than `99994 / 100000`. -/
theorem exists_tendsto_homCount_enGraph_div_pathGraph_doubleTxyz_400_3_800 :
    ∃ r : ℝ, r < 99994 / 100000 ∧
      Tendsto (fun n ↦ (homCount (enGraph n) (doubleTxyz 400 3 800).toDigraph : ℝ) /
        (homCount (SimpleGraph.pathGraph n) (doubleTxyz 400 3 800).toDigraph : ℝ))
        atTop (nhds r) := by
  obtain ⟨r, hr, ht⟩ := exists_tendsto_homCount_enGraph_div_pathGraph_TxyzHat_400_3_800
  refine ⟨r, hr, ht.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  rw [homCount_doubleTxyz_eq_two_mul (isTree_enGraph hn1) 400 3 800,
    homCount_doubleTxyz_eq_two_mul (SimpleGraph.isTree_pathGraph.mpr (by omega)) 400 3 800,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)).symm

end TxyzHat400_3_800

end Papers.arxiv_2510_18770
