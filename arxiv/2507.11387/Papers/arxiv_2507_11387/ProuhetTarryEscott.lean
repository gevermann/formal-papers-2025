module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Prouhet–Tarry–Escott Counterexamples for Section 6.2 Moment Thresholds

Genuine-carrier Prouhet–Tarry–Escott constructions (`pteA`, `pteB`, `pteMeasA`, `pteMeasB`)
showing sharpness of the `(s - n) / 2 ∈ ℕ` moment-matching threshold (`EqualMomentsUpTo (m - 1)`
yet `fourierSqEDist (n + 2 * m) μ ν = ⊤`) for Section 6.2 of `arXiv:2507.11387v1`, under standard
Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2507_11387

section Helpers
private def e0 (n : ℕ) [NeZero n] : EuclidVec n := EuclideanSpace.single (0 : Fin n) 1
private lemma norm_e0 {n : ℕ} [NeZero n] : ‖e0 n‖ = 1 := by simp [e0]
private lemma charFunNeg_probDirac {n : ℕ} (x ξ : EuclidVec n) :
    charFunNeg (probDirac x) ξ = Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) := by
  rw [charFunNeg_apply, probDirac_toMeasure, integral_dirac]
private lemma charFunNeg_empiricalMeasureN_eq {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n)
    (ξ : EuclidVec n) : charFunNeg (empiricalMeasureN x) ξ =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin N, charFunNeg (probDirac (x i)) ξ := by
  rw [charFunNeg_apply, integral_empiricalMeasureN x (by fun_prop), Complex.real_smul]
  simp [charFunNeg_apply]
private lemma fourierSqEDist_top_of_dyadic_box_lower {n : ℕ} [NeZero n] {s e c δ : ℝ}
    (i₀ : Fin n) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hes : e ≤ s - n)
    (k₀ : ℕ) {μ ν : ProbMeasure n}
    (hbd : ∀ (k : ℕ) (ξ : EuclidVec n), (3 / 4 : ℝ) * (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ)) ≤ ξ i₀ →
      ξ i₀ ≤ (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ)) →
      (∀ i, i ≠ i₀ → 0 ≤ ξ i ∧ ξ i ≤ δ * (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))) →
      c * ((2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))) ^ e ≤ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2) :
    fourierSqEDist s μ ν = ⊤ := by
  let r (k : ℕ) : ℝ := (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))
  let a (k : ℕ) (i : Fin n) : ℝ := if i = i₀ then (3 / 4 : ℝ) * r k else 0
  let b (k : ℕ) (i : Fin n) : ℝ := if i = i₀ then r k else δ * r k
  let D (k : ℕ) : Set (EuclidVec n) := WithLp.ofLp ⁻¹' Icc (a k) (b k)
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hDlt {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : Disjoint (D j₁) (D j₂) :=
    disjoint_left.mpr fun ξ h1 h2 ↦ by
      have hle : r j₂ ≤ r j₁ / 2 := (zpow_le_zpow_right₀ one_le_two (by omega :
        -((j₂ + k₀ : ℕ) : ℤ) ≤ -((j₁ + k₀ : ℕ) : ℤ) - 1)).trans_eq
        (by rw [zpow_sub₀ two_ne_zero, zpow_one])
      linarith [show 0 < r j₁ by positivity, show (3 / 4 : ℝ) * r j₁ ≤ ξ i₀ from by
        simpa [a] using h1.1 i₀, show ξ i₀ ≤ r j₂ from by simpa [b] using h2.2 i₀]
  have hvol (k : ℕ) : volume (D k) = ENNReal.ofReal ((1 / 4 : ℝ) * δ ^ (n - 1) * r k ^ n) := by
    rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Finset.prod_congr rfl fun i hi ↦
        show ENNReal.ofReal (b k i - a k i) = ENNReal.ofReal (δ * r k) by
          simp [a, b, (Finset.mem_erase.mp hi).1], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
      show b k i₀ - a k i₀ = (1 / 4 : ℝ) * r k by simp only [a, b, ↓reduceIte]; ring,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1; rw [mul_assoc, mul_left_comm (r k), ← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
    ring
  let c₀ : ℝ := c * (√(n : ℝ)) ^ (-s) * ((1 / 4 : ℝ) * δ ^ (n - 1))
  have hc₀ : 0 < c₀ := by have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); positivity
  have hDl (k : ℕ) : ENNReal.ofReal c₀ ≤
      ∫⁻ ξ in D k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) := by
    have hrk : 0 < r k := by positivity
    refine (show ENNReal.ofReal c₀ ≤
        ∫⁻ _ in D k, ENNReal.ofReal (c * r k ^ e * (√(n : ℝ) * r k) ^ (-s)) by
      rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow (Real.sqrt_nonneg n) hrk.le, ← Real.rpow_natCast (r k) n]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← show c₀ * r k ^ (e + (-s) + (n : ℝ)) = c * r k ^ e * ((√(n : ℝ)) ^ (-s) *
          r k ^ (-s)) * ((1 / 4 : ℝ) * δ ^ (n - 1) * r k ^ (n : ℝ)) by
        rw [Real.rpow_add hrk, Real.rpow_add hrk]; dsimp only [c₀]; ring]
      exact le_mul_of_one_le_right hc₀.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrk
        (zpow_le_one_of_nonpos₀ one_le_two (by omega)) (by linarith))
    ).trans (setLIntegral_mono' (hDm k) fun ξ hξ ↦ ?_)
    have h0lo : (3 / 4 : ℝ) * r k ≤ ξ i₀ := by simpa [a] using hξ.1 i₀
    have h0hi : ξ i₀ ≤ r k := by simpa [b] using hξ.2 i₀
    have hξ1 (i) (hne : i ≠ i₀) : 0 ≤ ξ i := by simpa [a, hne] using hξ.1 i
    have hξ2 (i) (hne : i ≠ i₀) : ξ i ≤ δ * r k := by simpa [b, hne] using hξ.2 i
    have hnorm : ‖ξ‖ ≤ √(n : ℝ) * r k := le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      refine (Finset.sum_le_sum (g := fun _ ↦ r k ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
      obtain ⟨h0, h1⟩ : 0 ≤ ξ i ∧ ξ i ≤ r k := by
        by_cases he : i = i₀
        · exact ⟨by rw [he]; linarith, by rw [he]; exact h0hi⟩
        · exact ⟨hξ1 i he, (hξ2 i he).trans (mul_le_of_le_one_left hrk.le hδ1)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact pow_le_pow_left₀ h0 h1 2) (by positivity)
    have hξp : 0 < ‖ξ‖ := ((mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hrk).trans_le h0lo).trans_le
      ((le_abs_self _).trans (PiLp.norm_apply_le ξ i₀))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_rpow_of_pos hξp, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (hbd k ξ h0lo h0hi fun i hne ↦
      ⟨hξ1 i hne, hξ2 i hne⟩) (Real.rpow_le_rpow_of_nonpos hξp hnorm (neg_nonpos.mpr hs))
      (by positivity) (sq_nonneg _))
  rw [fourierSqEDist_def]
  exact top_unique (((ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀).ne' :
    (∑' _ : ℕ, ENNReal.ofReal c₀) = ⊤).symm.trans_le ((tsum_le_tsum hDl).trans_eq
    (lintegral_iUnion₀ (fun k ↦ (hDm k).nullMeasurableSet) (fun _ _ h ↦
      ((lt_or_gt_of_ne h).elim hDlt fun h' ↦ (hDlt h').symm).aedisjoint) _).symm)).trans
    (setLIntegral_le_lintegral _ _))
end Helpers

/-! ### Section 6.2 & Prouhet–Tarry–Escott Lists -/

section Sec62Pte
mutual
/-- First Prouhet–Tarry–Escott list `A_m` (`2^m` natural numbers matching moments `0..m`). -/
def pteA : ℕ → List ℕ | 0 => [0] | m + 1 => pteA m ++ (pteB m).map (· + 1)
/-- Second Prouhet–Tarry–Escott list `B_m` (`2^m` natural numbers matching moments `0..m`). -/
def pteB : ℕ → List ℕ | 0 => [1] | m + 1 => pteB m ++ (pteA m).map (· + 1)
end
/-- Base case of the first Prouhet–Tarry–Escott list: `pteA 0 = [0]`. -/
theorem pteA_zero : pteA 0 = [0] := by rw [pteA]
/-- Recursive step for `pteA`: `pteA (m + 1) = pteA m ++ (pteB m).map (· + 1)`. -/
theorem pteA_succ (m : ℕ) : pteA (m + 1) = pteA m ++ (pteB m).map (· + 1) := by rw [pteA]
/-- Base case of the second Prouhet–Tarry–Escott list: `pteB 0 = [1]`. -/
theorem pteB_zero : pteB 0 = [1] := by rw [pteB]
/-- Recursive step for `pteB`: `pteB (m + 1) = pteB m ++ (pteA m).map (· + 1)`. -/
theorem pteB_succ (m : ℕ) : pteB (m + 1) = pteB m ++ (pteA m).map (· + 1) := by rw [pteB]
private lemma pte_length_aux : ∀ m : ℕ, (pteA m).length = 2 ^ m ∧ (pteB m).length = 2 ^ m
  | 0 => by simp [pteA_zero, pteB_zero]
  | m + 1 => by
    have ih := pte_length_aux m
    simp only [pteA_succ, pteB_succ, List.length_append, List.length_map, ih, pow_succ]
    omega
/-- The list `pteA m` has length `2 ^ m`. -/
theorem pteA_length (m : ℕ) : (pteA m).length = 2 ^ m := (pte_length_aux m).1
/-- The list `pteB m` has length `2 ^ m`. -/
theorem pteB_length (m : ℕ) : (pteB m).length = 2 ^ m := (pte_length_aux m).2
private lemma pte_getElem_zero_aux : ∀ m : ℕ,
    (pteA m)[0]'(by rw [pteA_length]; positivity) = 0 ∧
      (pteB m)[0]'(by rw [pteB_length]; positivity) = 1
  | 0 => by simp [pteA_zero, pteB_zero]
  | m + 1 => have ih := pte_getElem_zero_aux m; ⟨by simp only [pteA_succ]; exact
    (List.getElem_append_left (by rw [pteA_length]; positivity)).trans ih.1, by
    simp only [pteB_succ]; exact
    (List.getElem_append_left (by rw [pteB_length]; positivity)).trans ih.2⟩
/-- The first element of `pteA m` is `0`. -/
theorem pteA_getElem_zero (m : ℕ) : (pteA m)[0]'(by rw [pteA_length]; positivity) = 0 :=
  (pte_getElem_zero_aux m).1
/-- The first element of `pteB m` is `1`. -/
theorem pteB_getElem_zero (m : ℕ) : (pteB m)[0]'(by rw [pteB_length]; positivity) = 1 :=
  (pte_getElem_zero_aux m).2
/-- Zero belongs to `pteA m` for every `m`. -/
theorem zero_mem_pteA (m : ℕ) : 0 ∈ pteA m := pteA_getElem_zero m ▸ List.getElem_mem _
/-- One belongs to `pteB m` for every `m`. -/
theorem one_mem_pteB (m : ℕ) : 1 ∈ pteB m := pteB_getElem_zero m ▸ List.getElem_mem _
private lemma mem_pte_le : ∀ m : ℕ, (∀ a ∈ pteA m, a ≤ m + 1) ∧ (∀ b ∈ pteB m, b ≤ m + 1)
  | 0 => by simp [pteA_zero, pteB_zero]
  | m + 1 => by
    have ih := mem_pte_le m; simp only [pteA_succ, pteB_succ, List.mem_append, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ (h | ⟨_, h, rfl⟩)
      · exact (ih.1 _ h).trans (Nat.le_succ _)
      · exact Nat.succ_le_succ (ih.2 _ h)
    · rintro _ (h | ⟨_, h, rfl⟩)
      · exact (ih.2 _ h).trans (Nat.le_succ _)
      · exact Nat.succ_le_succ (ih.1 _ h)
private def pteSum (L : List ℕ) (k : ℕ) : ℤ := (L.map fun a : ℕ ↦ (a : ℤ) ^ k).sum
private def pteDiff (m k : ℕ) : ℤ := pteSum (pteA m) k - pteSum (pteB m) k
private lemma pteSum_map_add_one (L : List ℕ) (k : ℕ) : pteSum (L.map (· + 1)) k =
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * pteSum L j := by
  induction L with | nil => simp [pteSum] | cons a L ih =>
    have hp : ((a + 1 : ℕ) : ℤ) ^ k = ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℤ) * (a : ℤ) ^ j := by
      push_cast; rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    simp only [pteSum, List.map_cons, List.sum_cons, hp, mul_add,
      Finset.sum_add_distrib] at ih ⊢; linarith
private lemma pteDiff_succ (m k : ℕ) :
    pteDiff (m + 1) k = -∑ j ∈ Finset.range k, (k.choose j : ℤ) * pteDiff m j := by
  have hs1 : pteDiff (m + 1) k = pteDiff m k +
      (pteSum ((pteB m).map (· + 1)) k - pteSum ((pteA m).map (· + 1)) k) := by
    simp only [pteDiff, pteSum, pteA_succ, pteB_succ, List.map_append, List.sum_append]; ring
  rw [hs1, pteSum_map_add_one, pteSum_map_add_one, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ, Nat.choose_self, Finset.sum_congr rfl (g := fun j ↦
      -((k.choose j : ℤ) * pteDiff m j)) fun _ _ ↦ by simp only [pteDiff]; ring,
    Finset.sum_neg_distrib]; simp only [pteDiff, Nat.cast_one, one_mul]; ring
private lemma pte_diff_eq_zero : ∀ m k, k ≤ m → pteDiff m k = 0
  | 0, _, hk => by
    obtain rfl := Nat.eq_zero_of_le_zero hk; simp [pteDiff, pteSum, pteA_zero, pteB_zero]
  | m + 1, k, hk => by
    rw [pteDiff_succ, Finset.sum_eq_zero fun j hj ↦ by rw [pte_diff_eq_zero m j
      (Nat.lt_succ_iff.mp ((Finset.mem_range.mp hj).trans_le hk)), mul_zero], neg_zero]
/-- Equal integer power sums of `pteA m` and `pteB m` for all exponents `k ≤ m`. -/
theorem pte_power_sum_eq (m k : ℕ) (hk : k ≤ m) :
    ((pteA m).map (fun a : ℕ ↦ (a : ℤ) ^ k)).sum =
      ((pteB m).map (fun b : ℕ ↦ (b : ℤ) ^ k)).sum :=
  sub_eq_zero.mp (pte_diff_eq_zero m k hk)
/-- Exact nonzero power-sum gap at exponent `m + 1`: `(-1)^(m+1) * (m+1)!`. -/
theorem pte_power_sum_succ_diff (m : ℕ) :
    ((pteA m).map (fun a : ℕ ↦ (a : ℤ) ^ (m + 1))).sum -
      ((pteB m).map (fun b : ℕ ↦ (b : ℤ) ^ (m + 1))).sum =
      (-1 : ℤ) ^ (m + 1) * ((m + 1).factorial : ℤ) := by
  change pteDiff m (m + 1) = _; induction m with
  | zero => simp [pteDiff, pteSum, pteA_zero, pteB_zero]
  | succ m ih =>
    rw [pteDiff_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
      rw [pte_diff_eq_zero m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero]),
      zero_add, ih, show (m + 2).choose (m + 1) = m + 2 by simp, Nat.factorial_succ (m + 1)]
    push_cast; ring
private lemma sum_fin_list_getElem {M : Type*} [AddCommMonoid M] {N : ℕ} (L : List ℕ)
    (hL : L.length = N) (f : ℕ → M) :
    (∑ i : Fin N, f (L[i.1]'(lt_of_lt_of_eq i.isLt hL.symm))) = (L.map f).sum := by
  subst hL; rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
private def pteVec (n m : ℕ) [NeZero n] (L : List ℕ) (hL : L.length = 2 ^ m) :
    Fin (2 ^ m) → EuclidVec n :=
  fun i ↦ (L[i.1]'(lt_of_lt_of_eq i.isLt hL.symm) : ℝ) • EuclideanSpace.single (0 : Fin n) 1
/-- Empirical probability measure supported on `pteA m` scaled along `e_0` in `ℝⁿ`. -/
def pteMeasA (n m : ℕ) [NeZero n] : ProbMeasure n :=
  empiricalMeasureN (pteVec n m (pteA m) (pteA_length m))
/-- Empirical probability measure supported on `pteB m` scaled along `e_0` in `ℝⁿ`. -/
def pteMeasB (n m : ℕ) [NeZero n] : ProbMeasure n :=
  empiricalMeasureN (pteVec n m (pteB m) (pteB_length m))
/-- Definitional unfolding of `pteMeasA`. -/
theorem pteMeasA_def (n m : ℕ) [NeZero n] : pteMeasA n m = empiricalMeasureN (fun i : Fin (2 ^ m)
    ↦ ((pteA m)[i.1]'(by rw [pteA_length]; exact i.isLt) : ℝ) •
      EuclideanSpace.single (0 : Fin n) 1) := by rfl
/-- Definitional unfolding of `pteMeasB`. -/
theorem pteMeasB_def (n m : ℕ) [NeZero n] : pteMeasB n m = empiricalMeasureN (fun i : Fin (2 ^ m)
    ↦ ((pteB m)[i.1]'(by rw [pteB_length]; exact i.isLt) : ℝ) •
      EuclideanSpace.single (0 : Fin n) 1) := by rfl
private lemma list_map_cast_sum {R : Type*} [Ring R] (L : List ℕ) (k : ℕ) :
    (L.map (fun a : ℕ ↦ (a : R) ^ k)).sum = ((pteSum L k : ℤ) : R) := by
  induction L <;> simp [pteSum, *]
private lemma integral_prod_pteMeas_aux (n m k : ℕ) [NeZero n] (L : List ℕ)
    (hL : L.length = 2 ^ m) (v : Fin k → EuclidVec n) :
    ∫ x, ∏ j : Fin k, ⟪x, v j⟫ ∂(empiricalMeasureN (pteVec n m L hL) : Measure _) =
      ((2 ^ m : ℕ) : ℝ)⁻¹ * (((pteSum L k : ℤ) : ℝ) * ∏ j : Fin k, ⟪e0 n, v j⟫) := by
  rw [integral_empiricalMeasureN _ (by fun_prop), smul_eq_mul, ← list_map_cast_sum (R := ℝ) L k]
  congr 1; simp_rw [show ∀ i : Fin (2 ^ m), (∏ j : Fin k, ⟪pteVec n m L hL i, v j⟫) =
      (L[i.1]'(lt_of_lt_of_eq i.isLt hL.symm) : ℝ) ^ k * ∏ j : Fin k, ⟪e0 n, v j⟫ from
    fun i ↦ by simp [pteVec, e0, inner_smul_left, Finset.prod_mul_distrib], ← Finset.sum_mul,
    sum_fin_list_getElem L hL (fun a : ℕ ↦ (a : ℝ) ^ k)]
/-- `pteMeasA n m` and `pteMeasB n m` have equal multilinear moments up to order `m`. -/
theorem equalMomentsUpTo_pteMeas (n m : ℕ) [NeZero n] :
    EqualMomentsUpTo m (pteMeasA n m) (pteMeasB n m) := by
  refine ⟨hasRealMoment_empiricalMeasureN (m : ℝ) (Nat.cast_nonneg m)
      (pteVec n m (pteA m) (pteA_length m)),
    hasRealMoment_empiricalMeasureN (m : ℝ) (Nat.cast_nonneg m)
      (pteVec n m (pteB m) (pteB_length m)), fun k hk v ↦ ?_⟩
  dsimp only [pteMeasA, pteMeasB]
  rw [integral_prod_pteMeas_aux, integral_prod_pteMeas_aux,
    show pteSum (pteA m) k = pteSum (pteB m) k from pte_power_sum_eq m k hk]
/-- `pteMeasA n m` and `pteMeasB n m` are distinct (they differ at moment `m + 1`). -/
theorem pteMeasA_ne_pteMeasB (n m : ℕ) [NeZero n] : pteMeasA n m ≠ pteMeasB n m := fun heq ↦ by
  have hm := congrArg (fun ρ : ProbMeasure n ↦
    ∫ x, ∏ _ : Fin (m + 1), ⟪x, e0 n⟫ ∂(ρ : Measure (EuclidVec n))) heq
  dsimp only [pteMeasA, pteMeasB] at hm
  rw [integral_prod_pteMeas_aux, integral_prod_pteMeas_aux] at hm
  simp only [norm_e0, real_inner_self_eq_norm_sq, one_pow, Finset.prod_const_one, mul_one] at hm
  have h0 : (-1 : ℤ) ^ (m + 1) * ((m + 1).factorial : ℤ) = 0 := by
    rw [← pte_power_sum_succ_diff m]; change pteSum (pteA m) (m + 1) - pteSum (pteB m) _ = 0
    exact_mod_cast sub_eq_zero.mpr (mul_left_cancel₀ (inv_ne_zero (by positivity)) hm)
  exact absurd h0 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))

private lemma charFunNeg_pteList {n l : ℕ} [NeZero n] (L : List ℕ) (hL : L.length = 2 ^ l)
    (ξ : EuclidVec n) : charFunNeg (empiricalMeasureN (pteVec n l L hL)) ξ =
      (((2 ^ l : ℕ) : ℝ) : ℂ)⁻¹ *
        (L.map fun a : ℕ ↦ Complex.exp ((a : ℂ) * (((-ξ 0 : ℝ) : ℂ) * Complex.I))).sum := by
  rw [charFunNeg_empiricalMeasureN_eq, Complex.ofReal_inv, ← sum_fin_list_getElem L hL]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [charFunNeg_probDirac]; congr 1
    simp only [pteVec, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_neg]
    ring
private lemma norm_sum_map_le (L : List ℕ) (f : ℕ → ℂ) {B : ℝ} (hf : ∀ a ∈ L, ‖f a‖ ≤ B) :
    ‖(L.map f).sum‖ ≤ (L.length : ℝ) * B := by
  induction L with | nil => simp | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [norm_add_le (f a) (L.map f).sum, hf a List.mem_cons_self,
      ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)]
/-- Off-by-one moment threshold counterexample for Section 6.2: `pteMeasA n (m - 1)`
and `pteMeasB n (m - 1)` match moments up to `m - 1` yet `fourierSqEDist (n + 2 * m) μ ν = ⊤`. -/
theorem fourierSqEDist_eq_nat_off_by_one_counterexample {n m : ℕ} [NeZero n] (hm : 1 ≤ m) :
    ∃ μ ν : ProbMeasure n, HasRealMoment (m : ℝ) μ ∧ HasRealMoment (m : ℝ) ν ∧
      EqualMomentsUpTo (m - 1) μ ν ∧ μ ≠ ν ∧
      fourierSqEDist ((n : ℝ) + 2 * (m : ℝ)) μ ν = ⊤ := by
  let l := m - 1; have hl1 : l + 1 = m := Nat.sub_add_cancel hm
  refine ⟨pteMeasA n l, pteMeasB n l,
    by rw [pteMeasA_def]; exact hasRealMoment_empiricalMeasureN _ (Nat.cast_nonneg m) _,
    by rw [pteMeasB_def]; exact hasRealMoment_empiricalMeasureN _ (Nat.cast_nonneg m) _,
    equalMomentsUpTo_pteMeas n l, pteMeasA_ne_pteMeasB n l, ?_⟩
  let c₁ : ℝ := (1 / 2 : ℝ) * ((2 ^ l : ℕ) : ℝ)⁻¹ * (3 / 4 : ℝ) ^ m
  let Crem : ℝ := 4 * ((m : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < c₁)
    (by positivity : 0 < Crem + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
  refine fourierSqEDist_top_of_dyadic_box_lower (0 : Fin n) (e := 2 * (m : ℝ)) (c := c₁ ^ 2)
    (δ := 1) (by positivity) zero_lt_one le_rfl (by positivity) (by linarith) (k₁ + 1)
    fun k ξ hξ0_lo _ _ ↦ ?_
  let r : ℝ := (2 : ℝ) ^ (-((k + (k₁ + 1) : ℕ) : ℤ)); let z : ℂ := ((-ξ 0 : ℝ) : ℂ) * Complex.I
  have hξ0 : 0 ≤ ξ 0 := (by positivity : (0 : ℝ) ≤ 3 / 4 * r).trans hξ0_lo
  have hz_norm : ‖z‖ = ξ 0 := by simp [z, abs_of_nonneg hξ0]
  have hCrem : Crem * r ≤ c₁ := by
    have h2 : r ≤ (1 / 2 : ℝ) ^ k₁ := (zpow_le_zpow_right₀ one_le_two
      (by omega : -((k + (k₁ + 1) : ℕ) : ℤ) ≤ -(k₁ : ℤ))).trans_eq
      (by rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div])
    exact (mul_le_mul (by linarith) h2 (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hk₁.le (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  let R : ℕ → ℂ := fun a ↦ Complex.exp ((a : ℂ) * z) -
    ∑ j ∈ Finset.range (m + 1), ((a : ℂ) * z) ^ j / (j.factorial : ℂ)
  have hR_bd (a : ℕ) (ha : a ≤ m) : ‖R a‖ ≤ (Crem / 2) * r ^ (m + 1) := by
    have hr2 : r ≤ 1 / 2 := (zpow_le_zpow_right₀ one_le_two
      (by omega : -((k + (k₁ + 1) : ℕ) : ℤ) ≤ -1)).trans_eq (by norm_num)
    have hax : ‖(a : ℂ) * z‖ ≤ (m : ℝ) * r := by
      rw [norm_mul, Complex.norm_natCast, hz_norm]; gcongr
    have hx : ‖(a : ℂ) * z‖ / ((m + 1).succ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg m)]
    exact (Complex.exp_bound' hx).trans ((by gcongr : _ ≤ ((m : ℝ) * r) ^ (m + 1) /
      ((m + 1).factorial : ℝ) * 2).trans_eq (by dsimp [Crem]; rw [mul_pow]; ring))
  have hsplit (L : List ℕ) : (L.map fun a : ℕ ↦ Complex.exp ((a : ℂ) * z)).sum =
      (∑ j ∈ Finset.range (m + 1), (z ^ j / (j.factorial : ℂ)) * ((pteSum L j : ℤ) : ℂ)) +
        (L.map R).sum := by
    induction L with | nil => simp [pteSum] | cons a L ih =>
      have hT : (∑ j ∈ Finset.range (m + 1), ((a : ℂ) * z) ^ j / (j.factorial : ℂ)) =
          ∑ j ∈ Finset.range (m + 1), (z ^ j / (j.factorial : ℂ)) * (a : ℂ) ^ j :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
      simp only [List.map_cons, List.sum_cons, ih, pteSum, Int.cast_add, Int.cast_pow,
        Int.cast_natCast, mul_add, Finset.sum_add_distrib]; dsimp [R]; rw [hT]; ring
  let cP : ℂ := (((2 ^ l : ℕ) : ℝ) : ℂ)⁻¹
  let main : ℂ := cP * (z ^ m * (-1 : ℂ) ^ m)
  let rem : ℂ := cP * (((pteA l).map R).sum - ((pteB l).map R).sum)
  have hcf_eq : charFunNeg (pteMeasA n l) ξ - charFunNeg (pteMeasB n l) ξ = main + rem := by
    dsimp only [pteMeasA, pteMeasB]
    rw [charFunNeg_pteList, charFunNeg_pteList, hsplit, hsplit, ← mul_sub, add_sub_add_comm,
      ← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
        rw [show pteSum (pteA l) j = pteSum (pteB l) j from
          pte_power_sum_eq l j (by have := Finset.mem_range.mp hj; omega), sub_self]), zero_add,
      ← mul_sub, ← Int.cast_sub, show pteSum (pteA l) m - pteSum (pteB l) m =
        (-1 : ℤ) ^ m * (m.factorial : ℤ) by rw [← hl1]; exact pte_power_sum_succ_diff l,
      mul_add]; dsimp [main, rem, cP]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  have hmain_lb : 2 * c₁ * r ^ m ≤ ‖main‖ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_pow, hz_norm, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact (by dsimp [c₁]; rw [mul_pow]; ring :
      2 * c₁ * r ^ m = ((2 ^ l : ℕ) : ℝ)⁻¹ * ((3 / 4 : ℝ) * r) ^ m).symm ▸ by gcongr
  have hrem_ub : ‖rem‖ ≤ c₁ * r ^ m := by
    have hA := norm_sum_map_le (pteA l) R fun a ha ↦ hR_bd a (hl1 ▸ (mem_pte_le l).1 a ha)
    have hB := norm_sum_map_le (pteB l) R fun b hb ↦ hR_bd b (hl1 ▸ (mem_pte_le l).2 b hb)
    rw [pteA_length] at hA; rw [pteB_length] at hB
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hA hB))
      (by positivity)).trans ?_
    rw [show ((2 ^ l : ℕ) : ℝ)⁻¹ * (((2 ^ l : ℕ) : ℝ) * (Crem / 2 * r ^ (m + 1)) +
        ((2 ^ l : ℕ) : ℝ) * (Crem / 2 * r ^ (m + 1))) = (Crem * r) * r ^ m by
      rw [pow_succ]; field_simp [pow_ne_zero l two_ne_zero]; ring]
    exact mul_le_mul_of_nonneg_right hCrem (by positivity)
  have hd := norm_sub_norm_le main (-rem); rw [sub_neg_eq_add, norm_neg, ← hcf_eq] at hd
  change c₁ ^ 2 * r ^ (2 * (m : ℝ)) ≤ _
  rw [show (2 : ℝ) * m = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    show 2 * m = m * 2 by ring, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2
end Sec62Pte

end Papers.arxiv_2507_11387
