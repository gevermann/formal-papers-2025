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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2505_03101.ModularGadgets

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Gao–Mateer Polynomial Expansion and Linear Arithmetic Circuits

Gao–Mateer expansion at $X^{2^k} - X$, uniqueness and sharp degree characterization under standard
Lean axioms, and constructive $O(m \cdot 2^m)$ linear characteristic-$2$ expansion and
recombination circuits (`main.tex`, Sections 2–3, Definition 2.3,
`RA` Line 1, `DRA` Line 9).
-/

public section

namespace Papers.arxiv_2505_03101

open Finset

/-! ### 1. Gao–Mateer Expansion, Uniqueness, and Degree Characterization -/

/-- `fhat : Fin (2 ^ k) → Polynomial R` is a Gao–Mateer expansion of `f` at $X^{2^k} - X$ when
$f(X) = \sum_{i = 0}^{2^k - 1} X^i \hat{f}_i(X^{2^k} - X)$. -/
@[expose] def IsGaoMateerExpansion {R : Type*} [Ring R] (k : ℕ) (f : Polynomial R)
    (fhat : Fin (2 ^ k) → Polynomial R) : Prop :=
  f = ∑ i : Fin (2 ^ k),
    Polynomial.X ^ i.val * (fhat i).comp (Polynomial.X ^ (2 ^ k) - Polynomial.X)

/-- Definitional unfolding of `IsGaoMateerExpansion`. -/
theorem isGaoMateerExpansion_def {R : Type*} [Ring R] (k : ℕ) (f : Polynomial R)
    (fhat : Fin (2 ^ k) → Polynomial R) :
    IsGaoMateerExpansion k f fhat =
      (f = ∑ i : Fin (2 ^ k),
        Polynomial.X ^ i.val * (fhat i).comp (Polynomial.X ^ (2 ^ k) - Polynomial.X)) := rfl

/-- Characterization of `IsGaoMateerExpansion`. -/
@[simp, grind =]
lemma isGaoMateerExpansion_iff {R : Type*} [Ring R] (k : ℕ) (f : Polynomial R)
    (fhat : Fin (2 ^ k) → Polynomial R) :
    IsGaoMateerExpansion k f fhat ↔
      f = ∑ i : Fin (2 ^ k),
        Polynomial.X ^ i.val * (fhat i).comp (Polynomial.X ^ (2 ^ k) - Polynomial.X) := Iff.rfl

private lemma gaoMateerKernel_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X ^ (2 ^ k) - Polynomial.X : Polynomial R).Monic ∧
      (Polynomial.X ^ (2 ^ k) - Polynomial.X : Polynomial R).natDegree = 2 ^ k := by
  have h2le : 2 ≤ 2 ^ k := (Nat.pow_le_pow_right two_pos hk : 2 ^ 1 ≤ 2 ^ k)
  refine ⟨Polynomial.monic_X_pow_sub
    (by rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < 2 ^ k)), ?_⟩
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega),
    Polynomial.natDegree_X_pow]

private lemma coeff_X_pow_mul_comp_monic {R : Type*} [CommRing R] {g q : Polynomial R}
    (hqm : q.Monic) (hD : 0 < q.natDegree) (i : ℕ) :
    (Polynomial.X ^ i * g.comp q).coeff (i + g.natDegree * q.natDegree) = g.leadingCoeff ∧
      ∀ m, i + g.natDegree * q.natDegree < m → (Polynomial.X ^ i * g.comp q).coeff m = 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hD
  have hcomp : g.comp q =
      ∑ j ∈ Finset.range (g.natDegree + 1), Polynomial.C (g.coeff j) * q ^ j := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
  have hlow : ∀ j ∈ Finset.range g.natDegree, ∀ m, g.natDegree * q.natDegree ≤ m →
      (Polynomial.C (g.coeff j) * q ^ j).coeff m = 0 := fun j hj m hm ↦ by
    have hdeg : (Polynomial.C (g.coeff j) * q ^ j).degree ≤ (j * q.natDegree : ℕ) :=
      (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le (Polynomial.degree_pow_le _ _)).trans
          (by rw [zero_add, Polynomial.degree_eq_natDegree hq0, nsmul_eq_mul, ← Nat.cast_mul]))
    exact Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_lt (Nat.cast_lt.mpr
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) hD) hm)))
  have htop_deg : (q ^ g.natDegree).natDegree = g.natDegree * q.natDegree := hqm.natDegree_pow _
  have hsum : ∀ m, g.natDegree * q.natDegree ≤ m →
      (g.comp q).coeff m = g.leadingCoeff * (q ^ g.natDegree).coeff m := fun m hm ↦ by
    rw [hcomp, Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero fun j hj ↦ hlow j hj m hm, zero_add, Polynomial.coeff_C_mul]; rfl
  refine ⟨by rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right i _),
    Nat.add_sub_cancel_left, hsum _ le_rfl, ← htop_deg, (hqm.pow g.natDegree).coeff_natDegree,
    mul_one], fun m hm ↦ ?_⟩
  rw [Polynomial.coeff_X_pow_mul']; split_ifs
  · rw [hsum (m - i) (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (p := q ^ g.natDegree)
      (htop_deg ▸ (by omega)), mul_zero]
  · rfl

private lemma gaoMateer_max_term_eq {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) {f : Polynomial R} {fhat : Fin (2 ^ k) → Polynomial R}
    (hf : IsGaoMateerExpansion k f fhat) (hS : ∃ i : Fin (2 ^ k), fhat i ≠ 0) :
    ∃ i₀ : Fin (2 ^ k), fhat i₀ ≠ 0 ∧
      (∀ j : Fin (2 ^ k), fhat j ≠ 0 →
        j.val + (fhat j).natDegree * 2 ^ k ≤ i₀.val + (fhat i₀).natDegree * 2 ^ k) ∧
      f ≠ 0 ∧ f.natDegree = i₀.val + (fhat i₀).natDegree * 2 ^ k := by
  classical
  let q : Polynomial R := Polynomial.X ^ (2 ^ k) - Polynomial.X
  obtain ⟨hqm, hqd⟩ := gaoMateerKernel_monic_and_natDegree (R := R) hk
  have hD : 0 < q.natDegree := by rw [hqd]; exact Nat.two_pow_pos k
  let S := Finset.univ.filter fun i : Fin (2 ^ k) ↦ fhat i ≠ 0
  let degT : Fin (2 ^ k) → ℕ := fun i ↦ i.val + (fhat i).natDegree * 2 ^ k
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S degT
    (let ⟨i, hi⟩ := hS; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
  have hi₀_ne : fhat i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hdegT_inj : ∀ j ∈ S, j ≠ i₀ → degT j < degT i₀ := fun j hjS hjne ↦ by
    have hle := hi₀_max j hjS
    have hne : degT j ≠ degT i₀ := fun heq ↦ hjne (Fin.ext (by
      have hmod := congrArg (· % 2 ^ k) heq
      simp only [degT, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt,
        Nat.mod_eq_of_lt i₀.isLt] at hmod; exact hmod))
    omega
  rw [isGaoMateerExpansion_iff] at hf
  have hcoeff_top : f.coeff (degT i₀) = (fhat i₀).leadingCoeff := by
    rw [hf, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · have h1 := (coeff_X_pow_mul_comp_monic (g := fhat i₀) hqm hD i₀.val).1; rwa [hqd] at h1
    · intro j _ hjne; by_cases hj : fhat j = 0 <;> [simp [hj]; exact
        (coeff_X_pow_mul_comp_monic hqm hD j.val).2 (degT i₀)
          (by rw [hqd]; exact hdegT_inj j (mem_filter.mpr ⟨mem_univ _, hj⟩) hjne)]
    · intro hnot; exact (hnot (mem_univ i₀)).elim
  have hcoeff_gt : ∀ m, degT i₀ < m → f.coeff m = 0 := fun m hm ↦ by
    rw [hf, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : fhat j = 0 <;> [simp [hj]; exact (coeff_X_pow_mul_comp_monic hqm hD j.val).2 m
      (by rw [hqd]; exact lt_of_le_of_lt (hi₀_max j (mem_filter.mpr ⟨mem_univ _, hj⟩)) hm)]
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hi₀_ne
  exact ⟨i₀, hi₀_ne, fun j hj ↦ hi₀_max j (mem_filter.mpr ⟨mem_univ _, hj⟩),
    fun hf0 ↦ hlead (by rw [← hcoeff_top, hf0, Polynomial.coeff_zero]),
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero (hcoeff_top ▸ hlead))⟩

/-- Uniqueness of the Gao–Mateer expansion at $X^{2^k} - X$ ($k \ge 1$) over any nontrivial
commutative ring. -/
theorem IsGaoMateerExpansion.unique {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) {f : Polynomial R} {fhat ghat : Fin (2 ^ k) → Polynomial R}
    (hf : IsGaoMateerExpansion k f fhat) (hg : IsGaoMateerExpansion k f ghat) : fhat = ghat := by
  have hdiff : IsGaoMateerExpansion k (0 : Polynomial R) (fun i ↦ fhat i - ghat i) := by
    rw [isGaoMateerExpansion_iff] at hf hg ⊢; rw [← sub_self f]
    nth_rw 1 [hf]; nth_rw 1 [hg]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Polynomial.sub_comp, mul_sub]
  by_contra hne
  have hS : ∃ i : Fin (2 ^ k), fhat i - ghat i ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (funext fun i ↦ sub_eq_zero.mp (h0 i))
  exact (gaoMateer_max_term_eq hk hdiff hS).choose_spec.2.2.1 rfl

/-- Sharp degree equivalence for Gao–Mateer expansions at $X^{2^k} - X$ ($k \ge 1$). -/
theorem IsGaoMateerExpansion.degree_lt_iff {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) {f : Polynomial R} {fhat : Fin (2 ^ k) → Polynomial R}
    (hf : IsGaoMateerExpansion k f fhat) :
    f.degree < (N * 2 ^ k : ℕ) ↔ ∀ i : Fin (2 ^ k), (fhat i).degree < N := by
  by_cases hS : ∃ i : Fin (2 ^ k), fhat i ≠ 0
  · obtain ⟨i₀, hi₀_ne, hi₀_max, hf_ne, hf_deg⟩ := gaoMateer_max_term_eq hk hf hS
    rw [Polynomial.degree_eq_natDegree hf_ne, hf_deg, Nat.cast_lt]
    refine ⟨fun hlt i ↦ ?_, fun hlt ↦ ?_⟩
    · by_cases hi : fhat i = 0
      · simp [hi]
      · rw [Polynomial.degree_eq_natDegree hi, Nat.cast_lt]; have hle := hi₀_max i hi
        exact Nat.lt_of_mul_lt_mul_right (by omega : (fhat i).natDegree * 2 ^ k < N * 2 ^ k)
    · have hi₀_deg := hlt i₀; rw [Polynomial.degree_eq_natDegree hi₀_ne, Nat.cast_lt] at hi₀_deg
      calc i₀.val + (fhat i₀).natDegree * 2 ^ k
          < 2 ^ k + (fhat i₀).natDegree * 2 ^ k := Nat.add_lt_add_right i₀.isLt _
        _ = ((fhat i₀).natDegree + 1) * 2 ^ k := by ring
        _ ≤ N * 2 ^ k := Nat.mul_le_mul_right _ hi₀_deg
  · push Not at hS
    have hf0 : f = 0 := by rw [isGaoMateerExpansion_iff] at hf; rw [hf]; simp [hS]
    simp only [hf0, hS, Polynomial.degree_zero]
    exact ⟨fun _ _ ↦ WithBot.bot_lt_coe _, fun _ ↦ WithBot.bot_lt_coe _⟩

/-! ### 2. Characteristic-2 Polynomial Identities and Vector Splitting -/

private lemma poly_two_eq_zero {K : Type*} [CommRing K] [CharP K 2] : (2 : Polynomial K) = 0 := by
  rw [← Polynomial.C_ofNat, CharTwo.two_eq_zero, Polynomial.C_0]

private lemma poly_add_self {K : Type*} [CommRing K] [CharP K 2] (p : Polynomial K) :
    p + p = 0 := by rw [← two_mul p, poly_two_eq_zero, zero_mul]

private lemma poly_add_pow_two_pow {K : Type*} [CommRing K] [CharP K 2] (s : ℕ)
    (p q : Polynomial K) : (p + q) ^ (2 ^ s) = p ^ (2 ^ s) + q ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsq : ∀ a b : Polynomial K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
      rw [add_sq, poly_two_eq_zero, zero_mul, zero_mul, add_zero]
    rw [pow_succ, pow_mul, ih, hsq, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma gaoMateer_step_algebra {K : Type*} [CommRing K] [CharP K 2] {k s : ℕ}
    (f0 f10 f11 g0 g1 h : Polynomial K) (hh : h = f10 + f11)
    (hg0 : g0 = f0 + Polynomial.X ^ (2 ^ s) * h)
    (hg1 : g1 = h + Polynomial.X ^ (2 ^ (k + s) - 2 ^ s) * f11) :
    g0 + (Polynomial.X ^ (2 ^ k) - Polynomial.X) ^ (2 ^ s) * g1 =
      f0 + Polynomial.X ^ (2 ^ (k + s)) *
        (f10 + Polynomial.X ^ (2 ^ (k + s) - 2 ^ s) * f11) := by
  set p := 2 ^ s; set n := 2 ^ (k + s)
  set q : Polynomial K := Polynomial.X ^ (2 ^ k) - Polynomial.X
  have hp_le : p ≤ n := Nat.pow_le_pow_right two_pos (Nat.le_add_left s k)
  have hqpow : q ^ p + Polynomial.X ^ p = Polynomial.X ^ n := by
    dsimp [p, n, q]
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (poly_add_self _), poly_add_pow_two_pow,
      ← pow_mul, ← Nat.pow_add, add_assoc, poly_add_self, add_zero]
  have hXmul : (Polynomial.X : Polynomial K) ^ p * Polynomial.X ^ (n - p) = Polynomial.X ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hp_le]
  calc g0 + q ^ p * g1
      = f0 + (q ^ p + Polynomial.X ^ p) * f10 +
          ((q ^ p + Polynomial.X ^ p) + q ^ p * Polynomial.X ^ (n - p)) * f11 := by
        rw [hg0, hg1, hh]; ring
    _ = f0 + Polynomial.X ^ n * f10 +
          (Polynomial.X ^ p + q ^ p) * Polynomial.X ^ (n - p) * f11 := by
        rw [hqpow, ← hXmul]; ring
    _ = f0 + Polynomial.X ^ n * (f10 + Polynomial.X ^ (n - p) * f11) := by
        rw [add_comm (Polynomial.X ^ p) (q ^ p), hqpow]; ring

private lemma polyOfVec_cast {K : Type*} [Semiring K] {a b : ℕ} (h : a = b) (c : Fin b → K) :
    polyOfVec (c ∘ Fin.cast h) = polyOfVec c := by subst h; rfl

private lemma polyOfVec_split3 {K : Type*} [CommRing K] (n p : ℕ) (hp : p ≤ n)
    (v : Fin (2 * n) → K) :
    polyOfVec v = polyOfVec (fun u : Fin n ↦ v ⟨u.val, by omega⟩) + Polynomial.X ^ n *
      (polyOfVec (fun u : Fin (n - p) ↦ v ⟨n + u.val, by omega⟩) +
        Polynomial.X ^ (n - p) *
          polyOfVec (fun u : Fin p ↦ v ⟨2 * n - p + u.val, by omega⟩)) := by
  ext m; simp only [coeff_polyOfVec, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  split_ifs <;> (try simp only [add_zero, zero_add]) <;>
    first | (exfalso; omega) | exact congrArg v (Fin.ext (by dsimp; omega))

private lemma two_pow_k_succ_eq (k s : ℕ) : 2 ^ (k + (s + 1)) = 2 * 2 ^ (k + s) := by
  rw [← add_assoc, pow_succ, mul_comm]

private lemma two_mul_two_pow_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) : 2 * 2 ^ s ≤ 2 ^ (k + s) :=
  calc 2 * 2 ^ s ≤ 2 ^ k * 2 ^ s :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hk : 2 ^ 1 ≤ 2 ^ k)
    _ = 2 ^ (k + s) := (Nat.pow_add 2 k s).symm

private lemma polyOfVec_interleave {K : Type*} [Semiring K] (s : ℕ) (lo hi : Fin (2 ^ s) → K) :
    polyOfVec (fun j : Fin (2 ^ (s + 1)) ↦
      if hj : j.val < 2 ^ s then lo ⟨j.val, hj⟩
      else hi ⟨j.val - 2 ^ s,
        by have _hlt := Nat.lt_of_lt_of_eq j.isLt (pow_succ 2 s); omega⟩) =
      polyOfVec lo + Polynomial.X ^ (2 ^ s) * polyOfVec hi := by
  have _hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
  ext m; simp only [coeff_polyOfVec, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> exfalso <;> omega

private lemma addCount_step_bound {k s a : ℕ} (hk : 1 ≤ k) (ha : a ≤ 2 ^ (k + s - 1) * s) :
    a + a + 2 ^ (k + s) ≤ 2 ^ (k + (s + 1) - 1) * (s + 1) := by
  have hpow : 2 * 2 ^ (k + s - 1) = 2 ^ (k + s) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k + s)]
  calc a + a + 2 ^ (k + s)
      ≤ 2 ^ (k + s - 1) * s + 2 ^ (k + s - 1) * s + 2 ^ (k + s) :=
        Nat.add_le_add_right (by omega) _
    _ = 2 ^ (k + (s + 1) - 1) * (s + 1) := by
        rw [show k + (s + 1) - 1 = k + s by omega, ← hpow]; ring

private lemma gm_comp_distrib {K : Type*} [CommRing K] (k s : ℕ)
    (f0 f1 : Fin (2 ^ k) → Polynomial K) :
    (∑ i : Fin (2 ^ k),
        Polynomial.X ^ i.val * (f0 i).comp (Polynomial.X ^ (2 ^ k) - Polynomial.X)) +
      (Polynomial.X ^ (2 ^ k) - Polynomial.X) ^ (2 ^ s) *
        (∑ i : Fin (2 ^ k),
          Polynomial.X ^ i.val * (f1 i).comp (Polynomial.X ^ (2 ^ k) - Polynomial.X)) =
      ∑ i : Fin (2 ^ k), Polynomial.X ^ i.val *
        (f0 i + Polynomial.X ^ (2 ^ s) * f1 i).comp (Polynomial.X ^ (2 ^ k) - Polynomial.X) := by
  simp_rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-! ### 3. Constructive Linear Expansion Circuit -/

private def gmSplitCircuit (K : Type*) (k s : ℕ) (hk : 1 ≤ k) :
    ArithCircuit K (Fin (2 ^ (k + (s + 1)))) (Fin (2 ^ (k + s)) ⊕ Fin (2 ^ (k + s))) :=
  let n := 2 ^ (k + s); let p := 2 ^ s
  have hn_eq := two_pow_k_succ_eq k s; have hp_le := two_mul_two_pow_le hk s
  have hp_pos : 0 < p := Nat.two_pow_pos s
  { size := n
    gates g :=
      if hg : g.val < p then
        .add (.input ⟨n + g.val, by omega⟩) (.input ⟨2 * n - p + g.val, by omega⟩)
      else if hg2 : g.val < 2 * p then
        .add (.input ⟨g.val, by omega⟩) (.gate ⟨g.val - p, by omega⟩)
      else .add (.input ⟨g.val, by omega⟩) (.input ⟨n + (g.val - p), by omega⟩)
    outputs
      | .inl u => if hu : u.val < p then .input ⟨u.val, by omega⟩ else .gate ⟨u.val, u.isLt⟩
      | .inr u =>
        if hu : u.val < p then .gate ⟨u.val, by omega⟩ else .input ⟨n + u.val, by omega⟩ }

private lemma gmSplitCircuit_mulCount (K : Type*) (k s : ℕ) (hk : 1 ≤ k) :
    (gmSplitCircuit K k s hk).mulCount = 0 :=
  ArithCircuit.mulCount_eq_zero_of_forall fun g ↦ by
    dsimp only [gmSplitCircuit]; split_ifs <;> rfl

private lemma gmSplitCircuit_addCount (K : Type*) (k s : ℕ) (hk : 1 ≤ k) :
    (gmSplitCircuit K k s hk).addCount = 2 ^ (k + s) :=
  ArithCircuit.addCount_eq_size_of_forall fun g ↦ by
    dsimp only [gmSplitCircuit]; split_ifs <;> rfl

private lemma gmSplitCircuit_gateVal_lt {K : Type*} [CommRing K] (k s : ℕ) (hk : 1 ≤ k)
    (c : Fin (2 ^ (k + (s + 1))) → K) (g : Fin (2 ^ (k + s))) (hg : g.val < 2 ^ s) :
    (gmSplitCircuit K k s hk).gateVal c ⟨g.val, g.isLt⟩ =
      c ⟨2 ^ (k + s) + g.val, by have _hn := two_pow_k_succ_eq k s; omega⟩ +
        c ⟨2 * 2 ^ (k + s) - 2 ^ s + g.val, by have _hn := two_pow_k_succ_eq k s; omega⟩ := by
  have hn_eq := two_pow_k_succ_eq k s; rw [ArithCircuit.gateVal_eq]
  rw [show (gmSplitCircuit K k s hk).gates ⟨g.val, g.isLt⟩ =
    .add (.input ⟨2 ^ (k + s) + g.val, by omega⟩)
      (.input ⟨2 * 2 ^ (k + s) - 2 ^ s + g.val, by omega⟩) from by
    dsimp only [gmSplitCircuit]; rw [dite_eq_left hg]]; rfl

private lemma gmSplitCircuit_eval_inl {K : Type*} [CommRing K] (k s : ℕ) (hk : 1 ≤ k)
    (c : Fin (2 ^ (k + (s + 1))) → K) (u : Fin (2 ^ (k + s))) :
    (gmSplitCircuit K k s hk).eval c (.inl u) =
      if hu : u.val < 2 ^ s then c ⟨u.val, by have _hn := two_pow_k_succ_eq k s; omega⟩
      else if hu2 : u.val < 2 * 2 ^ s then
        c ⟨u.val, by have _hn := two_pow_k_succ_eq k s; omega⟩ +
          (c ⟨2 ^ (k + s) + (u.val - 2 ^ s), by have _hn := two_pow_k_succ_eq k s; omega⟩ +
            c ⟨2 * 2 ^ (k + s) - 2 ^ s + (u.val - 2 ^ s),
              by have _hn := two_pow_k_succ_eq k s; omega⟩)
      else c ⟨u.val, by have _hn := two_pow_k_succ_eq k s; omega⟩ +
        c ⟨2 ^ (k + s) + (u.val - 2 ^ s), by have _hn := two_pow_k_succ_eq k s; omega⟩ := by
  have hn_eq := two_pow_k_succ_eq k s; have hp_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]
  by_cases hu : u.val < 2 ^ s
  · rw [show (gmSplitCircuit K k s hk).outputs (.inl u) = .input ⟨u.val, by omega⟩ from by
      dsimp only [gmSplitCircuit]; rw [dite_eq_left hu], dite_eq_left hu]; rfl
  · rw [show (gmSplitCircuit K k s hk).outputs (.inl u) = .gate ⟨u.val, u.isLt⟩ from by
      dsimp only [gmSplitCircuit]; rw [dite_eq_right hu], dite_eq_right hu,
      ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]
    by_cases hu2 : u.val < 2 * 2 ^ s
    · have hsub1 : u.val - 2 ^ s < u.val := Nat.sub_lt (by omega) hp_pos
      have hsub2 : u.val - 2 ^ s < 2 ^ (k + s) := lt_trans hsub1 u.isLt
      rw [show (gmSplitCircuit K k s hk).gates ⟨u.val, u.isLt⟩ =
            .add (.input ⟨u.val, by omega⟩) (.gate ⟨u.val - 2 ^ s, hsub1⟩) from by
          dsimp only [gmSplitCircuit]; rw [dite_eq_right hu, dite_eq_left hu2],
        dite_eq_left hu2, ArithGate.evalVal_add, ArithWire.evalVal_input, ArithWire.evalVal_gate]
      exact congrArg (c ⟨u.val, by omega⟩ + ·)
        (gmSplitCircuit_gateVal_lt k s hk c ⟨u.val - 2 ^ s, hsub2⟩ (by dsimp; omega))
    · rw [show (gmSplitCircuit K k s hk).gates ⟨u.val, u.isLt⟩ =
            .add (.input ⟨u.val, by omega⟩)
              (.input ⟨2 ^ (k + s) + (u.val - 2 ^ s), by omega⟩) from by
          dsimp only [gmSplitCircuit]; rw [dite_eq_right hu, dite_eq_right hu2],
        dite_eq_right hu2]; rfl

private lemma gmSplitCircuit_eval_inr {K : Type*} [CommRing K] (k s : ℕ) (hk : 1 ≤ k)
    (c : Fin (2 ^ (k + (s + 1))) → K) (u : Fin (2 ^ (k + s))) :
    (gmSplitCircuit K k s hk).eval c (.inr u) =
      if hu : u.val < 2 ^ s then
        c ⟨2 ^ (k + s) + u.val, by have _hn := two_pow_k_succ_eq k s; omega⟩ +
          c ⟨2 * 2 ^ (k + s) - 2 ^ s + u.val, by have _hn := two_pow_k_succ_eq k s; omega⟩
      else c ⟨2 ^ (k + s) + u.val, by have _hn := two_pow_k_succ_eq k s; omega⟩ := by
  have hn_eq := two_pow_k_succ_eq k s
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]; dsimp only [gmSplitCircuit]
  split_ifs with hu
  · rw [ArithWire.evalVal_gate]; exact gmSplitCircuit_gateVal_lt k s hk c u hu
  · rfl

private def gmInterleaveMap (k s : ℕ) (q : Fin (2 ^ k) × Fin (2 ^ (s + 1))) :
    (Fin (2 ^ k) × Fin (2 ^ s)) ⊕ (Fin (2 ^ k) × Fin (2 ^ s)) :=
  if hq : q.2.val < 2 ^ s then .inl (q.1, ⟨q.2.val, hq⟩)
  else .inr (q.1, ⟨q.2.val - 2 ^ s,
    by have _hlt := Nat.lt_of_lt_of_eq q.2.isLt (pow_succ 2 s); omega⟩)

private def gaoMateerExpandAux (K : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (d : ℕ) → ArithCircuit K (Fin (2 ^ (k + d))) (Fin (2 ^ k) × Fin (2 ^ d))
  | 0 => ArithCircuit.proj (fun p ↦ (p.1 : Fin (2 ^ (k + 0))))
  | s + 1 =>
    let recC := gaoMateerExpandAux K k hk s
    ArithCircuit.compose (gmSplitCircuit K k s hk)
      ((ArithCircuit.pair (recC.mapInput Sum.inl) (recC.mapInput Sum.inr)).mapOutput
        (gmInterleaveMap k s))

private lemma gaoMateerExpandAux_mulCount (K : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (d : ℕ) → (gaoMateerExpandAux K k hk d).mulCount = 0
  | 0 => by simp [gaoMateerExpandAux]
  | s + 1 => by
    simp [gaoMateerExpandAux, gmSplitCircuit_mulCount, gaoMateerExpandAux_mulCount K k hk s]

private lemma gaoMateerExpandAux_addCount_le (K : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (d : ℕ) → (gaoMateerExpandAux K k hk d).addCount ≤ 2 ^ (k + d - 1) * d
  | 0 => by simp [gaoMateerExpandAux]
  | s + 1 => by
    simp only [gaoMateerExpandAux, ArithCircuit.addCount_compose, ArithCircuit.addCount_mapOutput,
      ArithCircuit.addCount_pair, ArithCircuit.addCount_mapInput, gmSplitCircuit_addCount]
    rw [add_comm (2 ^ (k + s))]
    exact addCount_step_bound hk (gaoMateerExpandAux_addCount_le K k hk s)

private lemma polyOfVec_split_step {K : Type*} [CommRing K] (k s : ℕ) (hk : 1 ≤ k)
    (c : Fin (2 ^ (k + (s + 1))) → K) :
    let n := 2 ^ (k + s); let p := 2 ^ s
    have hn_eq := two_pow_k_succ_eq k s; have hp_le := two_mul_two_pow_le hk s
    let f0 := polyOfVec (fun u : Fin n ↦ c ⟨u.val, by omega⟩)
    let f10 := polyOfVec (fun u : Fin (n - p) ↦ c ⟨n + u.val, by omega⟩)
    let f11 := polyOfVec (fun u : Fin p ↦ c ⟨2 * n - p + u.val, by omega⟩)
    polyOfVec c = f0 + Polynomial.X ^ n * (f10 + Polynomial.X ^ (n - p) * f11) ∧
      polyOfVec (fun u ↦ (gmSplitCircuit K k s hk).eval c (.inl u)) =
        f0 + Polynomial.X ^ p * (f10 + f11) ∧
      polyOfVec (fun u ↦ (gmSplitCircuit K k s hk).eval c (.inr u)) =
        (f10 + f11) + Polynomial.X ^ (n - p) * f11 := by
  intro n p hn_eq hp_le f0 f10 f11
  refine ⟨?_, ?_, ?_⟩
  · have h3 := polyOfVec_split3 n p (by omega) (c ∘ Fin.cast hn_eq.symm)
    rwa [polyOfVec_cast hn_eq.symm] at h3
  · ext m; dsimp only [f0, f10, f11]
    simp only [coeff_polyOfVec, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      gmSplitCircuit_eval_inl]
    split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | (exfalso; omega) | rfl
  · ext m; dsimp only [f10, f11]
    simp only [coeff_polyOfVec, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      gmSplitCircuit_eval_inr]
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first | (exfalso; omega) | rfl | exact congrArg c (Fin.ext (by dsimp [n, p]; omega))

private lemma gaoMateerExpandAux_eval {K : Type*} [CommRing K] [CharP K 2] (k : ℕ)
    (hk : 1 ≤ k) : (d : ℕ) → (c : Fin (2 ^ (k + d)) → K) →
    IsGaoMateerExpansion k (polyOfVec c)
      (fun i ↦ polyOfVec (fun j ↦ (gaoMateerExpandAux K k hk d).eval c (i, j)))
  | 0, c => by
    rw [isGaoMateerExpansion_iff, polyOfVec_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpoly : polyOfVec (fun j : Fin (2 ^ 0) ↦ (gaoMateerExpandAux K k hk 0).eval c (i, j)) =
        Polynomial.C (c i) := by simp [gaoMateerExpandAux, polyOfVec_def]
    rw [hpoly, Polynomial.C_comp, mul_comm]
  | s + 1, c => by
    let g0 : Fin (2 ^ (k + s)) → K := fun u ↦ (gmSplitCircuit K k s hk).eval c (.inl u)
    let g1 : Fin (2 ^ (k + s)) → K := fun u ↦ (gmSplitCircuit K k s hk).eval c (.inr u)
    have ih0 := gaoMateerExpandAux_eval k hk s g0; have ih1 := gaoMateerExpandAux_eval k hk s g1
    rw [isGaoMateerExpansion_iff] at ih0 ih1 ⊢
    obtain ⟨hf, hg0, hg1⟩ := polyOfVec_split_step k s hk c
    rw [hf, ← gaoMateer_step_algebra _ _ _ (polyOfVec g0) (polyOfVec g1) _ rfl hg0 hg1, ih0, ih1,
      gm_comp_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2; rw [← polyOfVec_interleave s]; congr 1
    ext j; simp only [gaoMateerExpandAux, ArithCircuit.eval_compose, ArithCircuit.eval_mapOutput,
      Function.comp_apply, gmInterleaveMap, ArithCircuit.eval_pair, ArithCircuit.eval_mapInput]
    split_ifs <;> rfl

/-- Constructive characteristic-$2$ linear arithmetic circuit computing the Gao–Mateer expansion
of a degree-$< 2^m$ polynomial at $X^{2^k} - X$ ($1 \le k \le m$) using $0$ multiplications and
at most $2^{m-1}(m - k)$ additions. -/
def gaoMateerExpandCircuit {K : Type*} (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ArithCircuit K (Fin (2 ^ m)) (Fin (2 ^ k) × Fin (2 ^ (m - k))) :=
  (gaoMateerExpandAux K k hk (m - k)).mapInput
    (Fin.cast (congrArg (2 ^ ·) (Nat.add_sub_of_le hkm)))

/-- `gaoMateerExpandCircuit` uses zero multiplication gates. -/
theorem gaoMateerExpandCircuit_mulCount {K : Type*} (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (gaoMateerExpandCircuit (K := K) k m hk hkm).mulCount = 0 := by
  simp [gaoMateerExpandCircuit, gaoMateerExpandAux_mulCount]

/-- `gaoMateerExpandCircuit` uses at most $2^{m - 1}(m - k)$ addition gates. -/
theorem gaoMateerExpandCircuit_addCount_le {K : Type*} (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (gaoMateerExpandCircuit (K := K) k m hk hkm).addCount ≤ 2 ^ (m - 1) * (m - k) := by
  simp only [gaoMateerExpandCircuit, ArithCircuit.addCount_mapInput]
  exact (gaoMateerExpandAux_addCount_le K k hk (m - k)).trans_eq (by rw [Nat.add_sub_of_le hkm])

/-- Correctness of `gaoMateerExpandCircuit`: in characteristic $2$, its outputs encode the
Gao–Mateer expansion of `polyOfVec c`. -/
theorem gaoMateerExpandCircuit_eval {K : Type*} [CommRing K] [CharP K 2] (k m : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (c : Fin (2 ^ m) → K) :
    IsGaoMateerExpansion k (polyOfVec c)
      (fun i ↦ polyOfVec (fun j ↦ (gaoMateerExpandCircuit k m hk hkm).eval c (i, j))) := by
  have heq : k + (m - k) = m := Nat.add_sub_of_le hkm
  have haux := gaoMateerExpandAux_eval k hk (m - k) (c ∘ Fin.cast (congrArg (2 ^ ·) heq))
  rw [polyOfVec_cast (congrArg (2 ^ ·) heq) c] at haux
  simpa only [gaoMateerExpandCircuit, ArithCircuit.eval_mapInput] using haux

/-- Existence and uniqueness of the Gao–Mateer expansion for every polynomial of degree $< 2^m$
over a nontrivial commutative ring of characteristic $2$ ($1 \le k \le m$). -/
theorem exists_gaoMateerExpansion {K : Type*} [CommRing K] [CharP K 2] [Nontrivial K]
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (f : Polynomial K) (hf : f.degree < (2 ^ m : ℕ)) :
    ∃! fhat : Fin (2 ^ k) → Polynomial K,
      IsGaoMateerExpansion k f fhat ∧ ∀ i : Fin (2 ^ k), (fhat i).degree < (2 ^ (m - k) : ℕ) := by
  let c : Fin (2 ^ m) → K := fun i ↦ f.coeff i.val
  have hfc : polyOfVec c = f := polyOfVec_coeff_eq_self f fun d hd ↦
    Polynomial.coeff_eq_zero_of_degree_lt (hf.trans_le (Nat.cast_le.mpr hd))
  let fhat : Fin (2 ^ k) → Polynomial K :=
    fun i ↦ polyOfVec (fun j ↦ (gaoMateerExpandCircuit k m hk hkm).eval c (i, j))
  refine ⟨fhat, ⟨?_, fun i ↦ degree_polyOfVec_lt _⟩, fun ghat ⟨hg, _⟩ ↦ ?_⟩
  · simpa only [hfc] using gaoMateerExpandCircuit_eval k m hk hkm c
  · exact hg.unique hk (hfc ▸ gaoMateerExpandCircuit_eval k m hk hkm c)

/-! ### 4. Constructive Linear Recombination Circuit -/

private def gmCombineCircuit (K : Type*) (k s : ℕ) (hk : 1 ≤ k) :
    ArithCircuit K (Fin (2 ^ (k + s)) ⊕ Fin (2 ^ (k + s))) (Fin (2 ^ (k + (s + 1)))) :=
  let n := 2 ^ (k + s); let p := 2 ^ s
  have hn_eq := two_pow_k_succ_eq k s; have hp_le := two_mul_two_pow_le hk s
  { size := n
    gates g :=
      if hg : g.val < n - p then
        .add (.input (.inl ⟨p + g.val, by omega⟩)) (.input (.inr ⟨g.val, g.isLt⟩))
      else .add (.input (.inr ⟨g.val - (n - p), by omega⟩)) (.input (.inr ⟨g.val, g.isLt⟩))
    outputs u :=
      if h1 : u.val < p then .input (.inl ⟨u.val, by omega⟩)
      else if h2 : u.val < n then .gate ⟨u.val - p, by omega⟩
      else if h3 : u.val < n + p then .gate ⟨(n - p) + (u.val - n), by omega⟩
      else .input (.inr ⟨u.val - n, by omega⟩) }

private lemma gmCombineCircuit_mulCount (K : Type*) (k s : ℕ) (hk : 1 ≤ k) :
    (gmCombineCircuit K k s hk).mulCount = 0 :=
  ArithCircuit.mulCount_eq_zero_of_forall fun g ↦ by
    dsimp only [gmCombineCircuit]; split_ifs <;> rfl

private lemma gmCombineCircuit_addCount (K : Type*) (k s : ℕ) (hk : 1 ≤ k) :
    (gmCombineCircuit K k s hk).addCount = 2 ^ (k + s) :=
  ArithCircuit.addCount_eq_size_of_forall fun g ↦ by
    dsimp only [gmCombineCircuit]; split_ifs <;> rfl

private lemma gmCombineCircuit_eval {K : Type*} [CommRing K] (k s : ℕ) (hk : 1 ≤ k)
    (g0 g1 : Fin (2 ^ (k + s)) → K) (u : Fin (2 ^ (k + (s + 1)))) :
    (gmCombineCircuit K k s hk).eval (Sum.elim g0 g1) u =
      if h1 : u.val < 2 ^ s then g0 ⟨u.val, by have := two_mul_two_pow_le hk s; omega⟩
      else if h2 : u.val < 2 ^ (k + s) then
        g0 ⟨u.val, h2⟩ + g1 ⟨u.val - 2 ^ s, by have _hp := Nat.two_pow_pos s; omega⟩
      else if h3 : u.val < 2 ^ (k + s) + 2 ^ s then
        g1 ⟨u.val - 2 ^ (k + s), by have := two_mul_two_pow_le hk s; omega⟩ +
          g1 ⟨u.val - 2 ^ s, by have := two_mul_two_pow_le hk s; omega⟩
      else g1 ⟨u.val - 2 ^ (k + s), by have _hn := two_pow_k_succ_eq k s; omega⟩ := by
  have hn_eq := two_pow_k_succ_eq k s; have hp_le := two_mul_two_pow_le hk s
  have hp_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]; dsimp only [gmCombineCircuit]
  split_ifs with h1 h2 h3
  · rfl
  · rw [ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]
    dsimp only [gmCombineCircuit]; rw [dite_eq_left (by omega)]
    exact congrArg₂ (· + ·) (congrArg g0 (Fin.ext (by dsimp; omega))) rfl
  · rw [ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]
    dsimp only [gmCombineCircuit]; rw [dite_eq_right (by omega)]
    exact congrArg₂ (· + ·) (congrArg g1 (Fin.ext (by dsimp; omega)))
      (congrArg g1 (Fin.ext (by dsimp; omega)))
  · rfl

private def gaoMateerRecombineAux (K : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (d : ℕ) → ArithCircuit K (Fin (2 ^ k) × Fin (2 ^ d)) (Fin (2 ^ (k + d)))
  | 0 => ArithCircuit.proj (fun i : Fin (2 ^ (k + 0)) ↦ (i, (0 : Fin (2 ^ 0))))
  | s + 1 =>
    let recC := gaoMateerRecombineAux K k hk s
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
    let lo := recC.mapInput (fun p : Fin (2 ^ k) × Fin (2 ^ s) ↦
      (p.1, ⟨p.2.val, by have _hlt := p.2.isLt; omega⟩))
    let hi := recC.mapInput (fun p : Fin (2 ^ k) × Fin (2 ^ s) ↦
      (p.1, ⟨2 ^ s + p.2.val, by have _hlt := p.2.isLt; omega⟩))
    ArithCircuit.compose (ArithCircuit.pair lo hi) (gmCombineCircuit K k s hk)

private lemma gaoMateerRecombineAux_mulCount (K : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (d : ℕ) → (gaoMateerRecombineAux K k hk d).mulCount = 0
  | 0 => by simp [gaoMateerRecombineAux]
  | s + 1 => by
    simp [gaoMateerRecombineAux, gmCombineCircuit_mulCount,
      gaoMateerRecombineAux_mulCount K k hk s]

private lemma gaoMateerRecombineAux_addCount_le (K : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (d : ℕ) → (gaoMateerRecombineAux K k hk d).addCount ≤ 2 ^ (k + d - 1) * d
  | 0 => by simp [gaoMateerRecombineAux]
  | s + 1 => by
    simp only [gaoMateerRecombineAux, ArithCircuit.addCount_compose, ArithCircuit.addCount_pair,
      ArithCircuit.addCount_mapInput, gmCombineCircuit_addCount]
    exact addCount_step_bound hk (gaoMateerRecombineAux_addCount_le K k hk s)

private lemma polyOfVec_combine_step {K : Type*} [CommRing K] (k s : ℕ) (hk : 1 ≤ k)
    (g0 g1 : Fin (2 ^ (k + s)) → K) :
    let n := 2 ^ (k + s); let p := 2 ^ s
    have hn_eq := two_pow_k_succ_eq k s; have hp_le := two_mul_two_pow_le hk s
    let fOut := (gmCombineCircuit K k s hk).eval (Sum.elim g0 g1)
    let f0 := polyOfVec (fun u : Fin n ↦ fOut ⟨u.val, by omega⟩)
    let f10 := polyOfVec (fun u : Fin (n - p) ↦ fOut ⟨n + u.val, by omega⟩)
    let f11 := polyOfVec (fun u : Fin p ↦ fOut ⟨2 * n - p + u.val, by omega⟩)
    let h := polyOfVec (fun u : Fin (n - p) ↦ g1 ⟨u.val, by omega⟩)
    polyOfVec fOut = f0 + Polynomial.X ^ n * (f10 + Polynomial.X ^ (n - p) * f11) ∧
      f0 = polyOfVec g0 + Polynomial.X ^ p * h ∧ f10 = h + f11 ∧
      polyOfVec g1 = h + Polynomial.X ^ (n - p) * f11 := by
  intro n p hn_eq hp_le fOut f0 f10 f11 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 := polyOfVec_split3 n p (by omega) (fOut ∘ Fin.cast hn_eq.symm)
    rwa [polyOfVec_cast hn_eq.symm] at h3
  · ext m; dsimp only [f0, fOut, h]
    simp only [coeff_polyOfVec, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      gmCombineCircuit_eval]
    split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | (exfalso; omega) | rfl
  · ext m; dsimp only [f10, h, f11, fOut]
    simp only [coeff_polyOfVec, Polynomial.coeff_add, gmCombineCircuit_eval]
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first
      | (exfalso; omega)
      | exact congrArg₂ (· + ·) (congrArg g1 (Fin.ext (by dsimp [n, p]; omega)))
          (congrArg g1 (Fin.ext (by dsimp [n, p]; omega)))
      | exact congrArg g1 (Fin.ext (by dsimp [n, p]; omega))
  · ext m; dsimp only [h, f11, fOut]
    simp only [coeff_polyOfVec, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      gmCombineCircuit_eval]
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first | (exfalso; omega) | exact congrArg g1 (Fin.ext (by dsimp [n, p]; omega))

private lemma gaoMateerRecombineAux_eval {K : Type*} [CommRing K] [CharP K 2] (k : ℕ)
    (hk : 1 ≤ k) : (d : ℕ) → (c : Fin (2 ^ k) × Fin (2 ^ d) → K) →
    IsGaoMateerExpansion k (polyOfVec ((gaoMateerRecombineAux K k hk d).eval c))
      (fun i ↦ polyOfVec (fun j ↦ c (i, j)))
  | 0, c => by
    rw [isGaoMateerExpansion_iff, polyOfVec_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpoly : polyOfVec (fun j : Fin (2 ^ 0) ↦ c (i, j)) = Polynomial.C (c (i, 0)) := by
      simp [polyOfVec_def]
    rw [hpoly, Polynomial.C_comp, mul_comm]; rfl
  | s + 1, c => by
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
    let c0 : Fin (2 ^ k) × Fin (2 ^ s) → K :=
      fun p ↦ c (p.1, ⟨p.2.val, by have _hlt := p.2.isLt; omega⟩)
    let c1 : Fin (2 ^ k) × Fin (2 ^ s) → K :=
      fun p ↦ c (p.1, ⟨2 ^ s + p.2.val, by have _hlt := p.2.isLt; omega⟩)
    let g0 := (gaoMateerRecombineAux K k hk s).eval c0
    let g1 := (gaoMateerRecombineAux K k hk s).eval c1
    have ih0 := gaoMateerRecombineAux_eval k hk s c0
    have ih1 := gaoMateerRecombineAux_eval k hk s c1
    rw [isGaoMateerExpansion_iff] at ih0 ih1 ⊢
    have hstep : (gaoMateerRecombineAux K k hk (s + 1)).eval c =
        (gmCombineCircuit K k s hk).eval (Sum.elim g0 g1) := by
      simp only [gaoMateerRecombineAux, ArithCircuit.eval_compose, ArithCircuit.eval_pair,
        ArithCircuit.eval_mapInput]; rfl
    obtain ⟨hfOut, hf0, hf10, hg1⟩ := polyOfVec_combine_step k s hk g0 g1
    have hreb : polyOfVec ((gmCombineCircuit K k s hk).eval (Sum.elim g0 g1)) =
        polyOfVec g0 + (Polynomial.X ^ (2 ^ k) - Polynomial.X) ^ (2 ^ s) * polyOfVec g1 := by
      rw [hfOut]
      exact (gaoMateer_step_algebra _ _ _ (polyOfVec g0) (polyOfVec g1) _
        (by rw [hf10, add_assoc, poly_add_self, add_zero])
        (by rw [hf0, add_assoc, poly_add_self, add_zero]) hg1).symm
    rw [hstep, hreb, ih0, ih1, gm_comp_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2; rw [← polyOfVec_interleave s]; congr 1
    ext j; split_ifs <;> [rfl; exact congrArg (fun t ↦ c (i, t)) (Fin.ext (by dsimp; omega))]

/-- Constructive characteristic-$2$ linear arithmetic circuit computing the inverse Gao–Mateer
recombination of $2^k$ polynomials of degree $< 2^{m - k}$ into a polynomial of degree $< 2^m$
using $0$ multiplications and at most $2^{m-1}(m - k)$ additions. -/
def gaoMateerRecombineCircuit {K : Type*} (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ArithCircuit K (Fin (2 ^ k) × Fin (2 ^ (m - k))) (Fin (2 ^ m)) :=
  (gaoMateerRecombineAux K k hk (m - k)).mapOutput
    (Fin.cast (congrArg (2 ^ ·) (Nat.add_sub_of_le hkm).symm))

/-- `gaoMateerRecombineCircuit` uses zero multiplication gates. -/
theorem gaoMateerRecombineCircuit_mulCount {K : Type*} (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (gaoMateerRecombineCircuit (K := K) k m hk hkm).mulCount = 0 := by
  simp [gaoMateerRecombineCircuit, gaoMateerRecombineAux_mulCount]

/-- `gaoMateerRecombineCircuit` uses at most $2^{m - 1}(m - k)$ addition gates. -/
theorem gaoMateerRecombineCircuit_addCount_le {K : Type*} (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (gaoMateerRecombineCircuit (K := K) k m hk hkm).addCount ≤ 2 ^ (m - 1) * (m - k) := by
  simp only [gaoMateerRecombineCircuit, ArithCircuit.addCount_mapOutput]
  exact (gaoMateerRecombineAux_addCount_le K k hk (m - k)).trans_eq
    (by rw [Nat.add_sub_of_le hkm])

/-- Correctness of `gaoMateerRecombineCircuit`: in characteristic $2$, its output vector encodes
the polynomial whose Gao–Mateer expansion is given by the input vectors. -/
theorem gaoMateerRecombineCircuit_eval {K : Type*} [CommRing K] [CharP K 2] (k m : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (c : Fin (2 ^ k) × Fin (2 ^ (m - k)) → K) :
    IsGaoMateerExpansion k (polyOfVec ((gaoMateerRecombineCircuit k m hk hkm).eval c))
      (fun i ↦ polyOfVec (fun j ↦ c (i, j))) := by
  have heq : m = k + (m - k) := (Nat.add_sub_of_le hkm).symm
  have haux := gaoMateerRecombineAux_eval k hk (m - k) c
  rw [gaoMateerRecombineCircuit, ArithCircuit.eval_mapOutput]
  rwa [polyOfVec_cast (congrArg (2 ^ ·) heq)]

/-- Recombination after expansion recovers the original coefficient vector. -/
theorem gaoMateerRecombineCircuit_eval_expandCircuit {K : Type*} [CommRing K] [CharP K 2]
    (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (c : Fin (2 ^ m) → K) :
    (gaoMateerRecombineCircuit k m hk hkm).eval
      ((gaoMateerExpandCircuit k m hk hkm).eval c) = c := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  · have h1 := gaoMateerExpandCircuit_eval k m hk hkm c
    have h2 := gaoMateerRecombineCircuit_eval k m hk hkm
      ((gaoMateerExpandCircuit k m hk hkm).eval c)
    rw [isGaoMateerExpansion_iff] at h1 h2; exact polyOfVec_injective (h2.trans h1.symm)

/-- Expansion after recombination recovers the original expansion vector. -/
theorem gaoMateerExpandCircuit_eval_recombineCircuit {K : Type*} [CommRing K] [CharP K 2]
    (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (c : Fin (2 ^ k) × Fin (2 ^ (m - k)) → K) :
    (gaoMateerExpandCircuit k m hk hkm).eval
      ((gaoMateerRecombineCircuit k m hk hkm).eval c) = c := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  · have h1 := (gaoMateerExpandCircuit_eval k m hk hkm _).unique hk
      (gaoMateerRecombineCircuit_eval k m hk hkm c)
    ext ⟨i, j⟩; exact congrFun (polyOfVec_injective (congrFun h1 i)) j

end Papers.arxiv_2505_03101

end
