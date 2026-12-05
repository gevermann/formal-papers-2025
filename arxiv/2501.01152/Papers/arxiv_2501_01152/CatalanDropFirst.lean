module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.CatalanHeightShift
public import Papers.arxiv_2501_01152.CatalanMain

import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dropped-First Ascent-Block Enumerations for Generalized Catalan Paths

This module formalizes the dropped-first ascent-block weighted enumerations from the end of
Section 3 of Jun Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`)
under standard Lean axioms:

- **Dropped-first generating series and Lagrange formula**: `catalanDropFirstSeries_eq` proves
  $P_*(x) = (1 - x C(x)^k)^{-1}$ using the height-shifted decompositions in `CatalanHeightShift`,
  and `catalanDropFirstWeightedSum_eq` extracts coefficients for $n \ge 1$ via Lagrange's Implicit
  Function Theorem (`lift_coeff_subst`).
- **Explicit dropped-first identities**: `catalanWeightedSum_dropFirst_one_add_id` evaluates
  $\sum_{C \in \mathcal{C}_n^{(k)}} \prod_{i=2}^{|\mathbf{u}(C)|} (1 + \mathbf{u}(C)_i) =
  \frac{1}{2 k n + 1} \binom{(2 k + 1) n}{n}$ for all $n \ge 0$, while
  `catalanWeightedSum_dropFirst_one_add_mul_id_zero` and
  `catalanWeightedSum_dropFirst_one_add_mul_id_of_pos` evaluate
  $\sum_{C \in \mathcal{C}_n^{(1)}} \prod_{i=2}^{|\mathbf{u}(C)|} (1 + m \mathbf{u}(C)_i)$ at
  $n = 0$ (value $1$) and for $1 \le n$ (where the $n^{-1}$ factor and upper limit $n - 1$ require
  $n \ge 1$).

## Main declarations

- `Papers.arxiv_2501_01152.catalanDropFirstWeightedSum`,
  `Papers.arxiv_2501_01152.catalanDropFirstSeries`,
  `Papers.arxiv_2501_01152.catalanDropFirstSeries_eq`,
  `Papers.arxiv_2501_01152.catalanDropFirstWeightedSum_eq`: dropped-first ascent-weighted sums,
  generating series, functional relation, and Lagrange formula.
- `Papers.arxiv_2501_01152.catalanWeightedSum_dropFirst_one_add_id`,
  `Papers.arxiv_2501_01152.catalanWeightedSum_dropFirst_one_add_mul_id_zero`,
  `Papers.arxiv_2501_01152.catalanWeightedSum_dropFirst_one_add_mul_id_of_pos`: closed-form
  dropped-first binomial evaluations.

## Source correspondence

- `main.tex`, Section 3 (lines 319–327):
  `catalanWeightedSum_dropFirst_one_add_id`,
  `catalanWeightedSum_dropFirst_one_add_mul_id_zero`,
  `catalanWeightedSum_dropFirst_one_add_mul_id_of_pos`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset PowerSeries
open scoped PowerSeries

/-! ### Dropped-first generating series and explicit binomial evaluations -/

section DropFirst

private lemma inv_one_sub_X_eq_mk_one : (1 - (X : ℂ⟦X⟧))⁻¹ = PowerSeries.mk 1 := by
  rw [← weightSeries_const_one, weightSeries_const_one_eq_mk_one]

private lemma coeff_inv_one_sub_X_pow (d m : ℕ) :
    coeff m ((1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) = ((Nat.choose (d + m) d : ℕ) : ℂ) := by
  rw [inv_one_sub_X_eq_mk_one, mk_one_pow_eq_mk_choose_add, coeff_mk]

private lemma subst_inv_one_sub_X {u : ℂ⟦X⟧} (hu : constantCoeff u = 0) :
    ((1 - (X : ℂ⟦X⟧))⁻¹).subst u = (1 - u)⁻¹ := by
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  rw [eq_inv_iff_mul_eq_one (by simp [hu]), ← coe_substAlgHom hsub,
    show (1 - u : ℂ⟦X⟧) = substAlgHom hsub (1 - (X : ℂ⟦X⟧)) by
      rw [map_sub, map_one, substAlgHom_X], ← map_mul, coe_substAlgHom,
    PowerSeries.inv_mul_cancel (1 - (X : ℂ⟦X⟧)) (by simp), ← coe_substAlgHom hsub, map_one]

private lemma coeff_one_add_C_mul_X_pow_mul_inv (c : ℂ) {a d r : ℕ} (hra : r ≤ a) :
    coeff r ((1 + C c * X) ^ a * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) =
      ∑ i ∈ range (r + 1),
        ((a.choose i : ℕ) : ℂ) * (((d + r - i).choose d : ℕ) : ℂ) * c ^ i := by
  rw [add_comm 1 (C c * X), add_pow (C c * X) 1 a, sum_mul, map_sum]
  have hterm (i : ℕ) :
      coeff r ((C c * X) ^ i * (1 : ℂ⟦X⟧) ^ (a - i) * (a.choose i : ℂ⟦X⟧) *
        (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) =
      if i ≤ r then ((a.choose i : ℕ) : ℂ) * (((d + r - i).choose d : ℕ) : ℂ) * c ^ i else 0 := by
    rw [one_pow, mul_one, mul_pow, ← map_pow C,
      show (C (c ^ i) * X ^ i) * (a.choose i : ℂ⟦X⟧) * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1) =
        X ^ i * (C (((a.choose i : ℕ) : ℂ) * c ^ i) * (1 - (X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) by
        rw [map_mul, map_natCast]; ring, PowerSeries.coeff_X_pow_mul']
    by_cases hir : i ≤ r
    · rw [ite_eq_left hir, ite_eq_left hir, coeff_C_mul,
        coeff_inv_one_sub_X_pow d (r - i), show d + (r - i) = d + r - i by omega]
      ring
    · rw [ite_eq_right hir, ite_eq_right hir]
  simp_rw [hterm]
  rw [← sum_filter, show (range (a + 1)).filter (fun i ↦ i ≤ r) = range (r + 1) by
    ext i; simp only [mem_filter, mem_range]; omega]

/-- Weighted sum over $k$-Catalan paths of size $n$ with the first ascent block omitted. -/
noncomputable def catalanDropFirstWeightedSum (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  ∑ C ∈ catalanPathFinset k n, (((ascentLengths {((1 : ℤ), (k : ℤ))} C).drop 1).map f).prod

/-- Explicit unfolding of `catalanDropFirstWeightedSum`. -/
theorem catalanDropFirstWeightedSum_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    catalanDropFirstWeightedSum k f n =
      ∑ C ∈ catalanPathFinset k n,
        (((ascentLengths {((1 : ℤ), (k : ℤ))} C).drop 1).map f).prod := by
  rfl

@[simp, grind =]
theorem catalanDropFirstWeightedSum_zero (k : ℕ+) (f : ℕ+ → ℂ) :
    catalanDropFirstWeightedSum k f 0 = 1 := by
  simp [catalanDropFirstWeightedSum_def]

/-- Formal generating series for dropped-first ascent weights. -/
noncomputable def catalanDropFirstSeries (k : ℕ+) (f : ℕ+ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (catalanDropFirstWeightedSum k f)

/-- Explicit unfolding of `catalanDropFirstSeries`. -/
theorem catalanDropFirstSeries_def (k : ℕ+) (f : ℕ+ → ℂ) :
    catalanDropFirstSeries k f = PowerSeries.mk (catalanDropFirstWeightedSum k f) := by
  rfl

@[simp, grind =]
theorem coeff_catalanDropFirstSeries (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    coeff n (catalanDropFirstSeries k f) = catalanDropFirstWeightedSum k f n := by
  simp [catalanDropFirstSeries_def]

@[simp, grind =]
theorem constantCoeff_catalanDropFirstSeries (k : ℕ+) (f : ℕ+ → ℂ) :
    constantCoeff (catalanDropFirstSeries k f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_catalanDropFirstSeries,
    catalanDropFirstWeightedSum_zero]

private noncomputable def catalanFromWeightedSum (k : ℕ+) (f : ℕ+ → ℂ) (h n : ℕ) : ℂ :=
  ∑ R ∈ catalanFromFinset k h n, ((ascentLengths {((1 : ℤ), (k : ℤ))} R).map f).prod

private lemma catalanFromWeightedSum_eq (k : ℕ+) (f : ℕ+ → ℂ) (h n : ℕ) :
    catalanFromWeightedSum k f h n = coeff n (catalanSeries k f ^ (h + 1)) := by
  induction h generalizing n with
  | zero =>
    rw [catalanFromWeightedSum, catalanFromFinset_zero_height, pow_one, coeff_catalanSeries,
      catalanWeightedSum_def]
  | succ h ih =>
    rw [catalanFromWeightedSum, sum_catalanFromFinset_succ, pow_succ', coeff_mul]
    refine sum_congr rfl fun ab _ ↦ ?_
    rw [coeff_catalanSeries, catalanWeightedSum_def, sum_mul]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [← ih ab.2, catalanFromWeightedSum, mul_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    have hnot : ((1 : ℤ), -1) ∉ ({((1 : ℤ), (k : ℤ))} : Set (ℤ × ℤ)) := by
      intro hm
      have := congrArg Prod.snd (Set.mem_singleton_iff.mp hm)
      omega
    rw [ascentLengths_append_cons_false A hnot B, List.map_append, List.prod_append]

/-- Generating-function identity for dropped-first ascent weights:
$P_*(x) = (1 - x C(x)^k)^{-1}$. -/
theorem catalanDropFirstSeries_eq (k : ℕ+) (f : ℕ+ → ℂ) :
    catalanDropFirstSeries k f = (1 - X * catalanSeries k f ^ (k : ℕ))⁻¹ := by
  let C := catalanSeries k f
  let Q := X * C ^ (k : ℕ)
  have hQ0 : constantCoeff Q = 0 := by simp [Q]
  rw [← subst_inv_one_sub_X hQ0, inv_one_sub_X_eq_mk_one]
  ext n
  rw [coeff_catalanDropFirstSeries]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [catalanDropFirstWeightedSum_zero,
      PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' hQ0), finsum_eq_single _ 0]
    · simp
    · intro d hd
      have hlt : (0 : ℕ∞) < (Q ^ d).order :=
        (Nat.cast_lt.mpr (Nat.pos_of_ne_zero hd)).trans_le
          (le_order_pow_of_constantCoeff_eq_zero d hQ0)
      rw [coeff_of_lt_order 0 hlt, smul_zero]
  · rw [catalanDropFirstWeightedSum_def, sum_catalanPathFinset_of_pos k hn,
      PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' hQ0),
      finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
    · have hsum_Icc :
          (∑ ℓ ∈ range (n + 1), coeff ℓ (PowerSeries.mk (1 : ℕ → ℂ)) • coeff n (Q ^ ℓ)) =
            ∑ ℓ ∈ Icc 1 n, coeff n (Q ^ ℓ) := by
        rw [sum_range_succ']
        simp only [pow_zero, coeff_mk, Pi.one_apply, one_smul, coeff_one,
          ite_eq_right (Nat.ne_of_gt hn), add_zero]
        rw [show Icc 1 n = (range n).image (· + 1) by
            ext x; simp only [mem_Icc, mem_image, mem_range]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩,
              fun ⟨a, ha, hax⟩ ↦ ⟨by omega, by omega⟩⟩,
          sum_image (fun _ _ _ _ h ↦ by omega)]
      rw [hsum_Icc]
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
      have hℓn : ℓ ≤ n := (mem_Icc.mp hℓ).2
      have hnot : ((1 : ℤ), -1) ∉ ({((1 : ℤ), (k : ℤ))} : Set (ℤ × ℤ)) := by
        intro hm
        have := congrArg Prod.snd (Set.mem_singleton_iff.mp hm)
        omega
      have hrep_ne : List.replicate ℓ ((1 : ℤ), (k : ℤ)) ≠ [] :=
        List.ne_nil_of_length_pos (by simp; omega)
      have hrep_mem : ∀ s ∈ List.replicate ℓ ((1 : ℤ), (k : ℤ)),
          s ∈ ({((1 : ℤ), (k : ℤ))} : Set (ℤ × ℤ)) := fun s hs ↦ by
        rw [(List.mem_replicate.mp hs).2]
        rfl
      have hterm :
          (∑ R ∈ catalanFromFinset k ((k : ℕ) * ℓ - 1) (n - ℓ),
            (((ascentLengths {((1 : ℤ), (k : ℤ))}
              (List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ ((1 : ℤ), -1) :: R)).drop 1).map f).prod) =
            catalanFromWeightedSum k f ((k : ℕ) * ℓ - 1) (n - ℓ) := by
        rw [catalanFromWeightedSum]
        refine sum_congr rfl fun R _ ↦ ?_
        rw [ascentLengths_all_true_append_cons_false hrep_mem hrep_ne hnot R, List.drop_succ_cons,
          List.drop_zero]
      rw [hterm, catalanFromWeightedSum_eq, Nat.sub_add_cancel (Nat.mul_pos k.pos hℓ1),
        show Q ^ ℓ = X ^ ℓ * C ^ ((k : ℕ) * ℓ) by dsimp only [Q]; rw [mul_pow, ← pow_mul],
        PowerSeries.coeff_X_pow_mul', ite_eq_left hℓn]
    · intro ℓ hℓ
      simp only [Function.mem_support, ne_eq, mem_coe, mem_range] at hℓ ⊢
      by_contra hge
      have hlt : (n : ℕ∞) < (Q ^ ℓ).order :=
        (Nat.cast_lt.mpr (by omega : n < ℓ)).trans_le (le_order_pow_of_constantCoeff_eq_zero ℓ hQ0)
      rw [coeff_of_lt_order n hlt, smul_zero] at hℓ
      exact hℓ rfl

private lemma derivative_mk_one_eq :
    derivative (PowerSeries.mk (1 : ℕ → ℂ)) = (1 - (X : ℂ⟦X⟧))⁻¹ ^ 2 := by
  ext n
  rw [coeff_derivative, coeff_mk, Pi.one_apply, one_mul,
    show (1 - (X : ℂ⟦X⟧))⁻¹ ^ 2 = (1 - (X : ℂ⟦X⟧))⁻¹ ^ (1 + 1) by rfl,
    coeff_inv_one_sub_X_pow 1 n, Nat.choose_one_right]
  simp [add_comm]

/-- Lagrange coefficient formula for dropped-first ascent weights ($1 \le n$). -/
theorem catalanDropFirstWeightedSum_eq (k : ℕ+) (f : ℕ+ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    catalanDropFirstWeightedSum k f n =
      (n : ℂ)⁻¹ * coeff (n - 1) ((1 - (X : ℂ⟦X⟧))⁻¹ ^ 2 * weightSeries f ^ ((k : ℕ) * n)) := by
  let C := catalanSeries k f
  let Q := X * C ^ (k : ℕ)
  let φ := weightSeries f ^ (k : ℕ)
  have hQ0 : constantCoeff Q = 0 := by simp [Q]
  have hφ : IsUnit (constantCoeff φ) := by
    rw [map_pow, constantCoeff_weightSeries, one_pow]
    exact isUnit_one
  have hQ_eq : Q = X * φ.subst Q := by
    have hsubQ : HasSubst Q := HasSubst.of_constantCoeff_zero' hQ0
    dsimp only [Q, φ]
    rw [subst_pow hsubQ, ← catalanSeries_eq k f]
  have hdrop : catalanDropFirstSeries k f = (PowerSeries.mk (1 : ℕ → ℂ)).subst Q := by
    rw [catalanDropFirstSeries_eq, ← subst_inv_one_sub_X hQ0, inv_one_sub_X_eq_mk_one]
  rw [← coeff_catalanDropFirstSeries, hdrop, lift_coeff_subst hφ hQ_eq _ hn,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast, derivative_mk_one_eq, ← pow_mul]

/-- Dropped-first ascent-weighted sum for $f(\ell) = 1 + \ell$:
$\sum_{C \in \mathcal{C}_n^{(k)}} \prod_{i=2}^{|\mathbf{u}(C)|} (1 + \mathbf{u}(C)_i) =
\frac{1}{2kn + 1} \binom{(2k + 1)n}{n}$. -/
theorem catalanWeightedSum_dropFirst_one_add_id (k : ℕ+) (n : ℕ) :
    (∑ C ∈ catalanPathFinset k n, (((ascentLengths {((1 : ℤ), (k : ℤ))} C).drop 1).map
        (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ))).prod) =
      ((2 * (k : ℕ) * n + 1 : ℕ) : ℂ)⁻¹ * ((((2 * (k : ℕ) + 1) * n).choose n : ℕ) : ℂ) := by
  rw [← catalanDropFirstWeightedSum_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [catalanDropFirstWeightedSum_eq k (fun ℓ ↦ 1 + (ℓ : ℂ)) hn,
      show (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ)) = fun ℓ : ℕ+ ↦ 1 + 1 * (ℓ : ℂ) by ext; simp,
      weightSeries_one_add_mul_id 1, sub_self, map_zero, zero_mul, add_zero]
    simp only [one_mul]
    rw [← pow_mul, ← pow_add,
      show 2 + 2 * ((k : ℕ) * n) = (2 * (k : ℕ) * n + 1) + 1 by ring,
      coeff_inv_one_sub_X_pow (2 * (k : ℕ) * n + 1) (n - 1)]
    have hsum : 2 * (k : ℕ) * n + 1 + (n - 1) = (2 * (k : ℕ) + 1) * n := by
      rw [add_mul, one_mul]
      omega
    have hsymm :
        ((2 * (k : ℕ) + 1) * n).choose (2 * (k : ℕ) * n + 1) =
          ((2 * (k : ℕ) + 1) * n).choose (n - 1) := by
      rw [← Nat.choose_symm (by rw [add_mul, one_mul]; omega),
        show (2 * (k : ℕ) + 1) * n - (2 * (k : ℕ) * n + 1) = n - 1 by
          rw [add_mul, one_mul]; omega]
    rw [hsum, hsymm]
    have hnat :
        ((2 * (k : ℕ) + 1) * n).choose n * n =
          ((2 * (k : ℕ) + 1) * n).choose (n - 1) * (2 * (k : ℕ) * n + 1) := by
      have h := Nat.choose_succ_right_eq ((2 * (k : ℕ) + 1) * n) (n - 1)
      rw [Nat.sub_add_cancel hn] at h
      convert h using 2
      rw [add_mul, one_mul]
      omega
    have hc :
        ((((2 * (k : ℕ) + 1) * n).choose n : ℕ) : ℂ) * (n : ℂ) =
          ((((2 * (k : ℕ) + 1) * n).choose (n - 1) : ℕ) : ℂ) *
            ((2 * (k : ℕ) * n + 1 : ℕ) : ℂ) := by
      exact_mod_cast hnat
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hkn0 : ((2 * (k : ℕ) * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [inv_mul_eq_iff_eq_mul₀ hn0, mul_left_comm, eq_inv_mul_iff_mul_eq₀ hkn0]
    linear_combination -hc

/-- Base value $n = 0$ of the dropped-first $1 + m \ell$ Dyck-path weighted sum: equals `1`. -/
theorem catalanWeightedSum_dropFirst_one_add_mul_id_zero (m : ℂ) :
    (∑ C ∈ catalanPathFinset 1 0, (((ascentLengths {((1 : ℤ), (1 : ℤ))} C).drop 1).map
        (fun ℓ : ℕ+ ↦ 1 + m * (ℓ : ℂ))).prod) = 1 := by
  simpa only [catalanDropFirstWeightedSum_def, PNat.val_ofNat, Nat.cast_one] using
    catalanDropFirstWeightedSum_zero 1 (fun ℓ : ℕ+ ↦ 1 + m * (ℓ : ℂ))

/-- Dropped-first ascent-weighted sum over Dyck paths $\mathcal{C}_n^{(1)}$ for
$f(\ell) = 1 + m \ell$ and $n \ge 1$:
$\frac{1}{n} \sum_{i=0}^{n-1} \binom{n}{i} \binom{3n - i}{2n + 1} (m - 1)^i$. -/
theorem catalanWeightedSum_dropFirst_one_add_mul_id_of_pos (m : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ C ∈ catalanPathFinset 1 n, (((ascentLengths {((1 : ℤ), (1 : ℤ))} C).drop 1).map
        (fun ℓ : ℕ+ ↦ 1 + m * (ℓ : ℂ))).prod) =
      (n : ℂ)⁻¹ *
        ∑ i ∈ range n, ((n.choose i : ℕ) : ℂ) *
          (((3 * n - i).choose (2 * n + 1) : ℕ) : ℂ) * (m - 1) ^ i := by
  change catalanDropFirstWeightedSum 1 (fun ℓ ↦ 1 + m * (ℓ : ℂ)) n = _
  rw [catalanDropFirstWeightedSum_eq 1 (fun ℓ ↦ 1 + m * (ℓ : ℂ)) hn, PNat.val_ofNat, one_mul,
    weightSeries_one_add_mul_id, mul_pow,
    show (1 - (X : ℂ⟦X⟧))⁻¹ ^ 2 * ((1 + C (m - 1) * X) ^ n * ((1 - (X : ℂ⟦X⟧))⁻¹ ^ 2) ^ n) =
      (1 + C (m - 1) * X) ^ n * (1 - (X : ℂ⟦X⟧))⁻¹ ^ ((2 * n + 1) + 1) by rw [← pow_mul]; ring,
    coeff_one_add_C_mul_X_pow_mul_inv (m - 1) (Nat.sub_le n 1), Nat.sub_add_cancel hn]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n - 1 := by rw [mem_range] at hi; omega
  rw [show 2 * n + 1 + (n - 1) - i = 3 * n - i by omega]

end DropFirst

end Papers.arxiv_2501_01152
