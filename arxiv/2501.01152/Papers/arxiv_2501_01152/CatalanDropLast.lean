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

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dropped-Last Ascent-Block Enumeration for Dyck Paths

This module formalizes the dropped-last ascent-block weighted enumeration over Dyck paths
$\mathcal{C}_n^{(1)}$ from the end of Section 3 of Jun Yan's *Lattice paths enumerations weighted
by ascent lengths* (`arXiv:2501.01152`) under standard Lean axioms:

- **Height-indexed dropped-last generating series**: using `sum_catalanFromFinset_succ` and
  `sum_catalanPathFinset_of_pos`, the auxiliary generating series $B_h(x)$ for Dyck-step paths
  starting at height $h$ with the final ascent block omitted satisfies the linear recurrence
  $B_h(x) - 1 = (B_0(x) - 1) \sum_{r=0}^h A(x)^r$, where $A(x)$ is the $(1 + \ell)$-weighted Dyck
  generating series (`catalanSeries 1 (fun ℓ ↦ 1 + ℓ)`).
- **Closed-form generating series and binomial identity**: solving the resulting linear relation
  yields $B_0(x) = A(x) - (2 - x)^{-1} (A(x) - 1)$, proving
  $$\sum_{C \in \mathcal{C}_n^{(1)}} \prod_{i=1}^{|\mathbf{u}(C)| - 1} (1 + \mathbf{u}(C)_i)
    = \frac{\binom{3n + 1}{n}}{n + 1}
      - \sum_{i=0}^{n-1} \frac{\binom{3n - 3i + 1}{n - i}}{2^{i + 1}(n - i + 1)}.$$

## Main declarations

- `Papers.arxiv_2501_01152.catalanWeightedSum_dropLast_one_add_id`: dropped-last $(1 + \ell)$
  ascent-weighted sum over Dyck paths $\mathcal{C}_n^{(1)}$.

## Source correspondence

- `main.tex`, Section 3 (lines 327–329):
  `catalanWeightedSum_dropLast_one_add_id`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset PowerSeries
open scoped PowerSeries

/-! ### Dropped-last ascent-block identity over Dyck paths -/

section DropLast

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

private noncomputable def catalanDropLastOneAddSum (n : ℕ) : ℂ :=
  ∑ C ∈ catalanPathFinset 1 n,
    (((ascentLengths {((1 : ℤ), (1 : ℤ))} C).dropLast).map (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ))).prod

private noncomputable def catalanDropLastOneAddSeries : ℂ⟦X⟧ :=
  PowerSeries.mk catalanDropLastOneAddSum

private lemma catalanDropLastOneAddSeries_def :
    catalanDropLastOneAddSeries = PowerSeries.mk catalanDropLastOneAddSum := rfl

private noncomputable def catalanHeightDropLastSum (h n : ℕ) : ℂ :=
  ∑ R ∈ catalanFromFinset 1 h n,
    (((ascentLengths {((1 : ℤ), (1 : ℤ))} R).dropLast).map (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ))).prod

private noncomputable def catalanHeightDropLastSeries (h : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk (catalanHeightDropLastSum h)

private lemma catalanHeightDropLastSum_zero (h : ℕ) : catalanHeightDropLastSum h 0 = 1 := by
  have hrep := catalan_ascentLengths_replicate_down 1 h
  simp only [PNat.val_ofNat, Nat.cast_one] at hrep
  rw [catalanHeightDropLastSum, catalanFromFinset_zero_eq, sum_singleton, hrep,
    List.dropLast_nil, List.map_nil, List.prod_nil]

private lemma catalanHeightDropLastSeries_succ (h : ℕ) :
    catalanHeightDropLastSeries (h + 1) =
      catalanDropLastOneAddSeries +
        catalanSeries 1 (fun ℓ ↦ 1 + (ℓ : ℂ)) * (catalanHeightDropLastSeries h - 1) := by
  let A := catalanSeries 1 (fun ℓ ↦ 1 + (ℓ : ℂ))
  ext n
  rw [catalanHeightDropLastSeries, catalanDropLastOneAddSeries_def, coeff_mk, map_add,
    coeff_mk, coeff_mul, catalanHeightDropLastSum, sum_catalanFromFinset_succ]
  have hsplit :
      (∑ ab ∈ antidiagonal n, ∑ A' ∈ catalanPathFinset 1 ab.1,
        ∑ B' ∈ catalanFromFinset 1 h ab.2,
          (((ascentLengths {((1 : ℤ), (1 : ℤ))}
            (A' ++ ((1 : ℤ), -1) :: B')).dropLast).map (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ))).prod) =
        ∑ ab ∈ antidiagonal n,
          if ab.2 = 0 then catalanDropLastOneAddSum ab.1
          else coeff ab.1 A * (catalanHeightDropLastSum h ab.2 - if ab.2 = 0 then 1 else 0) := by
    refine sum_congr rfl fun ab _ ↦ ?_
    have hnot : ((1 : ℤ), -1) ∉ ({((1 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ)) := by
      intro hm
      have := congrArg Prod.snd (Set.mem_singleton_iff.mp hm)
      omega
    by_cases hb0 : ab.2 = 0
    · rw [ite_eq_left hb0, hb0, catalanFromFinset_zero_eq, catalanDropLastOneAddSum]
      have hrep := catalan_ascentLengths_replicate_down 1 h
      simp only [PNat.val_ofNat, Nat.cast_one] at hrep
      refine sum_congr rfl fun A' _ ↦ ?_
      rw [sum_singleton, ascentLengths_append_cons_false A' hnot, hrep, List.append_nil]
    · rw [ite_eq_right hb0, ite_eq_right hb0, sub_zero, coeff_catalanSeries,
        catalanWeightedSum_def, PNat.val_ofNat, Nat.cast_one, sum_mul]
      refine sum_congr rfl fun A' _ ↦ ?_
      rw [catalanHeightDropLastSum, mul_sum]
      refine sum_congr rfl fun B' hB' ↦ ?_
      have hBne : ascentLengths {((1 : ℤ), (1 : ℤ))} B' ≠ [] :=
        ascentLengths_ne_nil_of_mem_catalanFromFinset_pos 1 (Nat.pos_of_ne_zero hb0)
          (by simpa [PNat.val_ofNat] using hB')
      rw [ascentLengths_append_cons_false A' hnot B', List.dropLast_append_of_ne_nil hBne,
        List.map_append, List.prod_append]
  rw [hsplit]
  have hsub_coeff (m : ℕ) :
      coeff m (catalanHeightDropLastSeries h - 1) =
        catalanHeightDropLastSum h m - if m = 0 then 1 else 0 := by
    rw [map_sub, coeff_one, catalanHeightDropLastSeries, coeff_mk]
  simp_rw [hsub_coeff]
  have hmem0 : (n, 0) ∈ antidiagonal n := mem_antidiagonal.mpr (add_zero n)
  rw [← add_sum_erase (antidiagonal n) (fun ab ↦
      if ab.2 = 0 then catalanDropLastOneAddSum ab.1
      else coeff ab.1 A * (catalanHeightDropLastSum h ab.2 - if ab.2 = 0 then 1 else 0)) hmem0]
  rw [← add_sum_erase (antidiagonal n) (fun ab ↦
      coeff ab.1 A * (catalanHeightDropLastSum h ab.2 - if ab.2 = 0 then 1 else 0)) hmem0]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_left rfl, catalanHeightDropLastSum_zero, sub_self, mul_zero, zero_add]
  congr 1
  refine sum_congr rfl fun ab hab ↦ ?_
  have hne : ab ≠ (n, 0) := (mem_erase.mp hab).1
  have hab' : ab.1 + ab.2 = n := mem_antidiagonal.mp (mem_erase.mp hab).2
  rw [ite_eq_right (fun h0 ↦ hne (Prod.ext (by omega) h0))]

private lemma catalanHeightDropLastSeries_sub_one (h : ℕ) :
    catalanHeightDropLastSeries h - 1 =
      (catalanDropLastOneAddSeries - 1) *
        ∑ r ∈ range (h + 1), catalanSeries 1 (fun ℓ ↦ 1 + (ℓ : ℂ)) ^ r := by
  let A := catalanSeries 1 (fun ℓ ↦ 1 + (ℓ : ℂ))
  let B := catalanDropLastOneAddSeries
  induction h with
  | zero =>
    have h0 : catalanHeightDropLastSeries 0 = B := by
      dsimp only [B]
      ext n
      rw [catalanHeightDropLastSeries, catalanDropLastOneAddSeries_def,
        coeff_mk, coeff_mk, catalanHeightDropLastSum, catalanFromFinset_zero_height,
        catalanDropLastOneAddSum]
    rw [h0, range_one, sum_singleton, pow_zero, mul_one]
  | succ h ih =>
    rw [catalanHeightDropLastSeries_succ, sum_range_succ']
    have hp : ∑ k ∈ range (h + 1), A ^ (k + 1) = A * ∑ k ∈ range (h + 1), A ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ by rw [pow_succ']
    change B + A * (catalanHeightDropLastSeries h - 1) - 1 =
      (B - 1) * (∑ k ∈ range (h + 1), A ^ (k + 1) + A ^ 0)
    rw [ih, hp, pow_zero]
    ring

private lemma coeff_mul_subst_trunc_of_const_zero (A P ψ : ℂ⟦X⟧)
    (hP0 : constantCoeff P = 0) {m n : ℕ} (hm : m ≤ n) :
    (∑ r ∈ range n, coeff m (P * (C (coeff r ψ) * (X * A) ^ r))) =
      coeff m (P * ψ.subst (X * A)) := by
  let U := X * A
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hsubU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  have hL :
      (∑ r ∈ range n, coeff m (P * (C (coeff r ψ) * U ^ r))) =
        ∑ r ∈ range n, ∑ ab ∈ antidiagonal m, coeff ab.1 P * (coeff r ψ * coeff ab.2 (U ^ r)) := by
    refine sum_congr rfl fun r _ ↦ ?_
    rw [coeff_mul]
    refine sum_congr rfl fun ab _ ↦ by rw [coeff_C_mul]
  rw [hL, sum_comm, coeff_mul]
  refine sum_congr rfl fun ab hab ↦ ?_
  have hab' := mem_antidiagonal.mp hab
  by_cases hab1 : ab.1 = 0
  · rw [hab1, coeff_zero_eq_constantCoeff_apply, hP0]
    simp
  · rw [PowerSeries.coeff_subst' hsubU, finsum_eq_sum_of_support_subset _ (s := range n)]
    · simp_rw [smul_eq_mul]
      rw [mul_sum]
    · intro r hr
      simp only [Function.mem_support, ne_eq, mem_coe, mem_range] at hr ⊢
      by_contra hnr
      have hlt : (ab.2 : ℕ∞) < (U ^ r).order :=
        (Nat.cast_lt.mpr (by omega : ab.2 < r)).trans_le
          (le_order_pow_of_constantCoeff_eq_zero r hU0)
      rw [coeff_of_lt_order ab.2 hlt, smul_zero] at hr
      exact hr rfl

private lemma coeff_mul_eq_of_coeff_le {f₁ g₁ f₂ g₂ : ℂ⟦X⟧} {n : ℕ}
    (h₁ : ∀ m ≤ n, coeff m f₁ = coeff m g₁)
    (h₂ : ∀ m ≤ n, coeff m f₂ = coeff m g₂) :
    ∀ m ≤ n, coeff m (f₁ * f₂) = coeff m (g₁ * g₂) := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun ab hab ↦ ?_
  have := mem_antidiagonal.mp hab
  rw [h₁ ab.1 (by omega), h₂ ab.2 (by omega)]

private lemma dropLast_series_coeff_trunc (A : ℂ⟦X⟧)
    (hA_inv2 : A = (1 - X * A)⁻¹ ^ 2) {m n : ℕ} (hm : m ≤ n) :
    coeff m (∑ ℓ ∈ Icc 1 n, C (1 + (ℓ : ℂ)) * X ^ ℓ * ∑ r ∈ range ℓ, A ^ r) =
      coeff m (X * A * (1 - X)⁻¹ + X * (1 - X)⁻¹ ^ 2 * (1 - X * A)⁻¹) := by
  let G₁ : ℂ⟦X⟧ := (1 - X)⁻¹
  let G₂ : ℂ⟦X⟧ := (1 - X)⁻¹ ^ 2
  have hG₁ : ∀ t : ℕ, coeff t G₁ = 1 := fun t ↦ by
    rw [show G₁ = PowerSeries.mk 1 from inv_one_sub_X_eq_mk_one, coeff_mk, Pi.one_apply]
  have hG₂ : ∀ t : ℕ, coeff t G₂ = (t : ℂ) + 1 := fun t ↦ by
    rw [show G₂ = (1 - (X : ℂ⟦X⟧))⁻¹ ^ (1 + 1) by rfl,
      coeff_inv_one_sub_X_pow 1 t, Nat.choose_one_right]
    push_cast
    ring
  have hswap :
      (∑ ℓ ∈ Icc 1 n, C (1 + (ℓ : ℂ)) * X ^ ℓ * ∑ r ∈ range ℓ, A ^ r) =
        ∑ r ∈ range n, (X * A) ^ r *
          ∑ t ∈ range (n - r), C (1 + ((r + t + 1 : ℕ) : ℂ)) * X ^ (t + 1) := by
    simp_rw [mul_sum, Finset.sum_sigma']
    refine sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2 - 1⟩) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    · simp only [mem_sigma, mem_Icc, mem_range] at hx ⊢
      omega
    · simp only [mem_sigma, mem_Icc, mem_range] at hx₁ hx₂
      have hfst : x₁.2 = x₂.2 := congrArg Sigma.fst heq
      have h1 := congrArg Sigma.snd heq
      dsimp only at h1
      exact Sigma.ext (by omega) (heq_of_eq hfst)
    · simp only [mem_sigma, mem_range] at hy
      refine ⟨⟨y.1 + y.2 + 1, y.1⟩, ?_, Sigma.ext rfl (heq_of_eq (by dsimp only; omega))⟩
      simp only [mem_sigma, mem_Icc, mem_range]
      omega
    · simp only [mem_sigma, mem_Icc, mem_range] at hx
      have hx1 : x.1 = x.2 + (x.1 - x.2 - 1 + 1) := by omega
      have hX : (X : ℂ⟦X⟧) ^ x.1 = X ^ x.2 * X ^ (x.1 - x.2 - 1 + 1) := by
        conv_lhs => rw [hx1, pow_add]
      have hC : (x.1 : ℂ) = ((x.2 + (x.1 - x.2 - 1) + 1 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : x.1 = x.2 + (x.1 - x.2 - 1) + 1)
      rw [hC, hX, mul_pow]
      ring
  rw [hswap, map_sum]
  have htrunc (r : ℕ) (hr : r < n) :
      coeff m ((X * A) ^ r * ∑ t ∈ range (n - r), C (1 + ((r + t + 1 : ℕ) : ℂ)) * X ^ (t + 1)) =
        coeff m ((X * G₁) * (C (coeff r G₂) * (X * A) ^ r)) +
          coeff m ((X * G₂) * (C (coeff r G₁) * (X * A) ^ r)) := by
    let P_r := ∑ t ∈ range (n - r), C (1 + ((r + t + 1 : ℕ) : ℂ)) * X ^ (t + 1)
    let F_r := C ((r : ℂ) + 1) * X * G₁ + X * G₂
    have heq : coeff m ((X * A) ^ r * (F_r - P_r)) = 0 := by
      rw [mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with hrm
      · rw [coeff_mul]
        refine sum_eq_zero fun ab hab ↦ ?_
        obtain ⟨a₁, a₂⟩ := ab
        rw [mem_antidiagonal] at hab
        have hF : coeff a₂ (F_r - P_r) = 0 := by
          rw [map_sub]
          rcases a₂ with _ | t
          · simp [F_r, P_r]
          · have ht : t < n - r := by omega
            have hFt : coeff (t + 1) F_r = 1 + ((r + t + 1 : ℕ) : ℂ) := by
              dsimp only [F_r]
              rw [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, hG₁ t, hG₂ t]
              push_cast
              ring
            have hPt : coeff (t + 1) P_r = 1 + ((r + t + 1 : ℕ) : ℂ) := by
              dsimp only [P_r]
              rw [map_sum]
              simp_rw [coeff_C_mul_X_pow]
              rw [sum_eq_single t]
              · simp
              · intro j _ hj
                exact ite_eq_right (by omega)
              · intro hnot
                exact absurd (mem_range.mpr ht) hnot
            rw [hFt, hPt, sub_self]
        dsimp only
        rw [hF, mul_zero]
      · rfl
    have hm_eq : coeff m ((X * A) ^ r * F_r) = coeff m ((X * A) ^ r * P_r) :=
      sub_eq_zero.mp (by rw [← map_sub, ← mul_sub]; exact heq)
    rw [← hm_eq, show (X * A) ^ r * F_r =
      (X * G₁) * (C (coeff r G₂) * (X * A) ^ r) + (X * G₂) * (C (coeff r G₁) * (X * A) ^ r) by
      dsimp only [F_r]; rw [hG₂ r, hG₁ r, map_one]; ring, map_add]
  rw [sum_congr rfl fun r hr ↦ htrunc r (mem_range.mp hr), sum_add_distrib]
  have hXA0 : constantCoeff (X * A) = 0 := by simp
  have hsubXA : HasSubst (X * A) := HasSubst.of_constantCoeff_zero' hXA0
  have hG₂_sub : G₂.subst (X * A) = (1 - X * A)⁻¹ ^ 2 := by
    rw [show G₂ = (1 - X)⁻¹ ^ 2 from rfl, ← coe_substAlgHom hsubXA,
      map_pow, coe_substAlgHom, subst_inv_one_sub_X hXA0]
  have hG₁_sub : G₁.subst (X * A) = (1 - X * A)⁻¹ := subst_inv_one_sub_X hXA0
  rw [coeff_mul_subst_trunc_of_const_zero A (X * G₁) G₂ (by simp) hm,
    coeff_mul_subst_trunc_of_const_zero A (X * G₂) G₁ (by simp) hm,
    hG₂_sub, hG₁_sub, ← hA_inv2, ← map_add]
  congr 1
  dsimp only [G₁, G₂]
  ring

private lemma inv_two_sub_X_eq :
    (2 - (X : ℂ⟦X⟧))⁻¹ = PowerSeries.mk fun i ↦ ((2 : ℂ) ^ (i + 1))⁻¹ := by
  have hc2 : constantCoeff (2 - (X : ℂ⟦X⟧)) ≠ 0 := by
    rw [map_sub, show (2 : ℂ⟦X⟧) = C 2 from rfl, constantCoeff_C, constantCoeff_X, sub_zero]
    norm_num
  symm
  rw [eq_inv_iff_mul_eq_one hc2]
  ext i
  cases i with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      map_sub, show (2 : ℂ⟦X⟧) = C 2 from rfl, constantCoeff_C, constantCoeff_X, sub_zero]
    norm_num
  | succ i =>
    rw [mul_sub, map_sub, coeff_succ_mul_X, coeff_mk,
      show (PowerSeries.mk fun i ↦ ((2 : ℂ) ^ (i + 1))⁻¹) * (2 : ℂ⟦X⟧) =
        C (2 : ℂ) * PowerSeries.mk fun i ↦ ((2 : ℂ) ^ (i + 1))⁻¹ by
        rw [mul_comm, show (2 : ℂ⟦X⟧) = C 2 from rfl],
      coeff_C_mul, coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero i), pow_succ]
    field_simp
    ring

/-- Dropped-last ascent-weighted sum over Dyck paths $\mathcal{C}_n^{(1)}$ for $f(\ell) = 1 +
\ell$: $\frac{1}{n + 1}\binom{3n + 1}{n} - \sum_{i=0}^{n-1}
\frac{\binom{3n - 3i + 1}{n - i}}{2^{i+1}(n - i + 1)}$. -/
theorem catalanWeightedSum_dropLast_one_add_id (n : ℕ) :
    (∑ C ∈ catalanPathFinset 1 n, (((ascentLengths {((1 : ℤ), (1 : ℤ))} C).dropLast).map
        (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ))).prod) =
      (((3 * n + 1).choose n : ℕ) : ℂ) / (n + 1 : ℂ) -
        ∑ i ∈ range n, (((3 * n - 3 * i + 1).choose (n - i) : ℕ) : ℂ) /
          ((2 : ℂ) ^ (i + 1) * (n - i + 1 : ℂ)) := by
  change catalanDropLastOneAddSum n = _
  let A := catalanSeries 1 (fun ℓ ↦ 1 + (ℓ : ℂ))
  let B := catalanDropLastOneAddSeries
  have hA_eq : (1 - X * A) ^ 2 * A = 1 := by
    simpa [A] using catalanSeries_one_add_mul_id_mul_sq 1 1
  have hA_inv2 : A = (1 - X * A)⁻¹ ^ 2 := by
    simpa [A] using catalanSeries_one_add_mul_id_eq 1 1
  have hB_eq :
      B - 1 - X * (1 - X)⁻¹ =
        (B - 1) * (X * A * (1 - X)⁻¹ + X * (1 - X)⁻¹ ^ 2 * (1 - X * A)⁻¹) := by
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hB0 : constantCoeff B = 1 := by
        dsimp only [B]
        rw [← coeff_zero_eq_constantCoeff_apply, catalanDropLastOneAddSeries_def, coeff_mk,
          catalanDropLastOneAddSum, catalanPathFinset_zero]
        simp
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_sub, map_sub,
        hB0, map_one, sub_self, map_mul, constantCoeff_X, zero_mul, sub_zero, map_mul, map_sub,
        hB0, map_one, sub_self, zero_mul]
    · have hm_eq :
          catalanDropLastOneAddSum m =
            1 + ∑ ℓ ∈ Icc 1 m, (1 + (ℓ : ℂ)) *
              coeff (m - ℓ) (catalanHeightDropLastSeries (ℓ - 1) - 1) := by
        rw [catalanDropLastOneAddSum, sum_catalanPathFinset_of_pos 1 hm]
        have hnot : ((1 : ℤ), -1) ∉ ({((1 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ)) := by
          intro hm'
          have := congrArg Prod.snd (Set.mem_singleton_iff.mp hm')
          omega
        have hsplit_term :
            (∑ ℓ ∈ Icc 1 m, ∑ R ∈ catalanFromFinset 1 (((1 : ℕ+) : ℕ) * ℓ - 1) (m - ℓ),
              (((ascentLengths {((1 : ℤ), (1 : ℤ))}
                (List.replicate ℓ ((1 : ℤ), ((1 : ℕ+) : ℤ)) ++
                  ((1 : ℤ), -1) :: R)).dropLast).map (fun j : ℕ+ ↦ 1 + (j : ℂ))).prod) =
              ∑ ℓ ∈ Icc 1 m, ((if ℓ = m then (1 : ℂ) else 0) + (1 + (ℓ : ℂ)) *
                coeff (m - ℓ) (catalanHeightDropLastSeries (ℓ - 1) - 1)) := by
          refine sum_congr rfl fun ℓ hℓ ↦ ?_
          have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
          have hrep_ne : List.replicate ℓ ((1 : ℤ), (1 : ℤ)) ≠ [] :=
            List.ne_nil_of_length_pos (by simp; omega)
          have hrep_mem : ∀ s ∈ List.replicate ℓ ((1 : ℤ), (1 : ℤ)),
              s ∈ ({((1 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ)) := fun s hs ↦ by
            rw [(List.mem_replicate.mp hs).2]
            rfl
          simp only [PNat.val_ofNat, Nat.cast_one, one_mul]
          by_cases hml : ℓ = m
          · subst hml
            have hrep := catalan_ascentLengths_replicate_down 1 (ℓ - 1)
            simp only [PNat.val_ofNat, Nat.cast_one] at hrep
            rw [ite_eq_left rfl, Nat.sub_self, catalanFromFinset_zero_eq, sum_singleton,
              ascentLengths_all_true_append_cons_false hrep_mem hrep_ne hnot, hrep,
              List.dropLast_singleton, List.map_nil, List.prod_nil, map_sub, coeff_one,
              ite_eq_left rfl, catalanHeightDropLastSeries, coeff_mk,
              catalanHeightDropLastSum_zero, sub_self, mul_zero, add_zero]
          · have hpos : 1 ≤ m - ℓ := by have := (mem_Icc.mp hℓ).2; omega
            rw [ite_eq_right hml, zero_add, map_sub, coeff_one,
              ite_eq_right (by omega : m - ℓ ≠ 0), sub_zero, catalanHeightDropLastSeries,
              coeff_mk, catalanHeightDropLastSum, mul_sum]
            refine sum_congr rfl fun R hR ↦ ?_
            have hRne : ascentLengths {((1 : ℤ), (1 : ℤ))} R ≠ [] :=
              ascentLengths_ne_nil_of_mem_catalanFromFinset_pos 1 hpos
                (by simpa [PNat.val_ofNat] using hR)
            rw [ascentLengths_all_true_append_cons_false hrep_mem hrep_ne hnot R,
              List.dropLast_cons_of_ne_nil hRne, List.map_cons, List.prod_cons]
            simp [Nat.toPNat]
        rw [hsplit_term, sum_add_distrib, sum_eq_single m (fun _ _ hne ↦ ite_eq_right hne)
          (fun hnot ↦ absurd (mem_Icc.mpr ⟨hm, le_rfl⟩) hnot), ite_eq_left rfl]
      have hLHS : coeff m (B - 1 - X * (1 - X)⁻¹) = catalanDropLastOneAddSum m - 1 := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hm)
        dsimp only [B]
        rw [map_sub, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero m'), sub_zero,
          coeff_succ_X_mul, inv_one_sub_X_eq_mk_one, coeff_mk, Pi.one_apply,
          catalanDropLastOneAddSeries_def, coeff_mk]
      have hRHS_sum :
          (∑ ℓ ∈ Icc 1 m, (1 + (ℓ : ℂ)) *
            coeff (m - ℓ) (catalanHeightDropLastSeries (ℓ - 1) - 1)) =
            coeff m ((B - 1) * ∑ ℓ ∈ Icc 1 m, C (1 + (ℓ : ℂ)) * X ^ ℓ * ∑ r ∈ range ℓ, A ^ r) := by
        rw [mul_sum, map_sum]
        refine sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
        have hℓm : ℓ ≤ m := (mem_Icc.mp hℓ).2
        rw [catalanHeightDropLastSeries_sub_one (ℓ - 1), Nat.sub_add_cancel hℓ1,
          show (B - 1) * (C (1 + (ℓ : ℂ)) * X ^ ℓ * ∑ r ∈ range ℓ, A ^ r) =
            X ^ ℓ * (C (1 + (ℓ : ℂ)) * ((B - 1) * ∑ r ∈ range ℓ, A ^ r)) by ring,
          PowerSeries.coeff_X_pow_mul', ite_eq_left hℓm, coeff_C_mul]
      rw [hLHS, hm_eq, add_sub_cancel_left, hRHS_sum]
      exact coeff_mul_eq_of_coeff_le (fun _ _ ↦ rfl)
        (fun d hd ↦ dropLast_series_coeff_trunc A hA_inv2 hd) m le_rfl
  let u := X * A
  have hu_inv : (1 - u) * (1 - u)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [u])
  have hX_inv : (1 - (X : ℂ⟦X⟧)) * (1 - (X : ℂ⟦X⟧))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hXu : X * (1 - u)⁻¹ = u * (1 - u) := by
    dsimp only [u]
    linear_combination -X * (1 - u)⁻¹ * hA_eq + (X * A * (1 - u)) * hu_inv
  have hX2 : (1 - (X : ℂ⟦X⟧))⁻¹ * (1 - (X : ℂ⟦X⟧)) ^ 2 = 1 - X := by
    linear_combination (1 - X) * hX_inv
  have hX2' : (1 - (X : ℂ⟦X⟧))⁻¹ ^ 2 * (1 - (X : ℂ⟦X⟧)) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, hX_inv, one_pow]
  have hB1 :
      (B - 1) * ((1 - (X : ℂ⟦X⟧)) ^ 2 - u * (1 - (X : ℂ⟦X⟧)) - u * (1 - u)) =
        X * (1 - (X : ℂ⟦X⟧)) := by
    have hmul := congrArg (· * (1 - (X : ℂ⟦X⟧)) ^ 2) hB_eq
    rw [sub_mul, sub_mul, mul_assoc X, hX2, mul_assoc (B - 1), add_mul,
      mul_assoc u, hX2, mul_right_comm _ (1 - u)⁻¹,
      mul_assoc X ((1 - X)⁻¹ ^ 2), hX2', mul_one, hXu] at hmul
    linear_combination hmul
  have hX_eq : X = u * (1 - u) ^ 2 := by
    dsimp only [u]
    linear_combination -X * hA_eq
  have hAu : (1 - u) ^ 2 * (A - 1) = u * (2 - u) := by linear_combination hA_eq
  have hpoly :
      ((1 - X) ^ 2 - u * (1 - X) - u * (1 - u)) * (u * (2 - u)) =
        (2 - X) * X * (1 - u) ^ 2 := by
    rw [hX_eq]
    ring
  have hX_mul : X * ((2 - X) * (B - 1)) = X * ((1 - X) * (A - 1)) := by
    have hmul := congrArg (· * (u * (2 - u)) * A) hB1
    rw [mul_assoc (B - 1), hpoly, ← hAu] at hmul
    linear_combination hmul - (X * ((2 - X) * (B - 1)) - X * ((1 - X) * (A - 1))) * hA_eq
  have hlin : (2 - X) * B = (2 - X) * A - (A - 1) := by
    have hcancel : (2 - X) * (B - 1) = (1 - X) * (A - 1) := by
      ext m
      have h := congrArg (coeff (m + 1)) hX_mul
      simpa [coeff_succ_X_mul] using h
    linear_combination hcancel
  have hB_sol : B = A - (2 - X)⁻¹ * (A - 1) := by
    have hinv2 : (2 - (X : ℂ⟦X⟧))⁻¹ * (2 - (X : ℂ⟦X⟧)) = 1 :=
      PowerSeries.inv_mul_cancel _ (by
        rw [map_sub, show (2 : ℂ⟦X⟧) = C 2 from rfl, constantCoeff_C, constantCoeff_X, sub_zero]
        norm_num)
    linear_combination -B * hinv2 + (2 - X)⁻¹ * hlin + A * hinv2
  have hA_coeff (m : ℕ) : coeff m A = (((3 * m + 1).choose m : ℕ) : ℂ) / (m + 1 : ℂ) := by
    dsimp only [A]
    rw [coeff_catalanSeries, catalanWeightedSum_one_add_id 1 m, PNat.val_ofNat, one_mul,
      show 2 * 1 + 1 = 3 by decide, ← div_eq_inv_mul]
    push_cast
    rfl
  have h_eq := congrArg (coeff n) hB_sol
  rw [show coeff n B = catalanDropLastOneAddSum n by
      dsimp only [B]; rw [catalanDropLastOneAddSeries_def, coeff_mk],
    map_sub, hA_coeff n, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i ((2 - (X : ℂ⟦X⟧))⁻¹) * coeff j (A - 1)),
    sum_range_succ, Nat.sub_self, map_sub, coeff_one, ite_eq_left rfl,
    show coeff 0 A = 1 by rw [hA_coeff 0]; simp, sub_self, mul_zero, add_zero] at h_eq
  rw [h_eq]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := mem_range.mp hi
  have hni_eq : (n : ℂ) - (i : ℂ) + 1 = ((n - i + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub hin.le, Nat.cast_one]
  have hni : ((n : ℂ) - (i : ℂ) + 1) ≠ 0 := by
    rw [hni_eq]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [inv_two_sub_X_eq, coeff_mk, map_sub, coeff_one,
    ite_eq_right (by omega : n - i ≠ 0), sub_zero, hA_coeff (n - i),
    show 3 * (n - i) + 1 = 3 * n - 3 * i + 1 by omega, Nat.cast_sub hin.le]
  field_simp

end DropLast

end Papers.arxiv_2501_01152
