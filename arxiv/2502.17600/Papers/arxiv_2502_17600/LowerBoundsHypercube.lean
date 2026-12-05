module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.LowerBoundsSmall

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Geometry and `m = n` Lower Bound (`arXiv:2502.17600`, Section 3)

This module completes Section 3 (`seclower`, `main.tex:607-913`) and proves Main Theorem 1
(`thm-main1`, `main.tex:264-274`) of Biniaz et al. (`arXiv:2502.17600`):

- **Theorem `thm:odak-set-lower`** (`theorem_odak_set_lower`, `main.tex:611-720`):
  `f_2(n, n) = Ω(n log n)` via the planar hypercube-set `Q_k`.
- **Theorem `prop:toth-set`** (`theorem_toth_set`, `main.tex:722-913`): for `3 * √n < m ≤ n`,
  `f_2(n, m) = Ω(n log(m / √n))` via shifted, scaled hypercube-sets `S_{g,i}`.
- **Theorem `thm-main1`** (`theorem_main1`, `main.tex:264-274`): tight `Θ` bounds on `f_d(n, m)`
  in every constant dimension `d ≥ 2` across all three regimes `m = O(√n)`, `m = ω(√n)`, and
  `m = n`.
-/

public section

namespace Papers.arxiv_2502_17600

@[simp] theorem firstCoord_two (p : Point 2) : firstCoord (by omega : 0 < 2) p = p 0 := rfl

/-! ### Closed-form exponentially stretched hypercube vectors and geometry -/

theorem sum_apply_zero {ι : Type*} (s : Finset ι) (f : ι → Point 2) :
    (∑ j ∈ s, f j) 0 = ∑ j ∈ s, (f j) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_apply_one {ι : Type*} (s : Finset ι) (f : ι → Point 2) :
    (∑ j ∈ s, f j) 1 = ∑ j ∈ s, (f j) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem geom_sum_eight (k : ℕ) :
    7 * ∑ j ∈ Finset.range k, (8 : ℝ) ^ j = (8 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geom_sum_two_Ico {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (2 : ℝ) ^ j = (2 : ℝ) ^ b - (2 : ℝ) ^ a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle, pow_succ]
      ring

/-- Closed-form planar vector `v(X, x) = (x, (X + 1) * 8^(X - x))` for `1 ≤ x ≤ X`.
Its Euclidean norm is strictly larger than twice the sum of norms of all vectors with strictly
larger `x' ∈ (x, X]`. -/
@[expose] noncomputable def hcVec (X x : ℕ) : Point 2 :=
  pt2 (x : ℝ) ((X + 1 : ℝ) * (8 : ℝ) ^ (X - x))

@[simp] theorem hcVec_zero (X x : ℕ) : hcVec X x 0 = (x : ℝ) := by simp [hcVec]

@[simp] theorem hcVec_one (X x : ℕ) :
    hcVec X x 1 = (X + 1 : ℝ) * (8 : ℝ) ^ (X - x) := by simp [hcVec]

theorem norm_hcVec_ge (X x : ℕ) :
    (X + 1 : ℝ) * (8 : ℝ) ^ (X - x) ≤ ‖hcVec X x‖ := by
  have h0 : (0 : Point 2) = pt2 0 0 := by ext c; fin_cases c <;> simp
  rw [← dist_zero_right, h0]
  have h := dist_pt2_ge_abs_y (x : ℝ) ((X + 1 : ℝ) * (8 : ℝ) ^ (X - x)) 0 0
  have hpos : 0 ≤ (X + 1 : ℝ) * (8 : ℝ) ^ (X - x) := by positivity
  rw [sub_zero, abs_of_nonneg hpos] at h
  exact h

theorem norm_hcVec_le {X x : ℕ} (hx : x ≤ X) :
    ‖hcVec X x‖ ≤ 2 * (X + 1 : ℝ) * (8 : ℝ) ^ (X - x) := by
  have h0 : (0 : Point 2) = pt2 0 0 := by ext c; fin_cases c <;> simp
  rw [← dist_zero_right, h0]
  have h := dist_pt2_le_add (x : ℝ) ((X + 1 : ℝ) * (8 : ℝ) ^ (X - x)) 0 0
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hy0 : 0 ≤ (X + 1 : ℝ) * (8 : ℝ) ^ (X - x) := by positivity
  rw [sub_zero, sub_zero, abs_of_nonneg hx0, abs_of_nonneg hy0] at h
  have hxX : (x : ℝ) ≤ (X + 1 : ℝ) := by exact_mod_cast (by omega : x ≤ X + 1)
  have hpow1 : (1 : ℝ) ≤ (8 : ℝ) ^ (X - x) := one_le_pow₀ (by norm_num)
  dsimp [hcVec]
  nlinarith

theorem two_mul_sum_norm_hcVec_lt {X x : ℕ} (F : Finset ℕ)
    (hF : ∀ x' ∈ F, x < x' ∧ x' ≤ X) :
    2 * ∑ x' ∈ F, ‖hcVec X x'‖ < ‖hcVec X x‖ := by
  have hsub : F ⊆ Finset.Ioc x X := fun x' hx' ↦ Finset.mem_Ioc.mpr (hF x' hx')
  have hsum1 : ∑ x' ∈ F, ‖hcVec X x'‖ ≤
      ∑ x' ∈ Finset.Ioc x X, (2 * (X + 1 : ℝ) * (8 : ℝ) ^ (X - x')) := by
    calc ∑ x' ∈ F, ‖hcVec X x'‖
        ≤ ∑ x' ∈ F, (2 * (X + 1 : ℝ) * (8 : ℝ) ^ (X - x')) :=
          Finset.sum_le_sum fun x' hx' ↦ norm_hcVec_le (hF x' hx').2
      _ ≤ ∑ x' ∈ Finset.Ioc x X, (2 * (X + 1 : ℝ) * (8 : ℝ) ^ (X - x')) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hbij : ∑ x' ∈ Finset.Ioc x X, (8 : ℝ) ^ (X - x') =
      ∑ j ∈ Finset.range (X - x), (8 : ℝ) ^ j := by
    refine Finset.sum_bij (fun x' _ ↦ X - x') ?_ ?_ ?_ ?_
    · intro x' hx'; rw [Finset.mem_Ioc] at hx'; rw [Finset.mem_range]; omega
    · intro a ha b hb heq; rw [Finset.mem_Ioc] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨X - j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hsum2 : ∑ x' ∈ Finset.Ioc x X, (2 * (X + 1 : ℝ) * (8 : ℝ) ^ (X - x')) =
      2 * (X + 1 : ℝ) * ∑ j ∈ Finset.range (X - x), (8 : ℝ) ^ j := by
    rw [← Finset.mul_sum, hbij]
  have hgeom := geom_sum_eight (X - x)
  have hnorm_x := norm_hcVec_ge X x
  have hX1 : (0 : ℝ) < (X + 1 : ℝ) := by positivity
  have hle3 : 7 * ∑ x' ∈ F, ‖hcVec X x'‖ ≤ 2 * (X + 1 : ℝ) * ((8 : ℝ) ^ (X - x) - 1) := by
    have h1 : 7 * ∑ x' ∈ F, ‖hcVec X x'‖ ≤
        2 * (X + 1 : ℝ) * (7 * ∑ j ∈ Finset.range (X - x), (8 : ℝ) ^ j) := by
      have : ∑ x' ∈ F, ‖hcVec X x'‖ ≤ 2 * (X + 1 : ℝ) * ∑ j ∈ Finset.range (X - x), (8 : ℝ) ^ j :=
        hsum2 ▸ hsum1
      linarith
    rwa [hgeom] at h1
  have hpow : (1 : ℝ) ≤ (8 : ℝ) ^ (X - x) := one_le_pow₀ (by norm_num)
  nlinarith

/-- Hypercube point indexed by `β : Fin k → Bool` for vectors `v : Fin k → Point 2`. -/
@[expose] noncomputable def hcSum {k : ℕ} (v : Fin k → Point 2) (β : Fin k → Bool) : Point 2 :=
  ∑ j : Fin k, if β j then v j else 0

theorem hcSum_zero {k : ℕ} (v : Fin k → Point 2) (β : Fin k → Bool) :
    (hcSum v β) 0 = ∑ j : Fin k, if β j then (v j) 0 else 0 := by
  unfold hcSum
  rw [sum_apply_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases β j <;> simp

theorem hcSum_one {k : ℕ} (v : Fin k → Point 2) (β : Fin k → Bool) :
    (hcSum v β) 1 = ∑ j : Fin k, if β j then (v j) 1 else 0 := by
  unfold hcSum
  rw [sum_apply_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases β j <;> simp

theorem hcSum_sub_eq {k : ℕ} (v : Fin k → Point 2) (β γ : Fin k → Bool) :
    hcSum v β - hcSum v γ =
      ∑ j : Fin k, (((if β j then (1 : ℝ) else 0) - (if γ j then 1 else 0)) • v j) := by
  unfold hcSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases β j <;> cases γ j <;> simp

theorem hc_binary_x_diff_ge {k c : ℕ} (_hc : 0 < c) {β γ : Fin k → Bool}
    {ℓ : Fin k} (hdiff : β ℓ ≠ γ ℓ) (hmin : ∀ j : Fin k, j < ℓ → β j = γ j) :
    ((c * 2 ^ ℓ.val : ℕ) : ℝ) ≤
      |(∑ j : Fin k, if β j then ((c * 2 ^ j.val : ℕ) : ℝ) else 0) -
       (∑ j : Fin k, if γ j then ((c * 2 ^ j.val : ℕ) : ℝ) else 0)| := by
  classical
  let D : Finset (Fin k) := Finset.univ.filter fun j ↦ β j ≠ γ j
  have hDne : D.Nonempty := ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩⟩
  let ℓ' : Fin k := D.max' hDne
  have hℓ'_mem : ℓ' ∈ D := Finset.max'_mem D hDne
  have hℓ'_diff : β ℓ' ≠ γ ℓ' := (Finset.mem_filter.mp hℓ'_mem).2
  have hℓ_le : ℓ ≤ ℓ' := Finset.le_max' D ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩)
  let δ : Fin k → ℝ := fun j ↦ (if β j then (1 : ℝ) else 0) - (if γ j then 1 else 0)
  have hδ_abs : ∀ j : Fin k, |δ j| ≤ 1 := fun j ↦ by
    dsimp [δ]; cases β j <;> cases γ j <;> norm_num
  have hδ_eq_zero : ∀ j : Fin k, β j = γ j → δ j = 0 := fun j h ↦ by
    dsimp [δ]; rw [h, sub_self]
  have hδ_ℓ'_abs : |δ ℓ'| = 1 := by
    dsimp [δ]
    cases h1 : β ℓ' <;> cases h2 : γ ℓ' <;> simp_all
  have hrew : (∑ j : Fin k, if β j then ((c * 2 ^ j.val : ℕ) : ℝ) else 0) -
      (∑ j : Fin k, if γ j then ((c * 2 ^ j.val : ℕ) : ℝ) else 0) =
      (c : ℝ) * ∑ j : Fin k, δ j * (2 : ℝ) ^ j.val := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [δ]; cases β j <;> cases γ j <;> simp
  rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ')]
  have hrest_le : |∑ j ∈ Finset.univ.erase ℓ', δ j * (2 : ℝ) ^ j.val| ≤
      (2 : ℝ) ^ ℓ'.val - (2 : ℝ) ^ ℓ.val := by
    calc |∑ j ∈ Finset.univ.erase ℓ', δ j * (2 : ℝ) ^ j.val|
        ≤ ∑ j ∈ Finset.univ.erase ℓ', |δ j * (2 : ℝ) ^ j.val| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ (Finset.univ.erase ℓ').filter (fun j ↦ ℓ ≤ j ∧ j < ℓ'),
            |δ j * (2 : ℝ) ^ j.val| := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
          rw [Finset.mem_filter] at hnot
          have hne_top : j ≠ ℓ' := (Finset.mem_erase.mp hj).1
          have hEq : β j = γ j := by
            by_contra hne
            have hle1 : ℓ ≤ j := by
              by_contra hlt; exact hne (hmin j (lt_of_not_ge hlt))
            have hle2 : j ≤ ℓ' :=
              Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            exact hnot ⟨hj, hle1, lt_of_le_of_ne hle2 hne_top⟩
          simp [hδ_eq_zero j hEq]
      _ ≤ ∑ j ∈ (Finset.univ.erase ℓ').filter (fun j ↦ ℓ ≤ j ∧ j < ℓ'), (2 : ℝ) ^ j.val := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j.val)]
          nlinarith [hδ_abs j, show (0 : ℝ) ≤ (2 : ℝ) ^ j.val by positivity]
      _ ≤ ∑ m ∈ Finset.Ico ℓ.val ℓ'.val, (2 : ℝ) ^ m := by
          have hinj : Set.InjOn (fun j : Fin k ↦ j.val)
              ((Finset.univ.erase ℓ').filter (fun j ↦ ℓ ≤ j ∧ j < ℓ')) :=
            fun a _ b _ h ↦ Fin.ext h
          have hsub : (((Finset.univ.erase ℓ').filter (fun j ↦ ℓ ≤ j ∧ j < ℓ')).image
              Fin.val) ⊆ Finset.Ico ℓ.val ℓ'.val := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            rw [Finset.mem_filter] at hj
            exact Finset.mem_Ico.mpr ⟨hj.2.1, hj.2.2⟩
          calc _ = ∑ m ∈ ((Finset.univ.erase ℓ').filter (fun j ↦ ℓ ≤ j ∧ j < ℓ')).image Fin.val,
                    (2 : ℝ) ^ m := (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
            _ ≤ ∑ m ∈ Finset.Ico ℓ.val ℓ'.val, (2 : ℝ) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (2 : ℝ) ^ ℓ'.val - (2 : ℝ) ^ ℓ.val := geom_sum_two_Ico hℓ_le
  have hmain : |δ ℓ' * (2 : ℝ) ^ ℓ'.val| = (2 : ℝ) ^ ℓ'.val := by
    rw [abs_mul, hδ_ℓ'_abs, one_mul, abs_of_nonneg (by positivity)]
  have htri := abs_sub_abs_le_abs_add (δ ℓ' * (2 : ℝ) ^ ℓ'.val)
    (∑ j ∈ Finset.univ.erase ℓ', δ j * (2 : ℝ) ^ j.val)
  linarith

theorem hc_binary_dist_gt_half {k c X : ℕ} (hc : 0 < c)
    (hX : ∀ j : Fin k, c * 2 ^ j.val ≤ X) {β γ : Fin k → Bool}
    {ℓ : Fin k} (hdiff : β ℓ ≠ γ ℓ) (hmin : ∀ j : Fin k, j < ℓ → β j = γ j) :
    (1 / 2 : ℝ) * ‖hcVec X (c * 2 ^ ℓ.val)‖ <
      dist (hcSum (fun j : Fin k ↦ hcVec X (c * 2 ^ j.val)) β)
        (hcSum (fun j : Fin k ↦ hcVec X (c * 2 ^ j.val)) γ) := by
  classical
  let v : Fin k → Point 2 := fun j ↦ hcVec X (c * 2 ^ j.val)
  let δ : Fin k → ℝ := fun j ↦ (if β j then (1 : ℝ) else 0) - (if γ j then 1 else 0)
  have hδ_abs : ∀ j : Fin k, |δ j| ≤ 1 := fun j ↦ by
    dsimp [δ]; cases β j <;> cases γ j <;> norm_num
  have hδ_ℓ_abs : |δ ℓ| = 1 := by
    dsimp [δ]; cases h1 : β ℓ <;> cases h2 : γ ℓ <;> simp_all
  rw [dist_eq_norm, hcSum_sub_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
  have hlead : ‖δ ℓ • v ℓ‖ = ‖v ℓ‖ := by rw [norm_smul, Real.norm_eq_abs, hδ_ℓ_abs, one_mul]
  have htail_le : ‖∑ j ∈ Finset.univ.erase ℓ, δ j • v j‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ℓ < j), ‖v j‖ := by
    calc ‖∑ j ∈ Finset.univ.erase ℓ, δ j • v j‖
        ≤ ∑ j ∈ Finset.univ.erase ℓ, ‖δ j • v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ℓ < j), ‖δ j • v j‖ := by
          symm
          refine Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
            ⟨ne_of_gt (Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩) fun j hj hnot ↦ ?_
          rw [Finset.mem_erase] at hj
          rw [Finset.mem_filter] at hnot
          have hlt : j < ℓ := lt_of_le_of_ne (not_lt.mp (fun h ↦ hnot ⟨Finset.mem_univ _, h⟩)) hj.1
          have hEq : β j = γ j := hmin j hlt
          have h0 : δ j = 0 := by dsimp [δ]; rw [hEq, sub_self]
          simp [h0]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ℓ < j), ‖v j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [hδ_abs j, norm_nonneg (v j)]
  let F : Finset ℕ := (Finset.univ.filter (fun j : Fin k ↦ ℓ < j)).image fun j ↦ c * 2 ^ j.val
  have htail_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ℓ < j), ‖v j‖ =
      ∑ x' ∈ F, ‖hcVec X x'‖ := by
    symm
    refine Finset.sum_image fun a _ b _ heq ↦ ?_
    have hpow : 2 ^ a.val = 2 ^ b.val := Nat.mul_left_cancel hc heq
    exact Fin.ext (Nat.pow_right_injective (by norm_num) hpow)
  have hF_prop : ∀ x' ∈ F, c * 2 ^ ℓ.val < x' ∧ x' ≤ X := by
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    exact ⟨Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) hj.2) hc, hX j⟩
  have hlt_sum := two_mul_sum_norm_hcVec_lt (x := c * 2 ^ ℓ.val) F hF_prop
  have hrev := norm_sub_norm_le (δ ℓ • v ℓ + ∑ j ∈ Finset.univ.erase ℓ, δ j • v j)
    (∑ j ∈ Finset.univ.erase ℓ, δ j • v j)
  rw [add_sub_cancel_right, hlead] at hrev
  have hrev2 : ‖v ℓ‖ - ‖∑ j ∈ Finset.univ.erase ℓ, δ j • v j‖ ≤
      ‖δ ℓ • v ℓ + ∑ j ∈ Finset.univ.erase ℓ, δ j • v j‖ := by
    have := norm_add_le (δ ℓ • v ℓ + ∑ j ∈ Finset.univ.erase ℓ, δ j • v j)
      (-(∑ j ∈ Finset.univ.erase ℓ, δ j • v j))
    rw [add_neg_cancel_right, norm_neg, hlead] at this
    linarith
  dsimp [v] at hrev2 htail_le htail_eq
  linarith

theorem exists_min_diff {k : ℕ} {β γ : Fin k → Bool} (hne : β ≠ γ) :
    ∃ ℓ : Fin k, β ℓ ≠ γ ℓ ∧ ∀ j : Fin k, j < ℓ → β j = γ j := by
  classical
  have hne' : (Finset.univ.filter fun j : Fin k ↦ β j ≠ γ j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne; ext j
    by_contra hd
    have : j ∈ (Finset.univ.filter fun j : Fin k ↦ β j ≠ γ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
    rw [h] at this; simp at this
  let ℓ := (Finset.univ.filter fun j : Fin k ↦ β j ≠ γ j).min' hne'
  refine ⟨ℓ, (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2, fun j hj ↦ ?_⟩
  by_contra hd
  have hle : ℓ ≤ j := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  exact not_lt_of_ge hle hj

theorem card_bool_fun_at_false {k : ℕ} (hk : 1 ≤ k) (t : Fin k) :
    (Finset.univ.filter fun β : Fin k → Bool ↦ β t = false).card = 2 ^ (k - 1) := by
  classical
  let A := Finset.univ.filter fun β : Fin k → Bool ↦ β t = false
  let B := Finset.univ.filter fun β : Fin k → Bool ↦ β t = true
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro β h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    rw [ha] at hb; simp at hb
  have hunion : A ∪ B = Finset.univ := by
    ext β
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases β t <;> simp
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun β _ ↦ Function.update β t true) ?_ ?_ ?_
    · intro β _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro β₁ h₁ β₂ h₂ heq
      ext j
      by_cases hj : j = t
      · subst hj
        exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      · have := congrFun heq j
        simpa [Function.update_of_ne hj] using this
    · intro γ hγ
      refine ⟨Function.update γ t false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext j
      by_cases hj : j = t
      · subst hj; simpa using (Finset.mem_filter.mp hγ).2.symm
      · simp [Function.update_of_ne hj]
  have htot : A.card + B.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  change A.card = 2 ^ (k - 1)
  omega

theorem odd_mul_pow_two_inj {g₁ g₂ t₁ t₂ : ℕ} (hg1 : 1 ≤ g₁) (hg2 : 1 ≤ g₂)
    (heq : (2 * g₁ - 1) * 2 ^ t₁ = (2 * g₂ - 1) * 2 ^ t₂) :
    g₁ = g₂ ∧ t₁ = t₂ := by
  have haux : ∀ a b r s : ℕ, 1 ≤ a → 1 ≤ b → r ≤ s →
      (2 * a - 1) * 2 ^ r = (2 * b - 1) * 2 ^ s → a = b ∧ r = s := by
    intro a b r s ha hb hrs h
    have hsplit : 2 ^ s = 2 ^ (s - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hrs]
    rw [hsplit, ← Nat.mul_assoc] at h
    have hcancel : 2 * a - 1 = (2 * b - 1) * 2 ^ (s - r) :=
      Nat.mul_right_cancel (by positivity : 0 < 2 ^ r) h
    by_cases hsr : s = r
    · subst hsr; simp at hcancel; exact ⟨by omega, rfl⟩
    · exfalso
      have hpos : 1 ≤ s - r := by omega
      have h2 : 2 ^ (s - r) = 2 * 2 ^ (s - r - 1) := by
        conv_lhs => rw [show s - r = (s - r - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      have hmul : (2 * b - 1) * (2 * 2 ^ (s - r - 1)) = 2 * ((2 * b - 1) * 2 ^ (s - r - 1)) := by
        ring
      rw [h2, hmul] at hcancel
      omega
  rcases le_total t₁ t₂ with hle | hle
  · exact haux g₁ g₂ t₁ t₂ hg1 hg2 hle heq
  · have ⟨h1, h2⟩ := haux g₂ g₁ t₂ t₁ hg2 hg1 hle heq.symm
    exact ⟨h1.symm, h2.symm⟩

/-! ### Theorem `thm:odak-set-lower`: `f_2(n, n) = Ω(n log n)` (`main.tex:611-720`) -/

/-- **Theorem `thm:odak-set-lower`** (`main.tex:611-720`):
For all `n ≥ 4`, `f_2(n, n) ≥ (1 / (8 * log 2)) * n * log n` (hence `f_2(n, n) = Ω(n log n)`). -/
theorem theorem_odak_set_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
      c * (n : ℝ) * Real.log n ≤ (maxClosestPairs 2 (by omega) n n : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (8 * Real.log 2), by positivity, fun n hn4 ↦ ?_⟩
  set k : ℕ := Nat.log 2 n
  have hk2 : 2 ≤ k := by
    have : 2 ^ 2 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let X : ℕ := 2 ^ k
  let v : Fin k → Point 2 := fun j ↦ hcVec X (2 ^ j.val)
  have hvX : ∀ j : Fin k, 1 * 2 ^ j.val ≤ X := fun j ↦ by
    simp only [one_mul, X]; exact Nat.pow_le_pow_right (by norm_num) (le_of_lt j.isLt)
  -- Hypercube vertices `Q = { hcSum v β | β : Fin k → Bool }` have integer x-coords `0..2^k - 1`.
  let xNat (β : Fin k → Bool) : ℕ := ∑ j : Fin k, if β j then 2 ^ j.val else 0
  have hx_eq : ∀ β : Fin k → Bool, (hcSum v β) 0 = (xNat β : ℝ) := by
    intro β
    rw [hcSum_zero]
    simp only [xNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases β j <;> simp [v, hcVec]
  have hxNat_lt : ∀ β : Fin k → Bool, xNat β < 2 ^ k := by
    intro β
    have hle : xNat β ≤ ∑ j : Fin k, 2 ^ j.val :=
      Finset.sum_le_sum fun j _ ↦ by cases β j <;> simp
    have hsum : ∑ j : Fin k, 2 ^ j.val = 2 ^ k - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j) k]
      have hR : (∑ j ∈ Finset.range k, (2 : ℝ) ^ j) = (2 : ℝ) ^ k - 1 := by
        simpa using geom_sum_two_Ico (Nat.zero_le k)
      have h1 : (∑ j ∈ Finset.range k, 2 ^ j) + 1 = 2 ^ k := by
        have hR' : ((∑ j ∈ Finset.range k, 2 ^ j : ℕ) : ℝ) + 1 = ((2 ^ k : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR'
      omega
    have hpos : 0 < 2 ^ k := by positivity
    omega
  have hxNat_inj : Function.Injective xNat := by
    intro β γ heq
    by_contra hne
    obtain ⟨ℓ, hdiff, hmin⟩ := exists_min_diff hne
    have hge := hc_binary_x_diff_ge (c := 1) (by omega) hdiff hmin
    have hsub : (∑ j : Fin k, if β j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) -
        (∑ j : Fin k, if γ j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) = 0 := by
      have h1 : (∑ j : Fin k, if β j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) = (xNat β : ℝ) := by
        simp only [one_mul, xNat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by cases β j <;> simp
      have h2 : (∑ j : Fin k, if γ j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) = (xNat γ : ℝ) := by
        simp only [one_mul, xNat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by cases γ j <;> simp
      rw [h1, h2, heq, sub_self]
    rw [hsub, abs_zero] at hge
    have hpos : (0 : ℝ) < ((1 * 2 ^ ℓ.val : ℕ) : ℝ) := by positivity
    linarith
  -- Diameter bound `Δ` for `Q_k`, and far-away padding points at `x = 2^k, ..., n - 1`.
  let Δ : ℝ := 1 + (2 * (X : ℝ) + 2) * (8 : ℝ) ^ X
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hQ_y_bound : ∀ β : Fin k → Bool, 0 ≤ (hcSum v β) 1 ∧ (hcSum v β) 1 < Δ := by
    intro β
    rw [hcSum_one]
    constructor
    · exact Finset.sum_nonneg fun j _ ↦ by
        cases β j
        · simp
        · simp only [↓reduceIte, v, hcVec, pt2_one]; positivity
    · have hle : ∑ j : Fin k, (if β j then (v j) 1 else 0) ≤
          ∑ j : Fin k, (X + 1 : ℝ) * (8 : ℝ) ^ (X - 2 ^ j.val) :=
        Finset.sum_le_sum fun j _ ↦ by
          cases β j
          · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
          · simp only [↓reduceIte, v, hcVec, pt2_one, le_refl]
      have hsub_inj : Set.InjOn (fun j : Fin k ↦ X - 2 ^ j.val) Set.univ := by
        intro a _ b _ heq
        have ha : 2 ^ a.val ≤ X := by simpa using hvX a
        have hb : 2 ^ b.val ≤ X := by simpa using hvX b
        have hpow_eq : 2 ^ a.val = 2 ^ b.val := by dsimp only at heq; omega
        exact Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_eq)
      have hsub_range : (Finset.univ.image fun j : Fin k ↦ X - 2 ^ j.val) ⊆ Finset.range X := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
        have hpos : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by norm_num)
        have hle' : 2 ^ j.val ≤ X := by simpa using hvX j
        rw [Finset.mem_range]; omega
      have hsum_le : ∑ j : Fin k, (8 : ℝ) ^ (X - 2 ^ j.val) ≤ (8 : ℝ) ^ X := by
        calc ∑ j : Fin k, (8 : ℝ) ^ (X - 2 ^ j.val)
            = ∑ m ∈ Finset.univ.image (fun j : Fin k ↦ X - 2 ^ j.val), (8 : ℝ) ^ m :=
              (Finset.sum_image (fun a _ b _ h ↦ hsub_inj (Set.mem_univ a) (Set.mem_univ b) h)).symm
          _ ≤ ∑ m ∈ Finset.range X, (8 : ℝ) ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
          _ = ((8 : ℝ) ^ X - 1) / 7 := by linarith [geom_sum_eight X]
          _ ≤ (8 : ℝ) ^ X := by linarith [show (0 : ℝ) ≤ (8 : ℝ) ^ X by positivity]
      rw [← Finset.mul_sum] at hle
      have hX1 : (0 : ℝ) ≤ (X + 1 : ℝ) := by positivity
      have hpow : (0 : ℝ) ≤ (8 : ℝ) ^ X := by positivity
      dsimp [Δ]; nlinarith
  let padPt (t : ℕ) : Point 2 := pt2 ((2 ^ k + t : ℕ) : ℝ) (((t + 2 : ℕ) : ℝ) * (2 * Δ))
  let Q : Finset (Point 2) := Finset.univ.image (hcSum v)
  let Ppad : Finset (Point 2) := (Finset.range (n - 2 ^ k)).image padPt
  let S : Finset (Point 2) := Q ∪ Ppad
  -- Distinct first coordinates, exact cardinality `n`, and balanced slab partition `a r = r - 1/2`.
  have hS_dfc : DistinctFirstCoord (by omega : 0 < 2) S := by
    intro p hp q hq hpq heq
    rcases Finset.mem_union.mp hp with hpQ | hpP <;> rcases Finset.mem_union.mp hq with hqQ | hqP
    · rcases Finset.mem_image.mp hpQ with ⟨β, _, rfl⟩
      rcases Finset.mem_image.mp hqQ with ⟨γ, _, rfl⟩
      simp only [firstCoord_two, hx_eq] at heq
      have hN : xNat β = xNat γ := by exact_mod_cast heq
      exact hpq (congrArg (hcSum v) (hxNat_inj hN))
    · rcases Finset.mem_image.mp hpQ with ⟨β, _, rfl⟩
      rcases Finset.mem_image.mp hqP with ⟨t, _, rfl⟩
      simp only [firstCoord_two, hx_eq, padPt, pt2_zero] at heq
      have hN : xNat β = 2 ^ k + t := by exact_mod_cast heq
      have := hxNat_lt β; omega
    · rcases Finset.mem_image.mp hpP with ⟨t, _, rfl⟩
      rcases Finset.mem_image.mp hqQ with ⟨β, _, rfl⟩
      simp only [firstCoord_two, hx_eq, padPt, pt2_zero] at heq
      have hN : 2 ^ k + t = xNat β := by exact_mod_cast heq
      have := hxNat_lt β; omega
    · rcases Finset.mem_image.mp hpP with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hqP with ⟨t₂, _, rfl⟩
      simp only [firstCoord_two, padPt, pt2_zero] at heq
      have hN : 2 ^ k + t₁ = 2 ^ k + t₂ := by exact_mod_cast heq
      exact hpq (congrArg padPt (by omega))
  have hQ_card : Q.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ (fun β γ h ↦ hxNat_inj (by
      have h0 := congrArg (fun p : Point 2 ↦ p 0) h
      rw [hx_eq, hx_eq] at h0; exact_mod_cast h0)), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hPpad_card : Ppad.card = n - 2 ^ k := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by
      have h0 := (pt2_inj h).1
      have hN : 2 ^ k + t₁ = 2 ^ k + t₂ := by exact_mod_cast h0
      omega), Finset.card_range]
  have hQP_disj : Disjoint Q Ppad := by
    rw [Finset.disjoint_left]
    intro p hpQ hpP
    rcases Finset.mem_image.mp hpQ with ⟨β, _, rfl⟩
    rcases Finset.mem_image.mp hpP with ⟨t, _, heq⟩
    have h0 := congrArg (fun z : Point 2 ↦ z 0) heq
    simp only [hx_eq, padPt, pt2_zero] at h0
    have hN : 2 ^ k + t = xNat β := by exact_mod_cast h0
    have := hxNat_lt β; omega
  have hS_card : S.card = n := by
    rw [Finset.card_union_of_disjoint hQP_disj, hQ_card, hPpad_card]; omega
  -- `xNat` surjects onto `{0, ..., 2^k - 1}`, so `S` has exact integer first coordinates `0..n-1`.
  have hxNat_surj : ∀ m < 2 ^ k, ∃ β : Fin k → Bool, xNat β = m := by
    have hImg : Finset.univ.image xNat = Finset.range (2 ^ k) := by
      apply Finset.eq_of_subset_of_card_le
      · intro m hm; rcases Finset.mem_image.mp hm with ⟨β, _, rfl⟩
        exact Finset.mem_range.mpr (hxNat_lt β)
      · rw [Finset.card_image_of_injective _ hxNat_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Finset.card_range]
    intro m hm
    have : m ∈ Finset.univ.image xNat := hImg.symm ▸ Finset.mem_range.mpr hm
    rcases Finset.mem_image.mp this with ⟨β, _, hβ⟩
    exact ⟨β, hβ⟩
  let a : Fin (n + 1) → ℝ := fun r ↦ (r.val : ℝ) - 1 / 2
  have ha_strict : StrictMono a := fun i j hij ↦ by
    dsimp [a]; have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; linarith
  have ha_part : IsSlabPartition (by omega : 0 < 2) S n a := by
    refine ⟨ha_strict, fun u ↦ ?_⟩
    rw [hS_card, blockSize_eq_div_of_dvd (by omega) dvd_rfl, Nat.div_self (by omega)]
    have hex : ∃ z ∈ S, z 0 = (u.val : ℝ) := by
      by_cases hu : u.val < 2 ^ k
      · obtain ⟨β, hβ⟩ := hxNat_surj u.val hu
        exact ⟨hcSum v β, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          by rw [hx_eq, hβ]⟩
      · refine ⟨padPt (u.val - 2 ^ k), Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))), ?_⟩
        simp only [padPt, pt2_zero]
        exact_mod_cast (by omega : 2 ^ k + (u.val - 2 ^ k) = u.val)
    obtain ⟨z, hzS, hz0⟩ := hex
    have heq_sing : slabPointsOpen (by omega : 0 < 2) S (a u.castSucc) (a u.succ) = {z} := by
      ext w
      rw [mem_slabPointsOpen, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, h1, h2⟩
        -- Every `w ∈ S` has integer first coordinate, so `u - 1/2 < w 0 < u + 1/2` forces `w 0 =
        -- u`.
        have hw_int : ∃ m : ℕ, w 0 = (m : ℝ) := by
          rcases Finset.mem_union.mp hwS with hwQ | hwP
          · rcases Finset.mem_image.mp hwQ with ⟨β, _, rfl⟩; exact ⟨xNat β, hx_eq β⟩
          · rcases Finset.mem_image.mp hwP with ⟨t, _, rfl⟩; exact ⟨2 ^ k + t, by simp [padPt]⟩
        rcases hw_int with ⟨m, hm⟩
        simp only [a, Fin.val_castSucc, Fin.val_succ, firstCoord_two, hm] at h1 h2
        have h1N : u.val ≤ m := by
          by_contra hlt; have : (m : ℝ) + 1 ≤ (u.val : ℝ) := by
            exact_mod_cast (by omega : m + 1 ≤ u.val)
          linarith
        have h2N : m ≤ u.val := by
          by_contra hlt; have : (u.val : ℝ) + 1 ≤ (m : ℝ) := by
            exact_mod_cast (by omega : u.val + 1 ≤ m)
          push_cast at h2; linarith
        have hw0 : firstCoord (by omega : 0 < 2) w = firstCoord (by omega : 0 < 2) z := by
          simp only [firstCoord_two, hm, hz0]; exact_mod_cast (by omega : m = u.val)
        by_contra hne
        exact hS_dfc w hwS z hzS hne hw0
      · rintro rfl
        refine ⟨hzS, ?_, ?_⟩ <;>
          · simp only [a, Fin.val_castSucc, Fin.val_succ, firstCoord_two, hz0]; push_cast; linarith
    rw [heq_sing, Finset.card_singleton]
  -- Index hypercube edges by `(t : Fin k, β : Fin k → Bool)` with `β t = false`.
  let EIdx : Finset (Fin k × (Fin k → Bool)) :=
    Finset.univ.filter fun tb ↦ tb.2 tb.1 = false
  have hEIdx_card : EIdx.card = k * 2 ^ (k - 1) := by
    have hEq : EIdx = Finset.univ.biUnion fun t : Fin k ↦
        (Finset.univ.filter fun β : Fin k → Bool ↦ β t = false).image fun β ↦ (t, β) := by
      ext ⟨t, β⟩
      simp [EIdx]
    rw [hEq, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      simp_rw [card_bool_fun_at_false (by omega : 1 ≤ k)]
      simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  let edgePair (tb : Fin k × (Fin k → Bool)) : Sym2 (Point 2) :=
    s(hcSum v tb.2, hcSum v (Function.update tb.2 tb.1 true))
  let W : Finset (Sym2 (Point 2)) := EIdx.image edgePair
  have hW_card : W.card = k * 2 ^ (k - 1) := by
    rw [Finset.card_image_of_injOn, hEIdx_card]
    intro ⟨t₁, β₁⟩ h₁ ⟨t₂, β₂⟩ h₂ heq
    have hf1 : β₁ t₁ = false := (Finset.mem_filter.mp h₁).2
    have hf2 : β₂ t₂ = false := (Finset.mem_filter.mp h₂).2
    have hdiff_pt : ∀ (t : Fin k) (β : Fin k → Bool), β t = false →
        hcSum v (Function.update β t true) - hcSum v β = v t := by
      intro t β hft
      rw [hcSum_sub_eq, Finset.sum_eq_single t]
      · simp [hft]
      · intro j _ hjt; simp [Function.update_of_ne hjt]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hxlt1 : (hcSum v β₁) 0 < (hcSum v (Function.update β₁ t₁ true)) 0 := by
      have hd := congrArg (fun p : Point 2 ↦ p 0) (hdiff_pt t₁ β₁ hf1)
      rw [PiLp.sub_apply, show (v t₁) 0 = ((2 ^ t₁.val : ℕ) : ℝ) by simp [v, hcVec]] at hd
      have hpos : (0 : ℝ) < (2 ^ t₁.val : ℕ) := by positivity
      linarith
    have hxlt2 : (hcSum v β₂) 0 < (hcSum v (Function.update β₂ t₂ true)) 0 := by
      have hd := congrArg (fun p : Point 2 ↦ p 0) (hdiff_pt t₂ β₂ hf2)
      rw [PiLp.sub_apply, show (v t₂) 0 = ((2 ^ t₂.val : ℕ) : ℝ) by simp [v, hcVec]] at hd
      have hpos : (0 : ℝ) < (2 ^ t₂.val : ℕ) := by positivity
      linarith
    dsimp [edgePair] at heq
    rw [Sym2.eq_iff] at heq
    have hβ_eq : β₁ = β₂ ∧ Function.update β₁ t₁ true = Function.update β₂ t₂ true := by
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : β₁ = β₂ := hxNat_inj (by
          have h0 := congrArg (fun p : Point 2 ↦ p 0) ha
          rw [hx_eq, hx_eq] at h0; exact_mod_cast h0)
        have h2 : Function.update β₁ t₁ true = Function.update β₂ t₂ true := hxNat_inj (by
          have h0 := congrArg (fun p : Point 2 ↦ p 0) hb
          rw [hx_eq, hx_eq] at h0; exact_mod_cast h0)
        exact ⟨h1, h2⟩
      · exfalso
        have h0a := congrArg (fun p : Point 2 ↦ p 0) ha
        have h0b := congrArg (fun p : Point 2 ↦ p 0) hb
        linarith
    rcases hβ_eq with ⟨rfl, hupd⟩
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      have hval := congrFun hupd t₁
      simp [Function.update_self, Function.update_of_ne hne, hf1] at hval
    exact Prod.ext ht_eq rfl
  -- Every edge `edgePair (t, β)` is the strictly unique closest pair in `⟦a (xNat β), a (xNat γ +
  -- 1)⟧`.
  have hW_spec : ∀ e ∈ W, ∃ (i j : Fin (n + 1)), i < j ∧
      ∃ p ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
      ∃ q ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
        p ≠ q ∧ e = s(p, q) ∧
        ∀ u ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
        ∀ w ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
          u ≠ w → s(u, w) ≠ s(p, q) → dist p q < dist u w := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨t, β⟩, htb, rfl⟩
    have hβt : β t = false := (Finset.mem_filter.mp htb).2
    let γ : Fin k → Bool := Function.update β t true
    let r : Point 2 := hcSum v β
    let s : Point 2 := hcSum v γ
    have hrs_diff : s - r = v t := by
      dsimp [r, s, γ]
      rw [hcSum_sub_eq, Finset.sum_eq_single t]
      · simp [hβt]
      · intro j _ hjt; simp [Function.update_of_ne hjt]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hrs_dist : dist r s = ‖v t‖ := by
      rw [dist_comm, dist_eq_norm, hrs_diff]
    have hrs_x : xNat γ = xNat β + 2 ^ t.val := by
      have h0 := congrArg (fun p : Point 2 ↦ p 0) hrs_diff
      rw [PiLp.sub_apply, show (v t) 0 = ((2 ^ t.val : ℕ) : ℝ) by simp [v, hcVec]] at h0
      simp only [r, s, hx_eq] at h0
      have hR : (xNat γ : ℝ) = (xNat β : ℝ) + ((2 ^ t.val : ℕ) : ℝ) := by linarith
      exact_mod_cast hR
    have hxr_lt : xNat β < 2 ^ k := hxNat_lt β
    have hxs_lt : xNat γ < 2 ^ k := hxNat_lt γ
    let i : Fin (n + 1) := ⟨xNat β, by omega⟩
    let j : Fin (n + 1) := ⟨xNat γ + 1, by omega⟩
    have hij : i < j := by
      rw [Fin.lt_def]; dsimp [i, j]
      have : 0 < 2 ^ t.val := by positivity
      omega
    have hr_slab : r ∈ slabPoints (by omega : 0 < 2) S (a i) (a j) := by
      rw [mem_slabPoints]
      refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_, ?_⟩
      · simp only [a, i, firstCoord_two, r, hx_eq]; linarith
      · simp only [a, j, firstCoord_two, r, hx_eq]
        have : (xNat β : ℝ) ≤ (xNat γ : ℝ) := by
          exact_mod_cast (hrs_x ▸ Nat.le_add_right (xNat β) (2 ^ t.val))
        push_cast; linarith
    have hs_slab : s ∈ slabPoints (by omega : 0 < 2) S (a i) (a j) := by
      rw [mem_slabPoints]
      refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_, ?_⟩
      · simp only [a, i, firstCoord_two, s, hx_eq]
        have : (xNat β : ℝ) ≤ (xNat γ : ℝ) := by
          exact_mod_cast (hrs_x ▸ Nat.le_add_right (xNat β) (2 ^ t.val))
        linarith
      · simp only [a, j, firstCoord_two, s, hx_eq]; push_cast; linarith
    have hrs_ne : r ≠ s := by
      intro h; have h0 := congrArg (fun p : Point 2 ↦ p 0) h
      rw [hx_eq, hx_eq] at h0
      have hN : xNat β = xNat γ := by exact_mod_cast h0
      have : 0 < 2 ^ t.val := by positivity
      omega
    refine ⟨i, j, hij, r, hr_slab, s, hs_slab, hrs_ne, rfl, ?_⟩
    intro u hu w hw huw hne_sym
    rcases (mem_slabPoints (by omega)).mp hu with ⟨huS, hu1, hu2⟩
    rcases (mem_slabPoints (by omega)).mp hw with ⟨hwS, hw1, hw2⟩
    -- Neither `u` nor `w` can be in `Ppad`, since all padding points have `x ≥ 2^k > xNat γ`.
    have hnot_pad : ∀ z ∈ S, z 0 ≤ (xNat γ : ℝ) + 1 / 2 → z ∈ Q := by
      intro z hzS hzle
      rcases Finset.mem_union.mp hzS with hzQ | hzP
      · exact hzQ
      · exfalso
        rcases Finset.mem_image.mp hzP with ⟨m, _, rfl⟩
        simp only [padPt, pt2_zero] at hzle
        have h1 : (xNat γ : ℝ) + 1 ≤ ((2 ^ k + m : ℕ) : ℝ) := by exact_mod_cast (by omega :
          xNat γ + 1 ≤ 2 ^ k + m)
        linarith
    have huQ : u ∈ Q := hnot_pad u huS (by
      simp only [a, j, firstCoord_two] at hu2; push_cast at hu2; linarith)
    have hwQ : w ∈ Q := hnot_pad w hwS (by
      simp only [a, j, firstCoord_two] at hw2; push_cast at hw2; linarith)
    rcases Finset.mem_image.mp huQ with ⟨βu, _, rfl⟩
    rcases Finset.mem_image.mp hwQ with ⟨βw, _, rfl⟩
    have hβuw : βu ≠ βw := fun h ↦ huw (by rw [h])
    obtain ⟨ℓ, hdiff, hmin⟩ := exists_min_diff hβuw
    have hdist_uw := hc_binary_dist_gt_half (c := 1) (X := X) (by omega) hvX hdiff hmin
    simp only [one_mul] at hdist_uw
    have hx_diff := hc_binary_x_diff_ge (c := 1) (by omega) hdiff hmin
    have hx_u_in : xNat β ≤ xNat βu ∧ xNat βu ≤ xNat γ := by
      simp only [a, i, j, firstCoord_two, hx_eq] at hu1 hu2
      constructor
      · by_contra hlt
        have : (xNat βu : ℝ) + 1 ≤ (xNat β : ℝ) := by
          exact_mod_cast (by omega : xNat βu + 1 ≤ xNat β)
        linarith
      · by_contra hlt
        have : (xNat γ : ℝ) + 1 ≤ (xNat βu : ℝ) := by
          exact_mod_cast (by omega : xNat γ + 1 ≤ xNat βu)
        push_cast at hu2; linarith
    have hx_w_in : xNat β ≤ xNat βw ∧ xNat βw ≤ xNat γ := by
      simp only [a, i, j, firstCoord_two, hx_eq] at hw1 hw2
      constructor
      · by_contra hlt
        have : (xNat βw : ℝ) + 1 ≤ (xNat β : ℝ) := by
          exact_mod_cast (by omega : xNat βw + 1 ≤ xNat β)
        linarith
      · by_contra hlt
        have : (xNat γ : ℝ) + 1 ≤ (xNat βw : ℝ) := by
          exact_mod_cast (by omega : xNat γ + 1 ≤ xNat βw)
        push_cast at hw2; linarith
    have habs_lt : |(xNat βu : ℝ) - (xNat βw : ℝ)| < ((2 ^ t.val : ℕ) : ℝ) := by
      have hle : |(xNat βu : ℝ) - (xNat βw : ℝ)| ≤ ((2 ^ t.val : ℕ) : ℝ) := by
        have h1 : (xNat β : ℝ) ≤ (xNat βu : ℝ) := by exact_mod_cast hx_u_in.1
        have h2 : (xNat βu : ℝ) ≤ (xNat γ : ℝ) := by exact_mod_cast hx_u_in.2
        have h3 : (xNat β : ℝ) ≤ (xNat βw : ℝ) := by exact_mod_cast hx_w_in.1
        have h4 : (xNat βw : ℝ) ≤ (xNat γ : ℝ) := by exact_mod_cast hx_w_in.2
        have h5 : (xNat γ : ℝ) = (xNat β : ℝ) + ((2 ^ t.val : ℕ) : ℝ) := by exact_mod_cast hrs_x
        rw [abs_le]; constructor <;> linarith
      refine lt_of_le_of_ne hle fun heq ↦ hne_sym ?_
      have h5 : (xNat γ : ℝ) = (xNat β : ℝ) + ((2 ^ t.val : ℕ) : ℝ) := by exact_mod_cast hrs_x
      have h1 : (xNat β : ℝ) ≤ (xNat βu : ℝ) := by exact_mod_cast hx_u_in.1
      have h2 : (xNat βu : ℝ) ≤ (xNat γ : ℝ) := by exact_mod_cast hx_u_in.2
      have h3 : (xNat β : ℝ) ≤ (xNat βw : ℝ) := by exact_mod_cast hx_w_in.1
      have h4 : (xNat βw : ℝ) ≤ (xNat γ : ℝ) := by exact_mod_cast hx_w_in.2
      rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
      · have hbu : xNat βu = xNat γ := by
          exact_mod_cast (by linarith : (xNat βu : ℝ) = (xNat γ : ℝ))
        have hbw : xNat βw = xNat β := by
          exact_mod_cast (by linarith : (xNat βw : ℝ) = (xNat β : ℝ))
        rw [hxNat_inj hbu, hxNat_inj hbw, Sym2.eq_swap]
      · have hbu : xNat βu = xNat β := by
          exact_mod_cast (by linarith : (xNat βu : ℝ) = (xNat β : ℝ))
        have hbw : xNat βw = xNat γ := by
          exact_mod_cast (by linarith : (xNat βw : ℝ) = (xNat γ : ℝ))
        rw [hxNat_inj hbu, hxNat_inj hbw]
    have hsum_eq1 : (∑ z : Fin k, if βu z then ((1 * 2 ^ z.val : ℕ) : ℝ) else 0) =
      (xNat βu : ℝ) := by
      simp only [one_mul, xNat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by cases βu z <;> simp
    have hsum_eq2 : (∑ z : Fin k, if βw z then ((1 * 2 ^ z.val : ℕ) : ℝ) else 0) =
      (xNat βw : ℝ) := by
      simp only [one_mul, xNat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by cases βw z <;> simp
    rw [hsum_eq1, hsum_eq2] at hx_diff
    have hpow_lt : 2 ^ ℓ.val < 2 ^ t.val := by
      have hR : ((2 ^ ℓ.val : ℕ) : ℝ) < ((2 ^ t.val : ℕ) : ℝ) := by
        simpa using lt_of_le_of_lt hx_diff habs_lt
      exact_mod_cast hR
    have hnorm_gt : 2 * ‖v t‖ < ‖v ℓ‖ := by
      have h := two_mul_sum_norm_hcVec_lt (X := X) (x := 2 ^ ℓ.val) {2 ^ t.val} fun x' hx' ↦ by
        rw [Finset.mem_singleton] at hx'; subst hx'
        exact ⟨hpow_lt, by simpa using hvX t⟩
      simpa [v] using h
    rw [hrs_dist]
    dsimp [v] at hnorm_gt ⊢
    linarith
  have hge := exists_generalPosition_card_slabClosestPairs_ge hS_dfc (by omega : 1 ≤ n) ha_part W
    hW_spec
  rw [hW_card, hS_card] at hge
  -- Convert `k * 2^(k - 1) ≥ (1 / (8 * log 2)) * n * log n` for `n ≥ 4`.
  have hgeR : ((k * 2 ^ (k - 1) : ℕ) : ℝ) ≤ (maxClosestPairs 2 (by omega) n n : ℝ) := by
    exact_mod_cast hge
  have hn_lt_4 : (n : ℝ) ≤ 4 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have h1 : n ≤ 4 * 2 ^ (k - 1) := by
      have h2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
        ring
      omega
    exact_mod_cast h1
  have hlogn_le : Real.log n ≤ (2 * Real.log 2) * (k : ℝ) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℕ) := by exact_mod_cast le_of_lt hlt_2k1
    have h2 : Real.log n ≤ Real.log ((2 : ℝ) ^ (k + 1 : ℕ)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    push_cast at h2
    nlinarith
  have hbound : (1 / (8 * Real.log 2)) * (n : ℝ) * Real.log n ≤
      (k : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have hprod : (n : ℝ) * Real.log n ≤ (8 * Real.log 2) * ((k : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ)) := by
      have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      calc (n : ℝ) * Real.log n
          ≤ (4 * ((2 ^ (k - 1) : ℕ) : ℝ)) * ((2 * Real.log 2) * (k : ℝ)) :=
            mul_le_mul hn_lt_4 hlogn_le hlog_nonneg (by positivity)
        _ = (8 * Real.log 2) * ((k : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ)) := by ring
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  push_cast at hgeR hbound
  linarith


end Papers.arxiv_2502_17600
