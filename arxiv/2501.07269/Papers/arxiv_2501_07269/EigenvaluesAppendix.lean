module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.EigenvaluesAppendixZero

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Non-Divisible `b_{l,j}` (`0 < j < l`)

This module formalizes the intermediate case `0 < j < l` of Appendix A (`\label{ap:coefficients}`,
`main.tex:719, 729`) of Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), for
`2 ≤ l ≤ k`, `2 * k ≤ n`, and `¬ k ∣ n`, and re-exports `EigenvaluesAppendixZero` (`j = 0, l`).

## Main declarations

* `bCoeff_of_not_dvd_of_lt`: `b_{l,j}` formula for `0 < j < l` (`main.tex:719, 729`).
* `bCoeff_of_not_dvd_zero`, `bCoeff_of_not_dvd_self`: re-exported from `EigenvaluesAppendixZero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Appendix A
(`\label{ap:coefficients}`, lines 711–733).

## Formalization Notes

None in this module. (The standing hypothesis `2 * k ≤ n` / `k < n / 2` from Section 1 and
Section 3 excludes `k > n / 2`.)
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

private lemma sum_Icc_δ_ε_reidx {m r : ℕ} (h2r : 2 * r ≤ m) (a b : ℕ → ℝ) :
    (∑ δ ∈ Finset.Icc 1 r, ∑ ε ∈ Finset.Icc 1 (m - r),
        if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) * (a δ * b ε) else 0) =
      ∑ d ∈ Finset.Icc 1 r, ((r : ℝ) - (d : ℝ) + 1) *
        ∑ δ ∈ Finset.Icc 1 (d - 1), a δ * b (d - δ) := by
  let f (d δ : ℕ) : ℝ := ((r : ℝ) - (d : ℝ) + 1) * (a δ * b (d - δ))
  have hLHS : (∑ δ ∈ Finset.Icc 1 r, ∑ ε ∈ Finset.Icc 1 (m - r),
      if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) * (a δ * b ε) else 0) =
      ∑ δ ∈ Finset.Icc 1 r, ∑ d ∈ Finset.Icc (δ + 1) r, f d δ := by
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    obtain ⟨hδ1, hδr⟩ := Finset.mem_Icc.mp hδ
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (m - r)).filter (fun ε ↦ δ + ε ≤ r) = Finset.Icc 1 (r - δ) := by
      ext ε; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    refine Finset.sum_bij (fun ε _ ↦ δ + ε)
      (fun ε hε ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hε).1; omega,
        by have := (Finset.mem_Icc.mp hε).2; omega⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun d hd ↦ ⟨d - δ, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hd).1; omega,
        by have := (Finset.mem_Icc.mp hd).2; omega⟩, Nat.add_sub_cancel'
          (by have := (Finset.mem_Icc.mp hd).1; omega)⟩)
      (fun ε hε ↦ by
        have hle : δ + ε ≤ r := by have := (Finset.mem_Icc.mp hε).2; omega
        dsimp only [f]
        rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_sub hle]
        ring)
  have hRHS : (∑ d ∈ Finset.Icc 1 r, ((r : ℝ) - (d : ℝ) + 1) *
      ∑ δ ∈ Finset.Icc 1 (d - 1), a δ * b (d - δ)) =
      ∑ d ∈ Finset.Icc 1 r, ∑ δ ∈ Finset.Icc 1 (d - 1), f d δ := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hLHS, hRHS]
  have hb1 : (∑ δ ∈ Finset.Icc 1 r, ∑ d ∈ Finset.Icc (δ + 1) r, f d δ) =
      ∑ δ ∈ Finset.Icc 1 r, ∑ d ∈ Finset.Icc 1 r, if δ < d then f d δ else 0 :=
    Finset.sum_congr rfl fun δ hδ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := (Finset.mem_Icc.mp hδ).1; omega
  rw [hb1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext δ; simp only [Finset.mem_filter, Finset.mem_Icc]
  have := (Finset.mem_Icc.mp hd).2; omega

/-- **Appendix A (`0 < j < l`)** (`main.tex:719, 729`): when `0 < j < l ≤ k`, `2 * k ≤ n`,
`¬ k ∣ n`, and `g = gcd n k`, `b_{l,j}` equals `c_{l,j}` times the double sum
over `1 ≤ d ≤ k / g` and `1 ≤ δ ≤ d - 1`. -/
theorem bCoeff_of_not_dvd_of_lt {n k l j : ℕ} [NeZero n] (hlk : l ≤ k)
    (hj0 : 0 < j) (hjl : j < l) (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    let g := Nat.gcd n k
    (bCoeff n k l j : ℝ) =
      ((j.factorial : ℝ) * ((l - j).factorial : ℝ) * ((k - j).factorial : ℝ) *
          ((n - k - l + j).factorial : ℝ) / ((g.factorial : ℝ) ^ (n / g))) *
        ∑ d ∈ Finset.Icc 1 (k / g), ((k / g : ℝ) - (d : ℝ) + 1) *
          ∑ δ ∈ Finset.Icc 1 (d - 1),
            (((δ * g).choose j : ℝ) - ((δ * g - g).choose j : ℝ)) *
              ((((d - δ) * g).choose (l - j) : ℝ) -
                (((d - δ) * g - g).choose (l - j) : ℝ)) := by
  intro g
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, hg, hgk, hr2, h2r, _, _⟩ := not_dvd_bounds hk1 h2k hndvd
  set m := n / g
  set r := k / g
  let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hgR_ne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
  have hr_div : (k : ℝ) / (g : ℝ) = (r : ℝ) := by
    rw [div_eq_iff hgR_ne]; exact_mod_cast (Nat.div_mul_cancel hgk).symm
  have hmem_blk : ∀ (a b : ℕ), b < m → ∀ x : ZMod n,
      x ∈ blkUnion n k a b ↔ (blockEquiv n g hg x).1.val ∈ Finset.Icc a b :=
    fun _ _ hbm x ↦ mem_blkUnion_iff_val_mem_Icc hbm x
  have hmeet1 : ∀ (a b e s : ℕ), a ≤ b → b < m → e ∈ Finset.Icc a b →
      (#((blkUnion n k a b).powersetCard s |>.filter fun C ↦
          ¬ Disjoint C (gBlock n g (e : ZMod m))) : ℝ) =
        (((b + 1 - a) * g).choose s : ℝ) - (((b - a) * g).choose s : ℝ) :=
    fun _ _ _ _ hab hbm he ↦ card_powersetCard_blkUnion_meet_one hab hbm he
  have hnot_disj : ∀ (C : Finset (ZMod n)) {u : ℕ}, u < m →
      (¬ Disjoint C (gBlock n g (u : ZMod m)) ↔
        u ∈ C.image (fun x ↦ (blockEquiv n g hg x).1.val)) :=
    fun C _ hum ↦ not_disjoint_gBlock_iff_mem_image hg C hum
  have hsub_iff : ∀ C (i : ZMod m),
      (C ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) ↔
        ∀ x ∈ C, ∃ q < r, (blockEquiv n g hg x).1 = i + (q : ZMod m) := fun C i ↦
    subset_cyclicShiftBlock_iff_blocks C i
  have hmul := mul_bCoeff_eq_sum_pairs hk1 h2k hndvd hjl.le hlk (j := j)
  dsimp only at hmul
  have hmul' : 2 * g.factorial ^ m * bCoeff n k l j =
      j.factorial * (l - j).factorial * (k - j).factorial * (n - k - l + j).factorial *
        ∑ C₁ ∈ (baseInterval n k (by omega)).1.powersetCard j,
          ∑ C₃ ∈ (Finset.univ \ (baseInterval n k (by omega)).1).powersetCard (l - j),
            #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
              C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := hmul
  have hB₀_eq : (baseInterval n k (by omega)).1 = blkUnion n k 0 (r - 1) :=
    baseInterval_eq_blkUnion hk1 (by omega)
  have hU_eq : Finset.univ \ (baseInterval n k (by omega)).1 = blkUnion n k r (m - 1) :=
    univ_sdiff_baseInterval_eq_blkUnion hk1 h2k
  have hmulR : (2 * (g.factorial : ℝ) ^ m) * (bCoeff n k l j : ℝ) =
      (j.factorial : ℝ) * ((l - j).factorial : ℝ) * ((k - j).factorial : ℝ) *
        ((n - k - l + j).factorial : ℝ) *
        ∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
          ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
            (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
              C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) := by
    have h' := congrArg (fun z : ℕ ↦ (z : ℝ)) hmul'
    push_cast at h'
    rw [hU_eq, hB₀_eq] at h'
    exact h'
  let occ : Finset (ZMod n) → Finset ℕ := fun C ↦ C.image (fun x ↦ (blockEquiv n g hg x).1.val)
  let Ipos : Finset (ZMod m) := (Finset.Icc 1 (r - 1)).image (fun i : ℕ ↦ (i : ZMod m))
  let Ineg : Finset (ZMod m) := (Finset.Icc (m - r + 1) (m - 1)).image (fun i : ℕ ↦ (i : ZMod m))
  have hdisj_pn : Disjoint Ipos Ineg := by
    rw [Finset.disjoint_left]
    intro i hp hn
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hn
    have hval := congrArg ZMod.val hEq
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hv₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hv₂
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hi_split : ∀ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
      ∀ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
      #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) =
        #(Ipos.filter fun i : ZMod m ↦
          C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) +
        #(Ineg.filter fun i : ZMod m ↦
          C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := by
    intro C₁ hC₁ C₃ hC₃
    obtain ⟨hC₁U, hC₁c⟩ := Finset.mem_powersetCard.mp hC₁
    obtain ⟨hC₃U, hC₃c⟩ := Finset.mem_powersetCard.mp hC₃
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [hC₁c]; omega)
    obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp (by rw [hC₃c]; omega)
    have hx₁_r : (blockEquiv n g hg x₁).1.val < r :=
      (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x₁).mp (hC₁U hx₁))).2.trans_lt
        (by omega)
    have hx₃_r : r ≤ (blockEquiv n g hg x₃).1.val :=
      (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x₃).mp (hC₃U hx₃))).1
    rw [← Finset.card_union_of_disjoint
      (hdisj_pn.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hsub
      have hi1 := (hsub_iff (C₁ ∪ C₃) i).mp hsub x₁ (Finset.mem_union_left _ hx₁)
      have hi3 := (hsub_iff (C₁ ∪ C₃) i).mp hsub x₃ (Finset.mem_union_right _ hx₃)
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := hi1
      obtain ⟨q₃, hq₃, hq₃_eq⟩ := hi3
      have hi0 : i.val ≠ 0 := by
        intro h0
        have hval := congrArg ZMod.val hq₃_eq
        have hadd : i + (q₃ : ZMod m) = (q₃ : ZMod m) := by
          rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero, zero_add]
        rw [hadd, ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      have himid : ¬ (r ≤ i.val ∧ i.val ≤ m - r) := by
        rintro ⟨hir, himr⟩
        have hadd : i + (q₁ : ZMod m) = ((i.val + q₁ : ℕ) : ZMod m) := by push_cast; simp
        have hlt : i.val + q₁ < m := by omega
        have hval := congrArg ZMod.val hq₁_eq
        rw [hadd, ZMod.val_natCast_of_lt hlt] at hval
        omega
      by_cases hil : i.val ≤ r - 1
      · left
        exact ⟨Finset.mem_image.mpr ⟨i.val, Finset.mem_Icc.mpr ⟨by omega, hil⟩,
          ZMod.natCast_zmod_val i⟩, hsub⟩
      · right
        exact ⟨Finset.mem_image.mpr ⟨i.val, Finset.mem_Icc.mpr ⟨by omega, by
          have := ZMod.val_lt i; omega⟩, ZMod.natCast_zmod_val i⟩, hsub⟩
    · rintro (⟨_, hsub⟩ | ⟨_, hsub⟩) <;> exact hsub
  let aFn (δ : ℕ) : ℝ := ((δ * g).choose j : ℝ) - ((δ * g - g).choose j : ℝ)
  let bFn (ε : ℕ) : ℝ := ((ε * g).choose (l - j) : ℝ) - ((ε * g - g).choose (l - j) : ℝ)
  let S₀ : ℝ := ∑ d ∈ Finset.Icc 1 r, ((r : ℝ) - (d : ℝ) + 1) *
    ∑ δ ∈ Finset.Icc 1 (d - 1), aFn δ * bFn (d - δ)
  have hpos_sum : (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
      ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        (#(Ipos.filter fun i : ZMod m ↦
          C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) = S₀ := by
    have hiff_pos : ∀ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
        ∀ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        ∀ (h1 : (occ C₁).Nonempty) (h3 : (occ C₃).Nonempty),
          #(Ipos.filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) =
          #(Finset.Icc ((occ C₃).max' h3 - r + 1) ((occ C₁).min' h1)) := by
      intro C₁ hC₁ C₃ hC₃ h1 h3
      obtain ⟨hC₁U, _⟩ := Finset.mem_powersetCard.mp hC₁
      obtain ⟨hC₃U, _⟩ := Finset.mem_powersetCard.mp hC₃
      have hu₁ : ∀ x ∈ C₁, (blockEquiv n g hg x).1.val < r := fun x hx ↦
        (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
          (hC₁U hx))).2.trans_lt (by omega)
      have hu₃ : ∀ x ∈ C₃, r ≤ (blockEquiv n g hg x).1.val ∧
          (blockEquiv n g hg x).1.val < m := fun x hx ↦ by
        have hmem := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp (hC₃U hx))
        exact ⟨hmem.1, by omega⟩
      have hmin₁_r : (occ C₁).min' h1 ≤ r - 1 := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h1)
        rw [← hEq]; exact Nat.le_sub_one_of_lt (hu₁ x hx)
      have hmax₃_r : r ≤ (occ C₃).max' h3 := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h3)
        rw [← hEq]; exact (hu₃ x hx).1
      have hiff_v : ∀ v ∈ Finset.Icc 1 (r - 1),
          (C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k (((v : ZMod m).val : ZMod n) * (g : ZMod n))) ↔
            v ∈ Finset.Icc ((occ C₃).max' h3 - r + 1) ((occ C₁).min' h1) := by
        intro v hv
        obtain ⟨hv1, hvr⟩ := Finset.mem_Icc.mp hv
        have hv_val : (v : ZMod m).val = v := ZMod.val_natCast_of_lt (by omega)
        rw [hsub_iff]
        constructor
        · intro hsub
          have hv_min : v ≤ (occ C₁).min' h1 := by
            obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h1)
            obtain ⟨q, hq, hxq⟩ := hsub x (Finset.mem_union_left _ hx)
            have hadd : (v : ZMod m) + (q : ZMod m) = ((v + q : ℕ) : ZMod m) := by push_cast; rfl
            have hval := congrArg ZMod.val hxq
            rw [hadd, ZMod.val_natCast_of_lt (by omega)] at hval
            rw [← hEq, hval]; omega
          have hv_max : (occ C₃).max' h3 - r + 1 ≤ v := by
            obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h3)
            obtain ⟨q, hq, hxq⟩ := hsub x (Finset.mem_union_right _ hx)
            have hadd : (v : ZMod m) + (q : ZMod m) = ((v + q : ℕ) : ZMod m) := by push_cast; rfl
            have hval := congrArg ZMod.val hxq
            rw [hadd, ZMod.val_natCast_of_lt (by omega)] at hval
            rw [← hEq, hval]; omega
          exact Finset.mem_Icc.mpr ⟨hv_max, hv_min⟩
        · intro hv_icc x hxU
          obtain ⟨hva, hvb⟩ := Finset.mem_Icc.mp hv_icc
          rcases Finset.mem_union.mp hxU with hx₁ | hx₃
          · have hmin_le : (occ C₁).min' h1 ≤ (blockEquiv n g hg x).1.val :=
              Finset.min'_le (occ C₁) _ (Finset.mem_image.mpr ⟨x, hx₁, rfl⟩)
            have hxlt := hu₁ x hx₁
            refine ⟨(blockEquiv n g hg x).1.val - v, by omega, ?_⟩
            rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
            ring
          · have hle_max : (blockEquiv n g hg x).1.val ≤ (occ C₃).max' h3 :=
              Finset.le_max' (occ C₃) _ (Finset.mem_image.mpr ⟨x, hx₃, rfl⟩)
            have hxr := (hu₃ x hx₃).1
            refine ⟨(blockEquiv n g hg x).1.val - v, by omega, ?_⟩
            rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
            ring
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ (fun i₁ _ i₂ _ h ↦ ZMod.val_injective m h) ?_
      · intro i hi
        obtain ⟨hiI, hiS⟩ := Finset.mem_filter.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hiI
        have hvm := Finset.mem_Icc.mp hv
        rw [ZMod.val_natCast_of_lt (by omega)]
        exact (hiff_v v hv).mp hiS
      · intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
        have hvI : (v : ZMod m) ∈ Ipos :=
          Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        refine ⟨(v : ZMod m), Finset.mem_filter.mpr ⟨hvI,
          (hiff_v v (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hv⟩,
          ZMod.val_natCast_of_lt (by omega)⟩
    let δOf : Finset (ZMod n) → ℕ := fun C₁ ↦
      if h : (occ C₁).Nonempty then r - (occ C₁).min' h else 0
    let εOf : Finset (ZMod n) → ℕ := fun C₃ ↦
      if h : (occ C₃).Nonempty then (occ C₃).max' h - r + 1 else 0
    have hδ_mem : ∀ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j, δOf C₁ ∈ Finset.Icc 1 r := by
      intro C₁ hC₁
      obtain ⟨hCU, hCc⟩ := Finset.mem_powersetCard.mp hC₁
      have h1 : (occ C₁).Nonempty := Finset.image_nonempty.mpr
        (Finset.card_pos.mp (by rw [hCc]; omega))
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h1)
      have hxU := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp (hCU hx))
      dsimp only [δOf]; rw [dite_eq_left h1, ← hEq]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hε_mem : ∀ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        εOf C₃ ∈ Finset.Icc 1 (m - r) := by
      intro C₃ hC₃
      obtain ⟨hCU, hCc⟩ := Finset.mem_powersetCard.mp hC₃
      have h3 : (occ C₃).Nonempty := Finset.image_nonempty.mpr
        (Finset.card_pos.mp (by rw [hCc]; omega))
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h3)
      have hxU := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp (hCU hx))
      dsimp only [εOf]; rw [dite_eq_left h3, ← hEq]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpart₁ := sum_Icc_filter_fiber ((blkUnion n k 0 (r - 1)).powersetCard j)
      (Finset.Icc 1 r) δOf hδ_mem
    have hsum_all : (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
        ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
          (#(Ipos.filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
        ∑ δ ∈ Finset.Icc 1 r, ∑ ε ∈ Finset.Icc 1 (m - r),
          if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) * (aFn δ * bFn ε) else 0 := by
      rw [hpart₁]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hpart₃ := sum_Icc_filter_fiber ((blkUnion n k r (m - 1)).powersetCard (l - j))
        (Finset.Icc 1 (m - r)) εOf hε_mem
      have hswap : (∑ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
          ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
            (#(Ipos.filter fun i : ZMod m ↦
              C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
          ∑ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
            ∑ ε ∈ Finset.Icc 1 (m - r),
              ∑ C₃ ∈ ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter (fun C₃ ↦ εOf C₃ = ε),
                (#(Ipos.filter fun i : ZMod m ↦
                  C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) :=
        Finset.sum_congr rfl fun C₁ _ ↦ hpart₃ _
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε hε ↦ ?_
      obtain ⟨hδ1, hδr⟩ := Finset.mem_Icc.mp hδ
      obtain ⟨hε1, hεmr⟩ := Finset.mem_Icc.mp hε
      have hconst_pair : ∀ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter
          (fun C₁ ↦ δOf C₁ = δ),
          ∀ C₃ ∈ ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter (fun C₃ ↦ εOf C₃ = ε),
          (#(Ipos.filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
            if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) else 0 := by
        intro C₁ hC₁ C₃ hC₃
        obtain ⟨hC₁m, hδC₁⟩ := Finset.mem_filter.mp hC₁
        obtain ⟨hC₃m, hεC₃⟩ := Finset.mem_filter.mp hC₃
        have h1 : (occ C₁).Nonempty := Finset.image_nonempty.mpr
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hC₁m).2]; omega))
        have h3 : (occ C₃).Nonempty := Finset.image_nonempty.mpr
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hC₃m).2]; omega))
        dsimp only [δOf] at hδC₁; rw [dite_eq_left h1] at hδC₁
        dsimp only [εOf] at hεC₃; rw [dite_eq_left h3] at hεC₃
        have hmin_r : (occ C₁).min' h1 ≤ r - 1 := by
          obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h1)
          rw [← hEq]
          exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
            ((Finset.mem_powersetCard.mp hC₁m).1 hx))).2
        have hmax_r : r ≤ (occ C₃).max' h3 := by
          obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h3)
          rw [← hEq]
          exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
            ((Finset.mem_powersetCard.mp hC₃m).1 hx))).1
        rw [hiff_pos C₁ hC₁m C₃ hC₃m h1 h3, Nat.card_Icc]
        by_cases hsum_r : δ + ε ≤ r
        · rw [ite_eq_left hsum_r]
          congr 1; omega
        · rw [ite_eq_right hsum_r]
          rw [show (occ C₁).min' h1 + 1 - ((occ C₃).max' h3 - r + 1) = 0 by omega, Nat.cast_zero]
      have hcard₁ : (#(((blkUnion n k 0 (r - 1)).powersetCard j).filter
          (fun C₁ ↦ δOf C₁ = δ)) : ℝ) = aFn δ := by
        have hfilt : ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ) =
            ((blkUnion n k (r - δ) (r - 1)).powersetCard j |>.filter fun C₁ ↦
              ¬ Disjoint C₁ (gBlock n g ((r - δ : ℕ) : ZMod m))) := by
          ext C₁
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hCU, hCc⟩, hδeq⟩
            have h1 : (occ C₁).Nonempty := Finset.image_nonempty.mpr
              (Finset.card_pos.mp (by rw [hCc]; omega))
            dsimp only [δOf] at hδeq; rw [dite_eq_left h1] at hδeq
            have hmin_r : (occ C₁).min' h1 ≤ r - 1 := by
              obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h1)
              rw [← hEq]
              exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))).2
            have hmin_eq : (occ C₁).min' h1 = r - δ := by omega
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_occ : (blockEquiv n g hg x).1.val ∈ occ C₁ :=
                Finset.mem_image.mpr ⟨x, hx, rfl⟩
              have hx_le := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨hmin_eq ▸ Finset.min'_le _ _ hx_occ, hx_le.2⟩
            · exact (hnot_disj C₁ (by omega)).mpr
                (hmin_eq ▸ Finset.min'_mem _ h1)
          · rintro ⟨⟨hCU, hCc⟩, hdisj⟩
            have hmem := (hnot_disj C₁ (by omega)).mp hdisj
            have h1 : (occ C₁).Nonempty := ⟨r - δ, hmem⟩
            have hmin : (occ C₁).min' h1 = r - δ := le_antisymm
              (Finset.min'_le _ _ hmem) (Finset.le_min' (occ C₁) h1 (r - δ) fun u hu ↦ by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
                exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                  (hCU hx))).1)
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_icc := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx_icc.2⟩
            · dsimp only [δOf]; rw [dite_eq_left h1, hmin]; omega
        rw [hfilt, hmeet1 _ _ _ _ (by omega : r - δ ≤ r - 1) (by omega)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
        rw [show r - 1 + 1 - (r - δ) = δ by omega, show r - 1 - (r - δ) = δ - 1 by omega,
          Nat.sub_mul, one_mul]
      have hcard₃ : (#(((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
          (fun C₃ ↦ εOf C₃ = ε)) : ℝ) = bFn ε := by
        have hfilt : ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
            (fun C₃ ↦ εOf C₃ = ε) =
            ((blkUnion n k r (r + ε - 1)).powersetCard (l - j) |>.filter fun C₃ ↦
              ¬ Disjoint C₃ (gBlock n g ((r + ε - 1 : ℕ) : ZMod m))) := by
          ext C₃
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hCU, hCc⟩, hεeq⟩
            have h3 : (occ C₃).Nonempty := Finset.image_nonempty.mpr
              (Finset.card_pos.mp (by rw [hCc]; omega))
            dsimp only [εOf] at hεeq; rw [dite_eq_left h3] at hεeq
            have hmax_r : r ≤ (occ C₃).max' h3 := by
              obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h3)
              rw [← hEq]
              exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))).1
            have hmax_eq : (occ C₃).max' h3 = r + ε - 1 := by omega
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_occ : (blockEquiv n g hg x).1.val ∈ occ C₃ :=
                Finset.mem_image.mpr ⟨x, hx, rfl⟩
              have hx_ge := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨hx_ge.1, hmax_eq ▸ Finset.le_max' _ _ hx_occ⟩
            · exact (hnot_disj C₃ (by omega)).mpr
                (hmax_eq ▸ Finset.max'_mem _ h3)
          · rintro ⟨⟨hCU, hCc⟩, hdisj⟩
            have hmem := (hnot_disj C₃ (by omega)).mp hdisj
            have h3 : (occ C₃).Nonempty := ⟨r + ε - 1, hmem⟩
            have hmax : (occ C₃).max' h3 = r + ε - 1 := le_antisymm
              (Finset.max'_le (occ C₃) h3 (r + ε - 1) fun u hu ↦ by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
                exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                  (hCU hx))).2)
              (Finset.le_max' _ _ hmem)
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_icc := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩
            · dsimp only [εOf]; rw [dite_eq_left h3, hmax]; omega
        rw [hfilt, hmeet1 _ _ _ _ (by omega : r ≤ r + ε - 1) (by omega)
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
        rw [show r + ε - 1 + 1 - r = ε by omega, show r + ε - 1 - r = ε - 1 by omega,
          Nat.sub_mul, one_mul]
      calc
        ∑ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
            ∑ C₃ ∈ ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter (fun C₃ ↦ εOf C₃ = ε),
              (#(Ipos.filter fun i : ZMod m ↦
                C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)
            = ∑ _C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
                (#(((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
                  (fun C₃ ↦ εOf C₃ = ε)) : ℝ) *
                  (if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun C₁ hC₁ ↦ ?_
              rw [Finset.sum_congr rfl (fun C₃ hC₃ ↦ hconst_pair C₁ hC₁ C₃ hC₃), Finset.sum_const,
                nsmul_eq_mul]
        _ = (if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) else 0) *
              ((#(((blkUnion n k 0 (r - 1)).powersetCard j).filter
                  (fun C₁ ↦ δOf C₁ = δ)) : ℝ) *
                (#(((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
                  (fun C₃ ↦ εOf C₃ = ε)) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) * (aFn δ * bFn ε) else 0 := by
              rw [hcard₁, hcard₃]; split_ifs <;> ring
    rw [hsum_all]
    exact sum_Icc_δ_ε_reidx h2r.le aFn bFn
  have hneg_sum : (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
      ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        (#(Ineg.filter fun i : ZMod m ↦
          C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) = S₀ := by
    have hiff_neg : ∀ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
        ∀ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        ∀ (h1 : (occ C₁).Nonempty) (h3 : (occ C₃).Nonempty),
          #(Ineg.filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) =
          #(Finset.Icc ((occ C₁).max' h1 + 1) (r - (m - (occ C₃).min' h3))) := by
      intro C₁ hC₁ C₃ hC₃ h1 h3
      obtain ⟨hC₁U, _⟩ := Finset.mem_powersetCard.mp hC₁
      obtain ⟨hC₃U, _⟩ := Finset.mem_powersetCard.mp hC₃
      have hu₁ : ∀ x ∈ C₁, (blockEquiv n g hg x).1.val < r := fun x hx ↦
        (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
          (hC₁U hx))).2.trans_lt (by omega)
      have hu₃ : ∀ x ∈ C₃, r ≤ (blockEquiv n g hg x).1.val ∧
          (blockEquiv n g hg x).1.val < m := fun x hx ↦ by
        have hmem := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp (hC₃U hx))
        exact ⟨hmem.1, by omega⟩
      have hmax₁_r : (occ C₁).max' h1 ≤ r - 1 := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h1)
        rw [← hEq]; exact Nat.le_sub_one_of_lt (hu₁ x hx)
      have hmin₃_r : r ≤ (occ C₃).min' h3 := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h3)
        rw [← hEq]; exact (hu₃ x hx).1
      have hmin₃_m : (occ C₃).min' h3 < m := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h3)
        rw [← hEq]; exact (hu₃ x hx).2
      have hiff_v : ∀ v' ∈ Finset.Icc 1 (r - 1),
          (C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k
              ((((m - r + v' : ℕ) : ZMod m).val : ZMod n) * (g : ZMod n))) ↔
            v' ∈ Finset.Icc ((occ C₁).max' h1 + 1) (r - (m - (occ C₃).min' h3)) := by
        intro v' hv'
        obtain ⟨hv1, hvr⟩ := Finset.mem_Icc.mp hv'
        have hiv_lt : m - r + v' < m := by omega
        have hiv_val : ((m - r + v' : ℕ) : ZMod m).val = m - r + v' :=
          ZMod.val_natCast_of_lt hiv_lt
        rw [hsub_iff]
        constructor
        · intro hsub
          have hv_max : (occ C₁).max' h1 + 1 ≤ v' := by
            obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h1)
            obtain ⟨q, hq, hxq⟩ := hsub x (Finset.mem_union_left _ hx)
            have hadd : ((m - r + v' : ℕ) : ZMod m) + (q : ZMod m) =
                (((m - r + v' + q : ℕ) : ZMod m)) := (Nat.cast_add _ _).symm
            have hge_m : m ≤ m - r + v' + q := by
              by_contra! hlt_m
              have hval := congrArg ZMod.val hxq
              rw [hadd, ZMod.val_natCast_of_lt hlt_m] at hval
              have := hu₁ x hx
              rw [hEq] at this
              omega
            have hmod : (m - r + v' + q) % m = v' + q - r := by
              rw [Nat.mod_eq_sub_mod hge_m, Nat.mod_eq_of_lt (by omega)]
              omega
            have hval := congrArg ZMod.val hxq
            rw [hadd, ZMod.val_natCast, hmod] at hval
            rw [← hEq, hval]; omega
          have hv_min : v' ≤ r - (m - (occ C₃).min' h3) := by
            obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h3)
            obtain ⟨q, hq, hxq⟩ := hsub x (Finset.mem_union_right _ hx)
            have hadd : ((m - r + v' : ℕ) : ZMod m) + (q : ZMod m) =
                (((m - r + v' + q : ℕ) : ZMod m)) := (Nat.cast_add _ _).symm
            have hlt_m : m - r + v' + q < m := by
              by_contra! hge_m
              have hmod : (m - r + v' + q) % m = v' + q - r := by
                rw [Nat.mod_eq_sub_mod hge_m, Nat.mod_eq_of_lt (by omega)]
                omega
              have hval := congrArg ZMod.val hxq
              rw [hadd, ZMod.val_natCast, hmod] at hval
              have := (hu₃ x hx).1
              rw [hEq] at this
              omega
            have hval := congrArg ZMod.val hxq
            rw [hadd, ZMod.val_natCast_of_lt hlt_m] at hval
            rw [← hEq, hval]; omega
          exact Finset.mem_Icc.mpr ⟨hv_max, hv_min⟩
        · intro hv_icc x hxU
          obtain ⟨hva, hvb⟩ := Finset.mem_Icc.mp hv_icc
          rcases Finset.mem_union.mp hxU with hx₁ | hx₃
          · have hle_max : (blockEquiv n g hg x).1.val ≤ (occ C₁).max' h1 :=
              Finset.le_max' (occ C₁) _ (Finset.mem_image.mpr ⟨x, hx₁, rfl⟩)
            refine ⟨r - v' + (blockEquiv n g hg x).1.val, by omega, ?_⟩
            have hm_cast : (m : ZMod m) = 0 := ZMod.natCast_self m
            push_cast [Nat.cast_sub (by omega : v' ≤ r), Nat.cast_sub (by omega : r ≤ m)]
            rw [ZMod.natCast_zmod_val]
            linear_combination -hm_cast
          · have hmin_le : (occ C₃).min' h3 ≤ (blockEquiv n g hg x).1.val :=
              Finset.min'_le (occ C₃) _ (Finset.mem_image.mpr ⟨x, hx₃, rfl⟩)
            have hxlt := (hu₃ x hx₃).2
            refine ⟨(blockEquiv n g hg x).1.val - (m - r + v'), by omega, ?_⟩
            rw [Nat.cast_sub (by omega)]
            push_cast [Nat.cast_sub (by omega : r ≤ m)]
            rw [ZMod.natCast_zmod_val]
            ring
      refine Finset.card_bij (fun i _ ↦ i.val + r - m) ?_
        (fun i₁ h₁ i₂ h₂ h ↦ by
          obtain ⟨hi₁, _⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hi₂, _⟩ := Finset.mem_filter.mp h₂
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hi₁
          obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hi₂
          obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hv₁
          obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hv₂
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
          have : v₁ = v₂ := by omega
          subst this; rfl) ?_
      · intro i hi
        obtain ⟨hiI, hiS⟩ := Finset.mem_filter.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hiI
        obtain ⟨hva, hvb⟩ := Finset.mem_Icc.mp hv
        have hv_lt : v < m := by omega
        rw [ZMod.val_natCast_of_lt hv_lt]
        let v' := v + r - m
        have hv_eq : v = m - r + v' := by omega
        rw [hv_eq] at hiS
        have hv'_icc : v' ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (hiff_v v' hv'_icc).mp hiS
      · intro v' hv'
        obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv'
        have hiv_lt : m - r + v' < m := by omega
        have hiI : ((m - r + v' : ℕ) : ZMod m) ∈ Ineg :=
          Finset.mem_image.mpr ⟨m - r + v', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        have hv'_icc : v' ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine ⟨((m - r + v' : ℕ) : ZMod m), Finset.mem_filter.mpr ⟨hiI,
          (hiff_v v' hv'_icc).mpr hv'⟩, ?_⟩
        rw [ZMod.val_natCast_of_lt hiv_lt]; omega
    let δOf : Finset (ZMod n) → ℕ := fun C₁ ↦
      if h : (occ C₁).Nonempty then (occ C₁).max' h + 1 else 0
    let εOf : Finset (ZMod n) → ℕ := fun C₃ ↦
      if h : (occ C₃).Nonempty then m - (occ C₃).min' h else 0
    have hδ_mem : ∀ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j, δOf C₁ ∈ Finset.Icc 1 r := by
      intro C₁ hC₁
      obtain ⟨hCU, hCc⟩ := Finset.mem_powersetCard.mp hC₁
      have h1 : (occ C₁).Nonempty := Finset.image_nonempty.mpr
        (Finset.card_pos.mp (by rw [hCc]; omega))
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h1)
      have hxU := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp (hCU hx))
      dsimp only [δOf]; rw [dite_eq_left h1, ← hEq]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hε_mem : ∀ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        εOf C₃ ∈ Finset.Icc 1 (m - r) := by
      intro C₃ hC₃
      obtain ⟨hCU, hCc⟩ := Finset.mem_powersetCard.mp hC₃
      have h3 : (occ C₃).Nonempty := Finset.image_nonempty.mpr
        (Finset.card_pos.mp (by rw [hCc]; omega))
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h3)
      have hxU := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp (hCU hx))
      dsimp only [εOf]; rw [dite_eq_left h3, ← hEq]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpart₁ := sum_Icc_filter_fiber ((blkUnion n k 0 (r - 1)).powersetCard j)
      (Finset.Icc 1 r) δOf hδ_mem
    have hsum_all : (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
        ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
          (#(Ineg.filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
        ∑ δ ∈ Finset.Icc 1 r, ∑ ε ∈ Finset.Icc 1 (m - r),
          if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) * (aFn δ * bFn ε) else 0 := by
      rw [hpart₁]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hpart₃ := sum_Icc_filter_fiber ((blkUnion n k r (m - 1)).powersetCard (l - j))
        (Finset.Icc 1 (m - r)) εOf hε_mem
      have hswap : (∑ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
          ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
            (#(Ineg.filter fun i : ZMod m ↦
              C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
          ∑ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
            ∑ ε ∈ Finset.Icc 1 (m - r),
              ∑ C₃ ∈ ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter (fun C₃ ↦ εOf C₃ = ε),
                (#(Ineg.filter fun i : ZMod m ↦
                  C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) :=
        Finset.sum_congr rfl fun C₁ _ ↦ hpart₃ _
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε hε ↦ ?_
      obtain ⟨hδ1, hδr⟩ := Finset.mem_Icc.mp hδ
      obtain ⟨hε1, hεmr⟩ := Finset.mem_Icc.mp hε
      have hconst_pair : ∀ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter
          (fun C₁ ↦ δOf C₁ = δ),
          ∀ C₃ ∈ ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter (fun C₃ ↦ εOf C₃ = ε),
          (#(Ineg.filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) =
            if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) else 0 := by
        intro C₁ hC₁ C₃ hC₃
        obtain ⟨hC₁m, hδC₁⟩ := Finset.mem_filter.mp hC₁
        obtain ⟨hC₃m, hεC₃⟩ := Finset.mem_filter.mp hC₃
        have h1 : (occ C₁).Nonempty := Finset.image_nonempty.mpr
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hC₁m).2]; omega))
        have h3 : (occ C₃).Nonempty := Finset.image_nonempty.mpr
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hC₃m).2]; omega))
        dsimp only [δOf] at hδC₁; rw [dite_eq_left h1] at hδC₁
        dsimp only [εOf] at hεC₃; rw [dite_eq_left h3] at hεC₃
        have hmin_lt : (occ C₃).min' h3 < m := by
          obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h3)
          rw [← hEq]
          have := (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
            ((Finset.mem_powersetCard.mp hC₃m).1 hx))).2
          omega
        rw [hiff_neg C₁ hC₁m C₃ hC₃m h1 h3, Nat.card_Icc]
        by_cases hsum_r : δ + ε ≤ r
        · rw [ite_eq_left hsum_r]; congr 1; omega
        · rw [ite_eq_right hsum_r]
          rw [show r - (m - (occ C₃).min' h3) + 1 - ((occ C₁).max' h1 + 1) = 0 by omega,
            Nat.cast_zero]
      have hcard₁ : (#(((blkUnion n k 0 (r - 1)).powersetCard j).filter
          (fun C₁ ↦ δOf C₁ = δ)) : ℝ) = aFn δ := by
        have hfilt : ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ) =
            ((blkUnion n k 0 (δ - 1)).powersetCard j |>.filter fun C₁ ↦
              ¬ Disjoint C₁ (gBlock n g ((δ - 1 : ℕ) : ZMod m))) := by
          ext C₁
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hCU, hCc⟩, hδeq⟩
            have h1 : (occ C₁).Nonempty := Finset.image_nonempty.mpr
              (Finset.card_pos.mp (by rw [hCc]; omega))
            dsimp only [δOf] at hδeq; rw [dite_eq_left h1] at hδeq
            have hmax_eq : (occ C₁).max' h1 = δ - 1 := by omega
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_occ : (blockEquiv n g hg x).1.val ∈ occ C₁ :=
                Finset.mem_image.mpr ⟨x, hx, rfl⟩
              have hx_ge := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨hx_ge.1, hmax_eq ▸ Finset.le_max' _ _ hx_occ⟩
            · exact (hnot_disj C₁ (by omega)).mpr
                (hmax_eq ▸ Finset.max'_mem _ h1)
          · rintro ⟨⟨hCU, hCc⟩, hdisj⟩
            have hmem := (hnot_disj C₁ (by omega)).mp hdisj
            have h1 : (occ C₁).Nonempty := ⟨δ - 1, hmem⟩
            have hmax : (occ C₁).max' h1 = δ - 1 := le_antisymm
              (Finset.max'_le (occ C₁) h1 (δ - 1) fun u hu ↦ by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
                exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                  (hCU hx))).2)
              (Finset.le_max' _ _ hmem)
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_icc := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩
            · dsimp only [δOf]; rw [dite_eq_left h1, hmax]; omega
        rw [hfilt, hmeet1 _ _ _ _ (Nat.zero_le (δ - 1)) (by omega)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)]
        rw [show δ - 1 + 1 - 0 = δ by omega, Nat.sub_zero, Nat.sub_mul, one_mul]
      have hcard₃ : (#(((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
          (fun C₃ ↦ εOf C₃ = ε)) : ℝ) = bFn ε := by
        have hfilt : ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
            (fun C₃ ↦ εOf C₃ = ε) =
            ((blkUnion n k (m - ε) (m - 1)).powersetCard (l - j) |>.filter fun C₃ ↦
              ¬ Disjoint C₃ (gBlock n g ((m - ε : ℕ) : ZMod m))) := by
          ext C₃
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hCU, hCc⟩, hεeq⟩
            have h3 : (occ C₃).Nonempty := Finset.image_nonempty.mpr
              (Finset.card_pos.mp (by rw [hCc]; omega))
            dsimp only [εOf] at hεeq; rw [dite_eq_left h3] at hεeq
            have hmin_lt : (occ C₃).min' h3 < m := by
              obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h3)
              rw [← hEq]
              have := (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))).2
              omega
            have hmin_eq : (occ C₃).min' h3 = m - ε := by omega
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_occ : (blockEquiv n g hg x).1.val ∈ occ C₃ :=
                Finset.mem_image.mpr ⟨x, hx, rfl⟩
              have hx_le := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨hmin_eq ▸ Finset.min'_le _ _ hx_occ, hx_le.2⟩
            · exact (hnot_disj C₃ (by omega)).mpr
                (hmin_eq ▸ Finset.min'_mem _ h3)
          · rintro ⟨⟨hCU, hCc⟩, hdisj⟩
            have hmem := (hnot_disj C₃ (by omega)).mp hdisj
            have h3 : (occ C₃).Nonempty := ⟨m - ε, hmem⟩
            have hmin : (occ C₃).min' h3 = m - ε := le_antisymm
              (Finset.min'_le _ _ hmem) (Finset.le_min' (occ C₃) h3 (m - ε) fun u hu ↦ by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
                exact (Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                  (hCU hx))).1)
            refine ⟨⟨fun x hx ↦ (hmem_blk _ _ (by omega) x).mpr ?_, hCc⟩, ?_⟩
            · have hx_icc := Finset.mem_Icc.mp ((hmem_blk _ _ (by omega) x).mp
                (hCU hx))
              exact Finset.mem_Icc.mpr ⟨by omega, hx_icc.2⟩
            · dsimp only [εOf]; rw [dite_eq_left h3, hmin]; omega
        rw [hfilt, hmeet1 _ _ _ _ (by omega : m - ε ≤ m - 1) (by omega)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
        rw [show m - 1 + 1 - (m - ε) = ε by omega, show m - 1 - (m - ε) = ε - 1 by omega,
          Nat.sub_mul, one_mul]
      calc
        ∑ C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
            ∑ C₃ ∈ ((blkUnion n k r (m - 1)).powersetCard (l - j)).filter (fun C₃ ↦ εOf C₃ = ε),
              (#(Ineg.filter fun i : ZMod m ↦
                C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)
            = ∑ _C₁ ∈ ((blkUnion n k 0 (r - 1)).powersetCard j).filter (fun C₁ ↦ δOf C₁ = δ),
                (#(((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
                  (fun C₃ ↦ εOf C₃ = ε)) : ℝ) *
                  (if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun C₁ hC₁ ↦ ?_
              rw [Finset.sum_congr rfl (fun C₃ hC₃ ↦ hconst_pair C₁ hC₁ C₃ hC₃), Finset.sum_const,
                nsmul_eq_mul]
        _ = (if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) else 0) *
              ((#(((blkUnion n k 0 (r - 1)).powersetCard j).filter
                  (fun C₁ ↦ δOf C₁ = δ)) : ℝ) *
                (#(((blkUnion n k r (m - 1)).powersetCard (l - j)).filter
                  (fun C₃ ↦ εOf C₃ = ε)) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = if δ + ε ≤ r then ((r - (δ + ε) + 1 : ℕ) : ℝ) * (aFn δ * bFn ε) else 0 := by
              rw [hcard₁, hcard₃]; split_ifs <;> ring
    rw [hsum_all]
    exact sum_Icc_δ_ε_reidx h2r.le aFn bFn
  have hdouble_sum : (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
      ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
        (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
      2 * S₀ := by
    have hsplit_sum : (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
        ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
          (#((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) =
        (∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
          ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
            (#(Ipos.filter fun i : ZMod m ↦
              C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ)) +
        ∑ C₁ ∈ (blkUnion n k 0 (r - 1)).powersetCard j,
          ∑ C₃ ∈ (blkUnion n k r (m - 1)).powersetCard (l - j),
            (#(Ineg.filter fun i : ZMod m ↦
              C₁ ∪ C₃ ⊆ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C₁ hC₁ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun C₃ hC₃ ↦ by
          exact_mod_cast hi_split C₁ hC₁ C₃ hC₃
    rw [hsplit_sum, hpos_sum, hneg_sum, two_mul]
  rw [hdouble_sum] at hmulR
  have hden_ne : (g.factorial : ℝ) ^ m ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g))
  have hS_rew : (∑ d ∈ Finset.Icc 1 r, ((k / g : ℝ) - (d : ℝ) + 1) *
      ∑ δ ∈ Finset.Icc 1 (d - 1), aFn δ * bFn (d - δ)) = S₀ :=
    Finset.sum_congr rfl fun d _ ↦ by rw [hr_div]
  change (bCoeff n k l j : ℝ) =
    ((j.factorial : ℝ) * ((l - j).factorial : ℝ) * ((k - j).factorial : ℝ) *
      ((n - k - l + j).factorial : ℝ) / (g.factorial : ℝ) ^ m) *
      ∑ d ∈ Finset.Icc 1 r, ((k / g : ℝ) - (d : ℝ) + 1) *
        ∑ δ ∈ Finset.Icc 1 (d - 1), aFn δ * bFn (d - δ)
  rw [hS_rew, div_mul_eq_mul_div, eq_div_iff hden_ne]
  linarith

end Papers.arxiv_2501_07269
