module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.ColoringTools

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Errata for Printed Statements in `arXiv:2511.10813`

Explicit, machine-checked counterexamples under standard Lean axioms for the seven printed errata
in Section 4 of `arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable graph*).

## Main declarations

* `erratum_thm4_6_iii_pos_sign`: Theorem 4.6(3)(iii) at `+3k` (`k = 1`), `χ = 3 ≠ 4`.
* `erratum_thm4_6_iv_neg_sign`: Theorem 4.6(3)(iv) at `-3k` (`k = 2`), `χ = 3 ≠ 4`.
* `erratum_thm4_6_k_zero_loops`: Theorem 4.6(3)(i), (ii), (v) at `k = 0` have loops (`χ ≤ 3`).
* `erratum_thm4_6_vi_k_one_a_one`: Theorem 4.6(3)(vi) at `k = 1`, `a = 1` has loops (`χ = 2`).
* `erratum_lem4_9_zero_y42`: Lemma 4.9 without `y_{42} ≠ 0` admits `χ = 4 ≠ 3`.
* `erratum_def4_10_A34_typo`: printed `A_{3,4}` annihilates row 1, unlike `collapseMatrix34`.
* `erratum_prop4_11_rank_one`: Proposition 4.11 fails for rank-1 loopless matrices.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

private theorem mHNF_not_hasLoops_chi3 {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = -1)
    (h11_even : Even (M 1 1)) (h11_ne : M 1 1 ≠ 0) (h20_ne : M 2 0 ≠ 0)
    (hmod : M 1 1 ≡ M 2 1 [ZMOD 3]) (hle2 : M 1 1 ≤ M 2 1) (habs : |M 1 1| ≤ |M 2 1|)
    (hlb : -|M 1 1| ≤ -2) (α : Fin 3 → ℚ)
    (hα : ∀ i : Fin 3, (1 : ℚ) / 3 ≤ α i ∧ α i ≤ 2 / 3)
    (hint : ∀ j : Fin 2, ∃ z : ℤ, ∑ i : Fin 3, (M i j : ℚ) * α i = z)
    (j₀ : Fin 2) (hodd : ¬ Even (∑ i : Fin 3, M i j₀)) :
    IsModifiedHNF M ∧ ¬ HasLoops M ∧ (sacgGraph M).chromaticNumber = 3 := by
  have hHNF : IsModifiedHNF M :=
    ⟨(hasNoZeroRows_iff M).mpr fun i ↦ ⟨0, by
       fin_cases i <;> [exact ne_of_eq_of_ne h00 (by norm_num);
         exact ne_of_eq_of_ne h10 (by norm_num); exact h20_ne]⟩,
     (hasNoZeroCols_iff M).mpr fun j ↦ by
       fin_cases j <;> [exact ⟨0, ne_of_eq_of_ne h00 (by norm_num)⟩; exact ⟨1, h11_ne⟩],
     h00 ▸ by norm_num, h01, Or.inr hmod, hle2, habs,
     by split_ifs; rw [h10]; exact ⟨hlb, by norm_num⟩⟩
  have hnoloop : ¬ HasLoops M := by
    rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
    dsimp only [Matrix.mulVec, dotProduct] at h0 h1 h2
    rw [Fin.sum_univ_two] at h0 h1 h2; rw [h00, h01] at h0; rw [h10] at h1
    have hdvd : (2 : ℤ) ∣ M 1 1 * u 1 :=
      dvd_mul_of_dvd_left (even_iff_two_dvd.mp h11_even) (u 1)
    fin_cases i <;> norm_num [Pi.single_apply] at h0 h1 h2
    · rw [show M 1 1 * u 1 = 1 by linarith] at hdvd; norm_num at hdvd
    · rw [show M 1 1 * u 1 = 1 by linarith] at hdvd; norm_num at hdvd
    · have hu0 : u 0 = 0 := by linarith
      rw [hu0] at h1; norm_num at h1
      have hu1 : u 1 = 0 := h1.resolve_left h11_ne
      rw [hu0, hu1] at h2; norm_num at h2
  have hle3 : (sacgGraph M).chromaticNumber ≤ 3 := by
    simpa only [show ((3 : ℕ) : ℕ∞) = 3 by rfl] using
      (colorable_three_of_rational_interval M α hα hint).chromaticNumber_le
  have hnot2 : ¬ (sacgGraph M).IsBipartite := by
    rw [isBipartite_iff_even_colSum M hnoloop]; exact fun heven ↦ hodd (heven j₀)
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnot2
  rcases le_or_gt (3 : ℕ∞) (sacgGraph M).chromaticNumber with hge3 | hlt3
  · exact ⟨hHNF, hnoloop, le_antisymm hle3 hge3⟩
  · exact absurd (Order.le_of_lt_add_one (by
      simpa only [show (2 : ℕ∞) + 1 = 3 by norm_num] using hlt3)) hnot2

private theorem colorable_of_zmod_hom_or_loop {m r N : ℕ} [NeZero N]
    (M : Matrix (Fin m) (Fin r) ℤ) (u : Fin m → ZMod N)
    (hu : ∀ i : Fin m, Pi.single i (1 : ℤ) ∈ heubergerSubgroup M ∨ u i ≠ 0)
    (horth : ∀ j : Fin r, ∑ i : Fin m, (M i j : ZMod N) * u i = 0) :
    (sacgGraph M).Colorable N := by
  let f : (Fin m → ℤ) →+ ZMod N :=
    { toFun := fun v ↦ ∑ i : Fin m, (v i : ZMod N) * u i
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hker : heubergerSubgroup M ≤ f.ker := by
    rintro _ ⟨w, rfl⟩; rw [AddMonoidHom.mem_ker]; change f (M *ᵥ w) = 0
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfac : (∑ i : Fin m, (M i j : ZMod N) * (w j : ZMod N) * u i) =
        (w j : ZMod N) * ∑ i : Fin m, (M i j : ZMod N) * u i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, horth j, mul_zero]
  let c := QuotientAddGroup.lift (heubergerSubgroup M) f hker
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨(c x).val, ZMod.val_lt (c x)⟩) ?_⟩
  intro x y hadj hcol; rw [sacgGraph_adj_iff] at hadj
  have hdiff0 : c (-x + y) = 0 := by
    rw [map_add, map_neg, ZMod.val_injective N (congrArg Fin.val hcol), neg_add_cancel]
  rcases hadj with ⟨hne, i, hi | hi⟩ <;> rcases hu i with hmem | hui
  · exact hne (neg_add_eq_zero.mp (hi.trans ((QuotientAddGroup.eq_zero_iff _).mpr hmem)))
  · have hval : c (-x + y) = u i := by
      rw [hi]; change f (Pi.single i 1) = u i; simp [f, Pi.single_apply]
    exact hui (hdiff0 ▸ hval).symm
  · exact hne (neg_add_eq_zero.mp (hi.trans
      ((QuotientAddGroup.eq_zero_iff _).mpr ((heubergerSubgroup M).neg_mem hmem))))
  · have hval : c (-x + y) = -u i := by
      rw [hi]; change f (-Pi.single i 1) = -u i; simp [f, Pi.single_apply]
    exact hui (neg_eq_zero.mp (hdiff0 ▸ hval).symm)

private theorem chi_two_of_top_loop_equal_rows {M : Matrix (Fin 3) (Fin 2) ℤ}
    (hmem : Pi.single (0 : Fin 3) (1 : ℤ) ∈ heubergerSubgroup M)
    (hrow : ∀ j : Fin 2, M 1 j = M 2 j)
    (horth : ∀ j : Fin 2, ∑ i : Fin 3, (M i j : ZMod 2) * ![0, 1, 1] i = 0) :
    (sacgGraph M).chromaticNumber = 2 := by
  have hle : (sacgGraph M).chromaticNumber ≤ 2 := by
    simpa only [show ((2 : ℕ) : ℕ∞) = 2 by rfl] using
      (colorable_of_zmod_hom_or_loop M ![0, 1, 1]
        (fun i ↦ by fin_cases i <;> [exact Or.inl hmem; exact Or.inr (by decide);
          exact Or.inr (by decide)]) horth).chromaticNumber_le
  have hnotmem : Pi.single (1 : Fin 3) (1 : ℤ) ∉ heubergerSubgroup M := by
    rw [mem_heubergerSubgroup_iff]; rintro ⟨u, hu⟩
    have h1 := congrFun hu 1; have h2 := congrFun hu 2
    dsimp only [Matrix.mulVec, dotProduct] at h1 h2; rw [Fin.sum_univ_two] at h1 h2
    rw [hrow 0, hrow 1] at h1; norm_num [Pi.single_apply] at h1 h2; omega
  exact le_antisymm hle (SimpleGraph.two_le_chromaticNumber_of_adj ((sacgGraph_adj_iff M _ _).mpr
    ⟨fun e ↦ hnotmem ((QuotientAddGroup.eq_zero_iff _).mp e.symm), 1, Or.inl (by simp)⟩))

private theorem single_zero_mem_of_col0 {M : Matrix (Fin 3) (Fin 2) ℤ}
    (h0 : M 0 0 = 1) (h1 : M 1 0 = 0) (h2 : M 2 0 = 0) :
    Pi.single (0 : Fin 3) (1 : ℤ) ∈ heubergerSubgroup M := by
  rw [mem_heubergerSubgroup_iff]; refine ⟨![1, 0], ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, h2]

/-- Counterexample to the printed `+3k` sign choice in Theorem 4.6(3)(iii) (`k = 1`):
the matrix has no loops and is in modified HNF, yet its SACG has chromatic number `3`. -/
theorem erratum_thm4_6_iii_pos_sign :
    let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, 2], ![2, 5]]
    IsModifiedHNF M ∧ ¬ HasLoops M ∧ (sacgGraph M).chromaticNumber = 3 := by
  intro M
  refine mHNF_not_hasLoops_chi3 (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    ⟨1, by norm_num [M]⟩ (by norm_num [M]) (by norm_num [M]) (by norm_num [M, Int.ModEq])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) ![2 / 5, 1 / 3, 7 / 15]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun j ↦ by fin_cases j <;> [exact ⟨1, by norm_num [M, Fin.sum_univ_three]⟩;
      exact ⟨3, by norm_num [M, Fin.sum_univ_three]⟩])
    1 (by rw [Fin.sum_univ_three]; norm_num [M]; decide)

/-- Counterexample to the printed `-3k` sign choice in Theorem 4.6(3)(iv) (`k = 2`):
the matrix has no loops and is in modified HNF, yet its SACG has chromatic number `3`. -/
theorem erratum_thm4_6_iv_neg_sign :
    let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, -2], ![-7, 4]]
    IsModifiedHNF M ∧ ¬ HasLoops M ∧ (sacgGraph M).chromaticNumber = 3 := by
  intro M
  refine mHNF_not_hasLoops_chi3 (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    ⟨-1, by norm_num [M]⟩ (by norm_num [M]) (by norm_num [M]) (by norm_num [M, Int.ModEq])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) ![2 / 3, 35 / 54, 31 / 54]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun j ↦ by fin_cases j <;> [exact ⟨-4, by norm_num [M, Fin.sum_univ_three]⟩;
      exact ⟨1, by norm_num [M, Fin.sum_univ_three]⟩])
    0 (by rw [Fin.sum_univ_three]; norm_num [M]; decide)

/-- Counterexamples showing Theorem 4.6(3)(i), (ii), and (v) fail at `k = 0`: all three matrices
have loops and chromatic numbers `2`, `2`, and `≤ 3`, respectively, rather than `4`. -/
theorem erratum_thm4_6_k_zero_loops :
    let M₁ : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 1], ![0, 1]]
    let M₂ : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1], ![0, -1]]
    let M₃ : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1], ![0, 2]]
    HasLoops M₁ ∧ HasLoops M₂ ∧ HasLoops M₃ ∧
      (sacgGraph M₁).chromaticNumber = 2 ∧
      (sacgGraph M₂).chromaticNumber = 2 ∧
      (sacgGraph M₃).chromaticNumber ≤ 3 := by
  intro M₁ M₂ M₃
  have hm₁ := single_zero_mem_of_col0 (M := M₁) rfl rfl rfl
  have hm₂ := single_zero_mem_of_col0 (M := M₂) rfl rfl rfl
  have hm₃ := single_zero_mem_of_col0 (M := M₃) rfl rfl rfl
  have hcol₃ : (sacgGraph M₃).Colorable 3 :=
    colorable_of_zmod_hom_or_loop M₃ ![0, 2, 1] (fun i ↦ by
      fin_cases i <;> [exact Or.inl hm₃; exact Or.inr (by decide); exact Or.inr (by decide)])
      (fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_three]; decide))
  exact ⟨(hasLoops_iff_mem M₁).mpr ⟨0, hm₁⟩, (hasLoops_iff_mem M₂).mpr ⟨0, hm₂⟩,
    (hasLoops_iff_mem M₃).mpr ⟨0, hm₃⟩,
    chi_two_of_top_loop_equal_rows hm₁ (fun j ↦ by fin_cases j <;> rfl)
      (fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_three]; decide)),
    chi_two_of_top_loop_equal_rows hm₂ (fun j ↦ by fin_cases j <;> rfl)
      (fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_three]; decide)),
    by simpa only [show ((3 : ℕ) : ℕ∞) = 3 by rfl] using hcol₃.chromaticNumber_le⟩

/-- Counterexample showing Theorem 4.6(3)(vi) at `k = 1`, `a = 1` fails modified HNF, has loops,
and has chromatic number `2` rather than `4`. -/
theorem erratum_thm4_6_vi_k_one_a_one :
    let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, 1], ![-1, 1]]
    ¬ IsModifiedHNF M ∧ HasLoops M ∧ (sacgGraph M).chromaticNumber = 2 := by
  intro M
  have hnotHNF : ¬ IsModifiedHNF M := fun h ↦ by have hlb := h.left_bound; norm_num [M] at hlb
  have hmem : Pi.single (0 : Fin 3) (1 : ℤ) ∈ heubergerSubgroup M := by
    rw [mem_heubergerSubgroup_iff]; refine ⟨![1, 1], ?_⟩
    ext i; fin_cases i <;>
      norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
  exact ⟨hnotHNF, (hasLoops_iff_mem M).mpr ⟨0, hmem⟩,
    chi_two_of_top_loop_equal_rows hmem (fun j ↦ by fin_cases j <;> rfl)
      (fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_three]; decide))⟩

/-- Counterexample to Lemma 4.9 (Tri-Triangle Lemma) when `y_{42} = 0` is not excluded:
the matrix is loopless with `M 3 1 = 0`, yet its SACG has chromatic number `4`. -/
theorem erratum_lem4_9_zero_y42 :
    let M : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of ![![1, 0], ![1, 2], ![1, 2], ![0, 0]]
    ¬ HasLoops M ∧ M 3 1 = 0 ∧ (sacgGraph M).chromaticNumber = 4 := by
  intro M
  have hnoloop : ¬ HasLoops M := by
    rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
    have h3 := congrFun hu 3; dsimp only [M, Matrix.mulVec, dotProduct] at h0 h1 h2 h3
    rw [Fin.sum_univ_two] at h0 h1 h2 h3
    fin_cases i <;> norm_num [Pi.single_apply] at h0 h1 h2 h3 <;> omega
  have hcol4 : (sacgGraph M).Colorable 4 := by
    let f : (Fin 4 → ℤ) →+ ZMod 2 × ZMod 2 :=
      { toFun := fun v ↦ (((v 0 + v 2 : ℤ) : ZMod 2), ((v 1 + v 2 + v 3 : ℤ) : ZMod 2))
        map_zero' := by simp
        map_add' := fun a b ↦ by ext <;> simp [add_add_add_comm] }
    have hker : heubergerSubgroup M ≤ f.ker := by
      rintro _ ⟨w, rfl⟩; rw [AddMonoidHom.mem_ker]; change f (M *ᵥ w) = 0
      have hw : (M *ᵥ w) 0 + (M *ᵥ w) 2 = 2 * (w 0 + w 1) ∧
          (M *ᵥ w) 1 + (M *ᵥ w) 2 + (M *ᵥ w) 3 = 2 * (w 0 + 2 * w 1) := by
        constructor <;> (norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
      have h2 : (2 : ZMod 2) = 0 := by decide
      ext
      · change (((M *ᵥ w) 0 + (M *ᵥ w) 2 : ℤ) : ZMod 2) = 0; rw [hw.1]; simp [h2]
      · change (((M *ᵥ w) 1 + (M *ᵥ w) 2 + (M *ᵥ w) 3 : ℤ) : ZMod 2) = 0; rw [hw.2]; simp [h2]
    let c := QuotientAddGroup.lift (heubergerSubgroup M) f hker
    refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨2 * (c x).1.val + (c x).2.val, by
      have := ZMod.val_lt (c x).1; have := ZMod.val_lt (c x).2; omega⟩) ?_⟩
    intro x y hadj hcol; rw [sacgGraph_adj_iff] at hadj
    have hv : 2 * (c x).1.val + (c x).2.val = 2 * (c y).1.val + (c y).2.val :=
      congrArg Fin.val hcol
    have := ZMod.val_lt (c x).1; have := ZMod.val_lt (c x).2
    have := ZMod.val_lt (c y).1; have := ZMod.val_lt (c y).2
    have hcxy : c x = c y :=
      Prod.ext (ZMod.val_injective 2 (by omega)) (ZMod.val_injective 2 (by omega))
    have hdiff0 : c (-x + y) = 0 := by rw [map_add, map_neg, hcxy, neg_add_cancel]
    have hfi : ∀ i : Fin 4, f (Pi.single i 1) ≠ 0 := fun i ↦ by fin_cases i <;> decide
    rcases hadj with ⟨_, i, hi | hi⟩
    · exact hfi i (by rw [← hdiff0, hi]; rfl)
    · have hneg : c (-x + y) = -f (Pi.single i 1) := by rw [hi, map_neg (sacgMk M), map_neg]; rfl
      exact hfi i (neg_eq_zero.mp (hneg.symm.trans hdiff0))
  have hle : (sacgGraph M).chromaticNumber ≤ 4 := by
    simpa only [show ((4 : ℕ) : ℕ∞) = 4 by rfl] using hcol4.chromaticNumber_le
  have hge : 4 ≤ (sacgGraph M).chromaticNumber := by
    let v₀ : sacgGroup M := 0; let v₁ := sacgMk M (Pi.single 0 1)
    let v₂ := sacgMk M (Pi.single 1 1); let v₃ := sacgMk M (-Pi.single 2 1)
    have hneq : ∀ i : Fin 4, sacgMk M (Pi.single i 1) ≠ 0 := fun i e ↦
      hnoloop ((hasLoops_iff_mem M).mpr ⟨i, (QuotientAddGroup.eq_zero_iff _).mp e⟩)
    have hadjP {x y : sacgGroup M} (i : Fin 4) (h : -x + y = sacgMk M (Pi.single i 1)) :=
      (sacgGraph_adj_iff M _ _).mpr ⟨fun e ↦ hneq i (by rw [← h, e, neg_add_cancel]), i, Or.inl h⟩
    have hadjN {x y : sacgGroup M} (i : Fin 4) (h : -x + y = sacgMk M (-Pi.single i 1)) :=
      (sacgGraph_adj_iff M _ _).mpr
        ⟨fun e ↦ hneq i (neg_eq_zero.mp (by rw [← map_neg (sacgMk M), ← h, e, neg_add_cancel])),
         i, Or.inr h⟩
    have hrel (u : Fin 2 → ℤ) {x y z : Fin 4 → ℤ} (h : M *ᵥ u = -(-x + y) + z) :
        -sacgMk M x + sacgMk M y = sacgMk M z := by
      rw [← map_neg, ← map_add]; exact QuotientAddGroup.eq.mpr ⟨u, h⟩
    have h01 := hadjP (x := v₀) (y := v₁) 0 (by simp [v₀, v₁])
    have h02 := hadjP (x := v₀) (y := v₂) 1 (by simp [v₀, v₂])
    have h03 := hadjN (x := v₀) (y := v₃) 2 (by simp [v₀, v₃])
    have h12 := hadjN (x := v₁) (y := v₂) 2 (hrel ![1, -1] (by ext k; fin_cases k <;>
      norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]))
    have h13 := hadjP (x := v₁) (y := v₃) 1 (hrel ![1, 0] (by ext k; fin_cases k <;>
      norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]))
    have h23 := hadjP (x := v₂) (y := v₃) 0 (hrel ![1, 0] (by ext k; fin_cases k <;>
      norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]))
    let verts : Fin 4 → sacgGroup M := ![v₀, v₁, v₂, v₃]
    have hadj : ∀ a b : Fin 4, a ≠ b → (sacgGraph M).Adj (verts a) (verts b) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact h01 | exact h02 | exact h03 | exact h12 |
          exact h13 | exact h23 | exact h01.symm | exact h02.symm | exact h03.symm |
          exact h12.symm | exact h13.symm | exact h23.symm
    have hnot3 : ¬ (sacgGraph M).Colorable 3 := fun ⟨κ⟩ ↦ by
      have hcard := Fintype.card_le_of_injective (fun a : Fin 4 ↦ κ (verts a))
        fun a b hab ↦ by by_contra hne; exact κ.valid (hadj a b hne) hab
      norm_num at hcard
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable] at hnot3
    have h3lt : (3 : ℕ∞) < (sacgGraph M).chromaticNumber :=
      lt_of_not_ge (by simpa only [show ((3 : ℕ) : ℕ∞) = 3 by rfl] using hnot3)
    simpa only [show (3 : ℕ∞) + 1 = 4 by norm_num] using Order.add_one_le_of_lt h3lt
  exact ⟨hnoloop, by norm_num [M], le_antisymm hle hge⟩

/-- Counterexample showing the printed matrix `A_{3,4}` in Definition 4.10 fails to preserve row
2 (`index 1`) of a `4 × 2` matrix, unlike `collapseMatrix34`. -/
theorem erratum_def4_10_A34_typo :
    let A34_printed : Matrix (Fin 3) (Fin 4) ℤ :=
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 1]]
    let M : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 0]]
    (A34_printed * M) 1 0 ≠ M 1 0 ∧ A34_printed * M = 0 ∧ (collapseMatrix34 * M) 1 0 = M 1 0 := by
  intro A34_printed M
  refine ⟨?_, ?_, ?_⟩
  · norm_num [A34_printed, M, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A34_printed, M, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [collapseMatrix34_mul_row1]

private theorem not_zeroRow_and_not_mHNF_of_col_prop {N : Matrix (Fin 3) (Fin 2) ℤ}
    {s : Fin 2 → ℤ} (hs : s 0 ≠ 0 ∨ s 1 ≠ 0) (c : Fin 3 → ℤ) (hc : ∀ i : Fin 3, c i ≠ 0)
    (hN : ∀ (i : Fin 3) (j : Fin 2), N i j = c i * s j) :
    ¬ (¬ HasNoZeroRows N ∨ IsModifiedHNF N) := by
  rintro (hz | hm)
  · apply hz; rw [hasNoZeroRows_iff]; intro i
    rcases hs with hs0 | hs1
    · exact ⟨0, by rw [hN i 0]; exact mul_ne_zero (hc i) hs0⟩
    · exact ⟨1, by rw [hN i 1]; exact mul_ne_zero (hc i) hs1⟩
  · have hs1 : s 1 = 0 := (mul_eq_zero.mp (hN 0 1 ▸ hm.topRight_zero)).resolve_left (hc 0)
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff N).mp hm.noZeroCols 1
    exact hi (by simp [hN i 1, hs1])

/-- Counterexample showing Proposition 4.11 fails for rank-1 matrices with no zero rows, no
zero columns, and no loops. -/
theorem erratum_prop4_11_rank_one :
    let M : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of ![![2, 2], ![4, 4], ![6, 6], ![8, 8]]
    HasNoZeroRows M ∧ HasNoZeroCols M ∧ ¬ HasLoops M ∧
      ¬ ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
        IsSignedPermMatrix P ∧ IsUnimodular U ∧ IsPreModifiedHNF (P * M * U) := by
  intro M
  have hnoloop : ¬ HasLoops M := by
    rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
    have hi := congrFun hu i; dsimp only [M, Matrix.mulVec, dotProduct] at hi
    rw [Fin.sum_univ_two] at hi; fin_cases i <;> (norm_num [Pi.single_apply] at hi; omega)
  refine ⟨(hasNoZeroRows_iff M).mpr fun i ↦ ⟨0, by fin_cases i <;> norm_num [M]⟩,
    (hasNoZeroCols_iff M).mpr fun j ↦ ⟨0, by fin_cases j <;> norm_num [M]⟩, hnoloop, ?_⟩
  rintro ⟨P, U, hP, hU, hpre⟩
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  let r : Fin 4 → ℤ := fun k ↦ 2 * ((k : ℤ) + 1)
  let a : Fin 4 → ℤ := fun i ↦ ε i * r (σ i)
  have hMentry : ∀ (k : Fin 4) (j : Fin 2), M k j = r k := fun k j ↦ by
    fin_cases k <;> fin_cases j <;> norm_num [M, r]
  have ha_ne : ∀ i : Fin 4, a i ≠ 0 := fun i ↦ by
    have hr : r (σ i) ≠ 0 := by dsimp only [r]; omega
    rcases hε i with hs | hs <;> simp [a, hs, hr]
  have ha_sum_ne : ∀ {i₁ i₂ : Fin 4}, i₁ ≠ i₂ → a i₁ + a i₂ ≠ 0 := fun {i₁ i₂} hne hsum ↦ by
    have habs : r (σ i₁) = r (σ i₂) := by
      have h1 : 0 < r (σ i₁) := by dsimp only [r]; omega
      have h2 : 0 < r (σ i₂) := by dsimp only [r]; omega
      rcases hε i₁ with e1 | e1 <;> rcases hε i₂ with e2 | e2 <;>
        simp only [a, e1, e2, one_mul, neg_one_mul] at hsum <;> omega
    exact hne (σ.injective (Fin.ext (by dsimp only [r] at habs; omega)))
  let s : Fin 2 → ℤ := ![U 0 0 + U 1 0, U 0 1 + U 1 1]
  have hs : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
    by_contra hboth; rcases not_or.mp hboth with ⟨hs0, hs1⟩
    rw [not_not] at hs0 hs1; have hdet := (isUnimodular_fin2_iff U).mp hU
    rw [show U 0 0 * U 1 1 - U 0 1 * U 1 0 = s 0 * U 1 1 - U 1 0 * s 1 by simp [s]; ring,
      hs0, hs1] at hdet; norm_num at hdet
  have hPMU (i : Fin 4) (j : Fin 2) :
      ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) * M * U) i j = a i * s j := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hrow (c : Fin 2) :
        ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) * M) i c = a i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [a, hMentry (σ i) c]
      · intro k _ hk; simp [hk]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hrow 0, hrow 1, ← mul_add]; fin_cases j <;> rfl
  rw [isPreModifiedHNF_iff] at hpre
  rcases hpre with ⟨h12, _⟩ | h23 | h34
  · refine not_zeroRow_and_not_mHNF_of_col_prop hs ![a 0 + a 1, a 2, a 3]
      (fun i ↦ by fin_cases i <;> [exact ha_sum_ne (by decide); exact ha_ne 2; exact ha_ne 3])
      (fun i j ↦ by (fin_cases i <;> simp [hPMU]); ring) h12
  · refine not_zeroRow_and_not_mHNF_of_col_prop hs ![a 0, a 1 + a 2, a 3]
      (fun i ↦ by fin_cases i <;> [exact ha_ne 0; exact ha_sum_ne (by decide); exact ha_ne 3])
      (fun i j ↦ by (fin_cases i <;> simp [hPMU]); ring) h23
  · refine not_zeroRow_and_not_mHNF_of_col_prop hs ![a 0, a 1, a 2 + a 3]
      (fun i ↦ by fin_cases i <;> [exact ha_ne 0; exact ha_ne 1; exact ha_sum_ne (by decide)])
      (fun i j ↦ by (fin_cases i <;> simp [hPMU]); ring) h34

end Papers.arxiv_2511_10813
