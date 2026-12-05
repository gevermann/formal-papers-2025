module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.LowerBoundsCongruent
public import Papers.arxiv_2504_05861.LowerBoundsFaure
public import Papers.arxiv_2504_05861.LowerBoundsHalfspaces
public import Papers.arxiv_2504_05861.LowerBoundsLines

import Papers.arxiv_2504_05861.Elementary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower Bounds: Axis-Aligned Boxes, Hypercubes, and Theorem 5.4 (`arXiv:2504.05861`)

This module formalizes Lemma 5.3(g)–(h) and proves all parts of Theorem 5.4 (`thm:lb`) from
Section 5 of `arXiv:2504.05861`.

## Main results

* `lem_K22_g`: Lemma 5.3(g) — $n$ axis-aligned boxes in $\mathbb{R}^d$ whose intersection graph is
  bipartite, $K_{2,2}$-free, and has $\Omega(n (\log n / \log\log n)^{d-2})$ edges.
* `lem_K22_h`: Lemma 5.3(h) — $n$ red/blue congruent axis-aligned hypercubes in $\mathbb{R}^d$
  with $K_{2,2}$-free bipartite intersection graph of
  $\Omega(n (\log n / \log\log n)^{\lfloor d/2 \rfloor - 1})$ edges.
* `thm_lb_i`, `thm_lb_ii_tetrahedra`, `thm_lb_ii_cubes`, `thm_lb_iii`, `thm_lb_iv`, `thm_lb_v`:
  Theorem 5.4(i)–(v) — hop-spanner lower bounds for tetrahedra, congruent regular tetrahedra,
  congruent cubes, congruent balls in $\mathbb{R}^5$, axis-aligned boxes, and congruent
  axis-aligned hypercubes.
-/

public section

namespace Papers.arxiv_2504_05861

/-! ### 4. Lemma 5.3(g) & (h): Axis-Aligned Boxes and Congruent Hypercubes -/

/-- Helper comparing `log (n / 2) / log log (n / 2)` with `log n / log log n` for `n ≥ 18`. -/
private lemma log_ratio_div_two_ge {n : ℕ} (hn : 18 ≤ n) :
    (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      Real.log ((n / 2 : ℕ) : ℝ) / Real.log (Real.log ((n / 2 : ℕ) : ℝ)) := by
  let m : ℕ := n / 2
  have hm_ge9 : 9 ≤ m := by omega
  have hm_ge3 : 3 ≤ m := by omega
  have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
    have : n ≤ 3 * m := by omega
    exact_mod_cast this
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show m ≤ n by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hllm_pos : 0 < Real.log (Real.log (m : ℝ)) := log_log_pos_of_three_le hm_ge3
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le (by omega)
  have hll_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlogm_pos (Real.log_le_log (by positivity) hm_le_n)
  -- Since m ≥ 9, 3 ≤ m, so n ≤ 3 * m ≤ m^2, hence log n ≤ 2 * log m!
  have hn_le_m2 : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h3m : n ≤ 3 * m := by omega
    have : n ≤ m ^ 2 := by nlinarith
    exact_mod_cast this
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have := Real.log_le_log (by positivity) hn_le_m2
    rw [Real.log_pow] at this
    simpa using this
  calc (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
      = (Real.log (n : ℝ) / 2) / Real.log (Real.log (n : ℝ)) := by ring
    _ ≤ Real.log (m : ℝ) / Real.log (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hlln_pos.le
    _ ≤ Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) :=
        div_le_div_of_nonneg_left hlogm_pos.le hllm_pos hll_le

/-- **Lemma 5.3(g)** (`lem:K22`, `main.tex:856`): for every `d ≥ 2`, there exists `c > 0` such that
for every `n ≥ 3`, there exist `n` axis-aligned boxes in `ℝ^d` whose intersection graph is
bipartite, `K_{2,2}`-free, and has at least `c * n * (log n / log log n)^{d - 2}` edges. -/
theorem lem_K22_g (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ B : Fin n → AxisAlignedBox d,
        Function.Injective B ∧
        (∃ color : Fin n → Bool,
          ∀ i j, (intersectionGraph (fun k ↦ (B k).toSet)).Adj i j → color i ≠ color j) ∧
        IsK22Free (intersectionGraph (fun k ↦ (B k).toSet)) ∧
        c * (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2) ≤
          ((intersectionGraph (fun k ↦ (B k).toSet)).edgeSet.ncard : ℝ) := by
  obtain ⟨c₀, hc₀, hgrid⟩ := exists_box_grid_int (d - 1) (by omega)
  have hlog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := log_log_pos_of_three_le le_rfl
  let cSmall : ℝ :=
    1 / ((18 : ℝ) * (Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ))) ^ (d - 2) + 1)
  let cLarge : ℝ := (c₀ / 3) * (1 / 2 : ℝ) ^ (d - 2)
  have hcSmall_pos : 0 < cSmall := by
    have : 0 ≤ Real.log (18 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hcLarge_pos : 0 < cLarge := by positivity
  refine ⟨min cSmall cLarge, lt_min hcSmall_pos hcLarge_pos, fun n hn ↦ ?_⟩
  by_cases hn18 : n < 18
  · -- Small n ∈ [3, 18): box 0 = [0, 1]^d, box 1 = [1/2, 3/2]^d, box k ≥ 2 = [2*k, 2*k+1]^d
    let B : Fin n → AxisAlignedBox d := fun k ↦
      if k.1 = 0 then
        { lo := fun _ ↦ 0, hi := fun _ ↦ 1, le := fun _ ↦ by norm_num }
      else if k.1 = 1 then
        { lo := fun _ ↦ 1 / 2, hi := fun _ ↦ 3 / 2, le := fun _ ↦ by norm_num }
      else
        { lo := fun _ ↦ (2 * k.1 : ℝ), hi := fun _ ↦ (2 * k.1 + 1 : ℝ), le := fun _ ↦ by linarith }
    have hadj_iff : ∀ a b : Fin n, (intersectionGraph (fun k ↦ (B k).toSet)).Adj a b ↔
        (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) := by
      intro a b
      simp only [intersectionGraph_adj, AxisAlignedBox.nonempty_inter_iff]
      constructor
      · rintro ⟨hne, hall⟩
        have h0 := hall ⟨0, by omega⟩
        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
        · exact absurd (Fin.ext (ha0.trans hb0.symm)) hne
        · by_cases hb1 : b.1 = 1
          · exact Or.inl ⟨ha0, hb1⟩
          · simp only [B, ha0, hb0, hb1, ↓reduceIte] at h0
            have : (2 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast (show 2 ≤ b.1 by omega)
            have := le_trans (le_max_right _ _) (h0.trans (min_le_left _ _))
            linarith
        · by_cases ha1 : a.1 = 1
          · exact Or.inr ⟨ha1, hb0⟩
          · simp only [B, ha0, ha1, hb0, ↓reduceIte] at h0
            have : (2 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (show 2 ≤ a.1 by omega)
            have := le_trans (le_max_left _ _) (h0.trans (min_le_right _ _))
            linarith
        · by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
          · exact absurd (Fin.ext (ha1.trans hb1.symm)) hne
          · simp only [B, ha0, hb0, hb1, ↓reduceIte] at h0
            simp only [ha1, ↓reduceIte] at h0
            have : (2 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast (show 2 ≤ b.1 by omega)
            have := le_trans (le_max_right _ _) (h0.trans (min_le_left _ _))
            linarith
          · simp only [B, ha0, ha1, hb0, ↓reduceIte] at h0
            simp only [hb1, ↓reduceIte] at h0
            have : (2 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (show 2 ≤ a.1 by omega)
            have := le_trans (le_max_left _ _) (h0.trans (min_le_right _ _))
            linarith
          · simp only [B, ha0, ha1, hb0, hb1, ↓reduceIte] at h0
            have h1 := le_trans (le_max_left _ _) (h0.trans (min_le_right _ _))
            have h2 := le_trans (le_max_right _ _) (h0.trans (min_le_left _ _))
            have hab : a.1 ≠ b.1 := fun heq ↦ hne (Fin.ext heq)
            rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
            · have : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (b.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast hgt
              linarith
      · rintro (⟨ha0, hb1⟩ | ⟨ha1, hb0⟩)
        · refine ⟨fun h ↦ by have := congrArg Fin.val h; omega, fun _ ↦ ?_⟩
          simp [B, ha0, hb1]; norm_num
        · refine ⟨fun h ↦ by have := congrArg Fin.val h; omega, fun _ ↦ ?_⟩
          simp [B, ha1, hb0]; norm_num
    refine ⟨B, ?_, ⟨fun k ↦ decide (k.1 = 0), fun a b hab ↦ ?_⟩, ?_, ?_⟩
    · intro a b h
      have h0 := congrFun (congrArg AxisAlignedBox.lo h) ⟨0, by omega⟩
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · by_cases hb1 : b.1 = 1
        · simp [B, ha0, hb1] at h0
        · simp [B, ha0, hb0, hb1] at h0
      · by_cases ha1 : a.1 = 1
        · simp [B, ha1, hb0] at h0
        · simp [B, ha0, ha1, hb0] at h0
      · by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
        · exact Fin.ext (ha1.trans hb1.symm)
        · simp [B, ha1, hb0, hb1] at h0
          have : (2 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast (show 2 ≤ b.1 by omega)
          linarith
        · simp [B, ha0, ha1, hb1] at h0
          have : (2 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (show 2 ≤ a.1 by omega)
          linarith
        · simp only [B, ha0, ha1, hb0, hb1, ↓reduceIte, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
            or_false, Nat.cast_inj] at h0
          exact Fin.ext h0
    · rw [hadj_iff] at hab
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    · intro u₁ u₂ v₁ v₂ hu _ h11 _ h21 _
      rw [hadj_iff] at h11 h21
      rcases h11 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h21 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hu (Fin.ext (h1.trans h3.symm))
      · omega
      · omega
      · exact hu (Fin.ext (h1.trans h3.symm))
    · have h1edge : 1 ≤ (intersectionGraph (fun k ↦ (B k).toSet)).edgeSet.ncard := by
        refine Nat.succ_le_iff.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
        refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
        exact (hadj_iff ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl ⟨rfl, rfl⟩)
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (18 : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hn18.le)
      have hll_ge : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (Real.log_pos (by norm_num))
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
      have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
      have hlog18_nn : 0 ≤ Real.log (18 : ℝ) := Real.log_nonneg (by norm_num)
      have hratio : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
          Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ)) := by
        calc Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
            ≤ Real.log (18 : ℝ) / Real.log (Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right hlogn_le hlln_pos.le
          _ ≤ Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ)) :=
              div_le_div_of_nonneg_left hlog18_nn hlog3_pos hll_ge
      have hprod_le : (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2) ≤
          (18 : ℝ) * (Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ))) ^ (d - 2) :=
        mul_le_mul (by exact_mod_cast hn18.le)
          (pow_le_pow_left₀ (by positivity) hratio (d - 2)) (by positivity) (by norm_num)
      have hcs : cSmall *
          ((n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2)) ≤ 1 := by
        dsimp only [cSmall]
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      calc min cSmall cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2)
          ≤ cSmall * ((n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ 1 := hcs
        _ ≤ ((intersectionGraph (fun k ↦ (B k).toSet)).edgeSet.ncard : ℝ) := by
            exact_mod_cast h1edge
  · -- Large n ≥ 18: lift (d - 1)-dimensional integer point-box grid of size m = n / 2 ≥ 9
    push Not at hn18
    let m : ℕ := n / 2
    have hm3 : 3 ≤ m := by omega
    obtain ⟨pts, lo, hi, hpts_inj, hbox_inj, hle, hK22, hinc⟩ := hgrid m hm3
    let B : Fin n → AxisAlignedBox d := fun k ↦
      if h1 : k.1 < m then
        let i : Fin m := ⟨k.1, h1⟩
        { lo := fun r ↦ if hr : r.1 < d - 1 then (pts i ⟨r.1, hr⟩ : ℝ) - 1 / 4 else 0
          hi := fun r ↦ if hr : r.1 < d - 1 then (pts i ⟨r.1, hr⟩ : ℝ) + 1 / 4 else (m : ℝ)
          le := fun r ↦ by split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) m] }
      else if h2 : k.1 < 2 * m then
        let j : Fin m := ⟨k.1 - m, by omega⟩
        { lo := fun r ↦ if hr : r.1 < d - 1 then (lo j ⟨r.1, hr⟩ : ℝ) else (j.1 : ℝ) + 1 / 2
          hi := fun r ↦ if hr : r.1 < d - 1 then (hi j ⟨r.1, hr⟩ : ℝ) else (j.1 : ℝ) + 3 / 4
          le := fun r ↦ by
            split_ifs with hr
            · exact Int.cast_le.mpr (hle j ⟨r.1, hr⟩)
            · linarith }
      else
        { lo := fun r ↦ if r.1 < d - 1 then 0 else -((k.1 + 5 : ℕ) : ℝ)
          hi := fun r ↦ if r.1 < d - 1 then 1 else -((k.1 + 4 : ℕ) : ℝ)
          le := fun r ↦ by
            split_ifs
            · norm_num
            · push_cast; linarith }
    have hlast_not : ¬ (⟨d - 1, by omega⟩ : Fin d).1 < d - 1 := by simp
    have hred_disj : ∀ (k₁ k₂ : Fin n) (h1 : k₁.1 < m) (h2 : k₂.1 < m),
        k₁ ≠ k₂ → ¬ ((B k₁).toSet ∩ (B k₂).toSet).Nonempty := by
      intro k₁ k₂ h1 h2 hne hinter
      rw [AxisAlignedBox.nonempty_inter_iff] at hinter
      have hpeq : pts ⟨k₁.1, h1⟩ = pts ⟨k₂.1, h2⟩ := by
        ext r
        have hr := hinter ⟨r.1, by omega⟩
        have hr_lt : (⟨r.1, by omega⟩ : Fin d).1 < d - 1 := r.2
        simp only [B, h1, h2, hr_lt, ↓reduceDIte] at hr
        have h1' := le_trans (le_max_left _ _) (hr.trans (min_le_right _ _))
        have h2' := le_trans (le_max_right _ _) (hr.trans (min_le_left _ _))
        have hi1 : pts ⟨k₁.1, h1⟩ r - pts ⟨k₂.1, h2⟩ r < 1 := by
          have : ((pts ⟨k₁.1, h1⟩ r - pts ⟨k₂.1, h2⟩ r : ℤ) : ℝ) < (1 : ℤ) := by
            push_cast; linarith
          exact_mod_cast this
        have hi2 : (-1 : ℤ) < pts ⟨k₁.1, h1⟩ r - pts ⟨k₂.1, h2⟩ r := by
          have : ((-1 : ℤ) : ℝ) < ((pts ⟨k₁.1, h1⟩ r - pts ⟨k₂.1, h2⟩ r : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        omega
      exact hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hpts_inj hpeq)))
    have hblue_disj : ∀ (k₁ k₂ : Fin n) (h1a : ¬ k₁.1 < m) (h1b : k₁.1 < 2 * m)
        (h2a : ¬ k₂.1 < m) (h2b : k₂.1 < 2 * m), k₁ ≠ k₂ →
        ¬ ((B k₁).toSet ∩ (B k₂).toSet).Nonempty := by
      intro k₁ k₂ h1a h1b h2a h2b hne hinter
      rw [AxisAlignedBox.nonempty_inter_iff] at hinter
      have hr := hinter ⟨d - 1, by omega⟩
      simp only [B, h1a, h1b, h2a, h2b, hlast_not, ↓reduceDIte] at hr
      have h1' := le_trans (le_max_left _ _) (hr.trans (min_le_right _ _))
      have h2' := le_trans (le_max_right _ _) (hr.trans (min_le_left _ _))
      have hneq : k₁.1 - m ≠ k₂.1 - m := by omega
      rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
      · have : ((k₁.1 - m : ℕ) : ℝ) + 1 ≤ ((k₂.1 - m : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      · have : ((k₂.1 - m : ℕ) : ℝ) + 1 ≤ ((k₁.1 - m : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith
    have hextra_disj : ∀ (k₁ k₂ : Fin n), ¬ k₁.1 < 2 * m → k₁ ≠ k₂ →
        ¬ ((B k₁).toSet ∩ (B k₂).toSet).Nonempty := by
      intro k₁ k₂ h1b hne hinter
      have h1a : ¬ k₁.1 < m := by omega
      rw [AxisAlignedBox.nonempty_inter_iff] at hinter
      have hr := hinter ⟨d - 1, by omega⟩
      by_cases h2a : k₂.1 < m
      · simp only [B, h1a, h1b, h2a, hlast_not, ↓reduceDIte] at hr
        have h1' := le_trans (le_max_right _ _) (hr.trans (min_le_left _ _))
        push_cast at h1'; linarith
      · by_cases h2b : k₂.1 < 2 * m
        · simp only [B, h1a, h1b, h2a, h2b, hlast_not, ↓reduceDIte] at hr
          have h1' := le_trans (le_max_right _ _) (hr.trans (min_le_left _ _))
          push_cast at h1'; linarith
        · simp only [B, h1a, h1b, h2a, h2b, hlast_not, ↓reduceDIte] at hr
          have h1' := le_trans (le_max_left _ _) (hr.trans (min_le_right _ _))
          have h2' := le_trans (le_max_right _ _) (hr.trans (min_le_left _ _))
          push_cast at h1' h2'
          have hneq : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
          -- Actually k₁, k₂ ≥ 2*m and n = 2*m or 2*m + 1, so there is AT MOST ONE extra box!
          omega
    have hrb_iff : ∀ (i j : Fin m),
        ((B ⟨i.1, by omega⟩).toSet ∩ (B ⟨m + j.1, by omega⟩).toSet).Nonempty ↔
          ∀ r : Fin (d - 1), lo j r ≤ pts i r ∧ pts i r ≤ hi j r := by
      intro i j
      have hi1 : (⟨i.1, by omega⟩ : Fin n).1 < m := i.2
      have hj1 : ¬ (⟨m + j.1, by omega⟩ : Fin n).1 < m := by simp
      have hj2 : (⟨m + j.1, by omega⟩ : Fin n).1 < 2 * m := by dsimp; omega
      have hjidx : (⟨(m + j.1) - m, by omega⟩ : Fin m) = j := Fin.ext (by simp)
      rw [AxisAlignedBox.nonempty_inter_iff]
      constructor
      · intro hall r
        have hr := hall ⟨r.1, by omega⟩
        have hr_lt : (⟨r.1, by omega⟩ : Fin d).1 < d - 1 := r.2
        simp only [B, hi1, hj1, hj2, hr_lt, ↓reduceDIte, hjidx] at hr
        have h1' := le_trans (le_max_right _ _) (hr.trans (min_le_left _ _))
        have h2' := le_trans (le_max_left _ _) (hr.trans (min_le_right _ _))
        have hlo_int : lo j r < pts i r + 1 := by
          have : (lo j r : ℝ) < ((pts i r + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hhi_int : pts i r < hi j r + 1 := by
          have : (pts i r : ℝ) < ((hi j r + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · intro h r
        by_cases hr : r.1 < d - 1
        · simp only [B, hi1, hj1, hj2, hr, ↓reduceDIte, hjidx]
          have hpair := h ⟨r.1, hr⟩
          have h1 : (lo j ⟨r.1, hr⟩ : ℝ) ≤ (pts i ⟨r.1, hr⟩ : ℝ) := Int.cast_le.mpr hpair.1
          have h2 : (pts i ⟨r.1, hr⟩ : ℝ) ≤ (hi j ⟨r.1, hr⟩ : ℝ) := Int.cast_le.mpr hpair.2
          exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
        · simp only [B, hi1, hj1, hj2, hr, ↓reduceDIte, Nat.add_sub_cancel_left]
          have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
          exact max_le (le_min (by positivity) (by positivity))
            (le_min (by linarith) (by linarith))
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · -- Injectivity of B
      intro k₁ k₂ hBeq
      by_contra hne
      have hself : ((B k₁).toSet ∩ (B k₁).toSet).Nonempty := by
        rw [Set.inter_self]
        exact ⟨WithLp.toLp 2 (B k₁).lo,
          (AxisAlignedBox.mem_toSet _ _).mpr fun r ↦ ⟨le_rfl, (B k₁).le r⟩⟩
      by_cases h1a : k₁.1 < m <;> by_cases h2a : k₂.1 < m
      · exact hred_disj k₁ k₂ h1a h2a hne (by rwa [← hBeq])
      · by_cases h2b : k₂.1 < 2 * m
        · have hlast := congrFun (congrArg AxisAlignedBox.lo hBeq) ⟨d - 1, by omega⟩
          simp only [B, h1a, h2a, h2b, hlast_not, ↓reduceDIte] at hlast
          linarith [Nat.cast_nonneg (α := ℝ) (k₂.1 - m)]
        · exact hextra_disj k₂ k₁ h2b (Ne.symm hne) (by rw [← hBeq]; exact hself)
      · by_cases h1b : k₁.1 < 2 * m
        · have hlast := congrFun (congrArg AxisAlignedBox.lo hBeq) ⟨d - 1, by omega⟩
          simp only [B, h1a, h1b, h2a, hlast_not, ↓reduceDIte] at hlast
          linarith [Nat.cast_nonneg (α := ℝ) (k₁.1 - m)]
        · exact hextra_disj k₁ k₂ h1b hne (by rw [← hBeq]; exact hself)
      · by_cases h1b : k₁.1 < 2 * m
        · by_cases h2b : k₂.1 < 2 * m
          · exact hblue_disj k₁ k₂ h1a h1b h2a h2b hne (by rw [← hBeq]; exact hself)
          · exact hextra_disj k₂ k₁ h2b (Ne.symm hne) (by rw [← hBeq]; exact hself)
        · exact hextra_disj k₁ k₂ h1b hne (by rw [← hBeq]; exact hself)
    · -- Bipartite coloring
      refine ⟨fun k ↦ decide (k.1 < m), fun k₁ k₂ ⟨hne, hinter⟩ ↦ ?_⟩
      by_cases h1 : k₁.1 < m <;> by_cases h2 : k₂.1 < m
      · exact (hred_disj k₁ k₂ h1 h2 hne hinter).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · by_cases h1b : k₁.1 < 2 * m
        · by_cases h2b : k₂.1 < 2 * m
          · exact (hblue_disj k₁ k₂ h1 h1b h2 h2b hne hinter).elim
          · exact (hextra_disj k₂ k₁ h2b hne.symm (by rwa [Set.inter_comm])).elim
        · exact (hextra_disj k₁ k₂ h1b hne hinter).elim
    · -- K_{2,2}-free
      intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
      have hside : ∀ a b, (intersectionGraph (fun k ↦ (B k).toSet)).Adj a b →
          (a.1 < m ∧ m ≤ b.1 ∧ b.1 < 2 * m) ∨ (b.1 < m ∧ m ≤ a.1 ∧ a.1 < 2 * m) := by
        intro a b ⟨hne, hinter⟩
        by_cases ha1 : a.1 < m
        · by_cases hb1 : b.1 < m
          · exact (hred_disj a b ha1 hb1 hne hinter).elim
          · by_cases hb2 : b.1 < 2 * m
            · exact Or.inl ⟨ha1, by omega, hb2⟩
            · exact (hextra_disj b a hb2 hne.symm (by rwa [Set.inter_comm])).elim
        · by_cases ha2 : a.1 < 2 * m
          · by_cases hb1 : b.1 < m
            · exact Or.inr ⟨hb1, by omega, ha2⟩
            · by_cases hb2 : b.1 < 2 * m
              · exact (hblue_disj a b ha1 ha2 hb1 hb2 hne hinter).elim
              · exact (hextra_disj b a hb2 hne.symm (by rwa [Set.inter_comm])).elim
          · exact (hextra_disj a b ha2 hne hinter).elim
      rcases hside u₁ v₁ h11 with ⟨hu1, hv1a, hv1b⟩ | ⟨hv1, hu1a, hu1b⟩
      · have hu2 : u₂.1 < m := by
          rcases hside u₂ v₁ h21 with ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact h
          · omega
        have hv2 : m ≤ v₂.1 ∧ v₂.1 < 2 * m := by
          rcases hside u₁ v₂ h12 with ⟨_, ha, hb⟩ | ⟨h, _, _⟩
          · exact ⟨ha, hb⟩
          · omega
        let i₁ : Fin m := ⟨u₁.1, hu1⟩; let i₂ : Fin m := ⟨u₂.1, hu2⟩
        let j₁ : Fin m := ⟨v₁.1 - m, by omega⟩; let j₂ : Fin m := ⟨v₂.1 - m, by omega⟩
        have hv1_eq : (⟨m + j₁.1, by omega⟩ : Fin n) = v₁ := Fin.ext (by simp [j₁]; omega)
        have hv2_eq : (⟨m + j₂.1, by omega⟩ : Fin n) = v₂ := Fin.ext (by simp [j₂]; omega)
        have hu1_eq : (⟨i₁.1, by omega⟩ : Fin n) = u₁ := Fin.ext rfl
        have hu2_eq : (⟨i₂.1, by omega⟩ : Fin n) = u₂ := Fin.ext rfl
        exact hK22 i₁ i₂ j₁ j₂
          (fun h ↦ hu (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
          (fun h ↦ hv (Fin.ext (by
            have := congrArg (Fin.val : Fin m → ℕ) h; simp [j₁, j₂] at this; omega)))
          ((hrb_iff i₁ j₁).mp (by rw [hu1_eq, hv1_eq]; exact h11.2))
          ((hrb_iff i₁ j₂).mp (by rw [hu1_eq, hv2_eq]; exact h12.2))
          ((hrb_iff i₂ j₁).mp (by rw [hu2_eq, hv1_eq]; exact h21.2))
          ((hrb_iff i₂ j₂).mp (by rw [hu2_eq, hv2_eq]; exact h22.2))
      · have hv2 : v₂.1 < m := by
          rcases hside u₁ v₂ h12 with ⟨h, _, _⟩ | ⟨h, _, _⟩
          · omega
          · exact h
        have hu2 : m ≤ u₂.1 ∧ u₂.1 < 2 * m := by
          rcases hside u₂ v₁ h21 with ⟨h, _, _⟩ | ⟨_, ha, hb⟩
          · omega
          · exact ⟨ha, hb⟩
        let i₁ : Fin m := ⟨v₁.1, hv1⟩; let i₂ : Fin m := ⟨v₂.1, hv2⟩
        let j₁ : Fin m := ⟨u₁.1 - m, by omega⟩; let j₂ : Fin m := ⟨u₂.1 - m, by omega⟩
        have hu1_eq : (⟨m + j₁.1, by omega⟩ : Fin n) = u₁ := Fin.ext (by simp [j₁]; omega)
        have hu2_eq : (⟨m + j₂.1, by omega⟩ : Fin n) = u₂ := Fin.ext (by simp [j₂]; omega)
        have hv1_eq : (⟨i₁.1, by omega⟩ : Fin n) = v₁ := Fin.ext rfl
        have hv2_eq : (⟨i₂.1, by omega⟩ : Fin n) = v₂ := Fin.ext rfl
        exact hK22 i₁ i₂ j₁ j₂
          (fun h ↦ hv (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
          (fun h ↦ hu (Fin.ext (by
            have := congrArg (Fin.val : Fin m → ℕ) h; simp [j₁, j₂] at this; omega)))
          ((hrb_iff i₁ j₁).mp (by rw [hv1_eq, hu1_eq, Set.inter_comm]; exact h11.2))
          ((hrb_iff i₁ j₂).mp (by rw [hv1_eq, hu2_eq, Set.inter_comm]; exact h21.2))
          ((hrb_iff i₂ j₁).mp (by rw [hv2_eq, hu1_eq, Set.inter_comm]; exact h12.2))
          ((hrb_iff i₂ j₂).mp (by rw [hv2_eq, hu2_eq, Set.inter_comm]; exact h22.2))
    · -- Edge count bound
      classical
      let incSet := (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
        fun q ↦ ∀ r : Fin (d - 1), lo q.2 r ≤ pts q.1 r ∧ pts q.1 r ≤ hi q.2 r)
      let f : Fin m × Fin m → Sym2 (Fin n) := fun p ↦ s(⟨p.1.1, by omega⟩, ⟨m + p.2.1, by omega⟩)
      have hf_inj : Function.Injective f := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        simp only [f, Sym2.eq_iff, Fin.mk.injEq] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change i₁.1 = i₂.1 at h1
          change m + j₁.1 = m + j₂.1 at h2
          exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2))
        · change i₁.1 = m + j₂.1 at h1
          omega
      have hsub : (incSet.image f : Set (Sym2 (Fin n))) ⊆
          (intersectionGraph (fun k ↦ (B k).toSet)).edgeSet := by
        intro e he
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        refine ⟨by simp [Fin.ext_iff]; omega, (hrb_iff i j).mpr (Finset.mem_filter.mp hij).2⟩
      have hcard_le : incSet.card ≤ (intersectionGraph (fun k ↦ (B k).toSet)).edgeSet.ncard := by
        calc incSet.card = (incSet.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ = ((incSet.image f : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).ncard :=
              (Set.ncard_coe_finset _).symm
          _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hratio := log_ratio_div_two_ge hn18
      have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hm_ge : (n : ℝ) / 3 ≤ (m : ℝ) := by
        have : n ≤ 3 * m := by omega
        have : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
        linarith
      have hexp : d - 1 - 1 = d - 2 := by omega
      rw [hexp] at hinc
      calc min cSmall cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2)
          ≤ cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
              (by positivity)
        _ = c₀ * ((n : ℝ) / 3) *
            ((1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ^ (d - 2) := by
            dsimp only [cLarge]; rw [mul_pow]; ring
        _ ≤ c₀ * (m : ℝ) *
            (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) ^ (d - 2) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hm_ge hc₀.le)
              (pow_le_pow_left₀ (by positivity) hratio (d - 2)) (by positivity) (by positivity)
        _ ≤ (incSet.card : ℝ) := hinc
        _ ≤ ((intersectionGraph (fun k ↦ (B k).toSet)).edgeSet.ncard : ℝ) := by
            exact_mod_cast hcard_le

/-- **Lemma 5.3(h)** (`lem:K22`, `main.tex:857`): for every `d ≥ 2`, there exists `c > 0` such that
for every `n ≥ 3`, there exist `n` red/blue congruent axis-aligned hypercubes in `ℝ^d` whose
bipartite intersection graph is `K_{2,2}`-free and has at least
`c * n * (log n / log log n)^{⌊d / 2⌋ - 1}` edges. -/
theorem lem_K22_h (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ (n₁ n₂ : ℕ) (_ : n₁ + n₂ = n) (M : ℝ)
        (R : Fin n₁ → AxisAlignedBox d) (B : Fin n₂ → AxisAlignedBox d),
        0 < M ∧
        (∀ i, IsAxisAlignedHypercube (R i) M) ∧
        (∀ j, IsAxisAlignedHypercube (B j) M) ∧
        IsK22Free (bipartiteIntersectionGraph (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet)) ∧
        c * (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d / 2 - 1) ≤
          ((bipartiteIntersectionGraph (fun i ↦ (R i).toSet)
            (fun j ↦ (B j).toSet)).edgeSet.ncard : ℝ) := by
  let k : ℕ := d / 2
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨c₀, hc₀, hgrid⟩ := exists_box_grid_int k hk_pos
  have hlog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := log_log_pos_of_three_le le_rfl
  let cSmall : ℝ :=
    1 / ((18 : ℝ) * (Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ))) ^ (k - 1) + 1)
  let cLarge : ℝ := (c₀ / 3) * (1 / 2 : ℝ) ^ (k - 1)
  have hcSmall_pos : 0 < cSmall := by
    have : 0 ≤ Real.log (18 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hcLarge_pos : 0 < cLarge := by positivity
  refine ⟨min cSmall cLarge, lt_min hcSmall_pos hcLarge_pos, fun n hn ↦ ?_⟩
  by_cases hn18 : n < 18
  · -- Small n ∈ [3, 18): 1 red hypercube [0, 1]^d and n - 1 blue hypercubes (first [0, 1]^d,
    -- rest far away [2*(j+1), 2*(j+1)+1]^d), giving 1 edge and trivially K_{2,2}-free!
    let R : Fin 1 → AxisAlignedBox d := fun _ ↦
      { lo := fun _ ↦ 0, hi := fun _ ↦ 1, le := fun _ ↦ by norm_num }
    let B : Fin (n - 1) → AxisAlignedBox d := fun j ↦
      { lo := fun _ ↦ (2 * j.1 : ℝ), hi := fun _ ↦ (2 * j.1 + 1 : ℝ),
        le := fun _ ↦ by linarith }
    refine ⟨1, n - 1, by omega, 1, R, B, by norm_num,
      fun _ ↦ ⟨by norm_num, fun _ ↦ by norm_num⟩,
      fun j ↦ ⟨by norm_num, fun _ ↦ by dsimp [B]; ring⟩, ?_, ?_⟩
    · rw [bipartiteIntersectionGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
      intro i₁ i₂ _ _ hi
      exact absurd (Subsingleton.elim i₁ i₂) hi
    · have h1edge : 1 ≤ (bipartiteIntersectionGraph (fun i ↦ (R i).toSet)
          (fun j ↦ (B j).toSet)).edgeSet.ncard := by
        refine Nat.succ_le_iff.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
        refine ⟨s(Sum.inl 0, Sum.inr ⟨0, by omega⟩), ?_⟩
        change ((R 0).toSet ∩ (B ⟨0, by omega⟩).toSet).Nonempty
        rw [AxisAlignedBox.nonempty_inter_iff]
        intro _; simp [R, B]
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (18 : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hn18.le)
      have hll_ge : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (Real.log_pos (by norm_num))
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
      have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
      have hlog18_nn : 0 ≤ Real.log (18 : ℝ) := Real.log_nonneg (by norm_num)
      have hratio : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
          Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ)) := by
        calc Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
            ≤ Real.log (18 : ℝ) / Real.log (Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right hlogn_le hlln_pos.le
          _ ≤ Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ)) :=
              div_le_div_of_nonneg_left hlog18_nn hlog3_pos hll_ge
      have hprod_le : (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (k - 1) ≤
          (18 : ℝ) * (Real.log (18 : ℝ) / Real.log (Real.log (3 : ℝ))) ^ (k - 1) :=
        mul_le_mul (by exact_mod_cast hn18.le)
          (pow_le_pow_left₀ (by positivity) hratio (k - 1)) (by positivity) (by norm_num)
      have hcs : cSmall *
          ((n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (k - 1)) ≤ 1 := by
        dsimp only [cSmall]
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      calc min cSmall cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (k - 1)
          ≤ cSmall * ((n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (k - 1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ 1 := hcs
        _ ≤ _ := by exact_mod_cast h1edge
  · -- Large n ≥ 18: lift k = d / 2 point-box grid of size m = n / 2 into congruent hypercubes
    push Not at hn18
    let m : ℕ := n / 2
    have hm3 : 3 ≤ m := by omega
    obtain ⟨pts, lo, hi, _, _, hle, hK22, hinc⟩ := hgrid m hm3
    let n₁ : ℕ := m
    let n₂ : ℕ := n - m
    -- Choose M strictly larger than 2 * max(|pts|, |lo|, |hi|) + 2
    let Bmax : ℕ :=
      (Finset.univ.sup fun i : Fin m ↦ Finset.univ.sup fun r : Fin k ↦ (pts i r).natAbs) +
      (Finset.univ.sup fun j : Fin m ↦ Finset.univ.sup fun r : Fin k ↦
        (lo j r).natAbs + (hi j r).natAbs) + 2
    let M : ℝ := 2 * (Bmax : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    have hpts_abs : ∀ (i : Fin m) (r : Fin k), |(pts i r : ℝ)| ≤ (Bmax : ℝ) := by
      intro i r
      have h1 : (pts i r).natAbs ≤ Bmax := by
        have ha : (pts i r).natAbs ≤ Finset.univ.sup fun r' : Fin k ↦ (pts i r').natAbs :=
          Finset.le_sup (f := fun r' : Fin k ↦ (pts i r').natAbs) (Finset.mem_univ r)
        have hb : (Finset.univ.sup fun r' : Fin k ↦ (pts i r').natAbs) ≤
            Finset.univ.sup fun i' : Fin m ↦ Finset.univ.sup fun r' : Fin k ↦ (pts i' r').natAbs :=
          Finset.le_sup (f := fun i' : Fin m ↦ Finset.univ.sup fun r' : Fin k ↦ (pts i' r').natAbs)
            (Finset.mem_univ i)
        dsimp only [Bmax]; omega
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    have hlo_abs : ∀ (j : Fin m) (r : Fin k), |(lo j r : ℝ)| ≤ (Bmax : ℝ) := by
      intro j r
      have h1 : (lo j r).natAbs ≤ Bmax := by
        have ha : (lo j r).natAbs ≤ Finset.univ.sup fun r' : Fin k ↦
            (lo j r').natAbs + (hi j r').natAbs :=
          le_trans (Nat.le_add_right _ _)
            (Finset.le_sup (f := fun r' : Fin k ↦ (lo j r').natAbs + (hi j r').natAbs)
              (Finset.mem_univ r))
        have hb : (Finset.univ.sup fun r' : Fin k ↦ (lo j r').natAbs + (hi j r').natAbs) ≤
            Finset.univ.sup fun j' : Fin m ↦ Finset.univ.sup fun r' : Fin k ↦
              (lo j' r').natAbs + (hi j' r').natAbs :=
          Finset.le_sup (f := fun j' : Fin m ↦ Finset.univ.sup fun r' : Fin k ↦
            (lo j' r').natAbs + (hi j' r').natAbs) (Finset.mem_univ j)
        dsimp only [Bmax]; omega
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    have hhi_abs : ∀ (j : Fin m) (r : Fin k), |(hi j r : ℝ)| ≤ (Bmax : ℝ) := by
      intro j r
      have h1 : (hi j r).natAbs ≤ Bmax := by
        have ha : (hi j r).natAbs ≤ Finset.univ.sup fun r' : Fin k ↦
            (lo j r').natAbs + (hi j r').natAbs :=
          le_trans (Nat.le_add_left _ _)
            (Finset.le_sup (f := fun r' : Fin k ↦ (lo j r').natAbs + (hi j r').natAbs)
              (Finset.mem_univ r))
        have hb : (Finset.univ.sup fun r' : Fin k ↦ (lo j r').natAbs + (hi j r').natAbs) ≤
            Finset.univ.sup fun j' : Fin m ↦ Finset.univ.sup fun r' : Fin k ↦
              (lo j' r').natAbs + (hi j' r').natAbs :=
          Finset.le_sup (f := fun j' : Fin m ↦ Finset.univ.sup fun r' : Fin k ↦
            (lo j' r').natAbs + (hi j' r').natAbs) (Finset.mem_univ j)
        dsimp only [Bmax]; omega
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    let R : Fin n₁ → AxisAlignedBox d := fun i ↦
      { lo := fun c ↦
          if hc : c.1 < 2 * k then
            let r : Fin k := ⟨c.1 / 2, by omega⟩
            if c.1 % 2 = 0 then -(pts i r : ℝ) else (pts i r : ℝ)
          else 0
        hi := fun c ↦
          if hc : c.1 < 2 * k then
            let r : Fin k := ⟨c.1 / 2, by omega⟩
            if c.1 % 2 = 0 then -(pts i r : ℝ) + M else (pts i r : ℝ) + M
          else M
        le := fun c ↦ by split_ifs <;> linarith }
    let B : Fin n₂ → AxisAlignedBox d := fun j ↦
      if hj : j.1 < m then
        let jj : Fin m := ⟨j.1, hj⟩
        { lo := fun c ↦
            if hc : c.1 < 2 * k then
              let r : Fin k := ⟨c.1 / 2, by omega⟩
              if c.1 % 2 = 0 then -(lo jj r : ℝ) - M else (hi jj r : ℝ) - M
            else 0
          hi := fun c ↦
            if hc : c.1 < 2 * k then
              let r : Fin k := ⟨c.1 / 2, by omega⟩
              if c.1 % 2 = 0 then -(lo jj r : ℝ) else (hi jj r : ℝ)
            else M
          le := fun c ↦ by split_ifs <;> linarith }
      else
        { lo := fun _ ↦ 3 * M, hi := fun _ ↦ 4 * M, le := fun _ ↦ by linarith }
    have hRB_iff : ∀ (i : Fin n₁) (j : Fin n₂),
        ((R i).toSet ∩ (B j).toSet).Nonempty ↔
          ∃ hj : j.1 < m, ∀ r : Fin k, lo ⟨j.1, hj⟩ r ≤ pts i r ∧ pts i r ≤ hi ⟨j.1, hj⟩ r := by
      intro i j
      rw [AxisAlignedBox.nonempty_inter_iff]
      by_cases hj : j.1 < m
      · let jj : Fin m := ⟨j.1, hj⟩
        constructor
        · intro hall
          refine ⟨hj, fun r ↦ ?_⟩
          have hc0 := hall ⟨2 * r.1, by omega⟩
          have hc1 := hall ⟨2 * r.1 + 1, by omega⟩
          have hlt0 : 2 * r.1 < 2 * k := by omega
          have hlt1 : 2 * r.1 + 1 < 2 * k := by omega
          have hmod0 : (2 * r.1) % 2 = 0 := by omega
          have hmod1 : ¬ (2 * r.1 + 1) % 2 = 0 := by omega
          have hdiv0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
          have hdiv1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
          dsimp only [R, B] at hc0 hc1
          simp only [hj, hlt0, hmod0, hdiv0, ↓reduceDIte, ↓reduceIte] at hc0
          simp only [hj, hlt1, hmod1, hdiv1, ↓reduceDIte, ↓reduceIte] at hc1
          have h0' := le_trans (le_max_left _ _) (hc0.trans (min_le_right _ _))
          have h1' := le_trans (le_max_left _ _) (hc1.trans (min_le_right _ _))
          exact ⟨Int.cast_le (R := ℝ).mp (by linarith), Int.cast_le (R := ℝ).mp (by linarith)⟩
        · rintro ⟨_, hall⟩ c
          by_cases hc : c.1 < 2 * k
          · let r : Fin k := ⟨c.1 / 2, by omega⟩
            have hr := hall r
            have hpa := (abs_le.mp (hpts_abs i r))
            have hla := (abs_le.mp (hlo_abs jj r))
            have hha := (abs_le.mp (hhi_abs jj r))
            have h1 : (lo jj r : ℝ) ≤ (pts i r : ℝ) := Int.cast_le.mpr hr.1
            have h2 : (pts i r : ℝ) ≤ (hi jj r : ℝ) := Int.cast_le.mpr hr.2
            by_cases hmod : c.1 % 2 = 0
            · simp only [R, B, hj, hc, hmod, ↓reduceDIte, ↓reduceIte]
              dsimp only [M]
              exact max_le (le_min (by linarith) (by linarith))
                (le_min (by linarith) (by linarith))
            · simp only [R, B, hj, hc, hmod, ↓reduceDIte, ↓reduceIte]
              dsimp only [M]
              exact max_le (le_min (by linarith) (by linarith))
                (le_min (by linarith) (by linarith))
          · simp only [R, B, hj, hc, ↓reduceDIte]
            exact max_le (le_min hM_pos.le hM_pos.le) (le_min hM_pos.le hM_pos.le)
      · constructor
        · intro hall
          exfalso
          have hc0 := hall ⟨0, by omega⟩
          have hlt0 : (⟨0, by omega⟩ : Fin d).1 < 2 * k := by dsimp; omega
          simp only [R, B, hj, hlt0, ↓reduceDIte, Nat.zero_mod, ↓reduceIte] at hc0
          have h1' := le_trans (le_max_right _ _) (hc0.trans (min_le_left _ _))
          have hpa := (abs_le.mp (hpts_abs i ⟨0, by omega⟩)).1
          dsimp only [M] at h1'
          linarith
        · rintro ⟨h, _⟩; exact absurd h hj
    refine ⟨n₁, n₂, by omega, M, R, B, hM_pos,
      fun i ↦ ⟨hM_pos, fun c ↦ by dsimp only [R]; split_ifs <;> ring⟩,
      fun j ↦ ⟨hM_pos, fun c ↦ by
        dsimp only [B]
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]; split_ifs <;> ring
        · simp only [hj, ↓reduceDIte]; ring⟩, ?_, ?_⟩
    · rw [bipartiteIntersectionGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
      intro i₁ i₂ j₁ j₂ hi_ne hj_ne h11 h12 h21 h22
      obtain ⟨hj1, e11⟩ := (hRB_iff i₁ j₁).mp h11
      obtain ⟨hj2, e12⟩ := (hRB_iff i₁ j₂).mp h12
      obtain ⟨_, e21⟩ := (hRB_iff i₂ j₁).mp h21
      obtain ⟨_, e22⟩ := (hRB_iff i₂ j₂).mp h22
      exact hK22 i₁ i₂ ⟨j₁.1, hj1⟩ ⟨j₂.1, hj2⟩ hi_ne
        (fun h ↦ hj_ne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))) e11 e12 e21 e22
    · classical
      rw [bipartiteIntersectionGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
      let incSet := (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
        fun q ↦ ∀ r : Fin k, lo q.2 r ≤ pts q.1 r ∧ pts q.1 r ≤ hi q.2 r)
      let emb : Fin m × Fin m → Fin n₁ × Fin n₂ := fun ⟨i, j⟩ ↦ (i, ⟨j.1, by omega⟩)
      have hemb_inj : Set.InjOn emb incSet := by
        rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        dsimp only [emb] at h
        exact Prod.ext (congrArg (fun p : Fin n₁ × Fin n₂ ↦ p.1) h)
          (Fin.ext (congrArg (fun p : Fin n₁ × Fin n₂ ↦ p.2.1) h))
      have hemb_mem : ∀ p ∈ incSet, emb p ∈
          (((Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂))).filter
            fun q ↦ ((R q.1).toSet ∩ (B q.2).toSet).Nonempty) := by
        rintro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, emb]
        exact (hRB_iff i ⟨j.1, by omega⟩).mpr ⟨j.2, (Finset.mem_filter.mp hij).2⟩
      have hcard_le := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
      have hratio := log_ratio_div_two_ge hn18
      have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hm_ge : (n : ℝ) / 3 ≤ (m : ℝ) := by
        have : n ≤ 3 * m := by omega
        have : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
        linarith
      calc min cSmall cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (k - 1)
          ≤ cLarge * (n : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
              (by positivity)
        _ = c₀ * ((n : ℝ) / 3) *
            ((1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ^ (k - 1) := by
            dsimp only [cLarge]; rw [mul_pow]; ring
        _ ≤ c₀ * (m : ℝ) *
            (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) ^ (k - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_ge hc₀.le)
              (pow_le_pow_left₀ (by positivity) hratio (k - 1)) (by positivity) (by positivity)
        _ ≤ (incSet.card : ℝ) := hinc
        _ ≤ _ := by exact_mod_cast hcard_le

/-! ### 5. Theorem 5.4 (`thm:lb`): Hop-Spanner Lower Bounds (i)–(v) -/

/-- Helper: any 3-hop spanner of a bipartite `K_{2,2}`-free simple graph must be the whole graph. -/
private lemma threeHopSpanner_eq_of_bipartite_isK22Free {V : Type*} {G : SimpleGraph V}
    (hbi : ∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v)
    (hK22 : IsK22Free G) {H : SimpleGraph V} (hH : IsHopSpanner G 3 H) :
    H = G := by
  obtain ⟨color, hcolor⟩ := hbi
  let U := {v : V // color v = true}
  let W := {v : V // color v = false}
  let e : V ≃ U ⊕ W :=
    { toFun := fun v ↦ if h : color v = true then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, Bool.eq_false_iff.mpr h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by dsimp; split_ifs <;> rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · simp [hv] }
  let R : U → W → Prop := fun u w ↦ G.Adj u.1 w.1
  have hGiso : G ≃g bipartiteGraph R :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        dsimp only [e, Equiv.coe_fn_mk]
        split_ifs with ha hb hb
        · simp only [bipartiteGraph_adj_inl_inl, false_iff]
          intro hab; exact hcolor a b hab (ha.trans hb.symm)
        · simp only [bipartiteGraph_adj_inl_inr, R]
        · simp only [bipartiteGraph_adj_inr_inl, R]
          exact G.adj_comm b a
        · simp only [bipartiteGraph_adj_inr_inr, false_iff]
          intro hab
          exact hcolor a b hab ((Bool.eq_false_iff.mpr ha).trans (Bool.eq_false_iff.mpr hb).symm) }
  have hK22' : IsK22Free (bipartiteGraph R) := by
    intro x₁ x₂ y₁ y₂ hx hy h11 h12 h21 h22
    exact hK22 (hGiso.symm x₁) (hGiso.symm x₂) (hGiso.symm y₁) (hGiso.symm y₂)
      (hGiso.symm.injective.ne hx) (hGiso.symm.injective.ne hy)
      (hGiso.symm.map_rel_iff.mpr h11) (hGiso.symm.map_rel_iff.mpr h12)
      (hGiso.symm.map_rel_iff.mpr h21) (hGiso.symm.map_rel_iff.mpr h22)
  let H' : SimpleGraph (U ⊕ W) := H.map hGiso.toEquiv.toEmbedding
  have hH'span : IsHopSpanner (bipartiteGraph R) 3 H' := by
    rw [isHopSpanner_iff_walk] at hH ⊢
    refine ⟨?_, fun x y hxy ↦ ?_⟩
    · intro x y ⟨_, a, b, hab, ha, hb⟩
      rw [← ha, ← hb]
      exact hGiso.map_rel_iff.mpr (hH.1 hab)
    · have hpre : G.Adj (hGiso.symm x) (hGiso.symm y) := hGiso.symm.map_rel_iff.mpr hxy
      obtain ⟨p, hp⟩ := hH.2 _ _ hpre
      let f : H →g H' :=
        ⟨hGiso.toEquiv, fun {a b} hab ↦ ⟨hGiso.injective.ne hab.ne, a, b, hab, rfl, rfl⟩⟩
      exact ⟨(p.map f).copy (hGiso.apply_symm_apply x) (hGiso.apply_symm_apply y),
        by simpa using hp⟩
  have hH'eq : H' = bipartiteGraph R := obs_lb_3hop hK22' hH'span
  refine le_antisymm hH.le fun a b hab ↦ ?_
  have hmem : H'.Adj (hGiso a) (hGiso b) := by
    rw [hH'eq]; exact hGiso.map_rel_iff.mpr hab
  rcases hmem with ⟨_, a', b', hab', ha', hb'⟩
  have hae : a' = a := hGiso.injective ha'
  have hbe : b' = b := hGiso.injective hb'
  rwa [← hae, ← hbe]

/-- Helper: transporting Lemma 5.2 (`lem_lb_2hop`) to an intersection graph indexed by
`Fin n` formed from red (`Fin n₁`) and blue (`Fin n₂`) families with `n₁ + n₂ = n`. -/
private lemma twoHopSpanner_edge_lb_of_red_blue {X : Type*} {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (R : Fin n₁ → Set X) (B : Fin n₂ → Set X)
    (hK22 : IsK22Free (bipartiteIntersectionGraph R B)) :
    let F : Fin n → Set X := fun k ↦
      if h : k.1 < n₁ then R ⟨k.1, h⟩ else B ⟨k.1 - n₁, by omega⟩
    ∀ H : SimpleGraph (Fin n), IsHopSpanner (intersectionGraph F) 2 H →
      (bipartiteIntersectionGraph R B).edgeSet.ncard ≤ H.edgeSet.ncard := by
  intro F H hH
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨n₁ + j.1, by omega⟩)
      invFun := fun k ↦ if h : k.1 < n₁ then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n₁, by omega⟩
      left_inv := by
        rintro (i | j)
        · simp [i.2]
        · have hnot : ¬ n₁ + j.1 < n₁ := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      right_inv := fun k ↦ by
        dsimp
        split_ifs with h
        · rfl
        · apply Fin.ext; dsimp; omega }
  let G' : SimpleGraph (Fin n₁ ⊕ Fin n₂) := (intersectionGraph F).comap e
  have hGiso : intersectionGraph F ≃g G' :=
    { toEquiv := e.symm
      map_rel_iff' := by
        intro a b
        change (intersectionGraph F).Adj (e (e.symm a)) (e (e.symm b)) ↔ _
        simp }
  obtain ⟨H', hH'span, hH'card⟩ := isHopSpanner_map_iso hGiso hH
  have hcross : (bipartiteGraph fun u v ↦ G'.Adj (Sum.inl u) (Sum.inr v)) =
      bipartiteIntersectionGraph R B := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j'
    · simp [bipartiteIntersectionGraph_eq_bipartiteGraph]
    · simp only [bipartiteGraph_adj_inl_inr, bipartiteIntersectionGraph_eq_bipartiteGraph, G',
        SimpleGraph.comap_adj, intersectionGraph_adj, e, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr]
      have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨n₁ + j'.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hFi : F ⟨i.1, by omega⟩ = R i := by simp [F, i.2]
      have hFj : F ⟨n₁ + j'.1, by omega⟩ = B j' := by
        have hnot : ¬ n₁ + j'.1 < n₁ := by omega
        simp only [F, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      rw [hFi, hFj, and_iff_right hne]
    · simp only [bipartiteGraph_adj_inr_inl, bipartiteIntersectionGraph_eq_bipartiteGraph, G',
        SimpleGraph.comap_adj, intersectionGraph_adj, e, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr]
      have hne : (⟨i'.1, by omega⟩ : Fin n) ≠ ⟨n₁ + j.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hFi : F ⟨i'.1, by omega⟩ = R i' := by simp [F, i'.2]
      have hFj : F ⟨n₁ + j.1, by omega⟩ = B j := by
        have hnot : ¬ n₁ + j.1 < n₁ := by omega
        simp only [F, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      rw [hFi, hFj, and_iff_right hne]
    · simp [bipartiteIntersectionGraph_eq_bipartiteGraph]
  have hlb := lem_lb_2hop G' (hcross ▸ hK22) hH'span
  rw [hcross, hH'card] at hlb
  exact hlb

/-- **Theorem 5.4(i)** (`thm:lb`, `main.tex:920`): there exists `c > 0` such that for every
`n ≥ 2`, there exist `n` tetrahedra in `ℝ³` whose intersection graph requires at least
`c * n^{4/3}` edges in any 3-hop spanner. -/
theorem thm_lb_i :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (T : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
        (verts : Fin n → Fin 4 → EuclideanSpace ℝ (Fin 3)),
        Function.Injective T ∧
        (∀ i, T i = geomSimplex (verts i)) ∧
        ∀ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph T) 3 H →
          c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, h⟩ := lem_K22_b
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨T, verts, hinj, hT, hbi, hK22, hedge⟩ := h n hn
  refine ⟨T, verts, hinj, hT, fun H hH ↦ ?_⟩
  rw [threeHopSpanner_eq_of_bipartite_isK22Free hbi hK22 hH]
  exact hedge

/-- **Theorem 5.4(ii) — Congruent regular tetrahedra** (`thm:lb`, `main.tex:921`): there exists
`c > 0` such that for every `n ≥ 2`, there exist `n` congruent regular tetrahedra in `ℝ³` whose
intersection graph requires at least `c * n^{4/3}` edges in any 2-hop spanner. -/
theorem thm_lb_ii_tetrahedra :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (M : ℝ) (T : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        0 < M ∧
        (∀ i, IsRegularTetrahedron M (T i)) ∧
        (∀ i, IsCongruent (geomSimplex (stdRegTetVerts M)) (T i)) ∧
        ∀ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph T) 2 H →
          c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, h⟩ := lem_K22_c_tetrahedra
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨n₁, n₂, hn12, M, R, B, hM, hRreg, hBreg, hRcong, hBcong, hK22, hedge⟩ := h n hn
  let T : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦
    if hk : k.1 < n₁ then R ⟨k.1, hk⟩ else B ⟨k.1 - n₁, by omega⟩
  refine ⟨M, T, hM,
    fun k ↦ by
      dsimp [T]
      split_ifs
      · exact hRreg _
      · exact hBreg _,
    fun k ↦ by
      dsimp [T]
      split_ifs
      · exact hRcong _
      · exact hBcong _,
    fun H hH ↦ ?_⟩
  have hlb := twoHopSpanner_edge_lb_of_red_blue hn12 R B hK22 H hH
  exact hedge.trans (by exact_mod_cast hlb)

/-- **Theorem 5.4(ii) — Congruent non-axis-aligned cubes** (`thm:lb`, `main.tex:921`): there exists
`c > 0` such that for every `n ≥ 2`, there exist `n` congruent cubes in `ℝ³` whose intersection
graph requires at least `c * n^{4/3}` edges in any 2-hop spanner. -/
theorem thm_lb_ii_cubes :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (M : ℝ) (T : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        0 < M ∧
        (∀ i, IsCongruentCube M (T i)) ∧
        ∀ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph T) 2 H →
          c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, h⟩ := lem_K22_c_cubes
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨n₁, n₂, hn12, M, R, B, hM, hRcube, hBcube, hK22, hedge⟩ := h n hn
  let T : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦
    if hk : k.1 < n₁ then R ⟨k.1, hk⟩ else B ⟨k.1 - n₁, by omega⟩
  refine ⟨M, T, hM,
    fun k ↦ by
      dsimp [T]
      split_ifs
      · exact hRcube _
      · exact hBcube _,
    fun H hH ↦ ?_⟩
  have hlb := twoHopSpanner_edge_lb_of_red_blue hn12 R B hK22 H hH
  exact hedge.trans (by exact_mod_cast hlb)

/-- **Theorem 5.4(iii)** (`thm:lb`, `main.tex:922`): there exists `c > 0` such that for every
`n ≥ 2`, there exist `n` congruent Euclidean balls in `ℝ⁵` whose intersection graph requires at
least `c * n^{4/3}` edges in any 2-hop spanner. -/
theorem thm_lb_iii :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (r : ℝ) (F : Fin n → EuclideanBall 5),
        0 < r ∧ (∀ i, (F i).radius = r) ∧
        ∀ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph (fun i ↦ (F i).toSet)) 2 H →
          c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, h⟩ := lem_K22_e
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨n₁, n₂, hn12, r, R, B, hr, hRrad, hBrad, hK22, hedge⟩ := h n hn
  let F : Fin n → EuclideanBall 5 := fun k ↦
    if hk : k.1 < n₁ then R ⟨k.1, hk⟩ else B ⟨k.1 - n₁, by omega⟩
  refine ⟨r, F, hr,
    fun k ↦ by
      dsimp [F]
      split_ifs
      · exact hRrad _
      · exact hBrad _,
    fun H hH ↦ ?_⟩
  have hFset : (fun k ↦ (F k).toSet) =
      fun k ↦ if hk : k.1 < n₁ then (R ⟨k.1, hk⟩).toSet else (B ⟨k.1 - n₁, by omega⟩).toSet := by
    ext k x; dsimp [F]; split_ifs <;> rfl
  rw [hFset] at hH
  have hlb := twoHopSpanner_edge_lb_of_red_blue hn12 (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet)
    hK22 H hH
  exact hedge.trans (by exact_mod_cast hlb)

/-- **Theorem 5.4(iv)** (`thm:lb`, `main.tex:923`): for every `d ≥ 2`, there exists `c > 0` such
that for every `n ≥ 3`, there exist `n` axis-aligned boxes in `ℝ^d` whose intersection graph
requires at least `c * n * (log n / log log n)^{d - 2}` edges in any 3-hop spanner. -/
theorem thm_lb_iv (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ B : Fin n → AxisAlignedBox d,
        Function.Injective B ∧
        ∀ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph (fun k ↦ (B k).toSet)) 3 H →
          c * (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 2) ≤
            (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, h⟩ := lem_K22_g d hd
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨B, hinj, hbi, hK22, hedge⟩ := h n hn
  refine ⟨B, hinj, fun H hH ↦ ?_⟩
  rw [threeHopSpanner_eq_of_bipartite_isK22Free hbi hK22 hH]
  exact hedge

/-- **Theorem 5.4(v)** (`thm:lb`, `main.tex:924`): for every `d ≥ 2`, there exists `c > 0` such
that for every `n ≥ 3`, there exist `n` congruent axis-aligned hypercubes in `ℝ^d` whose
intersection graph requires at least `c * n * (log n / log log n)^{⌊d / 2⌋ - 1}` edges in any
2-hop spanner. -/
theorem thm_lb_v (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ (M : ℝ) (F : Fin n → AxisAlignedBox d),
        0 < M ∧ (∀ i, IsAxisAlignedHypercube (F i) M) ∧
        ∀ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph (fun k ↦ (F k).toSet)) 2 H →
          c * (n : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d / 2 - 1) ≤
            (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, h⟩ := lem_K22_h d hd
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨n₁, n₂, hn12, M, R, B, hM, hRcube, hBcube, hK22, hedge⟩ := h n hn
  let F : Fin n → AxisAlignedBox d := fun k ↦
    if hk : k.1 < n₁ then R ⟨k.1, hk⟩ else B ⟨k.1 - n₁, by omega⟩
  refine ⟨M, F, hM,
    fun k ↦ by
      dsimp [F]
      split_ifs
      · exact hRcube _
      · exact hBcube _,
    fun H hH ↦ ?_⟩
  have hFset : (fun k ↦ (F k).toSet) =
      fun k ↦ if hk : k.1 < n₁ then (R ⟨k.1, hk⟩).toSet else (B ⟨k.1 - n₁, by omega⟩).toSet := by
    ext k x; dsimp [F]; split_ifs <;> rfl
  rw [hFset] at hH
  have hlb := twoHopSpanner_edge_lb_of_red_blue hn12 (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet)
    hK22 H hH
  exact hedge.trans (by exact_mod_cast hlb)

end Papers.arxiv_2504_05861
