module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
public import Papers.arxiv_2511_06171.HypergeomBound
public import Papers.arxiv_2511_06171.TypicalTuples
import Papers.arxiv_2511_06171.Params
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Hardness for Relative-Error Halfspace Testing

Formalization of Lemma 12 (`lemma:easy2`) and Lemma 8 (`lemma:maintechlower`) of `arXiv:2511.06171`
(`sections/Boolean-lower-bound.tex:765-774, 1169-1689`).

## Main results

* `Papers.arxiv_2511_06171.prob_query_hits_sphere_and_good_le`: Lemma 12 (`lemma:easy2`),
  showing that for any typical `U` and any `y` with `ham(y, U i) ≥ n^{0.4}` for all `i`,
  `Pr_{z ~ Z_U}[y ∈ Sphere_r(z) ∧ good(z, U)] ≤ 20 / n^{0.05} = o(1/q)`.
* `Papers.arxiv_2511_06171.lemma_maintechlower`: Lemma 8 (`lemma:maintechlower`), showing that
  for any query map `Φ : ({0, 1}^n)^s → {0, 1}^n`,
  `Pr_{z, U}[Φ(U) ∈ Sphere_r(z) ∧ ∀ i, ham(Φ(U), U i) ≥ n^{0.4}] = o(1/q)`.
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology

/-! ### Lemma 12 (`lemma:easy2`) and Lemma 8 (`lemma:maintechlower`) -/

/-- Flip bit `i` of a bit string `c : BitString s`. -/
private def flipBit {s : ℕ} (c : BitString s) (i : Fin s) : BitString s :=
  Function.update c i (!(c i))

/-- Existence of a `0 → 1` edge along a path from `0^s` to `1^s`
(`sections/Boolean-lower-bound.tex:1383-1392`). -/
private theorem exists_zero_to_one_edge {s : ℕ} (b : BitString s → Bool)
    (h0 : b (zeroBitString s) = false) (h1 : b (fun _ => true) = true) :
    ∃ (i₀ : Fin s) (c : BitString s), c i₀ = false ∧ b c = false ∧ b (flipBit c i₀) = true := by
  let step (k : ℕ) : BitString s := fun j => decide (j.val < k)
  have hstep0 : step 0 = zeroBitString s := by funext j; simp [step]
  have hsteps : step s = fun _ => true := by funext j; simp [step, j.isLt]
  have hex : ∃ k < s, b (step k) = false ∧ b (step (k + 1)) = true := by
    by_contra hall
    push Not at hall
    have hind : ∀ k ≤ s, b (step k) = false := by
      intro k hk
      induction k with
      | zero => rw [hstep0]; exact h0
      | succ k ih =>
          have hprev := ih (by omega)
          have hne := hall k (by omega) hprev
          cases hb : b (step (k + 1)) <;> simp_all
    have := hind s le_rfl
    rw [hsteps, h1] at this
    exact Bool.noConfusion this
  rcases hex with ⟨k, hk, hbk, hbk1⟩
  let i₀ : Fin s := ⟨k, hk⟩
  refine ⟨i₀, step k, by simp [step, i₀], hbk, ?_⟩
  have hflip : flipBit (step k) i₀ = step (k + 1) := by
    funext j
    simp only [flipBit, Function.update, step, i₀]
    split_ifs with hj
    · subst hj; simp
    · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      have : (j.val < k + 1) ↔ (j.val < k) := by omega
      simp [this]
  rwa [hflip]

/-- Window bound `|k₀(z) - κ₀| ≤ ⌊n^{0.21}⌋₊` for good centers `z` in a Case 2 fiber. -/
private theorem case2_fiber_window_bound
    {n r s : ℕ} (U : Fin s → BitString n) (y : BitString n)
    (b : BitString s → Bool) (ystar : BitString n)
    (hystar_def : ∀ i, ystar i = b (fun j => U j i))
    (hham_ystar : (hammingDist y ystar : ℝ) < (n : ℝ) ^ (0.21 : ℝ))
    {i₀ : Fin s} {c c' : BitString s}
    (hbc : b c = false) (hbc1 : b (flipBit c i₀) = true)
    (hbc'_ne : b c' ≠ false ∨ b (flipBit c' i₀) ≠ true)
    (hd_S01 : Disjoint (colSet U c) (colSet U (flipBit c i₀)))
    (hd_T01 : Disjoint (colSet U c') (colSet U (flipBit c' i₀)))
    (hd_ST : Disjoint (colSet U c ∪ colSet U (flipBit c i₀))
      (colSet U c' ∪ colSet U (flipBit c' i₀)))
    (hcount_S : ∀ w : BitString n,
      #{i ∈ colSet U c ∪ colSet U (flipBit c i₀) | w i = true} =
        #{i ∈ colSet U c | w i = true} + #{i ∈ colSet U (flipBit c i₀) | w i = true})
    (hcount_T : ∀ w : BitString n,
      #{i ∈ colSet U c' ∪ colSet U (flipBit c' i₀) | w i = true} =
        #{i ∈ colSet U c' | w i = true} + #{i ∈ colSet U (flipBit c' i₀) | w i = true})
    (hcount_γ : ∀ w : BitString n,
      #{i ∈ (colSet U c ∪ colSet U (flipBit c i₀)) ∪
          (colSet U c' ∪ colSet U (flipBit c' i₀)) | U i₀ i ≠ w i} =
        #{i ∈ colSet U c | w i = true} +
          ((colSet U (flipBit c i₀)).card - #{i ∈ colSet U (flipBit c i₀) | w i = true}) +
        #{i ∈ colSet U c' | w i = true} +
          ((colSet U (flipBit c' i₀)).card - #{i ∈ colSet U (flipBit c' i₀) | w i = true}))
    (z zstar : BitString n)
    (hz_sph : y ∈ hammingSphere z r) (hzstar_sph : y ∈ hammingSphere zstar r)
    (hagr : ∀ i ∉ (colSet U c ∪ colSet U (flipBit c i₀)) ∪
        (colSet U c' ∪ colSet U (flipBit c' i₀)), z i = zstar i)
    (hαz : #{i ∈ colSet U c ∪ colSet U (flipBit c i₀) | z i = true} =
      #{i ∈ colSet U c ∪ colSet U (flipBit c i₀) | zstar i = true})
    (hβz : #{i ∈ colSet U c' ∪ colSet U (flipBit c' i₀) | z i = true} =
      #{i ∈ colSet U c' ∪ colSet U (flipBit c' i₀) | zstar i = true})
    (hγz : #{i ∈ (colSet U c ∪ colSet U (flipBit c i₀)) ∪
        (colSet U c' ∪ colSet U (flipBit c' i₀)) | U i₀ i ≠ z i} =
      #{i ∈ (colSet U c ∪ colSet U (flipBit c i₀)) ∪
        (colSet U c' ∪ colSet U (flipBit c' i₀)) | U i₀ i ≠ zstar i}) :
    |(#{i ∈ colSet U c | z i = true} : ℤ) - (#{i ∈ colSet U c | zstar i = true} : ℤ)| ≤
      (⌊(n : ℝ) ^ (0.21 : ℝ)⌋₊ : ℤ) := by
  classical
  let c1 := flipBit c i₀
  let c'1 := flipBit c' i₀
  let S₀ := colSet U c; let S₁ := colSet U c1; let T₀ := colSet U c'; let T₁ := colSet U c'1
  let S := S₀ ∪ S₁; let T := T₀ ∪ T₁; let ST := S ∪ T
  let κ0 := #{i ∈ S₀ | zstar i = true}
  let κ1 := #{i ∈ S₁ | zstar i = true}
  let l0 := #{i ∈ T₀ | zstar i = true}
  let l1 := #{i ∈ T₁ | zstar i = true}
  have hS_z := hcount_S z; have hT_z := hcount_T z; have hγ_z := hcount_γ z
  have hS_zs := hcount_S zstar; have hT_zs := hcount_T zstar; have hγ_zs := hcount_γ zstar
  have hκ1_le : κ1 ≤ S₁.card := card_filter_le _ _
  have hl1_le : l1 ≤ T₁.card := card_filter_le _ _
  have hle1 : #{i ∈ S₁ | z i = true} ≤ S₁.card := card_filter_le _ _
  have hle2 : #{i ∈ T₁ | z i = true} ≤ T₁.card := card_filter_le _ _
  set Δ : ℤ := (#{i ∈ S₀ | z i = true} : ℤ) - (κ0 : ℤ)
  have hd_k1 : (#{i ∈ S₁ | z i = true} : ℤ) - (κ1 : ℤ) = -Δ := by
    dsimp only [S₀, S₁, c1, κ0, κ1, Δ] at *; omega
  have hd_l0 : (#{i ∈ T₀ | z i = true} : ℤ) - (l0 : ℤ) = -Δ := by
    dsimp only [S₀, S₁, T₀, T₁, c1, c'1, κ0, κ1, l0, l1, Δ] at *; omega
  have hd_l1 : (#{i ∈ T₁ | z i = true} : ℤ) - (l1 : ℤ) = Δ := by
    dsimp only [S₀, S₁, T₀, T₁, c1, c'1, κ0, κ1, l0, l1, Δ] at *; omega
  have hystar_split (w : BitString n) :
      hammingDist ystar w =
        #{i ∈ S₀ | ystar i ≠ w i} + #{i ∈ S₁ | ystar i ≠ w i} +
        #{i ∈ T₀ | ystar i ≠ w i} + #{i ∈ T₁ | ystar i ≠ w i} +
        #{i ∈ STᶜ | ystar i ≠ w i} := by
    have h1 := (card_filter_add_card_filter_not (s :=
      univ.filter fun i => ystar i ≠ w i) (· ∈ ST)).symm
    rw [filter_filter, filter_filter] at h1
    have ha : (univ.filter fun i => ystar i ≠ w i ∧
      i ∈ ST) = ST.filter fun i => ystar i ≠ w i := by ext i; simp [and_comm]
    have hb : (univ.filter fun i => ystar i ≠ w i ∧
      i ∉ ST) = STᶜ.filter fun i => ystar i ≠ w i := by ext i; simp [and_comm]
    rw [ha, hb] at h1
    unfold hammingDist
    rw [h1]; congr 1
    rw [show ST = (colSet U c ∪ colSet U (flipBit c i₀)) ∪
          (colSet U c' ∪ colSet U (flipBit c' i₀)) from rfl, filter_union,
      card_union_of_disjoint (hd_ST.mono (filter_subset _ _) (filter_subset _ _)),
      filter_union, filter_union,
      card_union_of_disjoint (hd_S01.mono (filter_subset _ _) (filter_subset _ _)),
      card_union_of_disjoint (hd_T01.mono (filter_subset _ _) (filter_subset _ _))]
    dsimp only [S₀, S₁, T₀, T₁, c1, c'1]; ring
  have hcol_cnt (A : Finset (Fin n)) (d : BitString s) (hA : A = colSet U d) (w : BitString n) :
      #{i ∈ A | ystar i ≠ w i} =
        if b d then A.card - #{i ∈ A | w i = true} else #{i ∈ A | w i = true} := by
    have hconst : ∀ i ∈ A, ystar i = b d := fun i hi => by
      rw [hA] at hi; rw [hystar_def i, mem_colSet.1 hi]
    cases hbd : b d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg Finset.card
        (filter_congr fun i hi => by rw [hconst i hi, hbd]; cases w i <;> simp)
    · simp only [↓reduceIte]
      have hf : A.filter (fun i => ystar i ≠ w i) = A.filter (fun i => w i = false) :=
        filter_congr fun i hi => by rw [hconst i hi, hbd]; cases w i <;> simp
      rw [hf]
      have h := card_filter_add_card_filter_not (s := A) (fun i => w i = false)
      have hf2 : A.filter (fun i => ¬ w i = false) = A.filter (fun i => w i = true) := by
        ext i; simp
      rw [hf2] at h; omega
  have hout_y : #{i ∈ STᶜ | ystar i ≠ z i} = #{i ∈ STᶜ | ystar i ≠ zstar i} :=
    congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
  have hdiff_ham : (hammingDist ystar z : ℤ) - (hammingDist ystar zstar : ℤ) = 2 * Δ ∨
      (hammingDist ystar z : ℤ) - (hammingDist ystar zstar : ℤ) = 4 * Δ := by
    rw [hystar_split z, hystar_split zstar, hout_y,
      hcol_cnt S₀ c rfl z, hcol_cnt S₀ c rfl zstar,
      hcol_cnt S₁ c1 rfl z, hcol_cnt S₁ c1 rfl zstar,
      hcol_cnt T₀ c' rfl z, hcol_cnt T₀ c' rfl zstar,
      hcol_cnt T₁ c'1 rfl z, hcol_cnt T₁ c'1 rfl zstar, hbc, hbc1]
    have hle_T0 : #{i ∈ T₀ | z i = true} ≤ T₀.card := card_filter_le _ _
    have hl0_le : l0 ≤ T₀.card := card_filter_le _ _
    cases hbc' : b c' <;> cases hbc'1 : b c'1
    · left; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · exfalso; exact hbc'_ne.elim (fun h => h hbc') (fun h => h hbc'1)
    · right; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · left; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have htri_z : |(hammingDist ystar z : ℝ) - (r : ℝ)| < (n : ℝ) ^ (0.21 : ℝ) := by
    have h1 : hammingDist ystar z ≤ hammingDist ystar y + hammingDist y z :=
      hammingDist_triangle _ _ _
    have h2 : hammingDist y z ≤ hammingDist y ystar + hammingDist ystar z :=
      hammingDist_triangle _ _ _
    rw [hammingDist_comm ystar y, mem_hammingSphere.1 hz_sph] at h1
    rw [mem_hammingSphere.1 hz_sph] at h2
    have h1R : (hammingDist ystar z : ℝ) ≤ (hammingDist y ystar : ℝ) + (r : ℝ) := by
      exact_mod_cast h1
    have h2R : (r : ℝ) ≤ (hammingDist y ystar : ℝ) + (hammingDist ystar z : ℝ) := by
      exact_mod_cast h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have htri_zs : |(hammingDist ystar zstar : ℝ) - (r : ℝ)| < (n : ℝ) ^ (0.21 : ℝ) := by
    have h1 : hammingDist ystar zstar ≤ hammingDist ystar y + hammingDist y zstar :=
      hammingDist_triangle _ _ _
    have h2 : hammingDist y zstar ≤ hammingDist y ystar + hammingDist ystar zstar :=
      hammingDist_triangle _ _ _
    rw [hammingDist_comm ystar y, mem_hammingSphere.1 hzstar_sph] at h1
    rw [mem_hammingSphere.1 hzstar_sph] at h2
    have h1R : (hammingDist ystar zstar : ℝ) ≤ (hammingDist y ystar : ℝ) + (r : ℝ) := by
      exact_mod_cast h1
    have h2R : (r : ℝ) ≤ (hammingDist y ystar : ℝ) + (hammingDist ystar zstar : ℝ) := by
      exact_mod_cast h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h2Δ : 2 * |(Δ : ℝ)| < 2 * (n : ℝ) ^ (0.21 : ℝ) := by
    have hsub_abs : |(hammingDist ystar z : ℝ) -
      (hammingDist ystar zstar : ℝ)| < 2 * (n : ℝ) ^ (0.21 : ℝ) := by
      have := abs_sub_le (hammingDist ystar z : ℝ) (r : ℝ) (hammingDist ystar zstar : ℝ)
      rw [abs_sub_comm (r : ℝ)] at this
      linarith
    rcases hdiff_ham with h2 | h4
    · have h2R : (hammingDist ystar z : ℝ) - (hammingDist ystar zstar : ℝ) = 2 * (Δ : ℝ) := by
        exact_mod_cast h2
      rw [h2R, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub_abs; exact hsub_abs
    · have h4R : (hammingDist ystar z : ℝ) - (hammingDist ystar zstar : ℝ) = 4 * (Δ : ℝ) := by
        exact_mod_cast h4
      rw [h4R, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsub_abs; linarith [abs_nonneg (Δ : ℝ)]
  have hΔ_lt : |(Δ : ℝ)| < (n : ℝ) ^ (0.21 : ℝ) := by linarith
  have hnat : Δ.natAbs ≤ ⌊(n : ℝ) ^ (0.21 : ℝ)⌋₊ := by
    have hR : (Δ.natAbs : ℝ) < (n : ℝ) ^ (0.21 : ℝ) := by simpa [Int.cast_abs] using hΔ_lt
    have hlt : Δ.natAbs < ⌊(n : ℝ) ^ (0.21 : ℝ)⌋₊ + 1 := by
      have : (Δ.natAbs : ℝ) < ((⌊(n : ℝ) ^ (0.21 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact hR.trans (Nat.lt_floor_add_one _)
      exact_mod_cast this
    omega
  exact_mod_cast (show (|Δ| : ℤ) = (Δ.natAbs : ℤ) from Int.abs_eq_natAbs Δ) ▸ (Int.ofNat_le.2 hnat)

/-- Single-fiber bound for Case 2 of Lemma 12 (`lemma:easy2`). -/
private theorem prob_query_hits_sphere_and_good_case2_fiber
    {n r s : ℕ} {δ : ℝ} (hn4 : 4 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hn39 : (128 : ℝ) ≤ (n : ℝ) ^ (0.39 : ℝ))
    (hn51 : (n : ℝ) ^ (0.35 : ℝ) + 1 ≤ (n : ℝ) ^ (0.51 : ℝ))
    (hn04 : (128 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) ≤ (n : ℝ) ^ (0.39 : ℝ))
    (h14_05 : (12 : ℝ) / (n : ℝ) ^ (0.14 : ℝ) ≤ 20 / (n : ℝ) ^ (0.05 : ℝ))
    (h2_21 : (2 : ℝ) ≤ (n : ℝ) ^ (0.21 : ℝ))
    (U : Fin s → BitString n) (y : BitString n)
    (hexp_ge : ∀ k ≤ s, (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ (n : ℝ) / 2 * (δ ^ k * (1 - δ) ^ (s - k)))
    (b : BitString s → Bool) (ystar : BitString n)
    (hystar_def : ∀ i, ystar i = b (fun j => U j i))
    (hham_ystar : (hammingDist y ystar : ℝ) < (n : ℝ) ^ (0.21 : ℝ))
    {i₀ i₁ : Fin s} (hi₁ : i₁ ≠ i₀) {c c' : BitString s}
    (hci0 : c i₀ = false) (hbc : b c = false) (hbc1 : b (flipBit c i₀) = true)
    (hc'i0 : c' i₀ = false) (hbc'_ne : b c' ≠ false ∨ b (flipBit c' i₀) ≠ true) (hcc' : c ≠ c')
    (GoodSet : Finset (BitString n))
    (hGoodSet : ∀ z, z ∈ GoodSet ↔
      z ∈ compatibleCenters r U ∧ y ∈ hammingSphere z r ∧ IsGoodPair δ z U)
    (f : BitString n × ℕ) :
    let S := colSet U c ∪ colSet U (flipBit c i₀)
    let ST := S ∪ (colSet U c' ∪ colSet U (flipBit c' i₀))
    let R : BitString n → BitString n × ℕ :=
      fun z => (fun i => if i ∈ ST then false else z i, #{i ∈ S | z i = true})
    ((GoodSet.filter fun z => R z = f).card : ℝ) ≤
      (20 / (n : ℝ) ^ (0.05 : ℝ)) *
        (((compatibleCenters r U).filter fun z => R z = f).card : ℝ) := by
  classical
  intro S ST R
  let c1 := flipBit c i₀
  let c'1 := flipBit c' i₀
  let S₀ := colSet U c; let S₁ := colSet U c1; let T₀ := colSet U c'; let T₁ := colSet U c'1
  let T := T₀ ∪ T₁
  have hc_c1 : c ≠ c1 := fun h => by have := congrFun h i₀; simp [c1, flipBit, hci0] at this
  have hc'_c'1 : c' ≠ c'1 := fun h => by have := congrFun h i₀; simp [c'1, flipBit, hc'i0] at this
  have hc_c'1 : c ≠ c'1 := fun h => by
    have := congrFun h i₀; simp [c'1, flipBit, hci0, hc'i0] at this
  have hc1_c' : c1 ≠ c' := fun h => by
    have := congrFun h i₀; simp [c1, flipBit, hci0, hc'i0] at this
  have hc1_c'1 : c1 ≠ c'1 := fun h => hcc' (by
    funext j; by_cases hj : j = i₀
    · subst hj; rw [hci0, hc'i0]
    · have := congrFun h j; simpa [c1, c'1, flipBit, hj] using this)
  have hd_S01 : Disjoint S₀ S₁ := disjoint_colSet U hc_c1
  have hd_T01 : Disjoint T₀ T₁ := disjoint_colSet U hc'_c'1
  have hd_S0T0 : Disjoint S₀ T₀ := disjoint_colSet U hcc'
  have hd_S0T1 : Disjoint S₀ T₁ := disjoint_colSet U hc_c'1
  have hd_S1T0 : Disjoint S₁ T₀ := disjoint_colSet U hc1_c'
  have hd_S1T1 : Disjoint S₁ T₁ := disjoint_colSet U hc1_c'1
  have hd_ST : Disjoint S T := disjoint_union_left.2
    ⟨disjoint_union_right.2 ⟨hd_S0T0, hd_S0T1⟩, disjoint_union_right.2 ⟨hd_S1T0, hd_S1T1⟩⟩
  let F := (compatibleCenters r U).filter fun z => R z = f
  let GF := GoodSet.filter fun z => R z = f
  rcases GF.eq_empty_or_nonempty with hE | ⟨zstar, hzstar⟩
  · dsimp only [GF] at hE; rw [hE, card_empty, Nat.cast_zero]; positivity
  have hzstar_compat : zstar ∈ compatibleCenters r U :=
    ((hGoodSet zstar).1 (mem_filter.1 hzstar).1).1
  have hzstar_sph : y ∈ hammingSphere zstar r := ((hGoodSet zstar).1 (mem_filter.1 hzstar).1).2.1
  have hzstar_good : IsGoodPair δ zstar U := ((hGoodSet zstar).1 (mem_filter.1 hzstar).1).2.2
  have hzstar_R : R zstar = f := (mem_filter.1 hzstar).2
  let κ0 := #{i ∈ S₀ | zstar i = true}
  let κ1 := #{i ∈ S₁ | zstar i = true}
  let l0 := #{i ∈ T₀ | zstar i = true}
  let l1 := #{i ∈ T₁ | zstar i = true}
  let α₁ := #{i ∈ S | zstar i = true}
  let β₁ := #{i ∈ T | zstar i = true}
  let γ := #{i ∈ ST | U i₀ i ≠ zstar i}
  have hκ0_le : κ0 ≤ S₀.card := card_filter_le _ _
  have hκ1_le : κ1 ≤ S₁.card := card_filter_le _ _
  have hl0_le : l0 ≤ T₀.card := card_filter_le _ _
  have hl1_le : l1 ≤ T₁.card := card_filter_le _ _
  have hcount_S (z : BitString n) : #{i ∈ S | z i = true} = #{i ∈ S₀ | z i =
    true} + #{i ∈ S₁ | z i = true} := by
    rw [show S = S₀ ∪ S₁ from rfl, filter_union,
      card_union_of_disjoint (hd_S01.mono (filter_subset _ _) (filter_subset _ _))]
  have hcount_T (z : BitString n) : #{i ∈ T | z i = true} = #{i ∈ T₀ | z i =
    true} + #{i ∈ T₁ | z i = true} := by
    rw [show T = T₀ ∪ T₁ from rfl, filter_union,
      card_union_of_disjoint (hd_T01.mono (filter_subset _ _) (filter_subset _ _))]
  have hcount_γ (z : BitString n) :
      #{i ∈ ST | U i₀ i ≠ z i} =
        #{i ∈ S₀ | z i = true} + (S₁.card - #{i ∈ S₁ | z i = true}) +
        #{i ∈ T₀ | z i = true} + (T₁.card - #{i ∈ T₁ | z i = true}) := by
    have hST_split : #{i ∈ ST | U i₀ i ≠ z i} =
        #{i ∈ S₀ | U i₀ i ≠ z i} + #{i ∈ S₁ | U i₀ i ≠ z i} +
        #{i ∈ T₀ | U i₀ i ≠ z i} + #{i ∈ T₁ | U i₀ i ≠ z i} := by
      rw [show ST = S ∪ T from rfl, filter_union,
        card_union_of_disjoint (hd_ST.mono (filter_subset _ _) (filter_subset _ _)),
        show S = S₀ ∪ S₁ from rfl, show T = T₀ ∪ T₁ from rfl, filter_union, filter_union,
        card_union_of_disjoint (hd_S01.mono (filter_subset _ _) (filter_subset _ _)),
        card_union_of_disjoint (hd_T01.mono (filter_subset _ _) (filter_subset _ _))]
      ring
    have hS0 : S₀.filter (fun i => U i₀ i ≠ z i) = S₀.filter (fun i => z i = true) :=
      filter_congr fun i hi => by
        have := congrFun (mem_colSet.1 hi) i₀; rw [this, hci0]; cases z i <;> simp
    have hS1 : #{i ∈ S₁ | U i₀ i ≠ z i} = S₁.card - #{i ∈ S₁ | z i = true} := by
      have hf : S₁.filter (fun i => U i₀ i ≠ z i) = S₁.filter (fun i => z i = false) :=
        filter_congr fun i hi => by
          have := congrFun (mem_colSet.1 hi) i₀; rw [this]; simp [c1, flipBit, hci0]
      rw [hf]
      have h := card_filter_add_card_filter_not (s := S₁) (fun i => z i = false)
      have hf2 : S₁.filter (fun i => ¬ z i = false) = S₁.filter (fun i => z i = true) := by
        ext i; simp
      rw [hf2] at h; omega
    have hT0 : T₀.filter (fun i => U i₀ i ≠ z i) = T₀.filter (fun i => z i = true) :=
      filter_congr fun i hi => by
        have := congrFun (mem_colSet.1 hi) i₀; rw [this, hc'i0]; cases z i <;> simp
    have hT1 : #{i ∈ T₁ | U i₀ i ≠ z i} = T₁.card - #{i ∈ T₁ | z i = true} := by
      have hf : T₁.filter (fun i => U i₀ i ≠ z i) = T₁.filter (fun i => z i = false) :=
        filter_congr fun i hi => by
          have := congrFun (mem_colSet.1 hi) i₀; rw [this]; simp [c'1, flipBit, hc'i0]
      rw [hf]
      have h := card_filter_add_card_filter_not (s := T₁) (fun i => z i = false)
      have hf2 : T₁.filter (fun i => ¬ z i = false) = T₁.filter (fun i => z i = true) := by
        ext i; simp
      rw [hf2] at h; omega
    rw [hST_split, hS0, hS1, hT0, hT1]
  have hF_iff : ∀ z : BitString n,
      z ∈ F ↔ (∀ i ∉ ST, z i = zstar i) ∧
        #{i ∈ S | z i = true} = α₁ ∧ #{i ∈ T | z i = true} = β₁ ∧
        #{i ∈ ST | U i₀ i ≠ z i} = γ := by
    intro z
    have hsplit3 (j : Fin s) (w : BitString n) :
        hammingDist (U j) w =
          #{i ∈ S | U j i ≠ w i} + #{i ∈ T | U j i ≠ w i} + #{i ∈ STᶜ | U j i ≠ w i} := by
      have h1 := (card_filter_add_card_filter_not (s :=
        univ.filter fun i => U j i ≠ w i) (· ∈ ST)).symm
      rw [filter_filter, filter_filter] at h1
      have ha : (univ.filter fun i => U j i ≠ w i ∧
        i ∈ ST) = ST.filter fun i => U j i ≠ w i := by ext i; simp [and_comm]
      have hb : (univ.filter fun i => U j i ≠ w i ∧
        i ∉ ST) = STᶜ.filter fun i => U j i ≠ w i := by ext i; simp [and_comm]
      rw [ha, hb] at h1
      unfold hammingDist
      rw [h1]; congr 1
      rw [show ST = S ∪ T from rfl, filter_union]
      exact card_union_of_disjoint (hd_ST.mono (filter_subset _ _) (filter_subset _ _))
    have hconstS (j : Fin s) (hj : j ≠ i₀) : ∀ i ∈ S, U j i = c j := fun i hi => by
      rcases mem_union.1 hi with h | h
      · exact congrFun (mem_colSet.1 h) j
      · have := congrFun (mem_colSet.1 h) j; simpa [c1, flipBit, hj] using this
    have hconstT (j : Fin s) (hj : j ≠ i₀) : ∀ i ∈ T, U j i = c' j := fun i hi => by
      rcases mem_union.1 hi with h | h
      · exact congrFun (mem_colSet.1 h) j
      · have := congrFun (mem_colSet.1 h) j; simpa [c'1, flipBit, hj] using this
    have hS_cnt (j : Fin s) (hj : j ≠ i₀) (w : BitString n) :
        #{i ∈ S | U j i ≠ w i} =
          if c j then S.card - #{i ∈ S | w i = true} else #{i ∈ S | w i = true} := by
      cases hcj : c j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg Finset.card
          (filter_congr fun i hi => by rw [hconstS j hj i hi, hcj]; cases w i <;> simp)
      · simp only [↓reduceIte]
        have hf : S.filter (fun i => U j i ≠ w i) = S.filter (fun i => w i = false) :=
          filter_congr fun i hi => by rw [hconstS j hj i hi, hcj]; cases w i <;> simp
        rw [hf]
        have h := card_filter_add_card_filter_not (s := S) (fun i => w i = false)
        have hf2 : S.filter (fun i => ¬ w i = false) = S.filter (fun i => w i = true) := by
          ext i; simp
        rw [hf2] at h; omega
    have hT_cnt (j : Fin s) (hj : j ≠ i₀) (w : BitString n) :
        #{i ∈ T | U j i ≠ w i} =
          if c' j then T.card - #{i ∈ T | w i = true} else #{i ∈ T | w i = true} := by
      cases hcj : c' j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg Finset.card
          (filter_congr fun i hi => by rw [hconstT j hj i hi, hcj]; cases w i <;> simp)
      · simp only [↓reduceIte]
        have hf : T.filter (fun i => U j i ≠ w i) = T.filter (fun i => w i = false) :=
          filter_congr fun i hi => by rw [hconstT j hj i hi, hcj]; cases w i <;> simp
        rw [hf]
        have h := card_filter_add_card_filter_not (s := T) (fun i => w i = false)
        have hf2 : T.filter (fun i => ¬ w i = false) = T.filter (fun i => w i = true) := by
          ext i; simp
        rw [hf2] at h; omega
    constructor
    · intro hz
      have hz_c := (mem_filter.1 hz).1
      have hz_R : R z = R zstar := (mem_filter.1 hz).2.trans hzstar_R.symm
      have hagr : ∀ i ∉ ST, z i = zstar i := fun i hi => by
        have := congrFun (congrArg Prod.fst hz_R) i; simpa [R, hi] using this
      have hα : #{i ∈ S | z i = true} = α₁ := congrArg Prod.snd hz_R
      refine ⟨hagr, hα, ?_, ?_⟩
      · have hham : hammingDist (U i₁) z = hammingDist (U i₁) zstar := by
          rw [mem_compatibleCenters.1 hz_c i₁, mem_compatibleCenters.1 hzstar_compat i₁]
        have hout : #{i ∈ STᶜ | U i₁ i ≠ z i} = #{i ∈ STᶜ | U i₁ i ≠ zstar i} :=
          congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
        rw [hsplit3 i₁ z, hsplit3 i₁ zstar, hout, hS_cnt i₁ hi₁ z, hS_cnt i₁ hi₁ zstar,
          hT_cnt i₁ hi₁ z, hT_cnt i₁ hi₁ zstar, hα] at hham
        have hle_z : #{i ∈ T | z i = true} ≤ T.card := card_filter_le _ _
        have hle_zs : β₁ ≤ T.card := card_filter_le _ _
        dsimp only [α₁, β₁] at hham hle_zs ⊢
        rcases Bool.eq_false_or_eq_true (c' i₁) with hc' | hc'
        · rw [hc'] at hham; simp only [↓reduceIte] at hham; omega
        · rw [hc'] at hham; simp only [Bool.false_eq_true, ↓reduceIte] at hham; omega
      · have hham : hammingDist (U i₀) z = hammingDist (U i₀) zstar := by
          rw [mem_compatibleCenters.1 hz_c i₀, mem_compatibleCenters.1 hzstar_compat i₀]
        have hsplit2 (w : BitString n) :
            hammingDist (U i₀) w = #{i ∈ ST | U i₀ i ≠ w i} + #{i ∈ STᶜ | U i₀ i ≠ w i} := by
          rw [hsplit3 i₀ w,
            ← card_union_of_disjoint (hd_ST.mono (filter_subset _ _) (filter_subset _ _)),
            ← filter_union]
        have hout : #{i ∈ STᶜ | U i₀ i ≠ z i} = #{i ∈ STᶜ | U i₀ i ≠ zstar i} :=
          congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
        rw [hsplit2 z, hsplit2 zstar, hout] at hham
        omega
    · rintro ⟨hagr, hα, hβ, hγ⟩
      have hR_eq : R z = f := by
        rw [← hzstar_R]; ext i
        · by_cases hi : i ∈ ST <;> simp [R, hi, hagr]
        · exact hα
      refine mem_filter.2 ⟨mem_compatibleCenters.2 fun j => ?_, hR_eq⟩
      rw [← mem_compatibleCenters.1 hzstar_compat j]
      by_cases hj : j = i₀
      · subst j
        have hsplit2 (w : BitString n) :
            hammingDist (U i₀) w = #{i ∈ ST | U i₀ i ≠ w i} + #{i ∈ STᶜ | U i₀ i ≠ w i} := by
          rw [hsplit3 i₀ w,
            ← card_union_of_disjoint (hd_ST.mono (filter_subset _ _) (filter_subset _ _)),
            ← filter_union]
        have hout : #{i ∈ STᶜ | U i₀ i ≠ z i} = #{i ∈ STᶜ | U i₀ i ≠ zstar i} :=
          congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
        rw [hsplit2 z, hsplit2 zstar, hout, hγ]
      · have hout : #{i ∈ STᶜ | U j i ≠ z i} = #{i ∈ STᶜ | U j i ≠ zstar i} :=
          congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
        rw [hsplit3 j z, hsplit3 j zstar, hout, hS_cnt j hj z, hS_cnt j hj zstar,
          hT_cnt j hj z, hT_cnt j hj zstar, hα, hβ]
  let M : ℕ := ⌊(n : ℝ) ^ (0.35 : ℝ)⌋₊
  let Z (Δ : ℤ) : ℝ :=
    if 0 ≤ (κ0 : ℤ) + Δ ∧ (κ0 : ℤ) + Δ ≤ S₀.card ∧
       0 ≤ (κ1 : ℤ) - Δ ∧ (κ1 : ℤ) - Δ ≤ S₁.card ∧
       0 ≤ (l0 : ℤ) - Δ ∧ (l0 : ℤ) - Δ ≤ T₀.card ∧
       0 ≤ (l1 : ℤ) + Δ ∧ (l1 : ℤ) + Δ ≤ T₁.card then
      (S₀.card.choose ((κ0 : ℤ) + Δ).toNat : ℝ) * (S₁.card.choose ((κ1 : ℤ) - Δ).toNat : ℝ) *
      (T₀.card.choose ((l0 : ℤ) - Δ).toNat : ℝ) * (T₁.card.choose ((l1 : ℤ) + Δ).toNat : ℝ)
    else 0
  let wc := bitWeight c; let wc' := bitWeight c'
  have hwc : wc < s := bitWeight_lt_of_eq_false hci0
  have hwc' : wc' < s := bitWeight_lt_of_eq_false hc'i0
  have hwc1 : bitWeight c1 = wc + 1 := by
    rw [show c1 = Function.update c i₀ true by simp [c1, flipBit, hci0]]
    exact bitWeight_update_true_of_false hci0
  have hwc'1 : bitWeight c'1 = wc' + 1 := by
    rw [show c'1 = Function.update c' i₀ true by simp [c'1, flipBit, hc'i0]]
    exact bitWeight_update_true_of_false hc'i0
  let Es0_0 := (n : ℝ) / 2 * (δ ^ wc * (1 - δ) ^ (s - wc))
  let Es0_1 := (n : ℝ) / 2 * (δ ^ (s - wc) * (1 - δ) ^ wc)
  let Es1_0 := (n : ℝ) / 2 * (δ ^ (wc + 1) * (1 - δ) ^ (s - (wc + 1)))
  let Es1_1 := (n : ℝ) / 2 * (δ ^ (s - (wc + 1)) * (1 - δ) ^ (wc + 1))
  let Et0_0 := (n : ℝ) / 2 * (δ ^ wc' * (1 - δ) ^ (s - wc'))
  let Et0_1 := (n : ℝ) / 2 * (δ ^ (s - wc') * (1 - δ) ^ wc')
  let Et1_0 := (n : ℝ) / 2 * (δ ^ (wc' + 1) * (1 - δ) ^ (s - (wc' + 1)))
  let Et1_1 := (n : ℝ) / 2 * (δ ^ (s - (wc' + 1)) * (1 - δ) ^ (wc' + 1))
  have hprod_eq' : Es0_0 * Es1_1 * Et0_1 * Et1_0 = Es0_1 * Es1_0 * Et0_0 * Et1_1 := by
    have hp1 : δ ^ wc * δ ^ (s - (wc + 1)) * δ ^ (s - wc') * δ ^ (wc' + 1) = δ ^ (2 * s) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hp2 : (1 - δ) ^ (s - wc) * (1 - δ) ^ (wc + 1) * (1 - δ) ^ wc' *
        (1 - δ) ^ (s - (wc' + 1)) = (1 - δ) ^ (2 * s) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hp3 : δ ^ (s - wc) * δ ^ (wc + 1) * δ ^ wc' * δ ^ (s - (wc' + 1)) = δ ^ (2 * s) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hp4 : (1 - δ) ^ wc * (1 - δ) ^ (s - (wc + 1)) * (1 - δ) ^ (s - wc') *
        (1 - δ) ^ (wc' + 1) = (1 - δ) ^ (2 * s) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hL : Es0_0 * Es1_1 * Et0_1 * Et1_0 =
        ((n : ℝ) / 2) ^ 4 * (δ ^ wc * δ ^ (s - (wc + 1)) * δ ^ (s - wc') * δ ^ (wc' + 1)) *
        ((1 - δ) ^ (s - wc) * (1 - δ) ^ (wc + 1) * (1 - δ) ^ wc' *
          (1 - δ) ^ (s - (wc' + 1))) := by
      dsimp [Es0_0, Es1_1, Et0_1, Et1_0]; ring
    have hR : Es0_1 * Es1_0 * Et0_0 * Et1_1 =
        ((n : ℝ) / 2) ^ 4 * (δ ^ (s - wc) * δ ^ (wc + 1) * δ ^ wc' * δ ^ (s - (wc' + 1))) *
        ((1 - δ) ^ wc * (1 - δ) ^ (s - (wc + 1)) * (1 - δ) ^ (s - wc') *
          (1 - δ) ^ (wc' + 1)) := by
      dsimp [Es0_1, Es1_0, Et0_0, Et1_1]; ring
    rw [hL, hR, hp1, hp2, hp3, hp4]
  have hcard_sub_eq (A : Finset (Fin n)) :
      A.card - #{i ∈ A | zstar i = true} = #{i ∈ A | zstar i = false} := by
    have h := card_filter_add_card_filter_not (s := A) (fun i => zstar i = false)
    have hf : A.filter (fun i => ¬ zstar i = false) = A.filter (fun i => zstar i = true) := by
      ext i; simp
    rw [hf] at h; omega
  have hwin := case2_binomial_window_bound hn39 hn51 hn04
    S₀.card S₁.card T₀.card T₁.card κ0 κ1 l0 l1 hκ0_le hκ1_le hl0_le hl1_le
    Es0_0 Es0_1 Es1_0 Es1_1 Et0_0 Et0_1 Et1_0 Et1_1
    (fun E hE => by
      simp only [mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hexp_ge wc (by omega)
      · have h := hexp_ge (s - wc) (by omega); rwa [Nat.sub_sub_self (by omega)] at h
      · exact hexp_ge (wc + 1) (by omega)
      · have h := hexp_ge (s - (wc + 1)) (by omega); rwa [Nat.sub_sub_self (by omega)] at h
      · exact hexp_ge wc' (by omega)
      · have h := hexp_ge (s - wc') (by omega); rwa [Nat.sub_sub_self (by omega)] at h
      · exact hexp_ge (wc' + 1) (by omega)
      · have h := hexp_ge (s - (wc' + 1)) (by omega); rwa [Nat.sub_sub_self (by omega)] at h)
    hprod_eq'
    (by simpa [κ0, Es0_1] using hzstar_good.true_bound c)
    (by rw [hcard_sub_eq]; simpa [Es0_0] using hzstar_good.false_bound c)
    (by simpa [κ1, Es1_1, hwc1] using hzstar_good.true_bound c1)
    (by rw [hcard_sub_eq]; simpa [Es1_0, hwc1] using hzstar_good.false_bound c1)
    (by simpa [l0, Et0_1] using hzstar_good.true_bound c')
    (by rw [hcard_sub_eq]; simpa [Et0_0] using hzstar_good.false_bound c')
    (by simpa [l1, Et1_1, hwc'1] using hzstar_good.true_bound c'1)
    (by rw [hcard_sub_eq]; simpa [Et1_0, hwc'1] using hzstar_good.false_bound c'1)
  have hcard_F_Δ : ∀ Δ : ℤ, |Δ| ≤ (M : ℤ) →
      ((F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) = (κ0 : ℤ) + Δ).card : ℝ) = Z Δ := by
    intro Δ hΔ
    have hv : 0 ≤ (κ0 : ℤ) + Δ ∧ (κ0 : ℤ) + Δ ≤ S₀.card ∧
        0 ≤ (κ1 : ℤ) - Δ ∧ (κ1 : ℤ) - Δ ≤ S₁.card ∧
        0 ≤ (l0 : ℤ) - Δ ∧ (l0 : ℤ) - Δ ≤ T₀.card ∧
        0 ≤ (l1 : ℤ) + Δ ∧ (l1 : ℤ) + Δ ≤ T₁.card := by
      by_contra hnv
      have h0 : Z Δ = 0 := by simp only [Z, hnv, ↓reduceIte]
      have hZ0_pos : 0 < Z 0 := by
        simp only [Z, add_zero, sub_zero, Nat.cast_nonneg, Nat.cast_le, hκ0_le, hκ1_le,
          hl0_le, hl1_le, and_self, ↓reduceIte, Int.toNat_natCast]
        have := Nat.choose_pos hκ0_le; have := Nat.choose_pos hκ1_le
        have := Nat.choose_pos hl0_le; have := Nat.choose_pos hl1_le
        positivity
      linarith [(hwin Δ hΔ).1]
    simp only [Z, hv, and_self, ↓reduceIte]
    let a0 := ((κ0 : ℤ) + Δ).toNat
    let a1 := ((κ1 : ℤ) - Δ).toNat
    let b0 := ((l0 : ℤ) - Δ).toNat
    let b1 := ((l1 : ℤ) + Δ).toNat
    have hbij := Finset.card_bij
      (fun z _ => ((S₀.filter fun i => z i = true, S₁.filter fun i => z i = true),
                   (T₀.filter fun i => z i = true, T₁.filter fun i => z i = true)))
      (s := F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) = (κ0 : ℤ) + Δ)
      (t := (S₀.powersetCard a0 ×ˢ S₁.powersetCard a1) ×ˢ
        (T₀.powersetCard b0 ×ˢ T₁.powersetCard b1))
      (fun z hz => by
        have hzF := (mem_filter.1 hz).1
        have hk0z := (mem_filter.1 hz).2
        obtain ⟨_, hαz, hβz, hγz⟩ := (hF_iff z).1 hzF
        have hS_z := hcount_S z; have hT_z := hcount_T z; have hγ_z := hcount_γ z
        have hS_zs := hcount_S zstar; have hT_zs := hcount_T zstar; have hγ_zs := hcount_γ zstar
        have ha0_eq : #{i ∈ S₀ | z i = true} = a0 := by omega
        have ha1_eq : #{i ∈ S₁ | z i = true} = a1 := by omega
        have hb0_eq : #{i ∈ T₀ | z i = true} = b0 := by omega
        have hb1_eq : #{i ∈ T₁ | z i = true} = b1 := by omega
        exact mem_product.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨filter_subset _ _, ha0_eq⟩,
          mem_powersetCard.2 ⟨filter_subset _ _, ha1_eq⟩⟩,
          mem_product.2 ⟨mem_powersetCard.2 ⟨filter_subset _ _, hb0_eq⟩,
          mem_powersetCard.2 ⟨filter_subset _ _, hb1_eq⟩⟩⟩)
      (fun z₁ hz₁ z₂ hz₂ heq => by
        have h1 := ((hF_iff z₁).1 (mem_filter.1 hz₁).1).1
        have h2 := ((hF_iff z₂).1 (mem_filter.1 hz₂).1).1
        funext i
        by_cases hiS0 : i ∈ S₀
        · have he := congrArg (fun p => p.1.1) heq; dsimp only at he
          have : i ∈ S₀.filter (fun j => z₁ j = true) ↔
            i ∈ S₀.filter (fun j => z₂ j = true) := by rw [he]
          simp only [mem_filter, hiS0, true_and] at this; exact Bool.eq_iff_iff.2 this
        · by_cases hiS1 : i ∈ S₁
          · have he := congrArg (fun p => p.1.2) heq; dsimp only at he
            have : i ∈ S₁.filter (fun j => z₁ j = true) ↔
              i ∈ S₁.filter (fun j => z₂ j = true) := by rw [he]
            simp only [mem_filter, hiS1, true_and] at this; exact Bool.eq_iff_iff.2 this
          · by_cases hiT0 : i ∈ T₀
            · have he := congrArg (fun p => p.2.1) heq; dsimp only at he
              have : i ∈ T₀.filter (fun j => z₁ j = true) ↔
                i ∈ T₀.filter (fun j => z₂ j = true) := by rw [he]
              simp only [mem_filter, hiT0, true_and] at this; exact Bool.eq_iff_iff.2 this
            · by_cases hiT1 : i ∈ T₁
              · have he := congrArg (fun p => p.2.2) heq; dsimp only at he
                have : i ∈ T₁.filter (fun j => z₁ j = true) ↔
                  i ∈ T₁.filter (fun j => z₂ j = true) := by rw [he]
                simp only [mem_filter, hiT1, true_and] at this; exact Bool.eq_iff_iff.2 this
              · have hiST : i ∉ ST := by
                  simp only [ST, S, mem_union, not_or]
                  exact ⟨⟨hiS0, hiS1⟩, ⟨hiT0, hiT1⟩⟩
                rw [h1 i hiST, h2 i hiST])
      (fun p hp => by
        simp only [mem_product, mem_powersetCard] at hp
        rcases hp with ⟨⟨⟨hA0, hcA0⟩, ⟨hA1, hcA1⟩⟩, ⟨⟨hB0, hcB0⟩, ⟨hB1, hcB1⟩⟩⟩
        let z : BitString n := fun i =>
          if i ∈ S₀ then decide (i ∈ p.1.1)
          else if i ∈ S₁ then decide (i ∈ p.1.2)
          else if i ∈ T₀ then decide (i ∈ p.2.1)
          else if i ∈ T₁ then decide (i ∈ p.2.2)
          else zstar i
        have hzS0 : S₀.filter (fun i => z i = true) = p.1.1 := by
          ext i; simp only [mem_filter, z]
          by_cases hi : i ∈ S₀
          · simp [hi]
          · exact ⟨fun h => absurd h.1 hi, fun h => absurd (hA0 h) hi⟩
        have hzS1 : S₁.filter (fun i => z i = true) = p.1.2 := by
          ext i; simp only [mem_filter, z]
          by_cases hi : i ∈ S₁
          · have h0 : i ∉ S₀ := Finset.disjoint_right.1 hd_S01 hi
            simp [hi, h0]
          · exact ⟨fun h => absurd h.1 hi, fun h => absurd (hA1 h) hi⟩
        have hzT0 : T₀.filter (fun i => z i = true) = p.2.1 := by
          ext i; simp only [mem_filter, z]
          by_cases hi : i ∈ T₀
          · have h0 : i ∉ S₀ := Finset.disjoint_right.1 hd_S0T0 hi
            have h1 : i ∉ S₁ := Finset.disjoint_right.1 hd_S1T0 hi
            simp [hi, h0, h1]
          · exact ⟨fun h => absurd h.1 hi, fun h => absurd (hB0 h) hi⟩
        have hzT1 : T₁.filter (fun i => z i = true) = p.2.2 := by
          ext i; simp only [mem_filter, z]
          by_cases hi : i ∈ T₁
          · have h0 : i ∉ S₀ := Finset.disjoint_right.1 hd_S0T1 hi
            have h1 : i ∉ S₁ := Finset.disjoint_right.1 hd_S1T1 hi
            have h2 : i ∉ T₀ := Finset.disjoint_right.1 hd_T01 hi
            simp [hi, h0, h1, h2]
          · exact ⟨fun h => absurd h.1 hi, fun h => absurd (hB1 h) hi⟩
        refine ⟨z, mem_filter.2 ⟨(hF_iff z).2 ⟨fun i hi => by
            have : i ∉ S₀ ∧ i ∉ S₁ ∧ i ∉ T₀ ∧ i ∉ T₁ := by
              simp only [ST, S, mem_union, not_or] at hi
              exact ⟨hi.1.1, hi.1.2, hi.2.1, hi.2.2⟩
            simp [z, this.1, this.2.1, this.2.2.1, this.2.2.2],
          by dsimp only [α₁]; rw [hcount_S, hzS0, hzS1, hcA0, hcA1, hcount_S zstar]
             dsimp only [κ0, κ1, a0, a1]; omega,
          by dsimp only [β₁]; rw [hcount_T, hzT0, hzT1, hcB0, hcB1, hcount_T zstar]
             dsimp only [l0, l1, b0, b1]; omega,
          by dsimp only [γ]
             rw [hcount_γ, hzS0, hzS1, hzT0, hzT1, hcA0, hcA1, hcB0, hcB1, hcount_γ zstar]
             dsimp only [κ0, κ1, l0, l1, a0, a1, b0, b1]; omega⟩,
          by rw [hzS0, hcA0]; dsimp only [a0]; omega⟩,
          Prod.ext (Prod.ext hzS0 hzS1) (Prod.ext hzT0 hzT1)⟩)
    rw [hbij, card_product, card_product, card_product, card_powersetCard, card_powersetCard,
      card_powersetCard, card_powersetCard]
    push_cast; ring
  let K : ℕ := ⌊(n : ℝ) ^ (0.21 : ℝ)⌋₊
  have hK_le_M : K ≤ M := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hGF_window : ∀ z ∈ GF, |(#{i ∈ S₀ | z i = true} : ℤ) - (κ0 : ℤ)| ≤ (K : ℤ) := by
    intro z hz
    have hzF : z ∈ F := mem_filter.2 ⟨((hGoodSet z).1 (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩
    have hz_sph : y ∈ hammingSphere z r := ((hGoodSet z).1 (mem_filter.1 hz).1).2.1
    obtain ⟨hagr, hαz, hβz, hγz⟩ := (hF_iff z).1 hzF
    exact case2_fiber_window_bound U y b ystar hystar_def hham_ystar hbc hbc1 hbc'_ne
      hd_S01 hd_T01 hd_ST hcount_S hcount_T hcount_γ z zstar hz_sph hzstar_sph hagr hαz hβz hγz
  let winK : Finset ℤ := Icc (-(K : ℤ)) (K : ℤ)
  let winM : Finset ℤ := Icc (-(M : ℤ)) (M : ℤ)
  have hGF_le_sum : (GF.card : ℝ) ≤ ∑ Δ ∈ winK, Z Δ := by
    have hsub : GF ⊆ winK.biUnion fun Δ => F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) =
      (κ0 : ℤ) + Δ := by
      intro z hz
      have hΔ := hGF_window z hz
      refine mem_biUnion.2 ⟨(#{i ∈ S₀ | z i = true} : ℤ) - (κ0 : ℤ), mem_Icc.2 (abs_le.1 hΔ),
        mem_filter.2 ⟨mem_filter.2 ⟨((hGoodSet z).1 (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩,
          by omega⟩⟩
    have hnat : GF.card ≤ ∑ Δ ∈ winK, (F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) =
      (κ0 : ℤ) + Δ).card :=
      (card_le_card hsub).trans card_biUnion_le
    calc (GF.card : ℝ) ≤ ∑ Δ ∈ winK, ((F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) =
      (κ0 : ℤ) + Δ).card : ℝ) := by
          exact_mod_cast hnat
      _ = ∑ Δ ∈ winK, Z Δ := sum_congr rfl fun Δ hΔ =>
          hcard_F_Δ Δ ((abs_le.2 (mem_Icc.1 hΔ)).trans (by exact_mod_cast hK_le_M))
  have hsum_le_F : ∑ Δ ∈ winM, Z Δ ≤ (F.card : ℝ) := by
    have hnat : ∑ Δ ∈ winM, (F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) =
      (κ0 : ℤ) + Δ).card ≤ F.card := by
      rw [← card_biUnion (fun a _ b _ hab => disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      exact card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    calc ∑ Δ ∈ winM, Z Δ
        = ∑ Δ ∈ winM, ((F.filter fun z => (#{i ∈ S₀ | z i = true} : ℤ) =
          (κ0 : ℤ) + Δ).card : ℝ) :=
          sum_congr rfl fun Δ hΔ => (hcard_F_Δ Δ (abs_le.2 (mem_Icc.1 hΔ))).symm
      _ ≤ (F.card : ℝ) := by exact_mod_cast hnat
  have hZ0_nn : 0 ≤ Z 0 := by dsimp [Z]; split_ifs <;> positivity
  have hnum_le : ∑ Δ ∈ winK, Z Δ ≤ (6 : ℝ) * (n : ℝ) ^ (0.21 : ℝ) * Z 0 := by
    calc ∑ Δ ∈ winK, Z Δ
        ≤ ∑ _Δ ∈ winK, (2 * Z 0) := sum_le_sum fun Δ hΔ =>
            (hwin Δ ((abs_le.2 (mem_Icc.1 hΔ)).trans (by exact_mod_cast hK_le_M))).2
      _ = (winK.card : ℝ) * (2 * Z 0) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (3 * (n : ℝ) ^ (0.21 : ℝ)) * (2 * Z 0) := by
          have hc : (winK.card : ℝ) = 2 * (K : ℝ) + 1 := by
            have : winK.card = 2 * K + 1 := by
              dsimp [winK]; rw [Int.card_Icc]; omega
            exact_mod_cast this
          have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (0.21 : ℝ) := Nat.floor_le (by positivity)
          have h1 : (winK.card : ℝ) ≤ 3 * (n : ℝ) ^ (0.21 : ℝ) := by
            linarith only [hc, hK_le, h2_21]
          gcongr
      _ = 6 * (n : ℝ) ^ (0.21 : ℝ) * Z 0 := by ring
  have hden_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) * Z 0 ≤ ∑ Δ ∈ winM, Z Δ := by
    calc (1 / 2 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) * Z 0
        = (n : ℝ) ^ (0.35 : ℝ) * ((1 / 2 : ℝ) * Z 0) := by ring
      _ ≤ (winM.card : ℝ) * ((1 / 2 : ℝ) * Z 0) := by
          have hc : (winM.card : ℝ) = 2 * (M : ℝ) + 1 := by
            have : winM.card = 2 * M + 1 := by dsimp [winM]; rw [Int.card_Icc]; omega
            exact_mod_cast this
          have hM_gt : (n : ℝ) ^ (0.35 : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
          have : (n : ℝ) ^ (0.35 : ℝ) ≤ (winM.card : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) M]
          gcongr
      _ = ∑ _Δ ∈ winM, ((1 / 2 : ℝ) * Z 0) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ Δ ∈ winM, Z Δ := sum_le_sum fun Δ hΔ => (hwin Δ (abs_le.2 (mem_Icc.1 hΔ))).1
  have hratio_14 : (6 * (n : ℝ) ^ (0.21 : ℝ)) ≤
    (12 / (n : ℝ) ^ (0.14 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (0.35 : ℝ)) := by
    have hpow : (n : ℝ) ^ (0.21 : ℝ) * (n : ℝ) ^ (0.14 : ℝ) = (n : ℝ) ^ (0.35 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    field_simp; linarith only [hpow]
  calc (GF.card : ℝ) ≤ ∑ Δ ∈ winK, Z Δ := hGF_le_sum
    _ ≤ 6 * (n : ℝ) ^ (0.21 : ℝ) * Z 0 := hnum_le
    _ ≤ (12 / (n : ℝ) ^ (0.14 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) * Z 0) := by
        have : 6 * (n : ℝ) ^ (0.21 : ℝ) * Z 0 ≤
            (12 / (n : ℝ) ^ (0.14 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (0.35 : ℝ)) * Z 0 :=
          mul_le_mul_of_nonneg_right hratio_14 hZ0_nn
        linarith
    _ ≤ (20 / (n : ℝ) ^ (0.05 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) * Z 0) := by gcongr
    _ ≤ (20 / (n : ℝ) ^ (0.05 : ℝ)) * ∑ Δ ∈ winM, Z Δ := by gcongr
    _ ≤ (20 / (n : ℝ) ^ (0.05 : ℝ)) * (F.card : ℝ) := by gcongr

/-- **Lemma 12 (`lemma:easy2`)**: for sufficiently large `n`, any `U` in the support of `U` (in
particular, any typical `U`), and any `y` with `ham(y, U i) ≥ n^{0.4}` for all `i : Fin s`,
`Pr_{z ~ Z_U}[y ∈ Sphere_r(z) ∧ good(z, U)] ≤ 20 / n^{0.05}` (which is `o(1/q)`;
`sections/Boolean-lower-bound.tex:1169-1177`). -/
theorem prob_query_hits_sphere_and_good_le :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hr : radiusParam n ≤ n) (U : Fin (sampleParam n) → BitString n),
        (compatibleCenters (radiusParam n) U).Nonempty →
        ∀ (y : BitString n),
        (∀ i : Fin (sampleParam n), (n : ℝ) ^ (0.4 : ℝ) ≤ (hammingDist y (U i) : ℝ)) →
        ((posteriorCenterDist n (radiusParam n) (sampleParam n) hr U).toOuterMeasure
          {z | y ∈ hammingSphere z (radiusParam n) ∧ IsGoodPair (deltaParam n) z U}).toReal ≤
          20 / (n : ℝ) ^ (0.05 : ℝ) := by
  classical
  -- Gather all needed asymptotic inequalities on `n`.
  have hn_conds : ∀ᶠ n : ℕ in atTop,
      (10 : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ) ∧
      (128 : ℝ) ≤ (n : ℝ) ^ (0.39 : ℝ) ∧
      (n : ℝ) ^ (0.35 : ℝ) + 1 ≤ (n : ℝ) ^ (0.51 : ℝ) ∧
      (128 : ℝ) * (n : ℝ) ^ (0.35 : ℝ) ≤ (n : ℝ) ^ (0.39 : ℝ) ∧
      (n : ℝ) ^ (0.21 : ℝ) + (radiusParam n : ℝ) < (n : ℝ) / 3 ∧
      (n : ℝ) ^ (0.51 : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) / 6 ∧
      (n : ℝ) ^ (0.21 : ℝ) < (n : ℝ) ^ (0.4 : ℝ) ∧
      (n : ℝ) ^ (0.51 : ℝ) ≤ (n : ℝ) / 12 ∧
      (12 : ℝ) / (n : ℝ) ^ (0.14 : ℝ) ≤ 20 / (n : ℝ) ^ (0.05 : ℝ) ∧
      (2 : ℝ) ≤ (n : ℝ) ^ (0.21 : ℝ) ∧
      (5 : ℝ) / 6 ≤ (1 - deltaParam n) ^ (sampleParam n) ∧
      deltaParam n ≤ 1 / 2 := by
    have hpow05 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).comp tendsto_natCast_atTop_atTop
    have hpow04 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.04)).comp tendsto_natCast_atTop_atTop
    have hpow09 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.09)).comp tendsto_natCast_atTop_atTop
    have hpow16 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.16)).comp tendsto_natCast_atTop_atTop
    have hpow19 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.19)).comp tendsto_natCast_atTop_atTop
    have hpow39 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.39)).comp tendsto_natCast_atTop_atTop
    have hpow49 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.49)).comp tendsto_natCast_atTop_atTop
    have hpow21 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.21)).comp tendsto_natCast_atTop_atTop
    have h1mδ : ∀ᶠ n : ℕ in atTop, (5 / 6 : ℝ) ≤ (1 - deltaParam n) ^ (sampleParam n) := by
      filter_upwards [tendsto_deltaParam_mul_sampleParam_zero.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
        tendsto_deltaParam_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 2] with n hds hδ _
      have hbern :
          1 - (sampleParam n : ℝ) * deltaParam n ≤ (1 - deltaParam n) ^ (sampleParam n) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
        exact one_add_mul_le_pow (by linarith) (sampleParam n)
      linarith
    filter_upwards [hpow05.eventually_ge_atTop 10, hpow04.eventually_ge_atTop 128,
      hpow09.eventually_ge_atTop 2, hpow16.eventually_ge_atTop 2, hpow19.eventually_ge_atTop 2,
      hpow39.eventually_ge_atTop 128, hpow49.eventually_ge_atTop 12, hpow21.eventually_ge_atTop 2,
      h1mδ, tendsto_deltaParam_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      eventually_radiusParam_bounds, eventually_ge_atTop 16]
      with n h05 h04 h09 h16 h19 h39 h49 h21 h1md hδ hrb hn
    dsimp only [Function.comp_apply] at h05 h04 h09 h16 h19 h39 h49 h21
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit (a b : ℝ) : (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) :=
      (Real.rpow_add hn_pos a b).symm
    refine ⟨h05, h39, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h21, h1md, by linarith⟩
    · have : (n : ℝ) ^ (0.35 : ℝ) * (n : ℝ) ^ (0.16 : ℝ) = (n : ℝ) ^ (0.51 : ℝ) := by
        rw [hsplit]; norm_num
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (0.35 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      nlinarith
    · have : (n : ℝ) ^ (0.35 : ℝ) * (n : ℝ) ^ (0.04 : ℝ) = (n : ℝ) ^ (0.39 : ℝ) := by
        rw [hsplit]; norm_num
      nlinarith
    · have hr_le : (radiusParam n : ℝ) ≤ (n : ℝ) / 10 := by
        have : (10 : ℝ) * (radiusParam n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrb.2
        linarith
      have h1 : (n : ℝ) ^ (0.21 : ℝ) * (n : ℝ) ^ (0.79 : ℝ) = (n : ℝ) := by
        rw [hsplit, show (0.21 : ℝ) + 0.79 = 1 by norm_num, Real.rpow_one]
      have h79 : (6 : ℝ) ≤ (n : ℝ) ^ (0.79 : ℝ) := by
        have h079 : (n : ℝ) ^ (0.39 : ℝ) * (n : ℝ) ^ (0.4 : ℝ) = (n : ℝ) ^ (0.79 : ℝ) := by
          rw [hsplit]; norm_num
        have h1' : (1 : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        nlinarith
      nlinarith
    · have : (n : ℝ) ^ (0.51 : ℝ) * (n : ℝ) ^ (0.39 : ℝ) = (n : ℝ) ^ (0.9 : ℝ) := by
        rw [hsplit]; norm_num
      nlinarith [Real.rpow_pos_of_pos hn_pos (0.51 : ℝ)]
    · have : (n : ℝ) ^ (0.21 : ℝ) * (n : ℝ) ^ (0.19 : ℝ) = (n : ℝ) ^ (0.4 : ℝ) := by
        rw [hsplit]; norm_num
      nlinarith
    · have : (n : ℝ) ^ (0.51 : ℝ) * (n : ℝ) ^ (0.49 : ℝ) = (n : ℝ) := by
        rw [hsplit, show (0.51 : ℝ) + 0.49 = 1 by norm_num, Real.rpow_one]
      nlinarith
    · have h09' : (n : ℝ) ^ (0.05 : ℝ) * (n : ℝ) ^ (0.09 : ℝ) = (n : ℝ) ^ (0.14 : ℝ) := by
        rw [hsplit]; norm_num
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← h09']
      nlinarith
  filter_upwards [hn_conds, eventually_sample_and_hyperplane_pos, eventually_two_pow_sampleParam_lt,
    eventually_ge_atTop 4] with n hnc hs_pos h2s hn4
  rcases hnc with ⟨hn10, hn39, hn51, hn04, hr_n3, h51_9, h21_4, h51_n, h14_05, h2_21, h1mδ, hδ_half⟩
  set r := radiusParam n
  set s := sampleParam n
  set δ := deltaParam n
  intro hr U hU y hy
  rw [posteriorCenterDist_eq_uniformOfFinset hr U hU,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  simp only [Set.mem_ofPred_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_pos : 0 < δ := deltaParam_pos (by omega)
  have hδs_ge : (n : ℝ) ^ (-0.1 : ℝ) ≤ δ ^ s := deltaParam_pow_sampleParam_ge hn4
  -- Lower bound on any good expectation `(n/2) * δ^k (1-δ)^{s-k} ≥ n^{0.9}/2`.
  have hexp_ge : ∀ k ≤ s, (n : ℝ) ^ (0.9 : ℝ) / 2 ≤ (n : ℝ) / 2 * (δ ^ k * (1 - δ) ^ (s - k)) := by
    intro k hk
    have hpow : δ ^ s ≤ δ ^ k * (1 - δ) ^ (s - k) := by
      have hle : δ ^ (s - k) ≤ (1 - δ) ^ (s - k) := pow_le_pow_left₀ hδ_pos.le (by linarith) _
      calc δ ^ s = δ ^ k * δ ^ (s - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
        _ ≤ δ ^ k * (1 - δ) ^ (s - k) := mul_le_mul_of_nonneg_left hle (pow_nonneg hδ_pos.le _)
    have h9 : (n : ℝ) ^ (0.9 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-0.1 : ℝ) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (-0.1 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-0.1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hn_pos]
      norm_num
    rw [h9]
    have : (n : ℝ) * (n : ℝ) ^ (-0.1 : ℝ) ≤ (n : ℝ) * (δ ^ k * (1 - δ) ^ (s - k)) :=
      mul_le_mul_of_nonneg_left (hδs_ge.trans hpow) hn_pos.le
    linarith
  let GoodSet := (compatibleCenters r U).filter
    fun z => y ∈ hammingSphere z r ∧ IsGoodPair δ z U
  -- Split into Case 1 and Case 2 (`sections/Boolean-lower-bound.tex:1205, 1353`).
  by_cases hCase1 : ∃ cstar : BitString s,
      (n : ℝ) ^ (0.2 : ℝ) ≤ (#{i ∈ colSet U cstar | y i = true} : ℝ) ∧
      (n : ℝ) ^ (0.2 : ℝ) ≤ (#{i ∈ colSet U cstar | y i = false} : ℝ)
  · -- **Case 1**: partition `compatibleCenters r U` by `R(z) = z|_{col_{c*}(U)^c}`.
    rcases hCase1 with ⟨cstar, hm1, hm0⟩
    let C := colSet U cstar
    let R (z : BitString n) : BitString n := fun i => if i ∈ C then false else z i
    let fibers := (compatibleCenters r U).image R
    -- It suffices to prove `#{z ∈ GoodSet | R z = f} / #{z ∈ compatibleCenters | R z = f} ≤ 20 /
    -- n^{0.05}` on every fiber `f`.
    have hfiber : ∀ f ∈ fibers,
        ((GoodSet.filter fun z => R z = f).card : ℝ) ≤
          (20 / (n : ℝ) ^ (0.05 : ℝ)) * (((compatibleCenters r U).filter fun z => R z =
            f).card : ℝ) := by
      intro f _
      let F := (compatibleCenters r U).filter fun z => R z = f
      let GF := GoodSet.filter fun z => R z = f
      rcases GF.eq_empty_or_nonempty with hE | ⟨z0, hz0⟩
      · dsimp only [GF] at hE; rw [hE, card_empty, Nat.cast_zero]; positivity
      have hz0_compat : z0 ∈ compatibleCenters r U := (mem_filter.1 (mem_filter.1 hz0).1).1
      have hz0_good : IsGoodPair δ z0 U := (mem_filter.1 (mem_filter.1 hz0).1).2.2
      have hz0_R : R z0 = f := (mem_filter.1 hz0).2
      let α₀ := #{i ∈ C | z0 i = false}
      let α₁ := #{i ∈ C | z0 i = true}
      let m₀ := #{i ∈ C | y i = false}
      let m₁ := #{i ∈ C | y i = true}
      have hα_sum : α₀ + α₁ = C.card := by
        have h := card_filter_add_card_filter_not (s := C) (fun i => z0 i = false)
        have hf : C.filter (fun i => ¬ z0 i = false) = C.filter (fun i => z0 i = true) := by
          ext i; simp
        rwa [hf] at h
      have hm_sum : m₀ + m₁ = C.card := by
        have h := card_filter_add_card_filter_not (s := C) (fun i => y i = false)
        have hf : C.filter (fun i => ¬ y i = false) = C.filter (fun i => y i = true) := by
          ext i; simp
        rwa [hf] at h
      have hα0_ge : (n : ℝ) ^ (0.9 : ℝ) / 3 ≤ (α₀ : ℝ) := by
        have h1 := hz0_good.false_bound cstar
        have h2 := hexp_ge (bitWeight cstar) (bitWeight_le cstar)
        linarith [(abs_le.1 h1).1]
      have hα1_ge : (n : ℝ) ^ (0.9 : ℝ) / 3 ≤ (α₁ : ℝ) := by
        have h1 := hz0_good.true_bound cstar
        have h2 := hexp_ge (s - bitWeight cstar) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self (bitWeight_le cstar)] at h2
        linarith [(abs_le.1 h1).1]
      -- Every `z ∈ F` has the same `#{i ∈ C | z i = true} = α₁`, and conversely any `z` agreeing
      -- with `z0` outside `C` with `α₁` ones in `C` lies in `F`.
      have hF_iff : ∀ z : BitString n,
          z ∈ F ↔ (∀ i ∉ C, z i = z0 i) ∧ #{i ∈ C | z i = true} = α₁ := by
        intro z
        have hR_iff : R z = R z0 ↔ ∀ i ∉ C, z i = z0 i := by
          constructor
          · intro h i hi; have := congrFun h i; simpa [R, hi] using this
          · intro h; funext i; by_cases hi : i ∈ C <;> simp [R, hi, h]
        constructor
        · intro hz
          have hz_c := (mem_filter.1 hz).1
          have hz_R : R z = R z0 := (mem_filter.1 hz).2.trans hz0_R.symm
          have hagr := hR_iff.1 hz_R
          refine ⟨hagr, ?_⟩
          -- Use `hammingDist (U j0) z = r = hammingDist (U j0) z0` for `j0 : Fin s` (`0 < s`).
          let j0 : Fin s := ⟨0, by omega⟩
          have hham_eq : hammingDist (U j0) z = hammingDist (U j0) z0 := by
            rw [mem_compatibleCenters.1 hz_c j0, mem_compatibleCenters.1 hz0_compat j0]
          have hsplit' (w : BitString n) :
              hammingDist (U j0) w = #{i ∈ C | U j0 i ≠ w i} + #{i ∈ Cᶜ | U j0 i ≠ w i} := by
            have h := (card_filter_add_card_filter_not (s :=
              univ.filter fun i => U j0 i ≠ w i) (· ∈ C)).symm
            rw [filter_filter, filter_filter] at h
            have h1 : (univ.filter fun i => U j0 i ≠ w i ∧
              i ∈ C) = C.filter fun i => U j0 i ≠ w i := by
              ext i; simp [and_comm]
            have h2 : (univ.filter fun i => U j0 i ≠ w i ∧
              i ∉ C) = Cᶜ.filter fun i => U j0 i ≠ w i := by
              ext i; simp [and_comm]
            rw [h1, h2] at h; exact h
          have hout : #{i ∈ Cᶜ | U j0 i ≠ z i} = #{i ∈ Cᶜ | U j0 i ≠ z0 i} := by
            refine congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
          rw [hsplit' z, hsplit' z0, hout] at hham_eq
          have hin : #{i ∈ C | U j0 i ≠ z i} = #{i ∈ C | U j0 i ≠ z0 i} := by omega
          have hconst : ∀ i ∈ C, U j0 i = cstar j0 := fun i hi => congrFun (mem_colSet.1 hi) j0
          cases hc0 : cstar j0
          · have hrew (w : BitString n) : C.filter (fun i => U j0 i ≠ w i) =
            C.filter (fun i => w i = true) := by
              refine filter_congr fun i hi => by rw [hconst i hi, hc0]; cases w i <;> simp
            rw [hrew z, hrew z0] at hin; exact hin
          · have hrew (w : BitString n) : C.filter (fun i => U j0 i ≠ w i) =
            C.filter (fun i => w i = false) := by
              refine filter_congr fun i hi => by rw [hconst i hi, hc0]; cases w i <;> simp
            rw [hrew z, hrew z0] at hin
            have hz_sum : #{i ∈ C | z i = false} + #{i ∈ C | z i = true} = C.card := by
              have h := card_filter_add_card_filter_not (s := C) (fun i => z i = false)
              have hf : C.filter (fun i => ¬ z i = false) = C.filter (fun i => z i = true) := by
                ext i; simp
              rwa [hf] at h
            omega
        · rintro ⟨hagr, hcard⟩
          refine mem_filter.2 ⟨mem_compatibleCenters.2 fun j => ?_, hz0_R ▸ hR_iff.2 hagr⟩
          rw [← mem_compatibleCenters.1 hz0_compat j]
          have hsplit' (w : BitString n) :
              hammingDist (U j) w = #{i ∈ C | U j i ≠ w i} + #{i ∈ Cᶜ | U j i ≠ w i} := by
            have h := (card_filter_add_card_filter_not (s :=
              univ.filter fun i => U j i ≠ w i) (· ∈ C)).symm
            rw [filter_filter, filter_filter] at h
            have h1 : (univ.filter fun i => U j i ≠ w i ∧
              i ∈ C) = C.filter fun i => U j i ≠ w i := by
              ext i; simp [and_comm]
            have h2 : (univ.filter fun i => U j i ≠ w i ∧
              i ∉ C) = Cᶜ.filter fun i => U j i ≠ w i := by
              ext i; simp [and_comm]
            rw [h1, h2] at h; exact h
          rw [hsplit' z, hsplit' z0]
          have hout : #{i ∈ Cᶜ | U j i ≠ z i} = #{i ∈ Cᶜ | U j i ≠ z0 i} :=
            congrArg Finset.card (filter_congr fun i hi => by rw [hagr i (mem_compl.1 hi)])
          have hconst : ∀ i ∈ C, U j i = cstar j := fun i hi => congrFun (mem_colSet.1 hi) j
          have hin : #{i ∈ C | U j i ≠ z i} = #{i ∈ C | U j i ≠ z0 i} := by
            cases hcj : cstar j
            · have hrew (w : BitString n) : C.filter (fun i => U j i ≠ w i) =
              C.filter (fun i => w i = true) := by
                refine filter_congr fun i hi => by rw [hconst i hi, hcj]; cases w i <;> simp
              rw [hrew z, hrew z0]; exact hcard
            · have hrew (w : BitString n) : C.filter (fun i => U j i ≠ w i) =
              C.filter (fun i => w i = false) := by
                refine filter_congr fun i hi => by rw [hconst i hi, hcj]; cases w i <;> simp
              rw [hrew z, hrew z0]
              have hz_sum : #{i ∈ C | z i = false} + #{i ∈ C | z i = true} = C.card := by
                have h := card_filter_add_card_filter_not (s := C) (fun i => z i = false)
                have hf : C.filter (fun i => ¬ z i = false) = C.filter (fun i => z i = true) := by
                  ext i; simp
                rwa [hf] at h
              omega
          rw [hin, hout]
      -- Compute `F.card = C.card.choose α₁`.
      have hF_card : F.card = C.card.choose α₁ := by
        have h := Finset.card_bij (fun z _ => C.filter fun i => z i = true)
          (s := F) (t := C.powersetCard α₁)
          (fun z hz => mem_powersetCard.2 ⟨filter_subset _ _, (hF_iff z).1 hz |>.2⟩)
          (fun z₁ hz₁ z₂ hz₂ heq => by
            funext i
            by_cases hi : i ∈ C
            · have : i ∈ C.filter (fun k => z₁ k = true) ↔ i ∈ C.filter (fun k => z₂ k = true) := by
                rw [heq]
              simp only [mem_filter, hi, true_and] at this
              exact Bool.eq_iff_iff.2 this
            · rw [(hF_iff z₁).1 hz₁ |>.1 i hi, (hF_iff z₂).1 hz₂ |>.1 i hi])
          (fun T hT => by
            rw [mem_powersetCard] at hT
            let z : BitString n := fun i => if i ∈ C then decide (i ∈ T) else z0 i
            refine ⟨z, (hF_iff z).2 ⟨fun i hi => by simp [z, hi], ?_⟩, ?_⟩
            · convert hT.2; ext i; simp only [mem_filter, z]
              by_cases hi : i ∈ C
              · simp [hi]
              · exact ⟨fun h => absurd h.1 hi, fun hiT => absurd (hT.1 hiT) hi⟩
            · ext i; simp only [mem_filter, z]
              by_cases hi : i ∈ C
              · simp [hi]
              · exact ⟨fun h => absurd h.1 hi, fun hiT => absurd (hT.1 hiT) hi⟩)
        rw [h, card_powersetCard]
      -- For `z ∈ GF`, `hammingDist y z = r` determines `k(z) = #{i ∈ C | y i = false ∧ z i = true}`
      -- uniquely!
      have hk_uniq : ∃ k : ℕ, k ≤ α₁ ∧ ∀ z ∈ GF, #{i ∈ C | y i = false ∧ z i = true} = k := by
        have hsplit_y (z : BitString n) :
            hammingDist y z = #{i ∈ C | y i ≠ z i} + #{i ∈ Cᶜ | y i ≠ z i} := by
          have h := (card_filter_add_card_filter_not (s :=
            univ.filter fun i => y i ≠ z i) (· ∈ C)).symm
          rw [filter_filter, filter_filter] at h
          have h1 : (univ.filter fun i => y i ≠ z i ∧ i ∈ C) = C.filter fun i => y i ≠ z i := by
            ext i; simp [and_comm]
          have h2 : (univ.filter fun i => y i ≠ z i ∧ i ∉ C) = Cᶜ.filter fun i => y i ≠ z i := by
            ext i; simp [and_comm]
          rw [h1, h2] at h; exact h
        have hC_rel (z : BitString n) (hzF : z ∈ F) :
            #{i ∈ C | y i ≠ z i} + α₁ = 2 * #{i ∈ C | y i = false ∧ z i = true} + m₁ := by
          have h1 : #{i ∈ C | y i ≠ z i} =
              #{i ∈ C | y i = false ∧ z i = true} + #{i ∈ C | y i = true ∧ z i = false} := by
            have h := (card_filter_add_card_filter_not (s :=
              C.filter fun i => y i ≠ z i) (fun i => y i = false)).symm
            rw [filter_filter, filter_filter] at h
            have ha : (C.filter fun i => y i ≠ z i ∧ y i = false) = C.filter fun i => y i = false ∧
              z i = true := by
              ext i; simp only [mem_filter]; cases y i <;> cases z i <;> simp
            have hb : (C.filter fun i => y i ≠ z i ∧ ¬ y i = false) = C.filter fun i => y i = true ∧
              z i = false := by
              ext i; simp only [mem_filter]; cases y i <;> cases z i <;> simp
            rw [ha, hb] at h; exact h
          have h2 : #{i ∈ C | y i = true ∧ z i = false} + #{i ∈ C | y i = true ∧
            z i = true} = m₁ := by
            have h := card_filter_add_card_filter_not (s :=
              C.filter fun i => y i = true) (fun i => z i = false)
            rw [filter_filter, filter_filter] at h
            have hb : (C.filter fun i => y i = true ∧
              ¬ z i = false) = C.filter fun i => y i = true ∧ z i = true := by
              ext i; simp
            rw [hb] at h; exact h
          have h3 : #{i ∈ C | y i = false ∧ z i = true} + #{i ∈ C | y i = true ∧
            z i = true} = α₁ := by
            have h := card_filter_add_card_filter_not (s :=
              C.filter fun i => z i = true) (fun i => y i = false)
            rw [filter_filter, filter_filter] at h
            have ha : (C.filter fun i => z i = true ∧ y i = false) = C.filter fun i => y i = false ∧
              z i = true := by
              ext i; simp [and_comm]
            have hb : (C.filter fun i => z i = true ∧
              ¬ y i = false) = C.filter fun i => y i = true ∧ z i = true := by
              ext i; simp [and_comm]
            rw [ha, hb] at h; rw [← (hF_iff z).1 hzF |>.2]; exact h
          omega
        let k0 := #{i ∈ C | y i = false ∧ z0 i = true}
        refine ⟨k0, ?_, fun z hz => ?_⟩
        · exact card_le_card fun i hi => by simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩
        · have hzF : z ∈ F :=
          mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩
          have hz0F : z0 ∈ F := mem_filter.2 ⟨hz0_compat, hz0_R⟩
          have hham : hammingDist y z = hammingDist y z0 := by
            have h1 := mem_hammingSphere.1 (mem_filter.1 (mem_filter.1 hz).1).2.1
            have h2 := mem_hammingSphere.1 (mem_filter.1 (mem_filter.1 hz0).1).2.1
            rw [h1, h2]
          have hout : #{i ∈ Cᶜ | y i ≠ z i} = #{i ∈ Cᶜ | y i ≠ z0 i} :=
            congrArg Finset.card
              (filter_congr fun i hi => by rw [(hF_iff z).1 hzF |>.1 i (mem_compl.1 hi)])
          rw [hsplit_y z, hsplit_y z0, hout] at hham
          have hrel1 := hC_rel z hzF
          have hrel2 := hC_rel z0 hz0F
          omega
      rcases hk_uniq with ⟨k, hk_le, hk_eq⟩
      have hGF_le : GF.card ≤ m₀.choose k * m₁.choose (α₁ - k) := by
        let C0 := C.filter fun i => y i = false
        let C1 := C.filter fun i => y i = true
        have hGF_inj : GF.card ≤ (C0.powersetCard k ×ˢ C1.powersetCard (α₁ - k)).card := by
          refine Finset.card_le_card_of_injOn
            (fun z => (C0.filter fun i => z i = true, C1.filter fun i => z i = true))
            (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ heq => ?_)
          · have hzF : z ∈ F :=
            mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩
            have hkz := hk_eq z hz
            have h1 : (C0.filter fun i => z i = true).card = k := by
              rw [filter_filter]; exact hkz
            have h2 : (C1.filter fun i => z i = true).card = α₁ - k := by
              have h := card_filter_add_card_filter_not (s :=
                C.filter fun i => z i = true) (fun i => y i = false)
              rw [filter_filter, filter_filter, (hF_iff z).1 hzF |>.2] at h
              have ha : (C.filter fun i => z i = true ∧
                y i = false) = C0.filter fun i => z i = true := by
                ext i; simp only [mem_filter, C0]; tauto
              have hb : (C.filter fun i => z i = true ∧
                ¬ y i = false) = C1.filter fun i => z i = true := by
                ext i; simp only [mem_filter, C1]; cases y i <;> tauto
              rw [ha, hb, h1] at h; omega
            exact mem_product.2 ⟨mem_powersetCard.2 ⟨filter_subset _ _, h1⟩,
              mem_powersetCard.2 ⟨filter_subset _ _, h2⟩⟩
          · have hz₁F : z₁ ∈ F :=
            mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hz₁).1).1, (mem_filter.1 hz₁).2⟩
            have hz₂F : z₂ ∈ F :=
              mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hz₂).1).1, (mem_filter.1 hz₂).2⟩
            have he1 := congrArg Prod.fst heq
            have he2 := congrArg Prod.snd heq
            dsimp only at he1 he2
            funext i
            by_cases hi : i ∈ C
            · cases hyi : y i
              · have : i ∈ C0.filter (fun j => z₁ j = true) ↔
                i ∈ C0.filter (fun j => z₂ j = true) := by rw [he1]
                simp only [mem_filter, C0, hi, hyi, and_self, true_and] at this
                exact Bool.eq_iff_iff.2 this
              · have : i ∈ C1.filter (fun j => z₁ j = true) ↔
                i ∈ C1.filter (fun j => z₂ j = true) := by rw [he2]
                simp only [mem_filter, C1, hi, hyi, and_self, true_and] at this
                exact Bool.eq_iff_iff.2 this
            · rw [(hF_iff z₁).1 hz₁F |>.1 i hi, (hF_iff z₂).1 hz₂F |>.1 i hi]
        simpa [card_product, card_powersetCard, m₀, m₁, C0, C1] using hGF_inj
      have hC_le_n : α₀ + α₁ ≤ n := by rw [hα_sum]; exact card_le_univ C |>.trans_eq (by simp)
      have hcl13 := hypergeom_point_mass_le hn10 (by omega : m₀ + m₁ = α₀ + α₁) hC_le_n
        hm0 hm1 hα0_ge hα1_ge hk_le
      rw [hα_sum] at hcl13
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := by
        rw [hF_card]; exact_mod_cast Nat.choose_pos (by omega : α₁ ≤ C.card)
      have hdiv : (GF.card : ℝ) / (F.card : ℝ) ≤ 20 / (n : ℝ) ^ (0.05 : ℝ) := by
        calc (GF.card : ℝ) / (F.card : ℝ)
            ≤ ((m₀.choose k : ℝ) * (m₁.choose (α₁ - k) : ℝ)) / ((C.card.choose α₁ : ℕ) : ℝ) := by
              rw [hF_card]; gcongr; exact_mod_cast hGF_le
          _ ≤ 20 / (n : ℝ) ^ (0.05 : ℝ) := hcl13
      exact (div_le_iff₀ hF_pos).1 hdiv
    -- Sum `hfiber` over all fibers to conclude Case 1.
    have hsum_good : (GoodSet.card : ℝ) = ∑ f ∈ fibers, ((GoodSet.filter fun z => R z =
      f).card : ℝ) := by
      have hnat : GoodSet.card = ∑ f ∈ fibers, (GoodSet.filter fun z => R z = f).card := by
        rw [← card_biUnion (fun a _ b _ hab =>
          disjoint_filter.2 fun _ _ h1 h2 => hab (h1.symm.trans h2))]
        congr 1; ext z; simp only [mem_biUnion, mem_filter, fibers, mem_image]
        exact ⟨fun hz => ⟨R z, ⟨z, (mem_filter.1 hz).1, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      exact_mod_cast hnat
    have hsum_all : ((compatibleCenters r U).card : ℝ) =
        ∑ f ∈ fibers, (((compatibleCenters r U).filter fun z => R z = f).card : ℝ) := by
      have hnat : (compatibleCenters r U).card =
          ∑ f ∈ fibers, ((compatibleCenters r U).filter fun z => R z = f).card := by
        rw [← card_biUnion (fun a _ b _ hab =>
          disjoint_filter.2 fun _ _ h1 h2 => hab (h1.symm.trans h2))]
        congr 1; ext z; simp only [mem_biUnion, mem_filter, fibers, mem_image]
        exact ⟨fun hz => ⟨R z, ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      exact_mod_cast hnat
    have hcard_pos : (0 : ℝ) < ((compatibleCenters r U).card : ℝ) := by exact_mod_cast card_pos.2 hU
    rw [div_le_iff₀ hcard_pos]
    have hfilt_eq : (compatibleCenters r U).filter (fun z => y ∈ hammingSphere z r ∧
      IsGoodPair δ z U) = GoodSet := rfl
    rw [hfilt_eq, hsum_good, hsum_all, mul_sum]
    exact sum_le_sum hfiber
  · -- **Case 2**: for every `c`, either `0`'s or `1`'s of `y` in `col_c(U)` is `< n^{0.2}`.
    push Not at hCase1
    -- Round `y` to `y*` constant on each `col_c(U)`.
    let b : BitString s → Bool := fun c =>
      decide ((#{i ∈ colSet U c | y i = false} : ℝ) < (n : ℝ) ^ (0.2 : ℝ))
    let ystar : BitString n := fun i => b (fun j => U j i)
    have hham_ystar : (hammingDist y ystar : ℝ) < (n : ℝ) ^ (0.21 : ℝ) := by
      have hpart : hammingDist y ystar = ∑ c : BitString s, #{i ∈ colSet U c | y i ≠ ystar i} := by
        unfold hammingDist
        have hbi : (univ.filter fun i : Fin n => y i ≠ ystar i) =
            (univ : Finset (BitString s)).biUnion fun c => (colSet U c).filter fun i => y i ≠
              ystar i := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_colSet]
          exact ⟨fun h => ⟨fun j => U j i, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
        rw [hbi, card_biUnion (fun a _ b _ hab =>
          (disjoint_colSet U hab).mono (filter_subset _ _) (filter_subset _ _))]
      have hper_c : ∀ c : BitString s, (#{i ∈ colSet U c | y i ≠
        ystar i} : ℝ) < (n : ℝ) ^ (0.2 : ℝ) := by
        intro c
        have hconst : ∀ i ∈ colSet U c, ystar i = b c := fun i hi => by
          simp only [ystar, mem_colSet.1 hi]
        by_cases h0 : (#{i ∈ colSet U c | y i = false} : ℝ) < (n : ℝ) ^ (0.2 : ℝ)
        · have hbc : b c = true := by simp [b, h0]
          have hf : (colSet U c).filter (fun i => y i ≠ ystar i) =
            (colSet U c).filter (fun i => y i = false) := by
            refine filter_congr fun i hi => by rw [hconst i hi, hbc]; cases y i <;> simp
          rwa [hf]
        · have hbc : b c = false := by simp [b, h0]
          have h1 : (#{i ∈ colSet U c | y i = true} : ℝ) < (n : ℝ) ^ (0.2 : ℝ) := by
            by_contra h1; exact h0 (hCase1 c (not_lt.1 h1))
          have hf : (colSet U c).filter (fun i => y i ≠ ystar i) =
            (colSet U c).filter (fun i => y i = true) := by
            refine filter_congr fun i hi => by rw [hconst i hi, hbc]; cases y i <;> simp
          rwa [hf]
      have hsum_lt : (hammingDist y ystar : ℝ) < (2 : ℝ) ^ s * (n : ℝ) ^ (0.2 : ℝ) := by
        rw [hpart, Nat.cast_sum]
        calc ∑ c : BitString s, (#{i ∈ colSet U c | y i ≠ ystar i} : ℝ)
            < ∑ _c : BitString s, (n : ℝ) ^ (0.2 : ℝ) :=
              sum_lt_sum_of_nonempty univ_nonempty fun c _ => hper_c c
          _ = (2 : ℝ) ^ s * (n : ℝ) ^ (0.2 : ℝ) := by
              rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow21 : (2 : ℝ) ^ s * (n : ℝ) ^ (0.2 : ℝ) < (n : ℝ) ^ (0.21 : ℝ) := by
        have : (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (0.2 : ℝ) = (n : ℝ) ^ (0.21 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith [h2s, Real.rpow_pos_of_pos hn_pos (0.2 : ℝ)]
      linarith
    -- Check `b 0^s = false` and `b 1^s = true`; otherwise `GoodSet = ∅`!
    by_cases hb0 : b (zeroBitString s) = false
    swap
    · have hbt : b (zeroBitString s) = true := by cases h : b (zeroBitString s) <;> simp_all
      have hemp : GoodSet = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        have hzs := mem_hammingSphere.1 (mem_filter.1 hz).2.1
        have hzg := (mem_filter.1 hz).2.2
        have hcol0 : (n : ℝ) / 3 ≤ (#{i ∈ colSet U (zeroBitString s) | z i = false} : ℝ) := by
          have h1 := hzg.false_bound (zeroBitString s)
          have hw : bitWeight (zeroBitString s) = 0 := bitWeight_zero s
          rw [hw, Nat.sub_zero, pow_zero, one_mul] at h1
          have := (abs_le.1 h1).1
          nlinarith only [this, h1mδ, h51_n, hn_pos]
        have hham_ge : (#{i ∈ colSet U (zeroBitString s) | z i =
          false} : ℝ) ≤ (hammingDist ystar z : ℝ) := by
          exact_mod_cast card_le_card (fun i hi => by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            have hyi : ystar i = true := by simp [ystar, mem_colSet.1 hi.1, hbt]
            rw [hyi, hi.2]; simp)
        have htri : (hammingDist ystar z : ℝ) ≤
          (hammingDist ystar y : ℝ) + (hammingDist y z : ℝ) := by
          exact_mod_cast hammingDist_triangle ystar y z
        rw [hammingDist_comm ystar y, hzs] at htri
        linarith
      rw [show (compatibleCenters r U).filter _ =
        GoodSet from rfl, hemp, card_empty, Nat.cast_zero, zero_div]
      positivity
    by_cases hb1 : b (fun _ => true) = true
    swap
    · have hbf : b (fun _ => true) = false := by cases h : b (fun _ => true) <;> simp_all
      have hemp : GoodSet = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        have hzs := mem_hammingSphere.1 (mem_filter.1 hz).2.1
        have hzg := (mem_filter.1 hz).2.2
        have hcol1 : (n : ℝ) / 3 ≤ (#{i ∈ colSet U (fun _ => true) | z i = true} : ℝ) := by
          have h1 := hzg.true_bound (fun _ => true)
          have hw : bitWeight (fun _ : Fin s => true) = s := bitWeight_all_true s
          rw [hw, Nat.sub_self, pow_zero, one_mul] at h1
          have := (abs_le.1 h1).1
          nlinarith only [this, h1mδ, h51_n, hn_pos]
        have hham_ge : (#{i ∈ colSet U (fun _ => true) | z i =
          true} : ℝ) ≤ (hammingDist ystar z : ℝ) := by
          exact_mod_cast card_le_card (fun i hi => by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            have hyi : ystar i = false := by simp [ystar, mem_colSet.1 hi.1, hbf]
            rw [hyi, hi.2]; simp)
        have htri : (hammingDist ystar z : ℝ) ≤
          (hammingDist ystar y : ℝ) + (hammingDist y z : ℝ) := by
          exact_mod_cast hammingDist_triangle ystar y z
        rw [hammingDist_comm ystar y, hzs] at htri
        linarith
      rw [show (compatibleCenters r U).filter _ =
        GoodSet from rfl, hemp, card_empty, Nat.cast_zero, zero_div]
      positivity
    -- Find `i₀, c, c'` with `c i₀ = c' i₀ = false`, `(b c, b (flipBit c i₀)) = (false, true) ≠ (b
    -- c', b (flipBit c' i₀))`.
    obtain ⟨i₀, c, hci0, hbc, hbc1⟩ := exists_zero_to_one_edge b hb0 hb1
    have hex_c' : ∃ c' : BitString s, c' i₀ = false ∧
        (b c' ≠ false ∨ b (flipBit c' i₀) ≠ true) := by
      by_contra hall
      push Not at hall
      have hbd : ∀ d : BitString s, b d = d i₀ := fun d => by
        cases hd : d i₀
        · exact (hall d hd).1
        · let d0 := flipBit d i₀
          have hd0 : d0 i₀ = false := by simp [d0, flipBit, hd]
          have hfd0 : flipBit d0 i₀ = d := by
            funext j; by_cases hj : j = i₀ <;> simp [d0, flipBit, hj, hd]
          rw [← hfd0]; exact (hall d0 hd0).2
      have hystar_eq : ystar = U i₀ := by funext i; exact hbd (fun j => U j i)
      have h1 := hy i₀
      rw [← hystar_eq] at h1
      linarith only [h1, hham_ystar, h21_4]
    rcases hex_c' with ⟨c', hc'i0, hbc'_ne⟩
    have hcc' : c ≠ c' := by
      intro heq; subst heq; exact hbc'_ne.elim (fun h => h hbc) (fun h => h hbc1)
    -- Pick a second row index `i₁ ≠ i₀` (`2 ≤ s`).
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin s, i₁ ≠ i₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin s) = i₀
      · exact ⟨⟨1, by omega⟩, fun h => by have := h.trans h0.symm; simp [Fin.ext_iff] at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    let S := colSet U c ∪ colSet U (flipBit c i₀)
    let ST := S ∪ (colSet U c' ∪ colSet U (flipBit c' i₀))
    -- Define fiber key `R(z) = (z|_{ST^c}, #{i ∈ S | z i = true})`.
    let R (z : BitString n) : BitString n × ℕ :=
      (fun i => if i ∈ ST then false else z i, #{i ∈ S | z i = true})
    let fibers := (compatibleCenters r U).image R
    have hfiber : ∀ f ∈ fibers,
        ((GoodSet.filter fun z => R z = f).card : ℝ) ≤
          (20 / (n : ℝ) ^ (0.05 : ℝ)) * (((compatibleCenters r U).filter fun z => R z =
            f).card : ℝ) := fun f _ =>
      prob_query_hits_sphere_and_good_case2_fiber hn4 hn_pos hn39 hn51 hn04 h14_05 h2_21 U y
        hexp_ge b ystar (fun _ => rfl) hham_ystar hi₁ hci0 hbc hbc1 hc'i0 hbc'_ne hcc'
        GoodSet (fun _ => mem_filter) f
    -- Sum over fibers to conclude Case 2.
    have hsum_good : (GoodSet.card : ℝ) = ∑ f ∈ fibers, ((GoodSet.filter fun z => R z =
      f).card : ℝ) := by
      have hnat : GoodSet.card = ∑ f ∈ fibers, (GoodSet.filter fun z => R z = f).card := by
        rw [← card_biUnion (fun a _ b _ hab =>
          disjoint_filter.2 fun _ _ h1 h2 => hab (h1.symm.trans h2))]
        congr 1; ext z; simp only [mem_biUnion, mem_filter, fibers, mem_image]
        exact ⟨fun hz => ⟨R z, ⟨z, (mem_filter.1 hz).1, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      exact_mod_cast hnat
    have hsum_all : ((compatibleCenters r U).card : ℝ) =
        ∑ f ∈ fibers, (((compatibleCenters r U).filter fun z => R z = f).card : ℝ) := by
      have hnat : (compatibleCenters r U).card =
          ∑ f ∈ fibers, ((compatibleCenters r U).filter fun z => R z = f).card := by
        rw [← card_biUnion (fun a _ b _ hab =>
          disjoint_filter.2 fun _ _ h1 h2 => hab (h1.symm.trans h2))]
        congr 1; ext z; simp only [mem_biUnion, mem_filter, fibers, mem_image]
        exact ⟨fun hz => ⟨R z, ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      exact_mod_cast hnat
    have hcard_pos : (0 : ℝ) < ((compatibleCenters r U).card : ℝ) := by exact_mod_cast card_pos.2 hU
    rw [div_le_iff₀ hcard_pos]
    have hfilt_eq : (compatibleCenters r U).filter (fun z => y ∈ hammingSphere z r ∧
      IsGoodPair δ z U) = GoodSet := rfl
    rw [hfilt_eq, hsum_good, hsum_all, mul_sum]
    exact sum_le_sum hfiber

/-- **Lemma 8 (`lemma:maintechlower`)**: for any query map `Φ : ({0, 1}^n)^s → {0, 1}^n`,
`Pr_{(z, U)}[Φ(U) ∈ Sphere_r(z) ∧ ∀ i, ham(Φ(U), U i) ≥ n^{0.4}] ≤ 20 / n^{0.05} + 2 exp(-n^{0.01})`
which is `o(1 / q)` (`sections/Boolean-lower-bound.tex:765-774, 1182-1198`). -/
theorem lemma_maintechlower :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hr : radiusParam n ≤ n) (Φ : (Fin (sampleParam n) → BitString n) → BitString n),
        ((jointSphereDist n (radiusParam n) (sampleParam n) hr).toOuterMeasure
          {p | Φ p.2 ∈ hammingSphere p.1 (radiusParam n) ∧
            ∀ i : Fin (sampleParam n), (n : ℝ) ^ (0.4 : ℝ) ≤
              (hammingDist (Φ p.2) (p.2 i) : ℝ)}).toReal ≤
          20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n := by
  classical
  filter_upwards [prob_not_isTypical_le, prob_query_hits_sphere_and_good_le] with n htyp hle2
  set r := radiusParam n
  set s := sampleParam n
  set δ := deltaParam n
  intro hr Φ
  set J := jointSphereDist n r s hr
  set MU := J.map Prod.snd
  let E : Set (BitString n × (Fin s → BitString n)) :=
    {p | Φ p.2 ∈ hammingSphere p.1 r ∧
      ∀ i : Fin s, (n : ℝ) ^ (0.4 : ℝ) ≤ (hammingDist (Φ p.2) (p.2 i) : ℝ)}
  -- Rewrite `Pr_J[E]` as `∑ U, MU(U) * Pr_{Z_U}[(z, U) ∈ E]`.
  have havg : (J.toOuterMeasure E).toReal =
      ∑ U : Fin s → BitString n, (MU U).toReal *
        ((posteriorCenterDist n r s hr U).toOuterMeasure {z | (z, U) ∈ E}).toReal := by
    have hmass (U : Fin s → BitString n) (z : BitString n) :
        (MU U).toReal * (posteriorCenterDist n r s hr U z).toReal = (J (z, U)).toReal :=
      marginal_mul_posteriorCenterDist_toReal hr U z
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun U _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
    refine sum_congr rfl fun z _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> simp [hmass]
  rw [havg]
  calc ∑ U : Fin s → BitString n, (MU U).toReal *
          ((posteriorCenterDist n r s hr U).toOuterMeasure {z | (z, U) ∈ E}).toReal
      ≤ ∑ U : Fin s → BitString n, (MU U).toReal *
          (if IsTypical r s hr δ U then 20 / (n : ℝ) ^ (0.05 : ℝ) + typicalThreshold n else 1) := by
        refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hU
        · by_cases hfar : ∀ i : Fin s, (n : ℝ) ^ (0.4 : ℝ) ≤ (hammingDist (Φ U) (U i) : ℝ)
          · have hsub : {z : BitString n | (z, U) ∈ E} ⊆
                {z | Φ U ∈ hammingSphere z r ∧ IsGoodPair δ z U} ∪ {z | ¬ IsGoodPair δ z U} := by
              intro z hz
              by_cases hg : IsGoodPair δ z U
              · exact Or.inl ⟨hz.1, hg⟩
              · exact Or.inr hg
            have henn := (MeasureTheory.measure_mono hsub).trans
              (MeasureTheory.measure_union_le
                (μ := (posteriorCenterDist n r s hr U).toOuterMeasure) _ _)
            have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2
              ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
               Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) henn
            rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htr
            exact htr.trans (add_le_add (hle2 hr U hU.compatibleCenters_nonempty (Φ U) hfar)
              hU.prob_not_good_le)
          · have hemp : {z : BitString n | (z, U) ∈ E} = ∅ := by
              ext z; simp [E, hfar]
            rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
            have : 0 < typicalThreshold n := typicalThreshold_pos n
            positivity
        · exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    _ = (MU.toOuterMeasure {U | IsTypical r s hr δ U}).toReal *
          (20 / (n : ℝ) ^ (0.05 : ℝ) + typicalThreshold n) +
        (MU.toOuterMeasure {U | ¬ IsTypical r s hr δ U}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun U _ => by
          simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
    _ ≤ 1 * (20 / (n : ℝ) ^ (0.05 : ℝ) + typicalThreshold n) + typicalThreshold n := by
        have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one MU {U | IsTypical r s hr δ U}
        have h2 := htyp hr
        have hpos : 0 ≤ 20 / (n : ℝ) ^ (0.05 : ℝ) + typicalThreshold n := by
          have : 0 < typicalThreshold n := typicalThreshold_pos n; positivity
        nlinarith
    _ = 20 / (n : ℝ) ^ (0.05 : ℝ) + 2 * typicalThreshold n := by ring

end Papers.arxiv_2511_06171
