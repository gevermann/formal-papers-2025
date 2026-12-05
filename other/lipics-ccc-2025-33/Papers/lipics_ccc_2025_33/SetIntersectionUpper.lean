module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs
public import Papers.lipics_ccc_2025_33.Prelims
public import Papers.lipics_ccc_2025_33.SetIntersectionLower
public import Papers.lipics_ccc_2025_33.SetIntersectionProtocol

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set Intersection Upper Bounds & Main Theorem 3 (`lipics-ccc-2025-33`, §1.1.1, §3.4)

- **Theorem 21** (`theorem_21_dist3_protocol`, `theorem_21_general_protocol`):
  explicit protocol achieving accuracy `≥ 0.1` on `hardnessDist3` with expected communication cost
  `O(N ^ (∑ i, α i - sup' α) * log N)` (and worst-case depth
  `O(k * log N * N ^ (∑ i, α i - sup' α))`), plus extension to general distributions `D` with
  `|S_i| = Θ(N^{1 - α_i})` and `|⋂ S_i| = Ω(N^{1 - ∑ α_i})`.
- **Theorem 3** (`theorem_3_set_intersection_lower`, `theorem_3_set_intersection_rand_lower`,
  `theorem_3_set_intersection_upper`): matching `Ω(N^(∑ α_i - max α_i) / k)` lower bound and
  `O(k log N · N^(∑ α_i - max α_i))` upper bound under `hardnessDist3`.
- `setInterParams_nondegenerate_witness`: unconditional joint witness inhabiting `SetInterParams`.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators ENNReal

private lemma depth_algebra_le (k c B : ℝ) (hk : 2 ≤ k) (hc : 1 ≤ c) (hB : 1 ≤ B) :
    1 + B * (c + 1) + (k - 1) * B ≤ 4 * k * c * B := by
  have h1 : 1 ≤ k * c * B := by
    have hcb : 1 ≤ c * B := by nlinarith
    nlinarith
  have h2 : B * (c + 1) ≤ 2 * k * c * B := by
    have hbc : B ≤ c * B := by nlinarith
    have h2' : B * (c + 1) ≤ 2 * (c * B) := by linarith
    have h3 : 2 * (c * B) ≤ k * (2 * (c * B)) := by nlinarith
    linarith [h2', h3]
  have h3 : (k - 1) * B ≤ k * c * B := by
    have hkc : k * B ≤ k * c * B := by
      have hcb : B ≤ c * B := by nlinarith
      nlinarith
    nlinarith
  linarith

/-! ### 1. Theorem 21 Part 1 (`hardnessDist3` Upper Bound, §3.4) -/

/-- **Theorem 21 (Part 1)** (`paper.md`, line 529): under `SetInterParams k N α`, there exists
an explicit deterministic `NIHProtocol` achieving accuracy `≥ 0.1` on `hardnessDist3` with
expected communication `≤ 5 * Nat.clog 2 N * N ^ (∑ i, α i - sup' α)` (i.e.
`O(N ^ (∑ i, α i - max α_i) log N)`) and worst-case depth
`≤ 4 * k * Nat.clog 2 N * N ^ (∑ i, α i - sup' α)`. -/
theorem theorem_21_dist3_protocol {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α) :
    ∃ P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N),
      0.1 ≤ setInterAcc P (hardnessDist3 α (by have := hp.hN; omega)
        (fun i => (hp.hα_pos i).le)) ∧
      expectedPathLen P (hardnessDist3 α (by have := hp.hN; omega)
        (fun i => (hp.hα_pos i).le)) ≤
        5 * (Nat.clog 2 N : ℝ) * (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) ∧
      (P.depth : ℝ) ≤
        4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) := by
  classical
  have hkpos : 0 < k := setInterParams_k_pos hp
  have hN1 : 1 ≤ N := by have := hp.hN; omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hα0 : ∀ i, 0 ≤ α i := fun i => (hp.hα_pos i).le
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ α
  set supα := Finset.univ.sup' ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ α
  set B_real := (N : ℝ) ^ (∑ i : Fin k, α i - supα)
  have hsum_sub_nonneg : 0 ≤ ∑ i : Fin k, α i - supα := by
    have hle : α i₀ ≤ ∑ i : Fin k, α i :=
      Finset.single_le_sum (fun i _ => hα0 i) (Finset.mem_univ i₀)
    linarith [hi₀]
  have hB_ge1 : 1 ≤ B_real := Real.one_le_rpow (Nat.one_le_cast.mpr hN1) hsum_sub_nonneg
  set B := Nat.floor B_real
  have hB_pos : 1 ≤ B := Nat.floor_pos.mpr hB_ge1
  have hB_le : (B : ℝ) ≤ B_real := Nat.floor_le (by positivity)
  let candList : Finset (Fin N) → List (Fin N) := pickByPermList (1 : Equiv.Perm (Fin N)) B
  let P := setInterCandidateProtocol k N i₀ B candList
  refine ⟨P, ?_, ?_, ?_⟩
  · -- Accuracy ≥ 0.1
    set D3 := hardnessDist3 α hN1 hα0
    set p : Fin k → ℝ := fun i => (N : ℝ) ^ (-α i)
    have hp0 : ∀ i, 0 ≤ p i := fun i => by positivity
    have hp1 : ∀ i, p i ≤ 1 := fun i =>
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN1) (neg_nonpos.mpr (hα0 i))
    let q : ℝ := (N : ℝ) ^ (-(∑ i : Fin k, α i - supα))
    have hq_pos : 0 < q := by positivity
    have hq_eq : q = ∏ j : {j : Fin k // j ≠ i₀}, p j.1 := by
      have hsum : (∑ j : {j : Fin k // j ≠ i₀}, -α j.1) = -(∑ i : Fin k, α i - supα) := by
        have heq : ∑ j : {j : Fin k // j ≠ i₀}, -α j.1 = ∑ j ∈ Finset.univ.erase i₀, -α j :=
          Finset.sum_bij (fun j _ => j.1)
            (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ => rfl
        rw [heq, Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ i₀), hi₀]
      simp_rw [p, ← Real.rpow_sum_of_pos hNpos, hsum]; rfl
    have hq_inv : B_real = q⁻¹ := by
      dsimp only [B_real, q]; rw [Real.rpow_neg hNpos.le, inv_inv]
    let w : Fin k → Bool → ℝ := fun i b => if b then p i else 1 - p i
    have hacc_ge : 1 - ∑ S₀ : Finset (Fin N),
        (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) * (1 - q) ^ (min B S₀.card) ≤
        setInterAcc P D3 := by
      have hhit_sub : ∀ S : ∀ _ : Fin k, Finset (Fin N),
          (¬ ∀ a ∈ (candList (S i₀)).toFinset, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S j.1) →
          setInterRel S (P.run S) := by
        intro S hnot
        push Not at hnot; obtain ⟨a, ha, hall⟩ := hnot
        exact setInterCandidateProtocol_correct i₀ B candList
          (fun Si a => pickByPermList_subset 1 B Si a)
          (fun Si => by rw [pickByPermList_length]; exact min_le_left _ _)
          S ⟨a, List.mem_toFinset.mp ha, fun j hj => hall ⟨j, hj⟩⟩
      have hcomp_le : 1 - setInterAcc P D3 ≤
          ∑ S : ∀ _ : Fin k, Finset (Fin N),
            (D3 S).toReal * (if ∀ a ∈ (candList (S i₀)).toFinset,
              ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S j.1 then (1 : ℝ) else 0) := by
        rw [setInterAcc_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have htot : ∑ S : ∀ _ : Fin k, Finset (Fin N), (D3 S).toReal = 1 :=
          Cslib.Probability.PMF.sum_toReal D3
        have h1 : ∀ S : ∀ _ : Fin k, Finset (Fin N),
            (D3 S).toReal - (if S ∈ ({S | setInterRel S (P.run S)}) then (D3 S).toReal else 0) ≤
            (D3 S).toReal * (if ∀ a ∈ (candList (S i₀)).toFinset,
              ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S j.1 then (1 : ℝ) else 0) := by
          intro S
          by_cases hm : ∀ a ∈ (candList (S i₀)).toFinset, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S j.1
          · rw [ite_eq_left_iff.mpr fun h => absurd hm h, mul_one]
            split_ifs <;> linarith [ENNReal.toReal_nonneg (a := D3 S)]
          · have hrel := hhit_sub S hm
            rw [ite_eq_right_iff.mpr fun h => absurd h hm, mul_zero,
              ite_eq_left_iff.mpr fun h => absurd (by simpa using hrel) h, sub_self]
        have hsum_sub : 1 -
          ∑ S, (if S ∈ ({S | setInterRel S (P.run S)}) then (D3 S).toReal else 0) =
            ∑ S, ((D3 S).toReal -
              (if S ∈ ({S | setInterRel S (P.run S)}) then (D3 S).toReal else 0)) := by
          rw [Finset.sum_sub_distrib, htot]
        have hsum_le := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => h1 S
        convert hsum_sub.trans_le hsum_le
      have hsplit := pi_finset_split_coord i₀ w (fun S₀ S' =>
        if ∀ a ∈ (candList S₀).toFinset, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j then (1 : ℝ) else 0)
      have hD3_eq : ∀ S : ∀ _ : Fin k, Finset (Fin N),
          (D3 S).toReal = ∏ i : Fin k, ∏ a : Fin N, w i (decide (a ∈ S i)) := by
        intro S; rw [hardnessDist3_apply_toReal hN1 hα0 S]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
        by_cases ha : a ∈ S i <;> simp [w, p, ha]
      simp_rw [hD3_eq] at hcomp_le
      rw [hsplit] at hcomp_le
      have hcard_eq : ∀ S₀ : Finset (Fin N), (candList S₀).toFinset.card = min B S₀.card := by
        intro S₀
        rw [List.toFinset_card_of_nodup (pickByPermList_nodup 1 B S₀), pickByPermList_length]
      have hinner : ∀ S₀ : Finset (Fin N),
          ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
            (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
              (if ∀ a ∈ (candList S₀).toFinset,
                ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j then (1 : ℝ) else 0) =
          (1 - q) ^ (min B S₀.card) := by
        intro S₀
        rw [← hcard_eq S₀, hq_eq]
        have hbm := bernoulli_sum_other_miss p i₀ (candList S₀).toFinset
        have hmatch : ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
            (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
              (if ∀ a ∈ (candList S₀).toFinset,
                ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j then (1 : ℝ) else 0) =
            ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
              (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, if a ∈ S' j then p j.1 else 1 - p j.1) *
              (if ∀ a ∈ (candList S₀).toFinset,
                ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun S' _ => ?_
          congr 1; refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => ?_
          by_cases ha : a ∈ S' j <;> simp [w, ha]
        exact hmatch.trans hbm
      simp_rw [hinner] at hcomp_le
      linarith
    set μ₀ := (N : ℝ) ^ (1 - supα)
    have hμ₀_ge : 8000 ≤ μ₀ := by
      have h1 := setInterParams_rpow_one_sub_alphaSup_ge hp
      have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hk2' : (2 : ℕ) ≤ k := hp.hk
        exact_mod_cast (by calc (2 : ℕ) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk2' 3)
      nlinarith
    have hB_le_μ₀ : B_real ≤ μ₀ := by
      refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) ?_
      linarith [hp.hα_sum]
    have hbern_tail : ∑ S₀ : Finset (Fin N),
        (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
          (if (S₀.card : ℝ) ≤ μ₀ / 2 then (1 : ℝ) else 0) ≤
        Real.exp (-μ₀ / 8) := by
      let b0 := boolBernoulliPMF (p i₀) (hp0 i₀) (hp1 i₀)
      let score : Fin N → Bool → ℝ := fun _ v => if v then 1 else 0
      have hscore : ∀ (_a : Fin N) v, v ∈ b0.support → score 0 v ∈ Set.Icc 0 1 := by
        intro _ v _; cases v <;> simp [score]
      have hmean : ∑ _a : Fin N, ∑ v : Bool, (b0 v).toReal * score 0 v = μ₀ := by
        have hbtrue : (b0 true).toReal = p i₀ := by
          dsimp only [b0]; rw [boolBernoulliPMF_apply, ite_eq_left_iff.mpr fun h => absurd rfl h,
            ENNReal.toReal_ofReal (hp0 i₀)]
        simp only [score, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
          add_zero, hbtrue, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show p i₀ = (N : ℝ) ^ (-supα) by simp [p, hi₀]]
        calc (N : ℝ) * (N : ℝ) ^ (-supα) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-supα) := by
              rw [Real.rpow_one]
          _ = μ₀ := by rw [← Real.rpow_add hNpos, ← sub_eq_add_neg]
      have hcher := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin N => b0) score
        (fun a v h => hscore a v h) hmean.symm.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq_prob :
          ∑ S₀ : Finset (Fin N), (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
            (if (S₀.card : ℝ) ≤ μ₀ / 2 then (1 : ℝ) else 0) =
          ((Cslib.Probability.PMF.pi (fun _ : Fin N => b0)).toOuterMeasure
            {f : Fin N → Bool | ∑ a : Fin N, score a (f a) ≤ (1 - 1 / 2) * μ₀}).toReal := by
        let e : Finset (Fin N) ≃ (Fin N → Bool) :=
          { toFun := fun S₀ a => decide (a ∈ S₀)
            invFun := fun f => Finset.univ.filter fun a => f a = true
            left_inv := fun S₀ => by ext a; simp
            right_inv := fun f => funext fun a => by simp }
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hmass : ((Cslib.Probability.PMF.pi (fun _ : Fin N => b0)) f).toReal =
            ∏ a : Fin N, w i₀ (decide (a ∈ e.symm f)) := by
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          dsimp only [b0, e]; rw [boolBernoulliPMF_apply]
          cases hf : f a <;> simp [w, hf, hp0 i₀, sub_nonneg.mpr (hp1 i₀)]
        have hcard_f : (e.symm f).card = ∑ a : Fin N, score a (f a) := by
          simp [e, score, Finset.sum_boole]
        rw [hmass, hcard_f]
        have hhalf : (1 - 1 / 2 : ℝ) * μ₀ = μ₀ / 2 := by ring
        rw [hhalf]
        by_cases hle : ∑ a : Fin N, score a (f a) ≤ μ₀ / 2 <;> simp [hle]
      rw [heq_prob]
      refine hcher.trans_eq ?_
      congr 1; ring
    have hgood_bound : ∀ S₀ : Finset (Fin N), μ₀ / 2 < (S₀.card : ℝ) →
        (1 - q) ^ (min B S₀.card) ≤ 2 / 3 := by
      intro S₀ hS₀
      have hmq : 1 / 2 ≤ ((min B S₀.card : ℕ) : ℝ) * q := by
        have hB_half : B_real / 2 ≤ ((min B S₀.card : ℕ) : ℝ) := by
          rcases le_total B S₀.card with hle | hle
          · rw [min_eq_left hle]
            by_cases hB1 : B = 1
            · rw [hB1, Nat.cast_one]
              have hlt2 : B_real < 2 := by
                by_contra h2; push Not at h2
                have : 2 ≤ B := Nat.le_floor (by exact_mod_cast h2)
                omega
              linarith
            · have hB2 : 2 ≤ B := by omega
              have hlt : B_real - 1 < B := Nat.sub_one_lt_floor B_real
              have hBr2 : 2 ≤ B_real := le_trans (by exact_mod_cast hB2) hB_le
              linarith
          · rw [min_eq_right hle]; linarith
        calc 1 / 2 = (B_real / 2) * q := by rw [hq_inv]; field_simp [hq_pos.ne']
          _ ≤ ((min B S₀.card : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_right hB_half hq_pos.le
      have h1q : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      have h1q0 : 0 ≤ 1 - q := by
        have : q ≤ 1 := by rw [← inv_inv q, ← hq_inv]; exact inv_le_one_of_one_le₀ hB_ge1
        linarith
      calc (1 - q) ^ (min B S₀.card)
          ≤ (Real.exp (-q)) ^ (min B S₀.card) := pow_le_pow_left₀ h1q0 h1q _
        _ = Real.exp (-(((min B S₀.card : ℕ) : ℝ) * q)) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 / 3 := by
            have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
              linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
            rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h32).trans_eq (by norm_num)
    have hw_tot : ∑ S₀ : Finset (Fin N), (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) = 1 := by
      let e : Finset (Fin N) ≃ (Fin N → Bool) :=
        { toFun := fun S₀ a => decide (a ∈ S₀)
          invFun := fun f => Finset.univ.filter fun a => f a = true
          left_inv := fun S₀ => by ext a; simp
          right_inv := fun f => funext fun a => by simp }
      rw [← Equiv.sum_comp e.symm]
      have hswap : ∀ f : Fin N → Bool, (∏ a : Fin N, w i₀ (decide (a ∈ e.symm f))) =
          ∏ a : Fin N, w i₀ (f a) := fun f => Finset.prod_congr rfl fun a _ => by simp [e]
      simp_rw [hswap, ← Fintype.prod_sum (fun _ b => w i₀ b)]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [Fintype.sum_bool]; simp [w]
    have hpow_le1 : ∀ S₀ : Finset (Fin N), (1 - q) ^ (min B S₀.card) ≤ 1 := fun S₀ => by
      have h1q0 : 0 ≤ 1 - q := by
        have : q ≤ 1 := by rw [← inv_inv q, ← hq_inv]; exact inv_le_one_of_one_le₀ hB_ge1
        linarith
      exact pow_le_one₀ h1q0 (by linarith)
    have hsum_bd : ∑ S₀ : Finset (Fin N),
        (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) * (1 - q) ^ (min B S₀.card) ≤
        2 / 3 + Real.exp (-μ₀ / 8) := by
      have hpt : ∀ S₀ : Finset (Fin N),
          (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) * (1 - q) ^ (min B S₀.card) ≤
          (2 / 3) * (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) +
          (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
            (if (S₀.card : ℝ) ≤ μ₀ / 2 then (1 : ℝ) else 0) := by
        intro S₀
        have hw0 : 0 ≤ ∏ a : Fin N, w i₀ (decide (a ∈ S₀)) :=
          Finset.prod_nonneg fun a _ => by
            by_cases ha : a ∈ S₀ <;> simp [w, ha, hp0 i₀, sub_nonneg.mpr (hp1 i₀)]
        by_cases hle : (S₀.card : ℝ) ≤ μ₀ / 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hle h, mul_one]
          have := hpow_le1 S₀
          nlinarith
        · rw [ite_eq_right_iff.mpr fun h => absurd h hle, mul_zero, add_zero]
          have := hgood_bound S₀ (lt_of_not_ge hle)
          nlinarith
      calc _ ≤ ∑ S₀ : Finset (Fin N),
              ((2 / 3) * (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) +
              (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
                (if (S₀.card : ℝ) ≤ μ₀ / 2 then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun S₀ _ => hpt S₀
        _ = (2 / 3) * (∑ S₀ : Finset (Fin N), ∏ a : Fin N, w i₀ (decide (a ∈ S₀))) +
              ∑ S₀ : Finset (Fin N), (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
                (if (S₀.card : ℝ) ≤ μ₀ / 2 then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 / 3 + Real.exp (-μ₀ / 8) := by rw [hw_tot, mul_one]; linarith [hbern_tail]
    have hexp_small : Real.exp (-μ₀ / 8) ≤ 1 / 100 := by
      have h1 : 100 ≤ Real.exp (μ₀ / 8) := by linarith [Real.add_one_le_exp (μ₀ / 8)]
      rw [show (-μ₀ / 8 : ℝ) = -(μ₀ / 8) by ring, Real.exp_neg, ← one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    linarith
  · -- Expected pathLen ≤ 5 * Nat.clog 2 N * N ^ (∑ i, α i - sup' α)
    set D3 := hardnessDist3 α hN1 hα0
    set p : Fin k → ℝ := fun i => (N : ℝ) ^ (-α i)
    have hp0 : ∀ i, 0 ≤ p i := fun i => by positivity
    have hp1 : ∀ i, p i ≤ 1 := fun i =>
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN1) (neg_nonpos.mpr (hα0 i))
    let w : Fin k → Bool → ℝ := fun i b => if b then p i else 1 - p i
    let ps := (List.finRange k).erase i₀
    have hps_len : ps.length = k - 1 := by
      rw [List.length_erase_of_mem (List.mem_finRange i₀), List.length_finRange]
    have hpath_le : ∀ S : ∀ _ : Fin k, Finset (Fin N),
        (pathLen P S : ℝ) ≤ 1 + (B : ℝ) * ((Nat.clog 2 N : ℝ) + 1) +
          ∑ r : Fin ps.length, ∑ a ∈ (candList (S i₀)).toFinset,
            (if (∀ j : Fin r.1, a ∈ S (ps[j.1])) then (1 : ℝ) else 0) := by
      intro S
      have hlen_le : ∀ Si, (candList Si).length ≤ B := fun Si => by
        rw [pickByPermList_length]; exact min_le_left _ _
      have hspec := setInterCandidateProtocol_pathLen_le i₀ B candList hlen_le S
      have hfl := filterAllParties_pathLen_le ps (candList (S i₀)) S
      have hsum_r : ∀ r : Fin ps.length,
          ((candList (S i₀)).filter fun a => decide (∀ j : Fin r.1, a ∈ S (ps[j.1]))).length ≤
          ∑ a ∈ (candList (S i₀)).toFinset,
            (if (∀ j : Fin r.1, a ∈ S (ps[j.1])) then 1 else 0) := by
        intro r
        have hnd : ((candList (S i₀)).filter fun a => decide (∀ j : Fin r.1,
          a ∈ S (ps[j.1]))).Nodup :=
          (pickByPermList_nodup 1 B (S i₀)).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        have hsub : ((candList (S i₀)).filter fun a =>
            decide (∀ j : Fin r.1, a ∈ S (ps[j.1]))).toFinset =
            (candList (S i₀)).toFinset.filter fun a => ∀ j : Fin r.1, a ∈ S (ps[j.1]) := by
          ext a; simp
        rw [hsub, Finset.card_filter]
      have hnat_bd : pathLen P S ≤ 1 + B * (Nat.clog 2 N + 1) +
          ∑ r : Fin ps.length, ∑ a ∈ (candList (S i₀)).toFinset,
            (if (∀ j : Fin r.1, a ∈ S (ps[j.1])) then 1 else 0) := by
        calc pathLen P S ≤ 1 + (candList (S i₀)).length * (Nat.clog 2 N + 1) +
              pathLen (filterAllParties ps (candList (S i₀))) S := hspec
          _ ≤ 1 + B * (Nat.clog 2 N + 1) + ∑ r : Fin ps.length, _ := by
              gcongr
              · exact hlen_le (S i₀)
              · exact hfl.trans (Finset.sum_le_sum fun r _ => hsum_r r)
      exact_mod_cast hnat_bd
    have hD3_eq : ∀ S : ∀ _ : Fin k, Finset (Fin N),
        (D3 S).toReal = ∏ i : Fin k, ∏ a : Fin N, w i (decide (a ∈ S i)) := by
      intro S; rw [hardnessDist3_apply_toReal hN1 hα0 S]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S i <;> simp [w, p, ha]
    have htot_D3 : ∑ S : ∀ _ : Fin k, Finset (Fin N), (D3 S).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal D3
    have hexp_tail : ∑ S : ∀ _ : Fin k, Finset (Fin N), (D3 S).toReal *
        (∑ r : Fin ps.length, ∑ a ∈ (candList (S i₀)).toFinset,
          if (∀ j : Fin r.1, a ∈ S (ps[j.1])) then (1 : ℝ) else 0) ≤
        2 * (B : ℝ) := by
      simp_rw [hD3_eq]
      rw [pi_finset_split_coord i₀ w (fun S₀ S' => ∑ r : Fin ps.length,
        ∑ a ∈ (candList S₀).toFinset,
          if (∀ j : Fin r.1,
            a ∈ S' ⟨ps[j.1], ((List.nodup_finRange k).mem_erase_iff.mp (List.getElem_mem _)).1⟩)
          then (1 : ℝ) else 0)]
      have hterm_S0 : ∀ S₀ : Finset (Fin N),
          ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
            (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
            (∑ r : Fin ps.length, ∑ a ∈ (candList S₀).toFinset,
              if (∀ j : Fin r.1, a ∈ S' ⟨ps[j.1],
                ((List.nodup_finRange k).mem_erase_iff.mp (List.getElem_mem _)).1⟩) then
                (1 : ℝ) else 0) ≤
          2 * (B : ℝ) := by
        intro S₀
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hr_sum : ∀ r : Fin ps.length,
            ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
              ∑ a ∈ (candList S₀).toFinset,
                (∏ j : {j : Fin k // j ≠ i₀}, ∏ b : Fin N, w j.1 (decide (b ∈ S' j))) *
                (if (∀ j : Fin r.1, a ∈ S' ⟨ps[j.1],
                  ((List.nodup_finRange k).mem_erase_iff.mp (List.getElem_mem _)).1⟩) then
                  (1 : ℝ) else 0) ≤
            (B : ℝ) * (1 / 2 : ℝ) ^ r.1 := by
          intro r
          rw [Finset.sum_comm]
          let T : Finset {j : Fin k // j ≠ i₀} :=
            Finset.univ.image (fun j : Fin r.1 =>
              ⟨ps[j.1], ((List.nodup_finRange k).mem_erase_iff.mp (List.getElem_mem _)).1⟩)
          have hT_card : T.card = r.1 := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro j₁ j₂ heq
              have hnd : ps.Nodup := (List.nodup_finRange k).erase i₀
              have hj := hnd.get_inj_iff.mp (congrArg Subtype.val heq)
              exact Fin.ext (by simpa using hj)
          have ha_prob : ∀ a ∈ (candList S₀).toFinset,
              ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
                (∏ j : {j : Fin k // j ≠ i₀}, ∏ b : Fin N, w j.1 (decide (b ∈ S' j))) *
                (if (∀ j : Fin r.1, a ∈ S' ⟨ps[j.1],
                  ((List.nodup_finRange k).mem_erase_iff.mp (List.getElem_mem _)).1⟩) then
                  (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ r.1 := by
            intro a _
            have hmatch : ∀ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
                (if (∀ j : Fin r.1, a ∈ S' ⟨ps[j.1],
                  ((List.nodup_finRange k).mem_erase_iff.mp (List.getElem_mem _)).1⟩) then
                  (1 : ℝ) else 0) =
                if (∀ j ∈ T, a ∈ S' j) then (1 : ℝ) else 0 := by
              intro S'; congr 1; simp [T]
            simp_rw [hmatch]
            have hsub := bernoulli_sum_other_subinter p i₀ T a
            have hmatch_w : ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
                (∏ j, ∏ b, w j.1 (decide (b ∈ S' j))) *
                (if (∀ j ∈ T, a ∈ S' j) then (1 : ℝ) else 0) = ∏ j ∈ T, p j.1 := by
              have heq : ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
                  (∏ j, ∏ b, w j.1 (decide (b ∈ S' j))) *
                  (if (∀ j ∈ T, a ∈ S' j) then (1 : ℝ) else 0) =
                  ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
                  (∏ j, ∏ b, if b ∈ S' j then p j.1 else 1 - p j.1) *
                  (if (∀ j ∈ T, a ∈ S' j) then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun S' _ => ?_
                congr 1; refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b _ => ?_
                by_cases hb : b ∈ S' j <;> simp [w, hb]
              exact heq.trans hsub
            rw [hmatch_w]
            calc ∏ j ∈ T, p j.1
                ≤ ∏ _j ∈ T, (1 / 2 : ℝ) := by
                    gcongr with j _
                    have h400 := setInterParams_rpow_alpha_ge hp j.1
                    have hinv : p j.1 = ((N : ℝ) ^ (α j.1))⁻¹ := by
                      dsimp only [p]; rw [Real.rpow_neg hNpos.le]
                    rw [hinv, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
              _ = (1 / 2 : ℝ) ^ T.card := by rw [Finset.prod_const]
              _ = (1 / 2 : ℝ) ^ r.1 := by rw [hT_card]
          calc _ ≤ ∑ _a ∈ (candList S₀).toFinset, (1 / 2 : ℝ) ^ r.1 :=
                Finset.sum_le_sum ha_prob
            _ = ((candList S₀).toFinset.card : ℝ) * (1 / 2 : ℝ) ^ r.1 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (B : ℝ) * (1 / 2 : ℝ) ^ r.1 := by
                gcongr
                rw [List.toFinset_card_of_nodup (pickByPermList_nodup 1 B S₀),
                  pickByPermList_length]
                exact_mod_cast min_le_left B S₀.card
        calc ∑ r : Fin ps.length, _
            ≤ ∑ r : Fin ps.length, (B : ℝ) * (1 / 2 : ℝ) ^ r.1 :=
              Finset.sum_le_sum fun r _ => hr_sum r
          _ = (B : ℝ) * ∑ r ∈ Finset.range ps.length, (1 / 2 : ℝ) ^ r := by
              rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
          _ ≤ (B : ℝ) * 2 := by
              gcongr
              have hgeom : ∑ r ∈ Finset.range ps.length, (1 / 2 : ℝ) ^ r =
                  2 * (1 - (1 / 2 : ℝ) ^ ps.length) := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
              rw [hgeom]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ps.length]
          _ = 2 * (B : ℝ) := by ring
      have hw_tot : ∑ S₀ : Finset (Fin N), (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) = 1 := by
        let e : Finset (Fin N) ≃ (Fin N → Bool) :=
          { toFun := fun S₀ a => decide (a ∈ S₀)
            invFun := fun f => Finset.univ.filter fun a => f a = true
            left_inv := fun S₀ => by ext a; simp
            right_inv := fun f => funext fun a => by simp }
        rw [← Equiv.sum_comp e.symm]
        have hswap : ∀ f : Fin N → Bool, (∏ a : Fin N, w i₀ (decide (a ∈ e.symm f))) =
            ∏ a : Fin N, w i₀ (f a) := fun f => Finset.prod_congr rfl fun a _ => by simp [e]
        simp_rw [hswap, ← Fintype.prod_sum (fun _ b => w i₀ b)]
        refine Finset.prod_eq_one fun _ _ => ?_
        rw [Fintype.sum_bool]; simp [w]
      calc _ ≤ ∑ S₀ : Finset (Fin N), (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) * (2 * (B : ℝ)) :=
            Finset.sum_le_sum fun S₀ _ => mul_le_mul_of_nonneg_left (hterm_S0 S₀)
              (Finset.prod_nonneg fun a _ => by
                by_cases ha : a ∈ S₀ <;> simp [w, ha, hp0 i₀, sub_nonneg.mpr (hp1 i₀)])
        _ = 2 * (B : ℝ) := by rw [← Finset.sum_mul, hw_tot, one_mul]
    have hclog_ge1 : (1 : ℝ) ≤ Nat.clog 2 N := by
      exact_mod_cast Nat.clog_pos (by omega) hp.hN
    rw [expectedPathLen_eq]
    calc ∑ S, (D3 S).toReal * (pathLen P S : ℝ)
        ≤ ∑ S, (D3 S).toReal * (1 + (B : ℝ) * ((Nat.clog 2 N : ℝ) + 1) +
            ∑ r : Fin ps.length, ∑ a ∈ (candList (S i₀)).toFinset,
              (if (∀ j : Fin r.1, a ∈ S (ps[j.1])) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpath_le S) ENNReal.toReal_nonneg
      _ = (∑ S, (D3 S).toReal) * (1 + (B : ℝ) * ((Nat.clog 2 N : ℝ) + 1)) +
            ∑ S, (D3 S).toReal * (∑ r : Fin ps.length, ∑ a ∈ (candList (S i₀)).toFinset,
              (if (∀ j : Fin r.1, a ∈ S (ps[j.1])) then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 1 + (B : ℝ) * ((Nat.clog 2 N : ℝ) + 1) + 2 * (B : ℝ) := by
          rw [htot_D3, one_mul]; linarith [hexp_tail]
      _ ≤ 5 * (Nat.clog 2 N : ℝ) * B_real := by
          have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
          nlinarith [hB1]
  · -- Worst-case depth ≤ 4 * k * Nat.clog 2 N * N ^ (∑ i, α i - sup' α)
    have hd := setInterCandidateProtocol_depth_le i₀ B candList
    have hclog_ge1 : (1 : ℝ) ≤ Nat.clog 2 N := by exact_mod_cast Nat.clog_pos (by omega) hp.hN
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.hk
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
    have hdr : (P.depth : ℝ) ≤
      1 + (B : ℝ) * ((Nat.clog 2 N : ℝ) + 1) + ((k : ℝ) - 1) * (B : ℝ) := by
      have hk1 : 1 ≤ k := by omega
      exact_mod_cast hd
    have h1 := depth_algebra_le k (Nat.clog 2 N) B hk2 hclog_ge1 hB1
    have h2 : 4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (B : ℝ) ≤
        4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * B_real := by
      gcongr
    linarith

/-! ### 2. Theorem 21 Part 2 (General Distributions, §3.4) -/

private lemma exists_perm_image_eq_within {N : ℕ} (S₀ Y₁ Y₂ : Finset (Fin N))
    (h1 : Y₁ ⊆ S₀) (h2 : Y₂ ⊆ S₀) (hc : Y₁.card = Y₂.card) :
    ∃ π : Equiv.Perm (Fin N), S₀.image π = S₀ ∧ Y₁.image π = Y₂ := by
  classical
  have hc1 : Fintype.card Y₁ = Fintype.card Y₂ := by simp [hc]
  have hc2 : Fintype.card (S₀ \ Y₁ : Finset (Fin N)) =
      Fintype.card (S₀ \ Y₂ : Finset (Fin N)) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset h1, Finset.card_sdiff_of_subset h2, hc]
  let e1 : Y₁ ≃ Y₂ := Fintype.equivOfCardEq hc1
  let e2 : (S₀ \ Y₁ : Finset (Fin N)) ≃ (S₀ \ Y₂ : Finset (Fin N)) := Fintype.equivOfCardEq hc2
  let f : Fin N → Fin N := fun a =>
    if ha : a ∈ Y₁ then (e1 ⟨a, ha⟩).1
    else if ha0 : a ∈ S₀ then (e2 ⟨a, Finset.mem_sdiff.mpr ⟨ha0, ha⟩⟩).1
    else a
  let g : Fin N → Fin N := fun b =>
    if hb : b ∈ Y₂ then (e1.symm ⟨b, hb⟩).1
    else if hb0 : b ∈ S₀ then (e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨hb0, hb⟩⟩).1
    else b
  have hfg : Function.LeftInverse g f := by
    intro a; dsimp only [f, g]
    by_cases ha : a ∈ Y₁
    · have h1m : (e1 ⟨a, ha⟩).1 ∈ Y₂ := (e1 ⟨a, ha⟩).2
      simp only [ha, h1m, ↓reduceDIte]; exact congrArg Subtype.val (e1.symm_apply_apply ⟨a, ha⟩)
    · by_cases ha0 : a ∈ S₀
      · have hmem := Finset.mem_sdiff.mp (e2 ⟨a, Finset.mem_sdiff.mpr ⟨ha0, ha⟩⟩).2
        simp only [ha, ha0, hmem.1, hmem.2, ↓reduceDIte]
        exact congrArg Subtype.val (e2.symm_apply_apply ⟨a, _⟩)
      · have ha2 : a ∉ Y₂ := fun h => ha0 (h2 h)
        simp only [ha, ha0, ha2, ↓reduceDIte]
  have hgf : Function.RightInverse g f := by
    intro b; dsimp only [f, g]
    by_cases hb : b ∈ Y₂
    · have h1m : (e1.symm ⟨b, hb⟩).1 ∈ Y₁ := (e1.symm ⟨b, hb⟩).2
      simp only [hb, h1m, ↓reduceDIte]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨b, hb⟩)
    · by_cases hb0 : b ∈ S₀
      · have hmem := Finset.mem_sdiff.mp (e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨hb0, hb⟩⟩).2
        simp only [hb, hb0, hmem.1, hmem.2, ↓reduceDIte]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨b, _⟩)
      · have hb1 : b ∉ Y₁ := fun h => hb0 (h1 h)
        simp only [hb, hb0, hb1, ↓reduceDIte]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_, ?_⟩
  · ext b; simp only [Finset.mem_image, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨a, ha0, rfl⟩; dsimp only [f]
      by_cases ha : a ∈ Y₁
      · simp only [ha, ↓reduceDIte]; exact h2 (e1 ⟨a, ha⟩).2
      · simp only [ha, ha0, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (e2 ⟨a, Finset.mem_sdiff.mpr ⟨ha0, ha⟩⟩).2).1
    · intro hb0; by_cases hb : b ∈ Y₂
      · refine ⟨(e1.symm ⟨b, hb⟩).1, h1 (e1.symm ⟨b, hb⟩).2, ?_⟩
        dsimp only [f]; simp only [(e1.symm ⟨b, hb⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨b, hb⟩)
      · have hmem := Finset.mem_sdiff.mp (e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨hb0, hb⟩⟩).2
        refine ⟨(e2.symm ⟨b, Finset.mem_sdiff.mpr ⟨hb0, hb⟩⟩).1, hmem.1, ?_⟩
        dsimp only [f]; simp only [hmem.1, hmem.2, ↓reduceDIte]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨b, _⟩)
  · ext b; simp only [Finset.mem_image, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; dsimp only [f]; simp only [ha, ↓reduceDIte]; exact (e1 ⟨a, ha⟩).2
    · intro hb; refine ⟨(e1.symm ⟨b, hb⟩).1, (e1.symm ⟨b, hb⟩).2, ?_⟩
      dsimp only [f]; simp only [(e1.symm ⟨b, hb⟩).2, ↓reduceDIte]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨b, hb⟩)

private lemma choose_sdiff_div_choose_le (m r B : ℕ) (hB : B ≤ m) (hm : 0 < m) (hr : r ≤ m) :
    ((m - r).choose B : ℝ) / (m.choose B : ℝ) ≤ Real.exp (-((B : ℝ) * (r : ℝ)) / (m : ℝ)) := by
  by_cases hmr : m - r < B
  · rw [Nat.choose_eq_zero_of_lt hmr, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  · push Not at hmr
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfac_pos : (0 : ℝ) < B.factorial := Nat.cast_pos.mpr (Nat.factorial_pos B)
    have hdesc1 : ((m - r).choose B : ℝ) * (B.factorial : ℝ) =
        ∏ j ∈ Finset.range B, ((m - r - j : ℕ) : ℝ) := by
      have hnat : (m - r).choose B * B.factorial = ∏ j ∈ Finset.range B, (m - r - j) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast hnat
    have hdesc2 : (m.choose B : ℝ) * (B.factorial : ℝ) =
        ∏ j ∈ Finset.range B, ((m - j : ℕ) : ℝ) := by
      have hnat : m.choose B * B.factorial = ∏ j ∈ Finset.range B, (m - j) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast hnat
    have hdiv_prod : ((m - r).choose B : ℝ) / (m.choose B : ℝ) =
        ∏ j ∈ Finset.range B, (((m - r - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib, ← hdesc1, ← hdesc2]
      field_simp [hfac_pos.ne']
    have hterm : ∀ j ∈ Finset.range B,
        ((m - r - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) ≤ Real.exp (-(r : ℝ) / (m : ℝ)) := by
      intro j hj
      have hj_lt : j < B := Finset.mem_range.mp hj
      have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmrj : ((m - r - j : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hr]
      have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hle_ratio : ((m - r - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) ≤ 1 - (r : ℝ) / (m : ℝ) := by
        rw [hmrj, hmj]
        have hmj_pos' : (0 : ℝ) < (m : ℝ) - (j : ℝ) := by linarith
        have h1 : 1 - (r : ℝ) / (m : ℝ) = ((m : ℝ) - (r : ℝ)) / (m : ℝ) := by
          field_simp [hm_pos.ne']
        rw [h1, div_le_div_iff₀ hmj_pos' hm_pos]
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) * (j : ℝ) by positivity]
      have hexp := Real.add_one_le_exp (-(r : ℝ) / (m : ℝ))
      have hneg : -((r : ℝ) / (m : ℝ)) = -(r : ℝ) / (m : ℝ) := by ring
      exact hle_ratio.trans (by linarith)
    calc ((m - r).choose B : ℝ) / (m.choose B : ℝ)
        = ∏ j ∈ Finset.range B, (((m - r - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) := hdiv_prod
      _ ≤ ∏ _j ∈ Finset.range B, Real.exp (-(r : ℝ) / (m : ℝ)) := by
          gcongr with j hj
          exact hterm j hj
      _ = (Real.exp (-(r : ℝ) / (m : ℝ))) ^ B := by rw [Finset.prod_const, Finset.card_range]
      _ = Real.exp (-((B : ℝ) * (r : ℝ)) / (m : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Theorem 21 (Part 2)** (`paper.md`, line 535): for any distribution `D` where each party's
set has size `Θ(N^{1 - α_i})` and the common intersection has size `Ω(N^{1 - ∑ α_i})`, there
is a public-coin randomized protocol `μ` achieving `randSetInterAcc μ D ≥ 1 / 2` with worst-case
depth `O(k * log N * N ^ (∑ i, α i - sup' α))`. -/
theorem theorem_21_general_protocol {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (D : PMF (∀ _ : Fin k, Finset (Fin N)))
    {c_low c_high c_inter : ℝ} (_hcl : 0 < c_low) (hch : 0 < c_high) (hci : 0 < c_inter)
    (hD_size : ∀ S ∈ D.support, ∀ i,
      c_low * (N : ℝ) ^ (1 - α i) ≤ ((S i).card : ℝ) ∧
        ((S i).card : ℝ) ≤ c_high * (N : ℝ) ^ (1 - α i))
    (hD_inter : ∀ S ∈ D.support,
      c_inter * (N : ℝ) ^ (1 - ∑ i : Fin k, α i) ≤
        ((Finset.univ.filter fun a : Fin N => ∀ i : Fin k, a ∈ S i).card : ℝ)) :
    ∃ μ : PMF (NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)),
      (1 / 2 : ℝ) ≤ randSetInterAcc μ D ∧
      ∀ P ∈ μ.support, (P.depth : ℝ) ≤
        (4 * (c_high / c_inter + 1)) * (k : ℝ) * (Nat.clog 2 N : ℝ) *
          (N : ℝ) ^ (∑ i : Fin k, α i -
            Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) := by
  classical
  have hkpos : 0 < k := setInterParams_k_pos hp
  have hN1 : 1 ≤ N := by have := hp.hN; omega
  have hα0 : ∀ i, 0 ≤ α i := fun i => (hp.hα_pos i).le
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ α
  set supα := Finset.univ.sup' ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ α
  set B_real := (c_high / c_inter) * (N : ℝ) ^ (∑ i : Fin k, α i - supα)
  have hB_pos_r : 0 < B_real := by positivity
  set B := Nat.ceil B_real
  have hB_pos : 1 ≤ B := Nat.ceil_pos.mpr hB_pos_r
  let proto (σ : Equiv.Perm (Fin N)) :=
    setInterCandidateProtocol k N i₀ B (pickByPermList σ B)
  let μ : PMF (NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)) :=
    (Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty).map proto
  refine ⟨μ, ?_, ?_⟩
  · have hhit_S : ∀ S ∈ D.support,
        (1 / 2 : ℝ) ≤
          (#((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
              setInterRel S ((proto σ).run S)) : ℝ) /
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
      intro S hS
      let I := Finset.univ.filter fun a : Fin N => ∀ i : Fin k, a ∈ S i
      have hI_sub : I ⊆ S i₀ := fun a ha => (Finset.mem_filter.mp ha).2 i₀
      have hI_pos : 0 < I.card := by
        have h1 : 0 < (I.card : ℝ) := lt_of_lt_of_le (by positivity) (hD_inter S hS)
        exact Nat.cast_pos.mp h1
      by_cases hB_le : (S i₀).card ≤ B
      · have hall : ∀ σ : Equiv.Perm (Fin N), setInterRel S ((proto σ).run S) := by
          intro σ
          obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hI_pos
          have ha₀_cand : a₀ ∈ pickByPermList σ B (S i₀) := by
            rw [pickByPermList_eq, List.mem_map]
            have htake : List.take B (((S i₀).image σ).sort (· ≤ ·)) =
                ((S i₀).image σ).sort (· ≤ ·) :=
              List.take_of_length_le (by simp [Finset.length_sort,
                Finset.card_image_of_injective _ σ.injective, hB_le])
            rw [htake]
            exact ⟨σ a₀, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ (hI_sub ha₀)),
              Equiv.symm_apply_apply _ _⟩
          exact setInterCandidateProtocol_correct i₀ B (pickByPermList σ B)
            (fun Si a => pickByPermList_subset σ B Si a)
            (fun Si => by rw [pickByPermList_length]; exact min_le_left _ _)
            S ⟨a₀, ha₀_cand, fun j _ => (Finset.mem_filter.mp ha₀).2 j⟩
        rw [Finset.filter_true_of_mem (fun σ _ => hall σ), Finset.card_univ, div_self
          (Nat.cast_pos.mpr Fintype.card_pos).ne']
        norm_num
      · push Not at hB_le
        let slice := (S i₀).powersetCard B
        have hslice_ne : slice.Nonempty := Finset.powersetCard_nonempty.mpr hB_le.le
        let cnt (Y : Finset (Fin N)) : ℕ :=
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
            (pickByPermList σ B (S i₀)).toFinset = Y).card
        have hcnt_const : ∀ Y₁ ∈ slice, ∀ Y₂ ∈ slice, cnt Y₁ = cnt Y₂ := by
          intro Y₁ hY₁ Y₂ hY₂
          obtain ⟨h1s, h1c⟩ := Finset.mem_powersetCard.mp hY₁
          obtain ⟨h2s, h2c⟩ := Finset.mem_powersetCard.mp hY₂
          obtain ⟨π, hπ0, hπY⟩ :=
            exists_perm_image_eq_within (S i₀) Y₁ Y₂ h1s h2s (h1c.trans h2c.symm)
          refine Finset.card_bij (fun σ _ => σ * π⁻¹)
            (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => mul_right_cancel h)
            (fun τ hτ => ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩)
          · rw [Finset.mem_filter] at hσ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have heq := pickByPermList_equivariant σ π B (S i₀)
            rw [hπ0] at heq; rw [heq, list_toFinset_map_eq, hσ.2, hπY]
          · rw [Finset.mem_filter] at hτ
            have heq := pickByPermList_equivariant (τ * π) π B (S i₀)
            simp only [mul_inv_cancel_right] at heq
            have heq' : (pickByPermList (τ * π) B (S i₀)).toFinset.image π =
                (pickByPermList τ B (S i₀)).toFinset := by
              have h1 := congrArg List.toFinset heq
              rw [hπ0, list_toFinset_map_eq] at h1; exact h1.symm
            rw [hτ.2, ← hπY] at heq'
            exact Finset.image_injective π.injective heq'
        have hcnt_sum : ∑ Y ∈ slice, cnt Y = Fintype.card (Equiv.Perm (Fin N)) := by
          have hbij : (Finset.univ : Finset (Equiv.Perm (Fin N))) =
              slice.biUnion fun Y => Finset.univ.filter fun σ =>
                (pickByPermList σ B (S i₀)).toFinset = Y := by
            ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
              true_iff]
            refine ⟨(pickByPermList σ B (S i₀)).toFinset, Finset.mem_powersetCard.mpr
              ⟨fun a ha => pickByPermList_subset σ B (S i₀) a (List.mem_toFinset.mp ha), ?_⟩, rfl⟩
            rw [List.toFinset_card_of_nodup (pickByPermList_nodup σ B (S i₀)),
              pickByPermList_length, min_eq_left hB_le.le]
          have hdisj : Set.PairwiseDisjoint (↑slice : Set (Finset (Fin N)))
              (fun Y => (Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
                (pickByPermList σ B (S i₀)).toFinset = Y) := by
            intro Y₁ _ Y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro σ h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [← Finset.card_univ (α := Equiv.Perm (Fin N)), hbij, Finset.card_biUnion hdisj]
        have hmiss_cnt : ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
              Disjoint (pickByPermList σ B (S i₀)).toFinset I).card ≤
            ((S i₀).card - I.card).choose B *
              (Fintype.card (Equiv.Perm (Fin N)) / slice.card) := by
          have hmiss_slice : (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
              (fun σ => Disjoint (pickByPermList σ B (S i₀)).toFinset I) =
              ((S i₀ \ I).powersetCard B).biUnion fun Y => Finset.univ.filter fun σ =>
                (pickByPermList σ B (S i₀)).toFinset = Y := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_powersetCard, Finset.subset_sdiff]
            constructor
            · intro hdisj
              refine ⟨(pickByPermList σ B (S i₀)).toFinset, ⟨⟨fun a ha =>
                pickByPermList_subset σ B (S i₀) a (List.mem_toFinset.mp ha), hdisj⟩, ?_⟩, rfl⟩
              rw [List.toFinset_card_of_nodup (pickByPermList_nodup σ B (S i₀)),
                pickByPermList_length, min_eq_left hB_le.le]
            · rintro ⟨Y, ⟨⟨_, hdisj⟩, _⟩, rfl⟩; exact hdisj
          rw [hmiss_slice]
          refine (Finset.card_biUnion_le).trans ?_
          have hsub : (S i₀ \ I).powersetCard B ⊆ slice :=
            Finset.powersetCard_mono Finset.sdiff_subset
          have hconst : ∀ Y ∈ (S i₀ \ I).powersetCard B, cnt Y =
              Fintype.card (Equiv.Perm (Fin N)) / slice.card := by
            intro Y hY
            have hY_eq := Finset.sum_congr rfl fun Y' hY' => hcnt_const Y' hY' Y (hsub hY)
            rw [Finset.sum_const, smul_eq_mul] at hY_eq
            have hs_pos : 0 < slice.card := Finset.card_pos.mpr hslice_ne
            calc cnt Y = (slice.card * cnt Y) / slice.card :=
                  (Nat.mul_div_cancel_left _ hs_pos).symm
              _ = Fintype.card (Equiv.Perm (Fin N)) / slice.card := by
                  rw [← hY_eq, hcnt_sum]
          exact le_of_eq (calc ∑ Y ∈ (S i₀ \ I).powersetCard B,
                ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
                  (pickByPermList σ B (S i₀)).toFinset = Y).card
              = ∑ Y ∈ (S i₀ \ I).powersetCard B, cnt Y := rfl
            _ = ∑ _Y ∈ (S i₀ \ I).powersetCard B,
                  (Fintype.card (Equiv.Perm (Fin N)) / slice.card) :=
                Finset.sum_congr rfl hconst
            _ = ((S i₀ \ I).powersetCard B).card *
                  (Fintype.card (Equiv.Perm (Fin N)) / slice.card) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ = ((S i₀).card - I.card).choose B *
                  (Fintype.card (Equiv.Perm (Fin N)) / slice.card) := by
                rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hI_sub])
        have hslice_card : slice.card = (S i₀).card.choose B := Finset.card_powersetCard _ _
        have hmiss_prob : ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
              Disjoint (pickByPermList σ B (S i₀)).toFinset I).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤ 1 / 2 := by
          have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) :=
            Nat.cast_pos.mpr Fintype.card_pos
          have hsl_pos : (0 : ℝ) < slice.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hslice_ne)
          have hm_pos : 0 < (S i₀).card := lt_trans (by omega) hB_le
          have hIr : I.card ≤ (S i₀).card := Finset.card_le_card hI_sub
          have hch_le := choose_sdiff_div_choose_le (S i₀).card I.card B hB_le.le hm_pos hIr
          have hBr_ge1 : 1 ≤ ((B : ℝ) * (I.card : ℝ)) / ((S i₀).card : ℝ) := by
            have hBr1 : B_real ≤ B := Nat.le_ceil _
            have hIr1 := hD_inter S hS
            have hSr1 := (hD_size S hS i₀).2
            have hSr_pos : (0 : ℝ) < (S i₀).card := Nat.cast_pos.mpr hm_pos
            rw [le_div_iff₀ hSr_pos, one_mul]
            have hN_pow : (N : ℝ) ^ (∑ i, α i - supα) * (N : ℝ) ^ (1 - ∑ i, α i) =
                (N : ℝ) ^ (1 - supα) := by
              rw [← Real.rpow_add (Nat.cast_pos.mpr hN1)]; congr 1; ring
            calc ((S i₀).card : ℝ) ≤ c_high * (N : ℝ) ^ (1 - α i₀) := hSr1
              _ = c_high * (N : ℝ) ^ (1 - supα) := by rw [hi₀]
              _ = (c_high / c_inter * (N : ℝ) ^ (∑ i, α i - supα)) *
                    (c_inter * (N : ℝ) ^ (1 - ∑ i, α i)) := by
                  rw [← hN_pow]; field_simp [hci.ne']
              _ ≤ (B : ℝ) * (I.card : ℝ) := by gcongr
          have hexp_le : Real.exp (-((B : ℝ) * (I.card : ℝ)) / ((S i₀).card : ℝ)) ≤ 1 / 2 := by
            have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
              have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) this
            exact (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)).trans h1
          have hdiv_le : ((Fintype.card (Equiv.Perm (Fin N)) / slice.card : ℕ) : ℝ) ≤
              (Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (slice.card : ℝ) :=
            le_div_iff₀ hsl_pos |>.mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
          calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
                  Disjoint (pickByPermList σ B (S i₀)).toFinset I).card : ℝ) /
                (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
              ≤ (((((S i₀).card - I.card).choose B : ℕ) : ℝ) *
                  ((Fintype.card (Equiv.Perm (Fin N)) / slice.card : ℕ) : ℝ)) /
                  (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
                gcongr; exact_mod_cast hmiss_cnt
            _ ≤ (((((S i₀).card - I.card).choose B : ℕ) : ℝ) *
                  ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (slice.card : ℝ))) /
                  (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by gcongr
            _ = (((S i₀).card - I.card).choose B : ℝ) / ((S i₀).card.choose B : ℝ) := by
                rw [hslice_card]; field_simp [hperm_pos.ne', hsl_pos.ne']
            _ ≤ 1 / 2 := hch_le.trans hexp_le
        have hhit_sub' : (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
            (fun σ => Disjoint (pickByPermList σ B (S i₀)).toFinset I) ∪
            Finset.univ.filter (fun σ => setInterRel S ((proto σ).run S)) =
            Finset.univ := by
          ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          by_cases hdisj : Disjoint (pickByPermList σ B (S i₀)).toFinset I
          · exact Or.inl hdisj
          · right; rw [Finset.not_disjoint_iff] at hdisj; obtain ⟨a, ha1, ha2⟩ := hdisj
            exact setInterCandidateProtocol_correct i₀ B (pickByPermList σ B)
              (fun Si a => pickByPermList_subset σ B Si a)
              (fun Si => by rw [pickByPermList_length]; exact min_le_left _ _)
              S ⟨a, List.mem_toFinset.mp ha1, fun j _ => (Finset.mem_filter.mp ha2).2 j⟩
        have hcard_un : Fintype.card (Equiv.Perm (Fin N)) ≤
            (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
              Disjoint (pickByPermList σ B (S i₀)).toFinset I).card +
            (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
              setInterRel S ((proto σ).run S)).card := by
          calc Fintype.card (Equiv.Perm (Fin N))
              = (Finset.univ : Finset (Equiv.Perm (Fin N))).card := Finset.card_univ.symm
            _ ≤ _ := by
                conv_lhs => rw [← hhit_sub']
                exact Finset.card_union_le
                  ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
                    Disjoint (pickByPermList σ B (S i₀)).toFinset I)
                  ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
                    setInterRel S ((proto σ).run S))
        have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hcard_un_r := (Nat.cast_le (α := ℝ)).mpr hcard_un
        push_cast at hcard_un_r
        rw [le_div_iff₀ hperm_pos]
        linarith [(div_le_iff₀ hperm_pos).mp hmiss_prob]
    rw [randSetInterAcc_eq]
    let unifP := Cslib.Probability.PMF.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin N)))
      Finset.univ_nonempty
    have hmeas_ge : ENNReal.ofReal (1 / 2) ≤
        (D.bind fun S => μ.map fun P => (S, P.run S)).toOuterMeasure
          {Sp | setInterRel Sp.1 Sp.2} := by
      have hmap_eq : (D.bind fun S => μ.map fun P => (S, P.run S)) =
          D.bind fun S => unifP.map fun σ => (S, (proto σ).run S) := by
        congr 1; ext S; rw [PMF.map_comp]; rfl
      rw [hmap_eq, bind_map_eval_toOuterMeasure_eq D unifP
        (fun σ S => (proto σ).run S) setInterRel]
      have hswap : (∑' σ : Equiv.Perm (Fin N),
          unifP σ * D.toOuterMeasure {S | setInterRel S ((proto σ).run S)}) =
          ∑ S : ∀ _ : Fin k, Finset (Fin N), D S *
            (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
                setInterRel S ((proto σ).run S)).card : ℝ≥0∞) /
              (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) := by
        simp_rw [tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype, Set.indicator_apply,
          unifP, Cslib.Probability.PMF.uniformOfFinset_apply, Finset.card_univ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hterm : ∀ σ : Equiv.Perm (Fin N),
            (if σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))) then
              (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ else 0) *
              (if S ∈ {S | setInterRel S ((proto σ).run S)} then D S else 0) =
            D S * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ *
              (if setInterRel S ((proto σ).run S) then 1 else 0)) := by
          intro σ; by_cases h : setInterRel S ((proto σ).run S) <;> simp [h, mul_comm]
        have hsum_ite :
            (∑ σ : Equiv.Perm (Fin N),
              if setInterRel S ((proto σ).run S) then (1 : ℝ≥0∞) else 0) =
            (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
              setInterRel S ((proto σ).run S)).card : ℝ≥0∞) := by
          simp [Finset.sum_boole]
        trans ∑ σ : Equiv.Perm (Fin N),
            D S * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ *
              (if setInterRel S ((proto σ).run S) then 1 else 0))
        · exact Finset.sum_congr rfl fun σ _ => by convert hterm σ
        · rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_ite, div_eq_mul_inv, mul_assoc,
            mul_comm (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹]
      rw [hswap]
      have hterm_S : ∀ S : ∀ _ : Fin k, Finset (Fin N),
          D S * ENNReal.ofReal (1 / 2) ≤
          D S * (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
              setInterRel S ((proto σ).run S)).card : ℝ≥0∞) /
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) := by
        intro S
        by_cases hS : S ∈ D.support
        · rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ D S)
          have hS' := hhit_S S hS
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
          exact ENNReal.ofReal_le_ofReal hS'
        · have h0 : D S = 0 := (PMF.apply_eq_zero_iff D S).mpr hS
          simp [h0]
      calc ENNReal.ofReal (1 / 2) = (∑' S, D S) * ENNReal.ofReal (1 / 2) := by
              rw [D.tsum_coe, one_mul]
        _ = ∑ S, D S * ENNReal.ofReal (1 / 2) := by
              rw [tsum_fintype, Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun S _ => hterm_S S
    have htoReal := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmeas_ge
    rwa [ENNReal.toReal_ofReal (by norm_num)] at htoReal
  · intro P hP
    rw [PMF.mem_support_map_iff] at hP
    obtain ⟨σ, _, rfl⟩ := hP
    have hd := setInterCandidateProtocol_depth_le i₀ B (pickByPermList σ B)
    have hclog_ge1 : (1 : ℝ) ≤ Nat.clog 2 N := by exact_mod_cast Nat.clog_pos (by omega) hp.hN
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.hk
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
    have hB_ub : (B : ℝ) ≤ B_real + 1 := (Nat.ceil_lt_add_one hB_pos_r.le).le
    have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (∑ i : Fin k, α i - supα) := by
      refine Real.one_le_rpow (Nat.one_le_cast.mpr hN1) ?_
      have hle : α i₀ ≤ ∑ i : Fin k, α i :=
        Finset.single_le_sum (fun i _ => hα0 i) (Finset.mem_univ i₀)
      linarith [hi₀]
    have hdr : ((proto σ).depth : ℝ) ≤
        1 + (B : ℝ) * ((Nat.clog 2 N : ℝ) + 1) + ((k : ℝ) - 1) * (B : ℝ) := by
      have hk1 : 1 ≤ k := by omega
      exact_mod_cast hd
    have hstep1 := depth_algebra_le k (Nat.clog 2 N) B hk2 hclog_ge1 hB1
    have hstep2 : 4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (B : ℝ) ≤
        4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (B_real + 1) := by gcongr
    have hstep3 : 4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (B_real + 1) ≤
        4 * (c_high / c_inter + 1) * (k : ℝ) * (Nat.clog 2 N : ℝ) *
          (N : ℝ) ^ (∑ i : Fin k, α i - supα) := by
      have hB_le' : B_real + 1 ≤ (c_high / c_inter + 1) * (N : ℝ) ^ (∑ i : Fin k, α i - supα) := by
        dsimp only [B_real]; nlinarith
      calc 4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (B_real + 1)
          ≤ 4 * (k : ℝ) * (Nat.clog 2 N : ℝ) *
              ((c_high / c_inter + 1) * (N : ℝ) ^ (∑ i : Fin k, α i - supα)) := by gcongr
        _ = _ := by ring
    linarith

/-! ### 3. Main Theorem 3 (§1.1.1) and Non-Degenerate Witness -/

/-- **Theorem 3 (Part 1, deterministic)** (`paper.md`, line 85): under `SetInterParams k N α`,
any deterministic protocol achieving accuracy `> 0.16` on `hardnessDist3` has depth
`> 0.0001 * N ^ (∑ i, α i - sup' α) / k`. -/
theorem theorem_3_set_intersection_lower {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (hacc : 0.16 < setInterAcc P (hardnessDist3 α (by have := hp.hN; omega)
      (fun i => (hp.hα_pos i).le))) :
    0.0001 * (N : ℝ) ^
      (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / k <
      (P.depth : ℝ) := by
  obtain ⟨s, hs, hs_bd, hacc2⟩ := lemma_19_dist3_to_dist2 hp P hacc.le
  have herr := lemma_19_err_lt hp
  have hacc2' : 0.15 < setInterAcc P (hardnessDist2 s hs) := by linarith
  obtain ⟨P', hdepth', hacc1⟩ := lemma_20_dist2_to_dist1 hp s hs (fun i => (hs_bd i).2) P
  have hacc1' : 0.1 < setInterVecAcc P' (hardnessDist1 (dist1Len k N α)) := by linarith
  have h16 := theorem_16_dist1_lower_bound hp P' hacc1'
  have hle : (P'.depth : ℝ) ≤ (P.depth : ℝ) := by exact_mod_cast hdepth'
  linarith

/-- **Theorem 3 (Part 1, public-coin randomized)** (`paper.md`, line 85): under
`SetInterParams k N α`, if a public-coin randomized protocol `μ` achieves accuracy `> 0.16` on
`hardnessDist3`, then some protocol `P ∈ μ.support` has depth
`> 0.0001 * N ^ (∑ i, α i - sup' α) / k`. -/
theorem theorem_3_set_intersection_rand_lower {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α)
    (μ : PMF (NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)))
    (hacc : 0.16 < randSetInterAcc μ (hardnessDist3 α (by have := hp.hN; omega)
      (fun i => (hp.hα_pos i).le))) :
    ∃ P ∈ μ.support, 0.0001 * (N : ℝ) ^
      (∑ i : Fin k, α i -
        Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) / k <
      (P.depth : ℝ) := by
  by_contra hnot
  push Not at hnot
  have hN1 : 1 ≤ N := by have := hp.hN; omega
  set D := hardnessDist3 α hN1 (fun i => (hp.hα_pos i).le)
  set E : Set ((∀ _ : Fin k, Finset (Fin N)) × Fin N) := {Sp | setInterRel Sp.1 Sp.2}
  have hP_le : ∀ P, μ P * D.toOuterMeasure {S | setInterRel S (P.run S)} ≤
      μ P * ENNReal.ofReal 0.16 := by
    intro P
    by_cases hP : P ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ μ P)
      have h3 : setInterAcc P D ≤ 0.16 := by
        by_contra hgt; push Not at hgt
        exact absurd (theorem_3_set_intersection_lower hp P hgt) (not_lt.mpr (hnot P hP))
      rw [setInterAcc_eq] at h3
      exact (ENNReal.le_ofReal_iff_toReal_le
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by norm_num)).mpr h3
    · have h0 : μ P = 0 := (PMF.apply_eq_zero_iff μ P).mpr hP
      simp [h0]
  have hmeas_eq : (D.bind fun S => μ.map fun P => (S, P.run S)).toOuterMeasure E =
      ∑' P, μ P * D.toOuterMeasure {S | setInterRel S (P.run S)} :=
    bind_map_eval_toOuterMeasure_eq D μ NIHProtocol.run setInterRel
  have hbound_enn : (D.bind fun S => μ.map fun P => (S, P.run S)).toOuterMeasure E ≤
      ENNReal.ofReal 0.16 := by
    rw [hmeas_eq]
    calc ∑' P, μ P * D.toOuterMeasure {S | setInterRel S (P.run S)}
        ≤ ∑' P, μ P * ENNReal.ofReal 0.16 := tsum_le_tsum hP_le
      _ = (∑' P, μ P) * ENNReal.ofReal 0.16 := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal 0.16 := by rw [μ.tsum_coe, one_mul]
  have hbound : randSetInterAcc μ D ≤ 0.16 := by
    rw [randSetInterAcc_eq]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hbound_enn
  linarith

/-- **Theorem 3 (Part 2)** (`paper.md`, line 86): under `SetInterParams k N α`, there exists
a protocol achieving accuracy `≥ 0.1` on `hardnessDist3` with worst-case communication cost
`≤ 4 * k * Nat.clog 2 N * N ^ (∑ i, α i - sup' α)` (i.e. `O(k log N · N ^ (∑ α_i - max α_i))`). -/
theorem theorem_3_set_intersection_upper {k N : ℕ} [NeZero N] {α : Fin k → ℝ}
    (hp : SetInterParams k N α) :
    ∃ P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N),
      0.1 ≤ setInterAcc P (hardnessDist3 α (by have := hp.hN; omega)
        (fun i => (hp.hα_pos i).le)) ∧
      (P.depth : ℝ) ≤
        4 * (k : ℝ) * (Nat.clog 2 N : ℝ) * (N : ℝ) ^ (∑ i : Fin k, α i -
          Finset.univ.sup' ⟨⟨0, setInterParams_k_pos hp⟩, Finset.mem_univ _⟩ α) := by
  obtain ⟨P, hacc, _, hdepth⟩ := theorem_21_dist3_protocol hp
  exact ⟨P, hacc, hdepth⟩

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting `SetInterParams`
with `k = 2`, `N = 64000000`, and `α = fun _ => 1 / 2`. -/
theorem setInterParams_nondegenerate_witness :
    ∃ (k N : ℕ) (α : Fin k → ℝ), Nonempty (SetInterParams k N α) := by
  refine ⟨2, 64000000, fun _ => 1 / 2, ⟨{
    hk := by omega
    hN := by norm_num
    hα_pos := fun _ => by norm_num
    hα_lt := fun _ => by norm_num
    hα_sum := by norm_num
    hk_min := ?_
    hk_max := ?_
  }⟩⟩
  · have hinf : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 / 2 :=
      le_antisymm (Finset.inf'_le (fun _ : Fin 2 => (1 / 2 : ℝ)) (Finset.mem_univ 0))
        (Finset.le_inf' _ _ fun _ _ => le_rfl)
    rw [hinf]
    have h64 : (20 : ℝ) ≤ ((64000000 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) / 2) := by
      have h16 : (1 / 6 : ℝ) ≤ (1 / 2 : ℝ) / 2 := by norm_num
      have hge := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (64000000 : ℕ)) h16
      have hexact : ((64000000 : ℕ) : ℝ) ^ (1 / 6 : ℝ) = 20 := by
        rw [show ((64000000 : ℕ) : ℝ) = (20 : ℝ) ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith [hexact]
    linarith
  · have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 / 2 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
        (Finset.le_sup' (fun _ : Fin 2 => (1 / 2 : ℝ)) (Finset.mem_univ 0))
    rw [hsup]
    have hexact : ((64000000 : ℕ) : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 3) = 20 := by
      rw [show ((64000000 : ℕ) : ℝ) = (20 : ℝ) ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith [hexact]

end Papers.lipics_ccc_2025_33
