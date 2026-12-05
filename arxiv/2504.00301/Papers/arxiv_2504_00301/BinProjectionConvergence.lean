module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00301.StationaryEvolution

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalized Configurations, Bin Projections, and Sharp Projection Convergence

Formalizes the `arXiv:2504.00301v2` Section 3.3 projection convergence formulation of Theorem 1.2
(`main.tex`, lines 205–220 and 988–1053) under standard Lean axioms:
1. Integer bin shifts (`shiftBin`), normalized initial configurations (`IsNormalizedBinInit`),
   and existence of an index/time shift (`exists_shift_isNormalizedBinInit`).
2. Projection `binProj` on $M + 1 = \lceil a_N / a_1 \rceil + 1$ bins (`projCount`), front index on
   $(T_k, T_{k+1}]$ (`front_binDyn_Ioc_carDepartTime`), and `firstLiquid_subset_proj_bins`.
3. Statement A (`abs_carDepartTime_diff_sub_stationaryPeriod_le`).
4. Counterexample to literal Statement B at $k = 0$ (`literalStatementB_counterexample_at_zero`,
   `not_literalStatementB`) and sharp repair for $k \ge M$ (`abs_binProj_sub_stationary_le`,
   `projConvergenceConst`, `abs_binProj_sub_stationary_le_pow`, and `firstLiquidInBin` bounds).
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Integer bin shifts and monotonicity of bin contents -/

/-- Integer rightward shift of a bin configuration by $s \in \mathbb{Z}$ ($k - s \mapsto k$). -/
def shiftBin (s : ℤ) (x : BinConfig) : BinConfig :=
  ⟨fun k ↦ x.val (k - s), isAdmissibleBinConfig_iff.mpr
    ⟨fun k ↦ x.nonneg (k - s), fun hs ↦ x.not_summable ((Equiv.subRight s).summable_iff.mp hs),
      x.front + s, fun k ↦ by rw [x.pos_iff_le_front]; omega⟩⟩

theorem shiftBin_val (s : ℤ) (x : BinConfig) : (shiftBin s x).val = fun k ↦ x.val (k - s) := by
  rfl

@[simp, grind =]
theorem shiftBin_val_apply (s : ℤ) (x : BinConfig) (k : ℤ) :
    (shiftBin s x).val k = x.val (k - s) := by rfl

@[simp, grind =]
theorem shiftBin_front (s : ℤ) (x : BinConfig) : (shiftBin s x).front = x.front + s :=
  BinConfig.front_eq_of_forall fun k ↦ by rw [shiftBin_val_apply, x.pos_iff_le_front]; omega

@[simp, grind =]
theorem tailSum_shiftBin (s : ℤ) (x : BinConfig) (m : ℤ) :
    tailSum (shiftBin s x).val m = tailSum x.val (m - s) := by
  rw [(shiftBin s x).tailSum_eq_sum_Icc m, shiftBin_front, x.tailSum_eq_sum_Icc (m - s)]
  exact Finset.sum_bij (fun k _ ↦ k - s) (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j + s, by rw [Finset.mem_Icc] at hj ⊢; omega,
    by omega⟩) (fun _ _ ↦ rfl)

private lemma binCursor_shiftBin {N : ℕ} (w : ParamSpace N) (s : ℤ) (x : BinConfig) (i : Fin N) :
    binCursor w (shiftBin s x) i = binCursor w x i + s := by
  rw [binCursor_eq_iff, tailSum_shiftBin, tailSum_shiftBin, add_sub_right_comm,
    add_sub_cancel_right]; exact binCursor_sandwich w x i

private lemma binDyn0_shiftBin {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (s : ℤ)
    (x : BinConfig) : binDyn0 w t ht (shiftBin s x) = shiftBin s (binDyn0 w t ht x) := by
  ext k; simp only [binDyn0_val_apply, shiftBin_val_apply, binCursor_shiftBin, binUnit_apply]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (if_congr (by omega) rfl rfl)

private lemma nextJumpTimeBin1_shiftBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : ℤ)
    (x : BinConfig) : nextJumpTimeBin1 w hN (shiftBin s x) = nextJumpTimeBin1 w hN x := by
  rw [nextJumpTimeBin1_eq_min, nextJumpTimeBin1_eq_min]; congr 1; ext i
  simp only [binCursor_shiftBin, tailSum_shiftBin, add_le_add_iff_right]
  rw [show binCursor w x i + s + 1 - s = binCursor w x i + 1 by ring]

private lemma binStateAtJump_shiftBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (s : ℤ)
    (x : BinConfig) : binStateAtJump w hN l (shiftBin s x) =
      shiftBin s (binStateAtJump w hN l x) := by
  induction l with
  | zero => simp only [binStateAtJump_zero]
  | succ l ih => simp only [binStateAtJump_succ, ih, nextJumpTimeBin1_shiftBin, binDyn0_shiftBin]

private lemma jumpTimeBin_shiftBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (s : ℤ)
    (x : BinConfig) : jumpTimeBin w hN l (shiftBin s x) = jumpTimeBin w hN l x := by
  induction l with
  | zero => simp only [jumpTimeBin_zero]
  | succ l ih => rw [jumpTimeBin_succ, jumpTimeBin_succ, ih, binStateAtJump_shiftBin,
      nextJumpTimeBin1_shiftBin]

/-- Full liquid bin dynamics $\Phi$ commutes with `shiftBin s`. -/
theorem binDyn_shiftBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) (s : ℤ)
    (x : BinConfig) : binDyn w hN t ht (shiftBin s x) = shiftBin s (binDyn w hN t ht x) := by
  obtain ⟨l, hlo, hhi⟩ := exists_mem_Ico_jumpTimeBin w hN ht x
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht (by rwa [jumpTimeBin_shiftBin])
      (by rw [jumpTimeBin_shiftBin]; exact hhi.le),
    binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo hhi.le, binStateAtJump_shiftBin, ← binDyn0_shiftBin]
  congr 1; simp [jumpTimeBin_shiftBin]

private lemma binDyn0_val_le {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig)
    (k : ℤ) : x.val k ≤ (binDyn0 w t ht x).val k :=
  (binDyn0_val_apply w t ht x k).symm ▸ le_add_of_nonneg_right (mul_nonneg ht
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (w.rate_pos i).le (binUnit_nonneg _ _)))

private lemma binStateAtJump_val_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (x : BinConfig) (k : ℤ) : x.val k ≤ (binStateAtJump w hN l x).val k := by
  induction l with
  | zero => rw [binStateAtJump_zero]
  | succ l ih => rw [binStateAtJump_succ]; exact ih.trans (binDyn0_val_le w _ _ _ k)

/-- Monotonicity in time of individual bin liquid amounts $t \mapsto \Phi(t, x)_k$. -/
theorem binDyn_val_mono {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) (hle : t₁ ≤ t₂) (x : BinConfig) (k : ℤ) :
    (binDyn w hN t₁ ht₁ x).val k ≤ (binDyn w hN t₂ ht₂ x).val k := by
  have hsub : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hsplit : binDyn w hN t₂ ht₂ x = binDyn w hN (t₂ - t₁) hsub (binDyn w hN t₁ ht₁ x) := by
    rw [binDyn_binDyn]; congr 1; ring
  rw [hsplit]; obtain ⟨l, hlo, hhi⟩ := exists_mem_Ico_jumpTimeBin w hN hsub (binDyn w hN t₁ ht₁ x)
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN hsub hlo hhi.le]
  exact (binStateAtJump_val_le w hN l _ k).trans (binDyn0_val_le w _ _ _ k)

/-- Monotonicity $T_{k_1} \le T_{k_2}$ of car departure times in the car index $k_1 \le k_2$. -/
theorem carDepartTime_mono {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y₀ : CarConfig) :
    Monotone (carDepartTime w hN y₀) := fun k₁ k₂ hk ↦ by
  rw [carDepartTime_le_iff w hN y₀ k₁ (carDepartTime_nonneg w hN y₀ k₂)]
  exact (loc_zero_le_carTraj_carDepartTime w hN y₀ k₂).trans
    (carTraj_antitone_car w hN y₀ _ (by omega))

/-! ### 2. Normalized initial bin configurations and existence of an index/time shift -/

/-- Number $M := \lceil a_N / a_1 \rceil$ of non-front bins needed for the first $a_N$ liquid. -/
noncomputable def projCount {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℕ :=
  Nat.ceil (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.loc ⟨0, hN⟩)

theorem projCount_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : projCount w hN =
    Nat.ceil (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.loc ⟨0, hN⟩) := by rfl

theorem one_le_projCount {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : 1 ≤ projCount w hN := by
  rw [projCount_def]; exact Nat.one_le_cast.mp (((one_le_div (w.loc_pos ⟨0, hN⟩)).mpr
    (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))).trans (Nat.le_ceil _))

theorem loc_last_le_projCount_mul {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ≤ (projCount w hN : ℝ) * w.loc ⟨0, hN⟩ := by
  rw [projCount_def, ← div_le_iff₀ (w.loc_pos ⟨0, hN⟩)]; exact Nat.le_ceil _

/-- Normalization hypothesis (`main.tex:996-998`) on an initial bin configuration $x_0$:
$y_k(0) = 0$ ($k \ge 0$), $y_{-1}(0) = a_1$, and $x_0(k) \ge a_1$ whenever $k \le -1$ and
$y_{k+1}(0) \le a_N$. -/
def IsNormalizedBinInit {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) : Prop :=
  (∀ k : ℤ, 0 ≤ k → tailSum x₀.val k = 0) ∧ tailSum x₀.val (-1) = w.loc ⟨0, hN⟩ ∧
    ∀ k : ℤ, k ≤ -1 → tailSum x₀.val (k + 1) ≤ w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ →
      w.loc ⟨0, hN⟩ ≤ x₀.val k

theorem isNormalizedBinInit_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) :
    IsNormalizedBinInit w hN x₀ =
      ((∀ k : ℤ, 0 ≤ k → tailSum x₀.val k = 0) ∧ tailSum x₀.val (-1) = w.loc ⟨0, hN⟩ ∧
        ∀ k : ℤ, k ≤ -1 → tailSum x₀.val (k + 1) ≤ w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ →
          w.loc ⟨0, hN⟩ ≤ x₀.val k) := by rfl

/-- Equivalence unfolding `IsNormalizedBinInit` in terms of `binToCarEquiv x₀`. -/
theorem isNormalizedBinInit_iff_car {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₀ : BinConfig} :
    IsNormalizedBinInit w hN x₀ ↔
      (∀ k : ℤ, 0 ≤ k → (binToCarEquiv x₀).pos k = 0) ∧
        (binToCarEquiv x₀).pos (-1) = w.loc ⟨0, hN⟩ ∧
        ∀ k : ℤ, k ≤ -1 →
          (binToCarEquiv x₀).pos (k + 1) ≤ w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ →
          w.loc ⟨0, hN⟩ ≤ (binToCarEquiv x₀).pos k - (binToCarEquiv x₀).pos (k + 1) := by
  rw [isNormalizedBinInit_def]; simp only [binToCarEquiv_pos_apply]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ by
    rw [x₀.tailSum_eq_add_succ k, add_sub_cancel_right]

section NormalizedProps
variable {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₀ : BinConfig}

theorem IsNormalizedBinInit.pos_eq_zero_of_nonneg (hx₀ : IsNormalizedBinInit w hN x₀)
    {k : ℤ} (hk : 0 ≤ k) : (binToCarEquiv x₀).pos k = 0 := by
  rw [binToCarEquiv_pos_apply, hx₀.1 k hk]

theorem IsNormalizedBinInit.front_eq_neg_one (hx₀ : IsNormalizedBinInit w hN x₀) :
    x₀.front = -1 := by
  have hlt := (x₀.tailSum_eq_zero_iff_front_lt 0).mp (hx₀.1 0 le_rfl)
  have hge := (x₀.tailSum_pos_iff_le_front (-1)).mp (by rw [hx₀.2.1]; exact w.loc_pos ⟨0, hN⟩)
  omega

theorem IsNormalizedBinInit.carDepartTime_zero (hx₀ : IsNormalizedBinInit w hN x₀) :
    carDepartTime w hN (binToCarEquiv x₀) 0 = 0 := by
  rw [carDepartTime_eq_zero_iff, binToCarEquiv_pos_apply, zero_sub, hx₀.2.1]

theorem IsNormalizedBinInit.carDepartTime_succ_sub_eq_trajInv (hx₀ : IsNormalizedBinInit w hN x₀)
    (k : ℕ) :
    carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
        carDepartTime w hN (binToCarEquiv x₀) k =
      trajInv (shiftedCarTraj w hN (binToCarEquiv x₀) k) (w.loc ⟨0, hN⟩) := by
  let y₀ := binToCarEquiv x₀
  have hk0 : y₀.pos k = 0 := hx₀.pos_eq_zero_of_nonneg (Int.natCast_nonneg k)
  rw [carDepartTime_eq_carPassTime w hN y₀ ((k : ℤ) + 1), add_sub_cancel_right,
    ← shiftedCarPassTime_of_le w hN y₀ k (by rw [hk0]; exact (w.loc_pos ⟨0, hN⟩).le),
    shiftedCarPassTime_eq_trajInv w hN y₀ hk0]

theorem IsNormalizedBinInit.strictMono_carDepartTime_nat (hx₀ : IsNormalizedBinInit w hN x₀) :
    StrictMono (fun k : ℕ ↦ carDepartTime w hN (binToCarEquiv x₀) k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hpos : 0 < carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
        carDepartTime w hN (binToCarEquiv x₀) k := by
      rw [hx₀.carDepartTime_succ_sub_eq_trajInv k]
      exact trajInv_pos
        (isCarTrajectory_shiftedCarTraj w hN _ (hx₀.pos_eq_zero_of_nonneg (Int.natCast_nonneg k)))
        (w.loc_pos ⟨0, hN⟩)
    push_cast; linarith

theorem IsNormalizedBinInit.tendsto_carDepartTime_atTop (hx₀ : IsNormalizedBinInit w hN x₀) :
    Tendsto (fun k : ℕ ↦ carDepartTime w hN (binToCarEquiv x₀) k) atTop atTop := by
  let δ := w.loc ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have hδ : 0 < δ := div_pos (w.loc_pos ⟨0, hN⟩) (w.cum_pos _)
  have hstep : ∀ k : ℕ, δ ≤ carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k := fun k ↦ by
    let y₀ := binToCarEquiv x₀
    let Δ := carDepartTime w hN y₀ ((k : ℤ) + 1) - carDepartTime w hN y₀ k
    have hk0 := hx₀.pos_eq_zero_of_nonneg (Int.natCast_nonneg k)
    have hΔ_nn : 0 ≤ Δ := by
      have := hx₀.strictMono_carDepartTime_nat (Nat.lt_succ_self k); push_cast at this; linarith
    have hval : shiftedCarTraj w hN y₀ k Δ = w.loc ⟨0, hN⟩ := by
      rw [show Δ = trajInv (shiftedCarTraj w hN y₀ k) (w.loc ⟨0, hN⟩) from
        hx₀.carDepartTime_succ_sub_eq_trajInv k]
      exact apply_trajInv (isCarTrajectory_shiftedCarTraj w hN y₀ hk0) (w.loc_pos ⟨0, hN⟩).le
    have hlip : shiftedCarTraj w hN y₀ k Δ - shiftedCarTraj w hN y₀ k 0 ≤
        w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ * (Δ - 0) := by
      rw [shiftedCarTraj_of_nonneg w hN y₀ k hΔ_nn, shiftedCarTraj_zero,
        ← carTraj_carDepartTime w hN y₀ k]
      exact (carTraj_sub_le w hN y₀ k (le_add_of_nonneg_left hΔ_nn)).trans_eq (by ring)
    rw [hval, shiftedCarTraj_zero, hk0, sub_zero, sub_zero] at hlip
    exact (div_le_iff₀ (w.cum_pos _)).mpr (by linarith)
  refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  induction k with
  | zero => simp [hx₀.carDepartTime_zero]
  | succ k ih => have := hstep k; push_cast; linarith

/-- Every positive time $t > 0$ lies in a unique interval $(T_k, T_{k+1}]$ ($k \in \mathbb{N}$). -/
theorem IsNormalizedBinInit.exists_mem_Ioc_carDepartTime (hx₀ : IsNormalizedBinInit w hN x₀)
    {t : ℝ} (ht : 0 < t) : ∃ k : ℕ, t ∈ Ioc (carDepartTime w hN (binToCarEquiv x₀) k)
      (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1)) := by
  let T : ℕ → ℝ := fun k ↦ carDepartTime w hN (binToCarEquiv x₀) k
  have hne : {k : ℕ | t ≤ T k}.Nonempty :=
    (tendsto_atTop.mp hx₀.tendsto_carDepartTime_atTop t).exists
  let m := Nat.find hne; have hm_ge : t ≤ T m := Nat.find_spec hne
  have hm_pos : 0 < m := by
    by_contra! hm0; rw [show m = 0 by omega] at hm_ge
    change t ≤ carDepartTime w hN (binToCarEquiv x₀) 0 at hm_ge
    rw [hx₀.carDepartTime_zero] at hm_ge; linarith
  refine ⟨m - 1, by by_contra! hle; exact (Nat.find_min hne (by omega : m - 1 < m)) hle, ?_⟩
  rwa [show ((m - 1 : ℕ) : ℤ) + 1 = ((m : ℕ) : ℤ) by omega]
end NormalizedProps

private lemma binDyn_carDepartTime_succ_val {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x₀ : BinConfig) {j : ℤ} (hj0 : (binToCarEquiv x₀).pos j = 0)
    (hj1 : (binToCarEquiv x₀).pos (j + 1) = 0) :
    let Tj1 := carDepartTime w hN (binToCarEquiv x₀) (j + 1)
    (binDyn w hN Tj1 (carDepartTime_nonneg w hN (binToCarEquiv x₀) (j + 1)) x₀).val j =
      w.loc ⟨0, hN⟩ := by
  intro Tj1; let y₀ := binToCarEquiv x₀; have hTj1_nn := carDepartTime_nonneg w hN y₀ (j + 1)
  have hcar_j : carTraj w hN y₀ j Tj1 = w.loc ⟨0, hN⟩ := by
    rw [show Tj1 = carPassTime w hN y₀ j (w.loc ⟨0, hN⟩) from
      (carDepartTime_eq_carPassTime w hN y₀ (j + 1)).trans (by rw [add_sub_cancel_right])]
    exact carTraj_carPassTime w hN y₀ j (by rw [hj0]; exact (w.loc_pos ⟨0, hN⟩).le)
  have ht1 : tailSum (binDyn w hN Tj1 hTj1_nn x₀).val j = w.loc ⟨0, hN⟩ := by
    rw [← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv,
      ← carTraj_of_nonneg w hN _ j hTj1_nn, hcar_j]
  have ht2 : tailSum (binDyn w hN Tj1 hTj1_nn x₀).val (j + 1) = 0 := by
    rw [← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv,
      ← carTraj_of_nonneg w hN _ (j + 1) hTj1_nn, carTraj_carDepartTime, hj1]
  linarith [BinConfig.tailSum_eq_add_succ (binDyn w hN Tj1 hTj1_nn x₀) j]

private lemma sum_Icc_eq_sub_tailSum (x : BinConfig) (a : ℤ) :
    ∀ n : ℕ, (∑ j ∈ Finset.Icc a (a + n), x.val j) + tailSum x.val (a + n + 1) = tailSum x.val a
  | 0 => by rw [Int.ofNat_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
            linarith [x.tailSum_eq_add_succ a]
  | n + 1 => by
    have hs : Finset.Icc a (a + ↑(n + 1)) = insert (a + ↑(n + 1)) (Finset.Icc a (a + ↑n)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hr := x.tailSum_eq_add_succ (a + ↑n + 1)
    rw [show (a + ↑(n + 1) : ℤ) = a + ↑n + 1 by push_cast; ring]
    linarith [sum_Icc_eq_sub_tailSum x a n]

/-- Existence of a bin-index shift $K \in \mathbb{Z}$ and stopping time $T_{K+1}$ after which
the shifted configuration satisfies `IsNormalizedBinInit w hN` (`main.tex:994-998`). -/
theorem exists_shift_isNormalizedBinInit {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) :
    ∃ K : ℤ, IsNormalizedBinInit w hN (shiftBin (-(K + 1))
      (binDyn w hN (carDepartTime w hN (binToCarEquiv x₀) (K + 1))
        (carDepartTime_nonneg w hN (binToCarEquiv x₀) (K + 1)) x₀)) := by
  let y₀ := binToCarEquiv x₀; let M := projCount w hN; let k₀ : ℤ := x₀.front + 1
  let K : ℤ := k₀ + (M : ℤ); let T := carDepartTime w hN y₀ (K + 1)
  have hT_nn := carDepartTime_nonneg w hN y₀ (K + 1); let xT := binDyn w hN T hT_nn x₀
  have hpos0 : ∀ m : ℤ, k₀ ≤ m → y₀.pos m = 0 := fun m hm ↦ by
    rw [binToCarEquiv_pos_apply]; exact x₀.tailSum_eq_zero_of_front_lt (by omega)
  have hval_ge : ∀ j : ℤ, k₀ ≤ j → j ≤ K → w.loc ⟨0, hN⟩ ≤ xT.val j := fun j hj₀ hjK ↦
    (binDyn_carDepartTime_succ_val w hN x₀ (hpos0 j hj₀) (hpos0 (j + 1) (by omega))).symm.trans_le
      (binDyn_val_mono w hN (carDepartTime_nonneg _ _ _ _) hT_nn
        (carDepartTime_mono w hN y₀ (by omega : j + 1 ≤ K + 1)) x₀ j)
  have htail_gt : w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ < tailSum xT.val k₀ := by
    have hsum_le : ∑ j ∈ Finset.Icc k₀ (k₀ + (M : ℤ)), xT.val j ≤ tailSum xT.val k₀ := by
      linarith [sum_Icc_eq_sub_tailSum xT k₀ M, xT.tailSum_nonneg (k₀ + M + 1)]
    have hsum_ge : ((M : ℝ) + 1) * w.loc ⟨0, hN⟩ ≤
        ∑ j ∈ Finset.Icc k₀ (k₀ + (M : ℤ)), xT.val j := by
      refine le_trans ?_ (Finset.sum_le_sum fun j hj ↦
        hval_ge j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      rw [Finset.sum_const, Int.card_Icc, show k₀ + (M : ℤ) + 1 - k₀ = ((M + 1 : ℕ) : ℤ) by omega,
        Int.toNat_natCast, nsmul_eq_mul]; push_cast; exact le_rfl
    linarith [loc_last_le_projCount_mul w hN, w.loc_pos ⟨0, hN⟩]
  refine ⟨K, fun k hk ↦ ?_, ?_, fun k hk hle ↦ ?_⟩
  · rw [tailSum_shiftBin, sub_neg_eq_add, ← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv,
      ← carTraj_of_nonneg w hN _ _ hT_nn]
    have hK1 : carTraj w hN y₀ (K + 1) T = 0 := by
      rw [carTraj_carDepartTime]; exact hpos0 _ (by omega)
    exact le_antisymm (hK1 ▸ carTraj_antitone_car w hN y₀ T (by omega)) (carTraj_nonneg _ _ _ _ _)
  · have hT_pass : carDepartTime w hN y₀ (K + 1) = carPassTime w hN y₀ K (w.loc ⟨0, hN⟩) :=
      (carDepartTime_eq_carPassTime w hN y₀ (K + 1)).trans (by rw [add_sub_cancel_right])
    rw [tailSum_shiftBin, sub_neg_eq_add, show (-1 : ℤ) + (K + 1) = K by ring,
      ← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv, ← carTraj_of_nonneg w hN _ K hT_nn,
        hT_pass]
    exact carTraj_carPassTime w hN y₀ K (by rw [hpos0 K (by omega)]; exact (w.loc_pos ⟨0, hN⟩).le)
  · rw [tailSum_shiftBin, sub_neg_eq_add] at hle; rw [shiftBin_val_apply, sub_neg_eq_add]
    have hm_ge : k₀ ≤ k + (K + 1) := by
      by_contra! hlt; linarith [xT.tailSum_antitone (by omega : k + 1 + (K + 1) ≤ k₀)]
    exact hval_ge (k + (K + 1)) hm_ge (by omega)

private lemma max_add_sub_max_mono {c T u₁ u₂ : ℝ} (hT : 0 ≤ T) (hu : u₁ ≤ u₂) :
    max (u₁ + T - c) 0 - max (u₁ - c) 0 ≤ max (u₂ + T - c) 0 - max (u₂ - c) 0 := by
  rcases le_total (u₁ + T) c with _ | _ <;> rcases le_total u₁ c with _ | _ <;>
    rcases le_total (u₂ + T) c with _ | _ <;> rcases le_total u₂ c with _ | _ <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- The canonical stationary slice `canonicalStationaryBinEvol w hN 0` satisfies
`IsNormalizedBinInit w hN` (`main.tex:1001`). -/
theorem isNormalizedBinInit_canonicalStationaryBinEvol_zero {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) : IsNormalizedBinInit w hN (canonicalStationaryBinEvol w hN 0) := by
  let x₀ := canonicalStationaryBinEvol w hN 0; let T := stationaryPeriod w hN
  have hT := stationaryPeriod_pos w hN
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk _ ↦ ?_⟩
  · rw [tailSum_canonicalStationaryBinEvol, zero_sub, stationaryTraj_of_nonpos w hN]
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hT.le]
  · rw [tailSum_canonicalStationaryBinEvol, show (0 : ℝ) - (-1 : ℤ) * T = T by push_cast; ring]
    dsimp [T]; rw [stationaryPeriod_def, stationaryTraj_stationaryInv w hN (w.loc_pos ⟨0, hN⟩).le]
  · rw [eq_sub_of_add_eq (x₀.tailSum_eq_add_succ k).symm, tailSum_canonicalStationaryBinEvol,
      tailSum_canonicalStationaryBinEvol]
    obtain ⟨m, _⟩ := Int.le.dest (show k + 1 ≤ 0 by omega)
    have hmk : (0 : ℝ) - (k : ℝ) * T = (m : ℝ) * T + T := by
      have : (k : ℤ) = -((m : ℤ) + 1) := by omega
      rw [this]; push_cast; ring
    have hmk1 : (0 : ℝ) - ((k + 1 : ℤ) : ℝ) * T = (m : ℝ) * T := by
      have : (k + 1 : ℤ) = -(m : ℤ) := by omega
      rw [this]; push_cast; ring
    have hmT : 0 ≤ (m : ℝ) * T := mul_nonneg (Nat.cast_nonneg m) hT.le
    rw [hmk, hmk1, stationaryTraj_eq_rampStep w hN (add_nonneg hmT hT.le),
      stationaryTraj_eq_rampStep w hN hmT, rampStep_def, rampStep_def, ← Finset.sum_sub_distrib]
    have hbase : w.loc ⟨0, hN⟩ = ∑ j : Fin N, w.rate j * (max (T - stationaryInv w hN (w.loc j) + T)
        0 - max (0 - stationaryInv w hN (w.loc j) + T) 0) := by
      trans stationaryTraj w hN T - stationaryTraj w hN 0
      · dsimp [T]; rw [stationaryPeriod_def, stationaryTraj_stationaryInv w hN (w.loc_pos _).le,
          stationaryTraj_zero, sub_zero]
      · rw [stationaryTraj_eq_rampStep w hN hT.le, stationaryTraj_eq_rampStep w hN le_rfl,
          rampStep_def, rampStep_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [T]; rw [← stationaryPeriod_def w hN]; ring
    rw [show stationaryInv w hN (w.loc ⟨0, hN⟩) = T from (stationaryPeriod_def w hN).symm, hbase]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (w.rate_pos j).le
    dsimp [T]; simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      max_add_sub_max_mono (c := stationaryInv w hN (w.loc j) - stationaryPeriod w hN) hT.le hmT

/-! ### 3. Front position on $(T_k, T_{k+1}]$, bin projection, and first-$a_N$ support -/

/-- Front-relative bin projection $\mathrm{proj}(x) \in \mathbb{R}^{M+1}$ (`main.tex:1003`). -/
noncomputable def binProj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    Fin (projCount w hN + 1) → ℝ := fun ℓ ↦ x.val (x.front - (ℓ.val : ℤ))

theorem binProj_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    binProj w hN x = fun ℓ ↦ x.val (x.front - (ℓ.val : ℤ)) := by rfl

@[simp, grind =]
theorem binProj_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig)
    (ℓ : Fin (projCount w hN + 1)) : binProj w hN x ℓ = x.val (x.front - (ℓ.val : ℤ)) := by rfl

theorem binProj_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig)
    (ℓ : Fin (projCount w hN + 1)) : 0 < binProj w hN x ℓ := by
  rw [binProj_apply, x.pos_iff_le_front]; omega

@[simp, grind =]
theorem binProj_shiftBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : ℤ) (x : BinConfig) :
    binProj w hN (shiftBin s x) = binProj w hN x := by
  ext ℓ; simp only [binProj_apply, shiftBin_val_apply, shiftBin_front]; ring_nf

/-- During $I_k = (T_k, T_{k+1}]$, the front bin of $\Phi(t, x_0)$ is $k$ (`main.tex:1005`). -/
theorem front_binDyn_Ioc_carDepartTime {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (carDepartTime w hN (binToCarEquiv x₀) k)
      (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1))) :
    have ht_nn : 0 ≤ t := (carDepartTime_nonneg w hN (binToCarEquiv x₀) k).trans ht.1.le
    (binDyn w hN t ht_nn x₀).front = (k : ℤ) := by
  intro ht_nn; let y₀ := binToCarEquiv x₀; rw [← binToCarEquiv_front, ← carDyn_binToCarEquiv]
  refine le_antisymm ?_ ?_
  · have h0 : (carDyn w hN t ht_nn y₀).pos ((k : ℤ) + 1) = 0 := by
      rw [← carTraj_of_nonneg w hN y₀ ((k : ℤ) + 1) ht_nn,
        carTraj_eq_pos_of_le_carDepartTime w hN y₀ ((k : ℤ) + 1) ht.2]
      exact hx₀.pos_eq_zero_of_nonneg (by omega)
    have hlt := (CarConfig.pos_eq_zero_iff_front_lt _ _).mp h0; dsimp only [y₀] at hlt; omega
  · rw [← CarConfig.pos_pos_iff_le_front, ← carTraj_of_nonneg w hN y₀ k ht_nn,
      ← hx₀.pos_eq_zero_of_nonneg (Int.natCast_nonneg k), ← carTraj_carDepartTime w hN y₀ k]
    exact strictMonoOn_carTraj_Ici w hN y₀ k le_rfl ht.1.le ht.1

/-- On $(0, T]$, the front of `canonicalStationaryBinEvol w hN t` is at bin $0$. -/
theorem front_canonicalStationaryBinEvol_Ioc {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Ioc 0 (stationaryPeriod w hN)) :
    (canonicalStationaryBinEvol w hN t).front = 0 := by
  rw [← binToCarEquiv_front, binToCarEquiv_canonicalStationaryBinEvol,
    canonicalStationaryCarEvol_front]
  have hT := stationaryPeriod_pos w hN
  have hceil : Int.ceil (t / stationaryPeriod w hN) = 1 :=
    Int.ceil_eq_iff.mpr ⟨by simp [(div_pos ht.1 hT)], by simp [(div_le_one hT).mpr ht.2]⟩
  omega

private lemma binDyn_val_ge_loc_zero_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {t : ℝ} (ht : 0 ≤ t)
    {j : ℤ} (hj_le : j ≤ (binDyn w hN t ht x₀).front - 1)
    (hle : tailSum (binDyn w hN t ht x₀).val (j + 1) ≤
      w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) :
    w.loc ⟨0, hN⟩ ≤ (binDyn w hN t ht x₀).val j := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [binDyn_zero, hx₀.front_eq_neg_one] at hj_le; rw [binDyn_zero] at hle ⊢
    exact hx₀.2.2 j (by omega) hle
  · obtain ⟨k, hmem⟩ := hx₀.exists_mem_Ioc_carDepartTime ht_pos
    rw [front_binDyn_Ioc_carDepartTime w hN hx₀ k hmem] at hj_le
    by_cases hj0 : 0 ≤ j
    · have hx := binDyn_carDepartTime_succ_val w hN x₀ (hx₀.pos_eq_zero_of_nonneg hj0)
        (hx₀.pos_eq_zero_of_nonneg (by omega))
      exact hx.symm.trans_le (binDyn_val_mono w hN (carDepartTime_nonneg _ _ _ _) ht
        ((carDepartTime_mono w hN _ (by omega : j + 1 ≤ (k : ℤ))).trans hmem.1.le) x₀ j)
    · exact (hx₀.2.2 j (by omega) ((tailSum_le_tailSum_binDyn w hN t ht x₀ (j +
      1)).trans hle)).trans
        (by simpa only [binDyn_zero] using binDyn_val_mono w hN le_rfl ht ht x₀ j)

/-- First-$a_N$-liquid support in the front $M + 1$ bins $\{f - M, \ldots, f\}$
(`main.tex:1003`). -/
theorem firstLiquid_subset_proj_bins {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {t : ℝ} (ht : 0 ≤ t) :
    let xt := binDyn w hN t ht x₀; let M := projCount w hN
    w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ≤ tailSum xt.val (xt.front - (M : ℤ)) ∧
      (∀ j : ℤ, j < xt.front - (M : ℤ) → firstLiquidInBin w hN xt j = 0) ∧
      ∀ ℓ : Fin (M + 1), 0 < binProj w hN xt ℓ := by
  intro xt M; let aN := w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have htail : aN ≤ tailSum xt.val (xt.front - (M : ℤ)) := by
    by_cases h1 : aN ≤ tailSum xt.val (xt.front - (M : ℤ) + 1)
    · exact h1.trans (xt.tailSum_antitone (by omega))
    · push Not at h1
      have hsum_ge : (M : ℝ) * w.loc ⟨0, hN⟩ ≤
          ∑ j ∈ Finset.Icc (xt.front - (M : ℤ)) (xt.front - 1), xt.val j := by
        refine le_trans ?_ (Finset.sum_le_sum fun j hj ↦
          binDyn_val_ge_loc_zero_of_lt w hN hx₀ ht (Finset.mem_Icc.mp hj).2
            ((xt.tailSum_antitone (by have := (Finset.mem_Icc.mp hj).1; omega)).trans h1.le))
        rw [Finset.sum_const, Int.card_Icc, show xt.front - 1 + 1 - (xt.front - (M : ℤ)) =
          (M : ℤ) by omega, Int.toNat_natCast, nsmul_eq_mul]
      have hs : Finset.Icc (xt.front - (M : ℤ)) xt.front =
          insert xt.front (Finset.Icc (xt.front - (M : ℤ)) (xt.front - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htail_eq : tailSum xt.val (xt.front - (M : ℤ)) =
          xt.val xt.front + ∑ j ∈ Finset.Icc (xt.front - (M : ℤ)) (xt.front - 1), xt.val j := by
        rw [xt.tailSum_eq_sum_Icc (xt.front - (M : ℤ)), hs,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      linarith [loc_last_le_projCount_mul w hN, xt.front_pos]
  refine ⟨htail, fun j hj ↦ ?_, fun ℓ ↦ binProj_pos w hN xt ℓ⟩
  rw [firstLiquidInBin_def]; exact max_eq_left (le_trans (min_le_right _ _)
    (sub_nonpos.mpr (htail.trans (xt.tailSum_antitone (by omega)))))

/-- First-$a_N$-liquid support property for `canonicalStationaryBinEvol w hN t` ($t \ge 0$). -/
theorem firstLiquid_subset_proj_bins_stationary {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {t : ℝ} (ht : 0 ≤ t) :
    let xinf := canonicalStationaryBinEvol w hN t; let M := projCount w hN
    w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ≤ tailSum xinf.val (xinf.front - (M : ℤ)) ∧
      (∀ j : ℤ, j < xinf.front - (M : ℤ) → firstLiquidInBin w hN xinf j = 0) ∧
      ∀ ℓ : Fin (M + 1), 0 < binProj w hN xinf ℓ := by
  have heq : canonicalStationaryBinEvol w hN t =
      binDyn w hN t ht (canonicalStationaryBinEvol w hN 0) := by
    rw [binDyn_canonicalStationaryBinEvol, zero_add]
  simpa only [heq] using
    firstLiquid_subset_proj_bins w hN (isNormalizedBinInit_canonicalStationaryBinEvol_zero w hN) ht

/-! ### 4. Statement A: Exponential convergence of front residence times -/

/-- Statement A (`\label{eq:exponentialcvperiods}`, `main.tex:1012`):
$|T_{k+1} - T_k - \widetilde{t}_\infty(a_1)| \le (\kappa / q_1)(1 - q_1/q_N)^k$. -/
theorem abs_carDepartTime_diff_sub_stationaryPeriod_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) (k : ℕ) :
    |(carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
        carDepartTime w hN (binToCarEquiv x₀) k) - stationaryPeriod w hN| ≤
      contractionConst w hN / w.rate ⟨0, hN⟩ *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ k := by
  let y₀ := binToCarEquiv x₀
  have heq : carDepartTime w hN y₀ ((k : ℤ) + 1) - carDepartTime w hN y₀ k =
      trajInv (shiftedCarTraj w hN y₀ ((0 : ℤ) + k)) (w.loc ⟨0, hN⟩) := by
    rw [zero_add]; exact hx₀.carDepartTime_succ_sub_eq_trajInv k
  rw [heq, stationaryPeriod_def, ← w.cum_mk_zero hN]
  exact trajInv_shiftedCarTraj_sub_stationaryInv_le w hN y₀
    (hx₀.pos_eq_zero_of_nonneg le_rfl) k (w.loc_pos ⟨0, hN⟩).le

/-! ### 5. Counterexample to literal Statement B at $k = 0$ -/

/-- Counterexample sequence with $x_k = 0$ ($k \ge 0$), $x_{-1} = 1$, $x_{-2} = 999$,
$x_k = 1$ ($k \le -3$). -/
def counterBinSeq (k : ℤ) : ℝ :=
  if 0 ≤ k then 0 else if k = -1 then 1 else if k = -2 then 999 else 1

@[simp]
theorem counterBinSeq_apply (k : ℤ) :
    counterBinSeq k = if 0 ≤ k then 0 else if k = -1 then 1 else if k = -2 then 999 else 1 := by
  rfl

private lemma counterBinSeq_pos_iff (k : ℤ) : 0 < counterBinSeq k ↔ k ≤ -1 := by
  rw [counterBinSeq_apply]; split_ifs <;> constructor <;> intro h <;>
    first | omega | (exfalso; linarith) | norm_num

private lemma isAdmissibleBinConfig_counterBinSeq : IsAdmissibleBinConfig counterBinSeq := by
  have hnn : ∀ k : ℤ, 0 ≤ counterBinSeq k := fun k ↦ by
    rw [counterBinSeq_apply]; split_ifs <;> norm_num
  rw [isAdmissibleBinConfig_iff]; refine ⟨hnn, fun hs ↦ ?_, -1, counterBinSeq_pos_iff⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (∑' k : ℤ, counterBinSeq k)
  have hle := hs.sum_le_tsum (Finset.Icc (-((n : ℤ) + 2)) (-3)) fun k _ ↦ hnn k
  have hc : ∀ k ∈ Finset.Icc (-((n : ℤ) + 2)) (-3), counterBinSeq k = 1 := fun k hk ↦ by
    have hk3 : k ≤ -3 := (Finset.mem_Icc.mp hk).2
    rw [counterBinSeq_apply, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have heq : (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) (-3), counterBinSeq k) = (n : ℝ) := by
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Int.card_Icc,
      show (-3 : ℤ) + 1 - -((n : ℤ) + 2) = (n : ℤ) by omega, Int.toNat_natCast, nsmul_eq_mul,
      mul_one]
  linarith

/-- Counterexample admissible bin configuration (`y_{-1}(0) = 1`, `y_{-2}(0) = 1000`). -/
def counterBinConfig : BinConfig := ⟨counterBinSeq, isAdmissibleBinConfig_counterBinSeq⟩

@[simp]
theorem counterBinConfig_val_apply (k : ℤ) : counterBinConfig.val k = counterBinSeq k := by rfl

private lemma tailSum_counterBinConfig_zero {k : ℤ} (hk : 0 ≤ k) :
    tailSum counterBinConfig.val k = 0 :=
  counterBinConfig.tailSum_eq_zero_of_front_lt (by
    rw [counterBinConfig.front_eq_of_forall fun m ↦ counterBinSeq_pos_iff m]; omega)

private lemma tailSum_counterBinConfig_neg_one : tailSum counterBinConfig.val (-1) = 1 := by
  rw [counterBinConfig.tailSum_eq_add_succ (-1), show (-1 : ℤ) + 1 = 0 by ring,
    tailSum_counterBinConfig_zero le_rfl, add_zero, counterBinConfig_val_apply,
    counterBinSeq_apply]; norm_num

private lemma tailSum_counterBinConfig_neg_two : tailSum counterBinConfig.val (-2) = 1000 := by
  rw [counterBinConfig.tailSum_eq_add_succ (-2), show (-2 : ℤ) + 1 = -1 by ring,
    tailSum_counterBinConfig_neg_one, counterBinConfig_val_apply, counterBinSeq_apply]; norm_num

theorem isNormalizedBinInit_counterBinConfig :
    IsNormalizedBinInit (canonicalParam 2) Nat.zero_lt_two counterBinConfig := by
  refine ⟨fun k hk ↦ tailSum_counterBinConfig_zero hk, ?_, fun k hk _ ↦ ?_⟩
  · rw [tailSum_counterBinConfig_neg_one, canonicalParam_loc_apply]; norm_num
  · rw [canonicalParam_loc_apply, counterBinConfig_val_apply, counterBinSeq_apply]
    split_ifs <;> first | omega | norm_num

theorem projCount_canonicalParam_two : projCount (canonicalParam 2) Nat.zero_lt_two = 2 := by
  rw [projCount_def, canonicalParam_loc_apply, canonicalParam_loc_apply]; norm_num

private noncomputable def twoStatTraj (t : ℝ) : ℝ := if 0 ≤ t then t + max (t - 1 / 2) 0 else 0

private lemma isStationaryTrajectory_twoStatTraj :
    IsStationaryTrajectory (canonicalParam 2) Nat.zero_lt_two twoStatTraj := by
  have heq : EqOn twoStatTraj (fun t ↦ t + max (t - 1 / 2) 0) (Ici 0) := fun t ht ↦ by
    simp [twoStatTraj, mem_Ici.mp ht]
  have hcont : ContinuousOn twoStatTraj (Ici 0) :=
    ((continuous_id.add
      ((continuous_id.sub continuous_const).max continuous_const)).continuousOn).congr heq
  have hmono : StrictMonoOn twoStatTraj (Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    rw [heq ht₁, heq ht₂]; dsimp only
    linarith [max_le_max (show t₁ - 1 / 2 ≤ t₂ - 1 / 2 by linarith) (le_refl (0 : ℝ))]
  have hmaps : MapsTo twoStatTraj (Ici 0) (Ici 0) := fun t ht ↦ by
    rw [mem_Ici, heq ht]; dsimp only; linarith [mem_Ici.mp ht, le_max_right (t - 1 / 2) 0]
  have htend : Tendsto twoStatTraj atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ eventually_atTop.2 ⟨max B 0, fun t ht ↦ by
      rw [heq (mem_Ici.mpr ((le_max_right B 0).trans ht))]; dsimp only
      linarith [le_max_left B 0, le_max_right (t - 1 / 2) 0]⟩
  have hsurj : SurjOn twoStatTraj (Ici 0) (Ici 0) := by
    have h := intermediate_value_Ici (a := (0 : ℝ)) hcont htend
    rw [heq (mem_Ici.mpr le_rfl)] at h; norm_num at h; exact h
  have hcar : IsCarTrajectory twoStatTraj :=
    isCarTrajectory_iff_bijOn.mpr ⟨hcont, hmono, ⟨hmaps, hmono.injOn, hsurj⟩⟩
  have hinv1 : trajInv twoStatTraj ((canonicalParam 2).loc 0) = 3 / 4 := by
    rw [canonicalParam_loc_apply]; exact (trajInv_eq_iff hcar (by norm_num) (by norm_num)).mpr
      (by rw [heq (mem_Ici.mpr (by norm_num))]; norm_num)
  have hinv2 : trajInv twoStatTraj ((canonicalParam 2).loc 1) = 5 / 4 := by
    rw [canonicalParam_loc_apply]; exact (trajInv_eq_iff hcar (by norm_num) (by norm_num)).mpr
      (by rw [heq (mem_Ici.mpr (by norm_num))]; norm_num)
  rw [isStationaryTrajectory_iff_isCarTrajectory]; refine ⟨hcar, fun t ht ↦ ?_⟩
  rw [heq ht, rampStep_def, Fin.sum_univ_two, show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl,
    hinv1, hinv2]; simp only [canonicalParam_rate]
  rw [one_mul, one_mul, show t - 3 / 4 + 3 / 4 = t by ring, max_eq_left ht,
    show t - 5 / 4 + 3 / 4 = t - 1 / 2 by ring]

theorem stationaryTraj_canonicalParam_two (t : ℝ) :
    stationaryTraj (canonicalParam 2) Nat.zero_lt_two t =
      if 0 ≤ t then t + max (t - 1 / 2) 0 else 0 := by
  split_ifs with ht
  · rw [← eq_stationaryTraj_of_isStationaryTrajectory isStationaryTrajectory_twoStatTraj ht]
    simp [twoStatTraj, ht]
  · exact stationaryTraj_of_nonpos _ _ (le_of_not_ge ht)

theorem stationaryPeriod_canonicalParam_two :
    stationaryPeriod (canonicalParam 2) Nat.zero_lt_two = 3 / 4 := by
  rw [stationaryPeriod_def, stationaryInv_def, show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl,
    canonicalParam_loc_apply]
  exact (trajInv_eq_iff (isCarTrajectory_stationaryTraj _ _) (by norm_num) (by norm_num)).mpr
    (by rw [stationaryTraj_canonicalParam_two]; norm_num)

theorem contractionConst_canonicalParam_two :
    contractionConst (canonicalParam 2) Nat.zero_lt_two = 8 := by
  let w := canonicalParam 2; have hN : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hup_eq : ∀ t : ℝ, 0 ≤ t → upperTrajSeq w hN 0 t = 2 * t := fun t _ ↦ by
    rw [upperTrajSeq_zero, upperTraj0_def, show upperSpeed0 w hN =
      fun _ ↦ (2 : ℝ) from funext fun _ ↦
        by rw [upperSpeed0_def, canonicalParam_cum_apply]; norm_num,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hcar_up := (isRecurrenceR_upperTrajSeq w hN).isCarTrajectory 0
  have hup0 : trajInv (upperTrajSeq w hN 0) (w.loc 0) = 1 / 2 :=
    (trajInv_eq_iff hcar_up (by rw [canonicalParam_loc_apply]; norm_num) (by norm_num)).mpr
      (by rw [hup_eq _ (by norm_num), canonicalParam_loc_apply]; norm_num)
  have hup1 : trajInv (upperTrajSeq w hN 0) (w.loc 1) = 1 :=
    (trajInv_eq_iff hcar_up (by rw [canonicalParam_loc_apply]; norm_num) (by norm_num)).mpr
      (by rw [hup_eq _ (by norm_num), canonicalParam_loc_apply]; norm_num)
  have hy_lo := isRecurrenceR_lowerTrajSeq w hN
  have hlo_int : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → trajInv (lowerTrajSeq w hN 0) x = x := fun x hx0 hx2 ↦ by
    have heq := hy_lo.trajInv_sub_eq_integral 0 le_rfl hx0
    rw [trajInv_zero (lowerTrajSeq w hN 0), sub_zero] at heq
    have hc : EqOn (fun _ : ℝ ↦ (1 : ℝ)) (fun s ↦ (rightDeriv (lowerTrajSeq w hN 0)
        (trajInv (lowerTrajSeq w hN 0) s))⁻¹) (Ioo 0 x) := fun s hs ↦ by
      have hd := rightDeriv_lowerTrajSeq_zero_trajInv w hN hs.1.le
      have hf : (Finset.univ.filter fun i : Fin 2 ↦ 0 < i.val ∧ w.loc i ≤ s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _ ⟨hj0, hle⟩; fin_cases j
        · simp at hj0
        · rw [canonicalParam_loc_apply] at hle; norm_num at hle; linarith [hs.2.trans_le hx2]
      rw [hf, Finset.sum_empty, add_zero, canonicalParam_rate] at hd
      change (1 : ℝ) = (rightDeriv (lowerTrajSeq w hN 0) (trajInv (lowerTrajSeq w hN 0) s))⁻¹
      rw [hd]; norm_num
    rw [heq, ← intervalIntegral.integral_congr_Ioo_of_le hx0 hc,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hlo0 : trajInv (lowerTrajSeq w hN 0) (w.loc 0) = 1 :=
    (hlo_int _ (by rw [canonicalParam_loc_apply]; norm_num)
      (by rw [canonicalParam_loc_apply]; norm_num)).trans
        (by rw [canonicalParam_loc_apply]; norm_num)
  have hlo1 : trajInv (lowerTrajSeq w hN 0) (w.loc 1) = 2 :=
    (hlo_int _ (by rw [canonicalParam_loc_apply]; norm_num)
      (by rw [canonicalParam_loc_apply]; norm_num)).trans
        (by rw [canonicalParam_loc_apply]; norm_num)
  let d : Fin 2 → ℝ := (fun j ↦ trajInv (lowerTrajSeq w hN 0) (w.loc j)) -
    (fun j ↦ trajInv (upperTrajSeq w hN 0) (w.loc j))
  have hd0 : d 0 = 1 / 2 := by dsimp [d]; rw [hlo0, hup0]; norm_num
  have hd1 : d 1 = 1 := by dsimp [d]; rw [hlo1, hup1]; norm_num
  have hnorm : ‖d‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> rw [Real.norm_eq_abs] <;> dsimp <;>
        first | (rw [hd0]; norm_num) | (rw [hd1]; norm_num))
    (by have h := norm_le_pi_norm d 1; rwa [hd1, Real.norm_eq_abs, abs_one] at h)
  rw [contractionConst_def, show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl,
    show (⟨0, hN⟩ : Fin 2) = 0 from rfl]
  change max 1 (max (w.cum 1 * trajInv (lowerTrajSeq w hN 0) (w.loc 1))
    (if (2 : ℕ) = 1 then 0 else 2 * w.cum 1 ^ 2 / (w.cum 1 - w.cum 0) * ‖d‖)) = 8
  rw [hlo1, hnorm, canonicalParam_cum_apply, canonicalParam_cum_apply]; norm_num

/-- **Counterexample to literal Statement B at $k = 0$ (`main.tex:1016`)**:
$\mathrm{LHS} = 1995/2 > 80 = \mathrm{RHS}$. -/
theorem literalStatementB_counterexample_at_zero :
    let w := canonicalParam 2; let hN := Nat.zero_lt_two; let x₀ := counterBinConfig
    let ℓ : Fin (projCount w hN + 1) := ⟨2, by rw [projCount_canonicalParam_two]; omega⟩
    let t : ℝ := 1 / 4; let T₀ := carDepartTime w hN (binToCarEquiv x₀) 0
    let T₁ := carDepartTime w hN (binToCarEquiv x₀) 1
    IsNormalizedBinInit w hN x₀ ∧ t ∈ Ioc 0 (min (T₁ - T₀) (stationaryPeriod w hN)) ∧
      (∀ ht : 0 ≤ t + T₀, |binProj w hN (binDyn w hN (t + T₀) ht x₀) ℓ -
          binProj w hN (canonicalStationaryBinEvol w hN t) ℓ| = 1995 / 2) ∧
      2 * contractionConst w hN * ((projCount w hN : ℝ) * w.cum ⟨1, by omega⟩ / w.rate ⟨0, hN⟩ +
        1) *
          (1 - w.cum ⟨0, hN⟩ / w.cum ⟨1, by omega⟩) ^ 0 = 80 ∧
      ∀ ht : 0 ≤ t + T₀, 2 * contractionConst w hN *
          ((projCount w hN : ℝ) * w.cum ⟨1, by omega⟩ / w.rate ⟨0, hN⟩ + 1) *
          (1 - w.cum ⟨0, hN⟩ / w.cum ⟨1, by omega⟩) ^ 0 <
        |binProj w hN (binDyn w hN (t + T₀) ht x₀) ℓ -
          binProj w hN (canonicalStationaryBinEvol w hN t) ℓ| := by
  intro w hN x₀ ℓ t T₀ T₁; have hx := isNormalizedBinInit_counterBinConfig
  have hc0 : binCursor w x₀ 0 = -1 := by
    rw [binCursor_eq_iff, show (-1 : ℤ) + 1 = 0 by ring, tailSum_counterBinConfig_zero le_rfl,
      tailSum_counterBinConfig_neg_one, canonicalParam_loc_apply]; norm_num
  have hc1 : binCursor w x₀ 1 = -2 := by
    rw [binCursor_eq_iff, show (-2 : ℤ) + 1 = -1 by ring, tailSum_counterBinConfig_neg_one,
      tailSum_counterBinConfig_neg_two, canonicalParam_loc_apply]; norm_num
  have hhit0 : cursorHitTimeBin w x₀ 0 = 1 := by
    have hf : ({j : Fin 2 | binCursor w x₀ 0 ≤ binCursor w x₀ j} : Finset (Fin 2)) = {0} := by
      ext j; fin_cases j <;> simp [hc0, hc1]
    rw [cursorHitTimeBin_def, hf, Finset.sum_singleton, hc0, show (-1 : ℤ) + 1 = 0 by ring,
      tailSum_counterBinConfig_zero le_rfl, canonicalParam_loc_apply, canonicalParam_rate]; norm_num
  have hhit1 : cursorHitTimeBin w x₀ 1 = 1 / 2 := by
    have hf : ({j : Fin 2 | binCursor w x₀ 1 ≤ binCursor w x₀ j} : Finset (Fin 2)) = Finset.univ :=
      by ext j; fin_cases j <;> simp [hc0, hc1]
    rw [cursorHitTimeBin_def, hf, Fin.sum_univ_two, hc1, show (-2 : ℤ) + 1 = -1 by ring,
      tailSum_counterBinConfig_neg_one, canonicalParam_loc_apply, canonicalParam_rate]; norm_num
  have hnj : nextJumpTimeBin1 w hN x₀ = 1 / 2 := by
    refine le_antisymm ((nextJumpTimeBin1_le_cursorHitTimeBin _ _ _ 1).trans_eq hhit1) ?_
    obtain ⟨i, hi⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 w hN x₀
    rw [← hi]; fin_cases i <;> dsimp
    · rw [hhit0]; norm_num
    · rw [hhit1]
  have htail_half : tailSum (binDyn w hN (1 / 2) (by norm_num) x₀).val 0 = 1 / 2 := by
    have hf : ({j : Fin 2 | (0 : ℤ) ≤ binCursor w x₀ j + 1} : Finset (Fin 2)) = {0} := by
      ext j; fin_cases j <;> simp [hc0, hc1]
    rw [binDyn_eq_binDyn0_of_le w hN (by norm_num) hnj.symm.le, tailSum_binDyn0,
      tailSum_counterBinConfig_zero le_rfl, hf, Finset.sum_singleton, canonicalParam_rate]; norm_num
  have hT1_gt : 1 / 2 < T₁ := by
    by_contra! hle
    have hge := (carDepartTime_le_iff w hN (binToCarEquiv x₀) 1 (by norm_num)).mp hle
    rw [sub_self, carTraj_of_nonneg w hN _ 0 (by norm_num), carDyn_binToCarEquiv,
      binToCarEquiv_pos_apply, htail_half, canonicalParam_loc_apply] at hge; norm_num at hge
  have hmem : t ∈ Ioc 0 (min (T₁ - T₀) (stationaryPeriod w hN)) := by
    dsimp [t]; rw [show T₀ = 0 from hx.carDepartTime_zero, sub_zero,
      stationaryPeriod_canonicalParam_two]
    exact ⟨by norm_num, le_min (by linarith) (by norm_num)⟩
  let xq := binDyn w hN (1 / 4) (by norm_num) x₀
  have hxq_val : ∀ k : ℤ, xq.val k = x₀.val k + (1 / 4) * (binUnit 0 k + binUnit (-1) k) :=
    fun k ↦ by
    dsimp [xq]; rw [binDyn_eq_binDyn0_of_le _ _ (by norm_num) (hnj ▸ by norm_num),
      binDyn0_val_apply, Fin.sum_univ_two, hc0, hc1]; dsimp [w, x₀]
    simp only [canonicalParam_rate]; ring
  have hfront_q : xq.front = 0 := xq.front_eq_of_forall fun k ↦ by
    rw [hxq_val k, counterBinConfig_val_apply, counterBinSeq_apply, binUnit_apply, binUnit_apply]
    split_ifs <;> constructor <;> intro h <;> first | omega | (exfalso; linarith) | norm_num
  have hidx : (0 : ℤ) - (ℓ.val : ℤ) = -2 := by dsimp [ℓ]
  have hproj_q : binProj w hN xq ℓ = 999 := by
    rw [binProj_apply, hfront_q, hidx, hxq_val (-2), counterBinConfig_val_apply,
      counterBinSeq_apply, binUnit_apply, binUnit_apply]; norm_num
  have hproj_s : binProj w hN (canonicalStationaryBinEvol w hN (1 / 4)) ℓ = 3 / 2 := by
    have hfs := front_canonicalStationaryBinEvol_Ioc w hN (t := 1 / 4)
      (by rw [stationaryPeriod_canonicalParam_two]; exact ⟨by norm_num, by norm_num⟩)
    rw [binProj_apply, hfs, hidx,
      eq_sub_of_add_eq ((canonicalStationaryBinEvol w hN (1 / 4)).tailSum_eq_add_succ (-2)).symm,
      show (-2 : ℤ) + 1 = -1 by ring, tailSum_canonicalStationaryBinEvol,
      tailSum_canonicalStationaryBinEvol, stationaryPeriod_canonicalParam_two,
      stationaryTraj_canonicalParam_two, stationaryTraj_canonicalParam_two]; norm_num
  have hrhs : 2 * contractionConst w hN *
      ((projCount w hN : ℝ) * w.cum ⟨1, by omega⟩ / w.rate ⟨0, hN⟩ + 1) *
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨1, by omega⟩) ^ 0 = 80 := by
    dsimp [w]; rw [contractionConst_canonicalParam_two, projCount_canonicalParam_two,
      canonicalParam_cum_apply, canonicalParam_rate]; norm_num
  have hlhs : ∀ ht : 0 ≤ t + T₀, |binProj w hN (binDyn w hN (t + T₀) ht x₀) ℓ -
      binProj w hN (canonicalStationaryBinEvol w hN t) ℓ| = 1995 / 2 := fun ht ↦ by
    have heq : binDyn w hN (t + T₀) ht x₀ = xq := by
      dsimp [xq]; congr 1; dsimp [t]; linarith [hx.carDepartTime_zero]
    rw [heq, hproj_q, hproj_s]; norm_num
  exact ⟨hx, hmem, hlhs, hrhs, fun ht ↦ by rw [hlhs ht, hrhs]; norm_num⟩

/-- Refutation of the universal literal Statement B (`main.tex:1016`). -/
theorem not_literalStatementB :
    ¬ ∀ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig), IsNormalizedBinInit w hN x₀ →
        ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) +
          1) -
            carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN)))
          (ℓ : Fin (projCount w hN + 1)),
          |binProj w hN (binDyn w hN (t + carDepartTime w hN (binToCarEquiv x₀) k)
              (by linarith [ht.1, carDepartTime_nonneg w hN (binToCarEquiv x₀) k]) x₀) ℓ -
            binProj w hN (canonicalStationaryBinEvol w hN t) ℓ| ≤
            2 * contractionConst w hN * ((projCount w hN : ℝ) *
                w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1) *
              (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ k := by
  intro hlit; obtain ⟨hx, hmem, _, _, hgt⟩ := literalStatementB_counterexample_at_zero
  have hle := hlit (canonicalParam 2) Nat.zero_lt_two counterBinConfig hx 0 (1 / 4) hmem
    ⟨2, by rw [projCount_canonicalParam_two]; omega⟩
  have hnn : 0 ≤ (1 / 4 : ℝ) + carDepartTime (canonicalParam 2) Nat.zero_lt_two
      (binToCarEquiv counterBinConfig) 0 := by
    linarith [hmem.1, carDepartTime_nonneg (canonicalParam 2) Nat.zero_lt_two
      (binToCarEquiv counterBinConfig) 0]
  linarith [hgt hnn]

/-! ### 6. Sharp repair of Statement B ($k \ge M$, $r^{k - M}$) and `firstLiquidInBin` bounds -/

private lemma abs_carDepartTime_sub_mul_period_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k j : ℕ} (hj : j ≤ k) :
    |(carDepartTime w hN (binToCarEquiv x₀) k -
        carDepartTime w hN (binToCarEquiv x₀) ((k - j : ℕ) : ℤ)) -
          (j : ℝ) * stationaryPeriod w hN| ≤
      (j : ℝ) * (contractionConst w hN / w.rate ⟨0, hN⟩) *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ (k - j) := by
  let y₀ := binToCarEquiv x₀; let T := stationaryPeriod w hN
  let r := 1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have htel : (carDepartTime w hN y₀ k - carDepartTime w hN y₀ ((k - j : ℕ) : ℤ)) - (j : ℝ) * T =
      ∑ m ∈ Finset.range j, ((carDepartTime w hN y₀ (((k - j + m : ℕ) : ℤ) + 1) -
        carDepartTime w hN y₀ ((k - j + m : ℕ) : ℤ)) - T) := by
    have h0 := Finset.sum_range_sub (fun m : ℕ ↦ carDepartTime w hN y₀ ((k - j + m : ℕ) : ℤ)) j
    simp only [Nat.add_zero, Nat.sub_add_cancel hj] at h0
    have hcongr : ∑ m ∈ Finset.range j, (carDepartTime w hN y₀ (((k - j + m : ℕ) : ℤ) + 1) -
        carDepartTime w hN y₀ ((k - j + m : ℕ) : ℤ)) = ∑ m ∈ Finset.range j,
        (carDepartTime w hN y₀ ((k - j + (m + 1) : ℕ) : ℤ) -
          carDepartTime w hN y₀ ((k - j + m : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun m _ ↦ by push_cast; ring_nf
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcongr, h0]
  have hsum : ∑ m ∈ Finset.range j, |(carDepartTime w hN y₀ (((k - j + m : ℕ) : ℤ) + 1) -
      carDepartTime w hN y₀ ((k - j + m : ℕ) : ℤ)) - T| ≤
      ∑ _m ∈ Finset.range j, contractionConst w hN / w.rate ⟨0, hN⟩ * r ^ (k - j) := by
    refine Finset.sum_le_sum fun m _ ↦ (abs_carDepartTime_diff_sub_stationaryPeriod_le w hN hx₀
      (k - j + m)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (w.contractionFactor_nonneg hN) (w.contractionFactor_lt_one hN).le (Nat.le_add_right _ _))
      (div_nonneg (contractionConst_pos w hN).le (w.rate_pos ⟨0, hN⟩).le))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [htel]; exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq (by dsimp [r]; ring))

private lemma abs_carTraj_sub_stationaryTraj_proj_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k j : ℕ} (hj : j ≤ k) {t : ℝ}
    (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN))) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    let q1 := w.rate ⟨0, hN⟩; let qN := w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    |carTraj w hN y₀ (k - (j : ℤ)) (t + Tk) -
        stationaryTraj w hN (t + (j : ℝ) * stationaryPeriod w hN)| ≤
      contractionConst w hN * ((j : ℝ) * qN / q1 + 1) * (1 - w.cum ⟨0, hN⟩ / qN) ^ (k - j) := by
  intro y₀ Tk q1 qN; let m : ℕ := k - j; let Tm := carDepartTime w hN y₀ m
  have hTm_le_Tk : Tm ≤ Tk := carDepartTime_mono w hN y₀ (by omega : (m : ℤ) ≤ (k : ℤ))
  have harg_nn : 0 ≤ t + (Tk - Tm) := by linarith [ht.1]
  have hstat_nn : 0 ≤ t + (j : ℝ) * stationaryPeriod w hN :=
    add_nonneg ht.1.le (mul_nonneg (Nat.cast_nonneg j) (stationaryPeriod_pos w hN).le)
  have hcar_eq : carTraj w hN y₀ (k - (j : ℤ)) (t + Tk) =
      shiftedCarTraj w hN y₀ m (t + (Tk - Tm)) := by
    rw [show (k : ℤ) - (j : ℤ) = (m : ℤ) by omega, shiftedCarTraj_of_nonneg w hN y₀ m harg_nn]
    congr 1; ring
  have h1 : |shiftedCarTraj w hN y₀ m (t + (Tk - Tm)) -
      shiftedCarTraj w hN y₀ m (t + (j : ℝ) * stationaryPeriod w hN)| ≤
      qN * ((j : ℝ) * (contractionConst w hN / q1) * (1 - w.cum ⟨0, hN⟩ / qN) ^ m) := by
    rw [shiftedCarTraj_of_nonneg w hN y₀ m harg_nn, shiftedCarTraj_of_nonneg w hN y₀ m hstat_nn]
    exact ((abs_carTraj_sub_le w hN y₀ m _ _).trans_eq (by congr 2; ring)).trans
      (mul_le_mul_of_nonneg_left (abs_carDepartTime_sub_mul_period_le w hN hx₀ hj) (w.cum_pos _).le)
  have h2 : |shiftedCarTraj w hN y₀ m (t + (j : ℝ) * stationaryPeriod w hN) -
      stationaryTraj w hN (t + (j : ℝ) * stationaryPeriod w hN)| ≤
      contractionConst w hN * (1 - w.cum ⟨0, hN⟩ / qN) ^ m := by
    simpa [zero_add] using abs_shiftedCarTraj_sub_stationaryTraj_le w hN y₀
      (hx₀.pos_eq_zero_of_nonneg le_rfl) m hstat_nn
  rw [hcar_eq]; refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  dsimp [m, q1, qN]; field_simp [(w.rate_pos ⟨0, hN⟩).ne']

private lemma abs_carTraj_pair_sub_stationary_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k : ℕ} (hk : projCount w hN ≤ k)
    {t : ℝ} (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN)))
    (ℓ : Fin (projCount w hN + 1)) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    let M := projCount w hN; let q1 := w.rate ⟨0, hN⟩
    let qN := w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    let B := contractionConst w hN * ((M : ℝ) * qN / q1 + 1) * (1 - w.cum ⟨0, hN⟩ / qN) ^ (k - M)
    |carTraj w hN y₀ ((k : ℤ) - (ℓ.val : ℤ)) (t + Tk) -
        stationaryTraj w hN (t + (ℓ.val : ℝ) * stationaryPeriod w hN)| ≤ B ∧
      |carTraj w hN y₀ ((k : ℤ) - (ℓ.val : ℤ) + 1) (t + Tk) -
          stationaryTraj w hN (t + ((ℓ.val : ℝ) - 1) * stationaryPeriod w hN)| ≤ B := by
  intro y₀ Tk M q1 qN B
  have hr_nn := w.contractionFactor_nonneg hN; have hr_lt := w.contractionFactor_lt_one hN
  have hℓ_le_M : ℓ.val ≤ M := Nat.lt_succ_iff.mp ℓ.isLt
  have hqN_nn := (w.cum_pos ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩).le
  have hq1_nn := (w.rate_pos ⟨0, hN⟩).le
  have hnn : 0 ≤ contractionConst w hN * ((M : ℝ) * qN / q1 + 1) :=
    mul_nonneg (contractionConst_pos w hN).le (add_nonneg (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hqN_nn) hq1_nn) zero_le_one)
  have hlift : ∀ j : ℕ, j ≤ M → contractionConst w hN * ((j : ℝ) * qN / q1 + 1) *
      (1 - w.cum ⟨0, hN⟩ / qN) ^ (k - j) ≤ B := fun j hj ↦ by
    dsimp only [B, q1, qN]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hqN_nn) hq1_nn) le_rfl)
      (contractionConst_pos w hN).le) (pow_le_pow_of_le_one hr_nn hr_lt.le (by omega))
      (pow_nonneg hr_nn _) hnn
  refine ⟨(abs_carTraj_sub_stationaryTraj_proj_le w hN hx₀ (hℓ_le_M.trans hk) ht).trans
      (hlift ℓ.val hℓ_le_M), ?_⟩
  rcases Nat.eq_zero_or_pos ℓ.val with h0 | hpos
  · have hleTk : t ≤ carDepartTime w hN y₀ ((k : ℤ) + 1) - Tk := ht.2.trans (min_le_left _ _)
    have hleT : t ≤ stationaryPeriod w hN := ht.2.trans (min_le_right _ _)
    rw [h0]; simp only [Nat.cast_zero, zero_sub, neg_one_mul, sub_zero]
    rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ ((k : ℤ) + 1) (by linarith),
      hx₀.pos_eq_zero_of_nonneg (by omega), stationaryTraj_of_nonpos w hN (by linarith),
      sub_self, abs_zero]; exact mul_nonneg hnn (pow_nonneg hr_nn _)
  · have h0 := abs_carTraj_sub_stationaryTraj_proj_le w hN hx₀ (j := ℓ.val - 1) (by omega) ht
    rw [show ((k : ℤ) - ((ℓ.val - 1 : ℕ) : ℤ)) = (k : ℤ) - (ℓ.val : ℤ) + 1 by omega,
      Nat.cast_sub hpos, Nat.cast_one] at h0
    have h1 := hlift (ℓ.val - 1) (by omega); dsimp only [q1, qN, B] at h0 h1 ⊢
    rw [Nat.cast_sub hpos, Nat.cast_one] at h1; exact h0.trans h1

/-- **Sharp repair of Statement B (`main.tex:1016, 1022-1051`)** for $k \ge M$ with $r^{k - M}$. -/
theorem abs_binProj_sub_stationary_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k : ℕ} (hk : projCount w hN ≤ k)
    {t : ℝ} (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN)))
    (ℓ : Fin (projCount w hN + 1)) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    |binProj w hN (binDyn w hN (t + Tk) (by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]) x₀) ℓ -
      binProj w hN (canonicalStationaryBinEvol w hN t) ℓ| ≤
      2 * contractionConst w hN * ((projCount w hN : ℝ) *
          w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1) *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^
          (k - projCount w hN) := by
  intro y₀ Tk; have htTk : 0 ≤ t + Tk := by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]
  have hleTk : t ≤ carDepartTime w hN y₀ ((k : ℤ) + 1) - Tk := ht.2.trans (min_le_left _ _)
  have hfx := front_binDyn_Ioc_carDepartTime w hN hx₀ k (t :=
    t + Tk) ⟨by linarith [ht.1], by linarith⟩
  have hfs := front_canonicalStationaryBinEvol_Ioc w hN ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hbin_x : binProj w hN (binDyn w hN (t + Tk) htTk x₀) ℓ =
      carTraj w hN y₀ ((k : ℤ) - (ℓ.val : ℤ)) (t + Tk) -
        carTraj w hN y₀ ((k : ℤ) - (ℓ.val : ℤ) + 1) (t + Tk) := by
    rw [binProj_apply, hfx,
      eq_sub_of_add_eq ((binDyn w hN (t + Tk) htTk x₀).tailSum_eq_add_succ _).symm,
      ← binToCarEquiv_pos_apply, ← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv,
      ← carTraj_of_nonneg w hN _ _ htTk, ← carTraj_of_nonneg w hN _ _ htTk]
  have hbin_s : binProj w hN (canonicalStationaryBinEvol w hN t) ℓ =
      stationaryTraj w hN (t + (ℓ.val : ℝ) * stationaryPeriod w hN) -
        stationaryTraj w hN (t + ((ℓ.val : ℝ) - 1) * stationaryPeriod w hN) := by
    rw [binProj_apply, hfs, zero_sub,
      eq_sub_of_add_eq ((canonicalStationaryBinEvol w hN t).tailSum_eq_add_succ _).symm,
      tailSum_canonicalStationaryBinEvol, tailSum_canonicalStationaryBinEvol]; push_cast; ring_nf
  obtain ⟨h1, h2⟩ := abs_carTraj_pair_sub_stationary_le w hN hx₀ hk ht ℓ
  rw [hbin_x, hbin_s]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).2],
    by linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]⟩

/-- Parameter-only prefactor $C(w) > 0$ (independent of $x_0$) converting $r^{k - M}$ to $r^k$. -/
noncomputable def projConvergenceConst {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℝ :=
  let M := projCount w hN
  let base := 2 * contractionConst w hN *
    ((M : ℝ) * w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1)
  if N = 1 then base
  else base / (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ M

theorem projConvergenceConst_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    projConvergenceConst w hN =
      let M := projCount w hN
      let base := 2 * contractionConst w hN *
        ((M : ℝ) * w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1)
      if N = 1 then base
      else base / (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ M := by rfl

theorem projConvergenceConst_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    0 < projConvergenceConst w hN := by
  rw [projConvergenceConst_def]
  have hbase : 0 < 2 * contractionConst w hN * ((projCount w hN : ℝ) *
      w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1) :=
    mul_pos (mul_pos zero_lt_two (contractionConst_pos w hN)) (add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (w.cum_pos _).le) (w.rate_pos _).le) zero_lt_one)
  split_ifs with hN1
  · exact hbase
  · exact div_pos hbase (pow_pos (sub_pos.mpr ((div_lt_one (w.cum_pos _)).mpr
      (w.cum_strictMono (Fin.mk_lt_mk.mpr (by omega))))) _)

private lemma shift_pow_le_projConvergenceConst_mul_pow {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (hN1 : N ≠ 1) {k : ℕ} (hk : projCount w hN ≤ k) :
    2 * contractionConst w hN *
        ((projCount w hN : ℝ) * w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1) *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ (k - projCount w hN) ≤
      projConvergenceConst w hN *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ k := by
  let M := projCount w hN; let r := 1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have hr_ne : r ≠ 0 := (sub_pos.mpr ((div_lt_one (w.cum_pos _)).mpr
    (w.cum_strictMono (Fin.mk_lt_mk.mpr (by omega))))).ne'
  have hr_pow_ne : (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^
      projCount w hN ≠ 0 := pow_ne_zero _ hr_ne
  rw [projConvergenceConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN1]
  have hpow : r ^ k = r ^ (k - M) * r ^ M := by rw [← pow_add, Nat.sub_add_cancel hk]
  dsimp [M, r] at hpow ⊢; rw [hpow]; exact le_of_eq (by field_simp [hr_pow_ne])

private lemma one_rule_eq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (hN1 : N = 1)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k : ℕ} (hk : projCount w hN ≤ k)
    {t : ℝ} (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN))) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    let xt := binDyn w hN (t + Tk) (by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]) x₀
    let xinf := canonicalStationaryBinEvol w hN t
    (∀ ℓ : Fin (projCount w hN + 1), binProj w hN xt ℓ = binProj w hN xinf ℓ) ∧
      ∀ j : ℤ, firstLiquidInBin w hN xt ((k : ℤ) + j) = firstLiquidInBin w hN xinf j := by
  intro y₀ Tk xt xinf
  have hM1 : projCount w hN = 1 := by
    subst hN1; rw [projCount_def, div_self (w.loc_pos _).ne']; norm_num
  have htTk : 0 ≤ t + Tk := by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]
  have hleTk : t ≤ carDepartTime w hN y₀ ((k : ℤ) + 1) - Tk := ht.2.trans (min_le_left _ _)
  have ht_x : t + Tk ∈ Ioc Tk (carDepartTime w hN y₀ ((k : ℤ) + 1)) :=
    ⟨by linarith [ht.1], by linarith⟩
  have ht_s : t ∈ Ioc 0 (stationaryPeriod w hN) := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hfx := front_binDyn_Ioc_carDepartTime w hN hx₀ k (t := t + Tk) ht_x
  have hfs := front_canonicalStationaryBinEvol_Ioc w hN ht_s
  have htraj : ∀ m : ℕ, ∀ s : ℝ, 0 ≤ s → shiftedCarTraj w hN y₀ m s = w.rate ⟨0, hN⟩ * s ∧
      stationaryTraj w hN s = w.rate ⟨0, hN⟩ * s := by
    subst hN1; intro m s hs
    exact ⟨by rw [shiftedCarTraj_eq_sum_shiftedCarPassTime w hN y₀
        (hx₀.pos_eq_zero_of_nonneg (Int.natCast_nonneg m)) hs, Fin.sum_univ_one]; simp [hs],
      by rw [stationaryTraj_eq_rampStep w hN hs, rampStep_def, Fin.sum_univ_one]; simp [hs]⟩
  have hT_one : ∀ m : ℕ, carDepartTime w hN y₀ ((m : ℤ) + 1) - carDepartTime w hN y₀ m =
      stationaryPeriod w hN := fun m ↦ by
    rw [hx₀.carDepartTime_succ_sub_eq_trajInv m, stationaryPeriod_def, stationaryInv_def,
      trajInv_congr fun s hs ↦ (htraj m s hs).1.trans (htraj m s hs).2.symm]
  have hxt_tail : ∀ m : ℤ, tailSum xt.val m = carTraj w hN y₀ m (t + Tk) := fun m ↦ by
    dsimp only [xt]; rw [← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv,
      ← carTraj_of_nonneg w hN _ m htTk]
  have hval_eq : ∀ i : Fin 2, xt.val ((k : ℤ) - (i.val : ℤ)) = xinf.val (-(i.val : ℤ)) := fun i ↦ by
    have hk1 : carTraj w hN y₀ ((k : ℤ) + 1) (t + Tk) = 0 := by
      rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ _ ht_x.2]
      exact hx₀.pos_eq_zero_of_nonneg (by omega)
    have hpk : carTraj w hN y₀ k (t + Tk) = w.rate ⟨0, hN⟩ * t := by
      rw [show t + Tk = t + carDepartTime w hN y₀ k by rfl,
        ← shiftedCarTraj_of_nonneg w hN y₀ k ht.1.le]; exact (htraj k t ht.1.le).1
    fin_cases i
    · change xt.val (k : ℤ) = xinf.val 0
      rw [eq_sub_of_add_eq (xt.tailSum_eq_add_succ _).symm,
        eq_sub_of_add_eq (xinf.tailSum_eq_add_succ _).symm, hxt_tail, hxt_tail]
      dsimp only [xinf]; rw [tailSum_canonicalStationaryBinEvol, tailSum_canonicalStationaryBinEvol,
        hk1, hpk, show t - ((0 : ℤ) : ℝ) * stationaryPeriod w hN = t by push_cast; ring,
        show t - ((0 + 1 : ℤ) : ℝ) * stationaryPeriod w hN = t - stationaryPeriod w hN by
          push_cast; ring,
        (htraj k t ht.1.le).2, stationaryTraj_of_nonpos w hN (by linarith [ht_s.2])]
    · have htT_nn : 0 ≤ t + stationaryPeriod w hN :=
      add_nonneg ht.1.le (stationaryPeriod_pos w hN).le
      have hTm := hT_one (k - 1); rw [show (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) by omega] at hTm
      have hpkm1 : carTraj w hN y₀ ((k : ℤ) - 1) (t + Tk) =
          w.rate ⟨0, hN⟩ * (t + stationaryPeriod w hN) := by
        rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
          show t + Tk = (t + stationaryPeriod w hN) + carDepartTime w hN y₀ ((k - 1 : ℕ) : ℤ) by
            dsimp [Tk]; linarith,
          ← shiftedCarTraj_of_nonneg w hN y₀ _ htT_nn]; exact (htraj (k - 1) _ htT_nn).1
      change xt.val ((k : ℤ) - 1) = xinf.val (-1)
      rw [eq_sub_of_add_eq (xt.tailSum_eq_add_succ _).symm,
        eq_sub_of_add_eq (xinf.tailSum_eq_add_succ _).symm, hxt_tail, hxt_tail]
      dsimp only [xinf]; rw [tailSum_canonicalStationaryBinEvol, tailSum_canonicalStationaryBinEvol,
        show t - ((-1 : ℤ) : ℝ) * stationaryPeriod w hN = t + stationaryPeriod w hN by
          push_cast; ring,
        show t - ((-1 + 1 : ℤ) : ℝ) * stationaryPeriod w hN = t by push_cast; ring,
        show (k : ℤ) - 1 + 1 = (k : ℤ) by ring, hpkm1, hpk,
        (htraj k _ htT_nn).2, (htraj k t ht.1.le).2]
  refine ⟨fun ℓ ↦ ?_, fun j ↦ ?_⟩
  · have hℓ1 : ℓ.val ≤ 1 := by have := Nat.lt_succ_iff.mp ℓ.isLt; omega
    rw [binProj_apply, binProj_apply, hfx, hfs, zero_sub]; exact hval_eq ⟨ℓ.val, by omega⟩
  · by_cases hj_pos : 0 < j
    · exact (le_antisymm ((firstLiquidInBin_le_val w hN xt _).trans_eq
        (xt.eq_zero_of_front_lt (by rw [hfx]; omega))) (firstLiquidInBin_nonneg w hN xt _)).trans
        (le_antisymm ((firstLiquidInBin_le_val w hN xinf j).trans_eq
          (xinf.eq_zero_of_front_lt (by rw [hfs]; omega)))
            (firstLiquidInBin_nonneg w hN xinf j)).symm
    · by_cases hj_lt : j < -(projCount w hN : ℤ)
      · exact ((firstLiquid_subset_proj_bins w hN hx₀ htTk).2.1 _ (by rw [hfx]; omega)).trans
          ((firstLiquid_subset_proj_bins_stationary w hN ht.1.le).2.1 j (by rw [hfs]; omega)).symm
      · have hj01 : j = 0 ∨ j = -1 := by omega
        have h0 := hval_eq 0; simp only [Fin.val_zero, Nat.cast_zero, sub_zero, neg_zero] at h0
        rcases hj01 with rfl | rfl
        · rw [add_zero, firstLiquidInBin_def, firstLiquidInBin_def,
            xt.tailSum_eq_zero_of_front_lt (by rw [hfx]; omega),
            xinf.tailSum_eq_zero_of_front_lt (by rw [hfs]; omega), h0]
        · have h1 := hval_eq 1; simp only [Fin.val_one, Nat.cast_one] at h1
          have htk : tailSum xt.val ((k : ℤ) - 1 + 1) = tailSum xinf.val (-1 + 1) := by
            rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring, show (-1 : ℤ) + 1 = 0 by ring,
              xt.tailSum_eq_add_succ, xinf.tailSum_eq_add_succ,
              xt.tailSum_eq_zero_of_front_lt (by rw [hfx]; omega),
              xinf.tailSum_eq_zero_of_front_lt (by rw [hfs]; omega), h0]
          rw [firstLiquidInBin_def, firstLiquidInBin_def,
            show (k : ℤ) + -1 = (k : ℤ) - 1 by ring, h1, htk]

/-- Unconditional $C(w) r^k$ convergence bound on `binProj` for $k \ge M$ (`main.tex:1016`). -/
theorem abs_binProj_sub_stationary_le_pow {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k : ℕ} (hk : projCount w hN ≤ k)
    {t : ℝ} (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN)))
    (ℓ : Fin (projCount w hN + 1)) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    |binProj w hN (binDyn w hN (t + Tk) (by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]) x₀) ℓ -
      binProj w hN (canonicalStationaryBinEvol w hN t) ℓ| ≤
      projConvergenceConst w hN *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ k := by
  intro y₀ Tk; by_cases hN1 : N = 1
  · rw [(one_rule_eq w hN hN1 hx₀ hk ht).1 ℓ, sub_self, abs_zero]
    exact mul_nonneg (projConvergenceConst_pos w hN).le
      (pow_nonneg (w.contractionFactor_nonneg hN) k)
  · exact (abs_binProj_sub_stationary_le w hN hx₀ hk ht ℓ).trans
      (shift_pow_le_projConvergenceConst_mul_pow w hN hN1 hk)

/-- Exponential convergence of `firstLiquidInBin` at $k + j$ for $k \ge M$
(`main.tex:1022-1051`). -/
theorem abs_firstLiquidInBin_sub_stationary_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k : ℕ} (hk : projCount w hN ≤ k)
    {t : ℝ} (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN))) (j : ℤ) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    |firstLiquidInBin w hN
        (binDyn w hN (t + Tk) (by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]) x₀)
        ((k : ℤ) + j) - firstLiquidInBin w hN (canonicalStationaryBinEvol w hN t) j| ≤
      2 * contractionConst w hN * ((projCount w hN : ℝ) *
          w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1) *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^
          (k - projCount w hN) := by
  intro y₀ Tk; let M := projCount w hN
  have htTk : 0 ≤ t + Tk := by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]
  let xt := binDyn w hN (t + Tk) htTk x₀; let xinf := canonicalStationaryBinEvol w hN t
  have hleTk : t ≤ carDepartTime w hN y₀ ((k : ℤ) + 1) - Tk := ht.2.trans (min_le_left _ _)
  have hfx := front_binDyn_Ioc_carDepartTime w hN hx₀ k (t :=
    t + Tk) ⟨by linarith [ht.1], by linarith⟩
  have hfs := front_canonicalStationaryBinEvol_Ioc w hN ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hrhs_nn : 0 ≤ 2 * contractionConst w hN * ((M : ℝ) *
      w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ / w.rate ⟨0, hN⟩ + 1) *
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ (k - M) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (contractionConst_pos w hN).le)
      (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (w.cum_pos _).le)
        (w.rate_pos _).le) zero_le_one)) (pow_nonneg (w.contractionFactor_nonneg hN) _)
  by_cases hj_pos : 0 < j
  · rw [le_antisymm ((firstLiquidInBin_le_val w hN xt _).trans_eq
        (xt.eq_zero_of_front_lt (by rw [hfx]; omega))) (firstLiquidInBin_nonneg w hN xt _),
      le_antisymm ((firstLiquidInBin_le_val w hN xinf j).trans_eq
        (xinf.eq_zero_of_front_lt (by rw [hfs]; omega))) (firstLiquidInBin_nonneg w hN xinf j),
      sub_self, abs_zero]; exact hrhs_nn
  · by_cases hj_lt : j < -(M : ℤ)
    · rw [(firstLiquid_subset_proj_bins w hN hx₀ htTk).2.1 _ (by rw [hfx]; omega),
        (firstLiquid_subset_proj_bins_stationary w hN ht.1.le).2.1 j (by rw [hfs]; omega),
        sub_self, abs_zero]; exact hrhs_nn
    · let ℓ : Fin (M + 1) := ⟨(-j).toNat, by omega⟩
      have hj_eq : j = -(ℓ.val : ℤ) := by dsimp [ℓ]; omega
      let aN := w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
      have hmin_lip : ∀ a b : ℝ, |min a aN - min b aN| ≤ |a - b| := fun a b ↦ by
        rcases le_total a aN with _ | _ <;> rcases le_total b aN with _ | _
        · rw [min_eq_left ‹_›, min_eq_left ‹_›]
        · rw [min_eq_left ‹_›, min_eq_right ‹_›, abs_le]
          exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
        · rw [min_eq_right ‹_›, min_eq_left ‹_›, abs_le]
          exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
        · rw [min_eq_right ‹_›, min_eq_right ‹_›, sub_self, abs_zero]; exact abs_nonneg _
      have hfl_x : firstLiquidInBin w hN xt ((k : ℤ) + j) =
          min (carTraj w hN y₀ ((k : ℤ) - (ℓ.val : ℤ)) (t + Tk)) aN -
            min (carTraj w hN y₀ ((k : ℤ) - (ℓ.val : ℤ) + 1) (t + Tk)) aN := by
        dsimp only [xt]; rw [firstLiquidInBin_eq_min_sub_min, hj_eq, ← binToCarEquiv_pos_apply,
          ← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv,
          ← carTraj_of_nonneg w hN _ _ htTk, ← carTraj_of_nonneg w hN _ _ htTk]
        dsimp only [aN, y₀]; ring_nf
      have hfl_s : firstLiquidInBin w hN xinf j =
          min (stationaryTraj w hN (t + (ℓ.val : ℝ) * stationaryPeriod w hN)) aN -
            min (stationaryTraj w hN (t + ((ℓ.val : ℝ) - 1) * stationaryPeriod w hN)) aN := by
        dsimp only [xinf]; rw [firstLiquidInBin_eq_min_sub_min, hj_eq,
          tailSum_canonicalStationaryBinEvol, tailSum_canonicalStationaryBinEvol]
        dsimp only [aN]; push_cast; ring_nf
      obtain ⟨h1, h2⟩ := abs_carTraj_pair_sub_stationary_le w hN hx₀ hk ht ℓ
      rw [hfl_x, hfl_s]
      have ha := (hmin_lip _ _).trans h1; have hb := (hmin_lip _ _).trans h2
      exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2],
        by linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]⟩

/-- Unconditional $C(w) r^k$ convergence bound on `firstLiquidInBin` for all $k \ge M$. -/
theorem abs_firstLiquidInBin_sub_stationary_le_pow {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} (hx₀ : IsNormalizedBinInit w hN x₀) {k : ℕ} (hk : projCount w hN ≤ k)
    {t : ℝ} (ht : t ∈ Ioc 0 (min (carDepartTime w hN (binToCarEquiv x₀) ((k : ℤ) + 1) -
      carDepartTime w hN (binToCarEquiv x₀) k) (stationaryPeriod w hN))) (j : ℤ) :
    let y₀ := binToCarEquiv x₀; let Tk := carDepartTime w hN y₀ k
    |firstLiquidInBin w hN
        (binDyn w hN (t + Tk) (by linarith [ht.1, carDepartTime_nonneg w hN y₀ k]) x₀)
        ((k : ℤ) + j) - firstLiquidInBin w hN (canonicalStationaryBinEvol w hN t) j| ≤
      projConvergenceConst w hN *
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) ^ k := by
  intro y₀ Tk; by_cases hN1 : N = 1
  · rw [(one_rule_eq w hN hN1 hx₀ hk ht).2 j, sub_self, abs_zero]
    exact mul_nonneg (projConvergenceConst_pos w hN).le
      (pow_nonneg (w.contractionFactor_nonneg hN) k)
  · exact (abs_firstLiquidInBin_sub_stationary_le w hN hx₀ hk ht j).trans
      (shift_pow_le_projConvergenceConst_mul_pow w hN hN1 hk)

end Papers.arxiv_2504_00301

end
