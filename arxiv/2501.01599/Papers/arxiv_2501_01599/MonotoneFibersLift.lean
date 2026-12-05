module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MonotoneFibersRedEasy
public import Papers.arxiv_2501_01599.ToolsCutbacks
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Universal-Cover Lift and Canonical Monotone Push-Up

This helper module for `MonotoneFibers.lean` constructs:
- `homLiftNat` and `homLiftInt`, the `ℤ`-lift of a cycle homomorphism anchored at `0`,
- `pushUpLiftInt` and `monotonePushUp`, the canonical monotone push-up map `φ⁺`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma exists_add_mul_eq_nat (m : ℕ) [NeZero m] (k : ℤ) :
    ∃ q r : ℕ, k + (q : ℤ) * (m : ℤ) = (r : ℤ) := by
  have hm1 : 1 ≤ m := NeZero.pos m
  refine ⟨k.natAbs, (k + (k.natAbs : ℤ) * (m : ℤ)).toNat, ?_⟩
  have hge : 0 ≤ k + (k.natAbs : ℤ) * (m : ℤ) := by
    cases k with
    | ofNat n =>
      dsimp [Int.natAbs]
      nlinarith
    | negSucc n =>
      have : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [this]
      nlinarith [show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) from rfl]
  exact (Int.toNat_of_nonneg hge).symm

private lemma zmod_int_cast_natCast_val {m : ℕ} [NeZero m] (a : ZMod m) :
    ((a.val : ℤ) : ZMod m) = a := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_cast_eq_of_add_mul {m : ℕ} (k : ℤ) (q r : ℕ)
    (h : k + (q : ℤ) * (m : ℤ) = (r : ℤ)) : (k : ZMod m) = (r : ZMod m) := by
  have hcast := congrArg (Int.cast : ℤ → ZMod m) h
  push_cast at hcast
  simpa using hcast

/-! ### Universal-Cover Lift `homLiftInt` -/

/-- Cumulative signed step sum over `0, 1, ..., k - 1` along `φ`. -/
def homLiftNat {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℕ) : ℤ :=
  ∑ t ∈ Finset.range k, cycleStepSign (φ (t : ZMod m)) (φ ((t + 1 : ℕ) : ZMod m))

@[simp] theorem homLiftNat_zero {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homLiftNat φ 0 = 0 := by
  simp [homLiftNat]

theorem homLiftNat_succ {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℕ) :
    homLiftNat φ (k + 1) =
      homLiftNat φ k + cycleStepSign (φ (k : ZMod m)) (φ ((k + 1 : ℕ) : ZMod m)) := by
  simp [homLiftNat, Finset.sum_range_succ]

theorem homLiftNat_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homLiftNat φ m = homIncrease φ := by
  rw [homLiftNat, homIncrease_def]
  let e : Fin m ≃ ZMod m :=
    { toFun := fun t ↦ (t.val : ZMod m)
      invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun t ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt])
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  calc ∑ t ∈ Finset.range m, cycleStepSign (φ (t : ZMod m)) (φ ((t + 1 : ℕ) : ZMod m))
      = ∑ t : Fin m, cycleStepSign (φ (e t)) (φ (e t + 1)) := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        simp only [ht, ↓reduceDIte]
        change cycleStepSign (φ (t : ZMod m)) (φ ((t + 1 : ℕ) : ZMod m)) =
          cycleStepSign (φ (t : ZMod m)) (φ ((t : ZMod m) + 1))
        push_cast; rfl
    _ = ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) :=
        e.sum_comp (fun i ↦ cycleStepSign (φ i) (φ (i + 1)))

theorem homLiftNat_add_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℕ) :
    homLiftNat φ (k + m) = homLiftNat φ k + homIncrease φ := by
  induction k with
  | zero => simp [homLiftNat_m]
  | succ k ih =>
    have h1 : k + 1 + m = (k + m) + 1 := by omega
    have h2 : (((k + m : ℕ) : ZMod m)) = (k : ZMod m) := by push_cast; simp
    have h3 : (((k + m + 1 : ℕ) : ZMod m)) = ((k + 1 : ℕ) : ZMod m) := by push_cast; simp
    rw [h1, homLiftNat_succ, homLiftNat_succ, ih, h2, h3]
    ring

/-- Periodic `ℤ`-lift of `φ` anchored at `homLiftInt φ 0 = 0`. -/
def homLiftInt {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) : ℤ :=
  (k / (m : ℤ)) * homIncrease φ + homLiftNat φ (k % (m : ℤ)).toNat

theorem homLiftInt_def {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) :
    homLiftInt φ k = (k / (m : ℤ)) * homIncrease φ + homLiftNat φ (k % (m : ℤ)).toNat := rfl

@[simp] theorem homLiftInt_zero {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homLiftInt φ 0 = 0 := by
  simp [homLiftInt]

theorem homLiftInt_natCast {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℕ) :
    homLiftInt φ (k : ℤ) = homLiftNat φ k := by
  rw [homLiftInt]
  have hdiv : ((k : ℤ) / (m : ℤ)) = ((k / m : ℕ) : ℤ) := (Int.natCast_ediv k m).symm
  have hmod : ((k : ℤ) % (m : ℤ)).toNat = k % m := by
    rw [← Int.natCast_emod k m, Int.toNat_natCast]
  rw [hdiv, hmod]
  have hrec : ∀ q r : ℕ, homLiftNat φ (r + q * m) = (q : ℤ) * homIncrease φ + homLiftNat φ r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : r + (q + 1) * m = (r + q * m) + m := by ring
      rw [heq, homLiftNat_add_m, ih]
      push_cast; ring
  have hsplit : k % m + (k / m) * m = k := by
    have := Nat.div_add_mod k m
    rw [mul_comm] at this
    omega
  conv_rhs => rw [← hsplit]
  exact (hrec (k / m) (k % m)).symm

theorem homLiftInt_add_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    homLiftInt φ (k + (m : ℤ)) = homLiftInt φ k + homIncrease φ := by
  have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [homLiftInt, homLiftInt, Int.add_ediv_of_dvd_right (dvd_refl (m : ℤ)),
    Int.ediv_self hm_ne, Int.add_emod_right]
  ring

theorem homLiftInt_sub_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    homLiftInt φ (k - (m : ℤ)) = homLiftInt φ k - homIncrease φ := by
  have h := homLiftInt_add_m φ (k - (m : ℤ))
  have hk : k - (m : ℤ) + (m : ℤ) = k := sub_add_cancel k (m : ℤ)
  rw [hk] at h
  omega

theorem homLiftInt_add_mul_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) (q : ℕ) :
    homLiftInt φ (k + (q : ℤ) * (m : ℤ)) = homLiftInt φ k + (q : ℤ) * homIncrease φ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : k + ((q + 1 : ℕ) : ℤ) * (m : ℤ) = (k + (q : ℤ) * (m : ℤ)) + (m : ℤ) := by
      push_cast; ring
    rw [heq, homLiftInt_add_m, ih]
    push_cast; ring

theorem homLiftInt_sub_mul_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) (q : ℕ) :
    homLiftInt φ (k - (q : ℤ) * (m : ℤ)) = homLiftInt φ k - (q : ℤ) * homIncrease φ := by
  have h := homLiftInt_add_mul_m φ (k - (q : ℤ) * (m : ℤ)) q
  have hk : k - (q : ℤ) * (m : ℤ) + (q : ℤ) * (m : ℤ) = k := sub_add_cancel k _
  rw [hk] at h
  omega

theorem homLiftInt_succ {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    homLiftInt φ (k + 1) - homLiftInt φ k =
      cycleStepSign (φ (k : ZMod m)) (φ ((k + 1 : ℤ) : ZMod m)) := by
  obtain ⟨q, r, hq⟩ := exists_add_mul_eq_nat m k
  have h1 : (k + 1) + (q : ℤ) * (m : ℤ) = ((r + 1 : ℕ) : ℤ) := by push_cast; omega
  have hL : homLiftInt φ k = homLiftNat φ r - (q : ℤ) * homIncrease φ := by
    have := homLiftInt_add_mul_m φ k q
    rw [hq, homLiftInt_natCast] at this
    omega
  have hR : homLiftInt φ (k + 1) = homLiftNat φ (r + 1) - (q : ℤ) * homIncrease φ := by
    have := homLiftInt_add_mul_m φ (k + 1) q
    rw [h1, homLiftInt_natCast] at this
    omega
  have hz1 : (k : ZMod m) = (r : ZMod m) := zmod_cast_eq_of_add_mul k q r hq
  have hz2 : ((k + 1 : ℤ) : ZMod m) = ((r + 1 : ℕ) : ZMod m) :=
    zmod_cast_eq_of_add_mul (k + 1) q (r + 1) h1
  rw [hR, hL, homLiftNat_succ, hz1, hz2]
  ring

theorem homLiftInt_cast_zmod {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    φ (k : ZMod m) = φ 0 + (homLiftInt φ k : ZMod n) := by
  obtain ⟨q, r, hq⟩ := exists_add_mul_eq_nat m k
  have hnat : ∀ t : ℕ, φ (t : ZMod m) = φ 0 + (homLiftNat φ t : ZMod n) := by
    intro t
    have hev := hom_prefix_eval hn φ 0 t
    simpa [homLiftNat] using hev
  have hdvd : (n : ℤ) ∣ homIncrease φ := dvd_homIncrease hn φ
  have hzero : (homIncrease φ : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mpr hdvd
  have hk_mod : (k : ZMod m) = (r : ZMod m) := zmod_cast_eq_of_add_mul k q r hq
  have hL : (homLiftInt φ k : ZMod n) = (homLiftNat φ r : ZMod n) := by
    have := homLiftInt_add_mul_m φ k q
    rw [hq, homLiftInt_natCast] at this
    have hcast := congrArg (Int.cast : ℤ → ZMod n) this
    push_cast at hcast
    rw [hzero, mul_zero, add_zero] at hcast
    exact hcast.symm
  rw [hk_mod, hnat r, hL]

/-! ### Prefix-Max Lift `pushUpLiftInt` and Canonical `monotonePushUp` -/

/-- Canonical prefix-maximum lift `L_φ^+(k) = max_{0 ≤ t < m} L_φ(k - t)`. -/
def pushUpLiftInt {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) : ℤ :=
  (Finset.range m).sup' ⟨0, Finset.mem_range.mpr (NeZero.pos m)⟩ fun t ↦
    homLiftInt φ (k - (t : ℤ))

theorem pushUpLiftInt_def {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) :
    pushUpLiftInt φ k = (Finset.range m).sup' ⟨0, Finset.mem_range.mpr (NeZero.pos m)⟩
      fun t ↦ homLiftInt φ (k - (t : ℤ)) := rfl

private lemma le_pushUpLiftInt_sub {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (k : ℤ) {t : ℕ} (ht : t < m) :
    homLiftInt φ (k - (t : ℤ)) ≤ pushUpLiftInt φ k :=
  Finset.le_sup' (s := Finset.range m) (fun s ↦ homLiftInt φ (k - (s : ℤ)))
    (Finset.mem_range.mpr ht)

theorem exists_eq_pushUpLiftInt {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    ∃ t ∈ Finset.range m, pushUpLiftInt φ k = homLiftInt φ (k - (t : ℤ)) :=
  Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (NeZero.pos m)⟩
    (fun t ↦ homLiftInt φ (k - (t : ℤ)))

theorem le_pushUpLiftInt_of_le {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hinc : 0 < homIncrease φ) {j k : ℤ} (hjk : j ≤ k) :
    homLiftInt φ j ≤ pushUpLiftInt φ k := by
  have hm_pos : 0 < m := NeZero.pos m
  let d : ℕ := (k - j).toNat
  have hd : k - j = (d : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  let q : ℕ := d / m
  let r : ℕ := d % m
  have hr_lt : r < m := Nat.mod_lt d hm_pos
  have hdr : (d : ℤ) = (q : ℤ) * (m : ℤ) + (r : ℤ) := by
    have hdiv := Nat.div_add_mod d m
    have hnat : d = q * m + r := by rw [mul_comm] at hdiv; exact hdiv.symm
    exact_mod_cast hnat
  have hj_eq : j = (k - (r : ℤ)) - (q : ℤ) * (m : ℤ) := by linarith [hd, hdr]
  have h1 : homLiftInt φ j ≤ homLiftInt φ (k - (r : ℤ)) := by
    rw [hj_eq, homLiftInt_sub_mul_m]
    have hmul : 0 ≤ (q : ℤ) * homIncrease φ := mul_nonneg (Nat.cast_nonneg q) (le_of_lt hinc)
    omega
  exact h1.trans (le_pushUpLiftInt_sub φ k hr_lt)

theorem pushUpLiftInt_add_m {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    pushUpLiftInt φ (k + (m : ℤ)) = pushUpLiftInt φ k + homIncrease φ := by
  apply le_antisymm
  · dsimp only [pushUpLiftInt]
    refine Finset.sup'_le (H := ⟨0, Finset.mem_range.mpr (NeZero.pos m)⟩) _ fun t ht ↦ ?_
    have hsub : k + (m : ℤ) - (t : ℤ) = (k - (t : ℤ)) + (m : ℤ) := by ring
    rw [hsub, homLiftInt_add_m]
    exact add_le_add (le_pushUpLiftInt_sub φ k (Finset.mem_range.mp ht)) le_rfl
  · obtain ⟨t, ht, hEq⟩ := exists_eq_pushUpLiftInt φ k
    rw [hEq]
    have hsub : k - (t : ℤ) + (m : ℤ) = k + (m : ℤ) - (t : ℤ) := by ring
    calc homLiftInt φ (k - (t : ℤ)) + homIncrease φ
        = homLiftInt φ (k + (m : ℤ) - (t : ℤ)) := by rw [← homLiftInt_add_m, hsub]
      _ ≤ pushUpLiftInt φ (k + (m : ℤ)) :=
          le_pushUpLiftInt_sub φ (k + (m : ℤ)) (Finset.mem_range.mp ht)

theorem pushUpLiftInt_succ_eq_max {m n : ℕ} [NeZero m] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hinc : 0 < homIncrease φ) (k : ℤ) :
    pushUpLiftInt φ (k + 1) = max (pushUpLiftInt φ k) (homLiftInt φ (k + 1)) := by
  apply le_antisymm
  · obtain ⟨t, ht, hEq⟩ := exists_eq_pushUpLiftInt φ (k + 1)
    rw [hEq]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · have hle : k + 1 - (t : ℤ) ≤ k := by omega
      exact (le_pushUpLiftInt_of_le φ hinc hle).trans (le_max_left _ _)
  · refine max_le ?_ (le_pushUpLiftInt_of_le φ hinc le_rfl)
    obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt φ k
    rw [hEq]
    exact le_pushUpLiftInt_of_le φ hinc (by omega)

theorem pushUpLiftInt_step_bounds {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) (k : ℤ) :
    pushUpLiftInt φ k ≤ pushUpLiftInt φ (k + 1) ∧
    pushUpLiftInt φ (k + 1) ≤ pushUpLiftInt φ k + 1 := by
  rw [pushUpLiftInt_succ_eq_max φ hinc k]
  refine ⟨le_max_left _ _, max_le (by omega) ?_⟩
  have hk_le := le_pushUpLiftInt_of_le φ hinc (le_rfl : k ≤ k)
  have hstep := homLiftInt_succ φ k
  have hmem := cycleStepSign_hom_mem hn φ (k : ZMod m)
  have hcast : ((k : ZMod m) + 1) = ((k + 1 : ℤ) : ZMod m) := by push_cast; ring
  rw [hcast] at hmem
  rcases hmem with h0 | h1 | hneg <;> omega

theorem pushUpLiftInt_eq_of_succ_eq_add_one {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) (k : ℤ)
    (hs : pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k + 1) :
    homLiftInt φ k = pushUpLiftInt φ k ∧
    homLiftInt φ (k + 1) = pushUpLiftInt φ (k + 1) := by
  have hm := pushUpLiftInt_succ_eq_max φ hinc k
  rw [hs] at hm
  have hL : homLiftInt φ (k + 1) = pushUpLiftInt φ k + 1 := by
    rcases le_total (pushUpLiftInt φ k) (homLiftInt φ (k + 1)) with hle | hle
    · rw [max_eq_right hle] at hm
      exact hm.symm
    · rw [max_eq_left hle] at hm
      omega
  have hk_le := le_pushUpLiftInt_of_le φ hinc (le_rfl : k ≤ k)
  have hstep := homLiftInt_succ φ k
  have hmem := cycleStepSign_hom_mem hn φ (k : ZMod m)
  have hcast : ((k : ZMod m) + 1) = ((k + 1 : ℤ) : ZMod m) := by push_cast; ring
  rw [hcast] at hmem
  have hK : homLiftInt φ k = pushUpLiftInt φ k := by
    rcases hmem with h0 | h1 | hneg <;> omega
  exact ⟨hK, by rw [hs, hL]⟩

private lemma pushUpLiftInt_cast_zmod {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (k : ℤ) :
    (pushUpLiftInt φ ((k : ZMod m).val : ℤ) : ZMod n) = (pushUpLiftInt φ k : ZMod n) := by
  have hm_pos : 0 < m := NeZero.pos m
  obtain ⟨q, r, hqr⟩ := exists_add_mul_eq_nat m k
  have hper : ∀ k0 : ℤ, (pushUpLiftInt φ (k0 + (m : ℤ)) : ZMod n) =
      (pushUpLiftInt φ k0 : ZMod n) := by
    intro k0
    rw [pushUpLiftInt_add_m]
    have hzero : (homIncrease φ : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mpr (dvd_homIncrease hn φ)
    push_cast; rw [hzero, add_zero]
  have hper_mul : ∀ k0 : ℤ, ∀ q0 : ℕ,
      (pushUpLiftInt φ (k0 + (q0 : ℤ) * (m : ℤ)) : ZMod n) =
        (pushUpLiftInt φ k0 : ZMod n) := by
    intro k0 q0
    induction q0 with
    | zero => simp
    | succ q0 ih =>
      have heq : k0 + ((q0 + 1 : ℕ) : ℤ) * (m : ℤ) = (k0 + (q0 : ℤ) * (m : ℤ)) + (m : ℤ) := by
        push_cast; ring
      rw [heq, hper, ih]
  have hval : (k : ZMod m).val = r % m := by
    have hk' : (k : ZMod m) = ((r % m : ℕ) : ZMod m) := by
      have h1 : (k : ZMod m) = (r : ZMod m) := zmod_cast_eq_of_add_mul k q r hqr
      rw [h1, ← ZMod.natCast_mod]
    rw [hk', ZMod.val_natCast, Nat.mod_mod]
  have hr_mod : (pushUpLiftInt φ (r : ℤ) : ZMod n) =
      (pushUpLiftInt φ ((r % m : ℕ) : ℤ) : ZMod n) := by
    have hdiv := Nat.div_add_mod r m
    have hnat : r = r % m + (r / m) * m := by rw [mul_comm] at hdiv; omega
    have hr_eq : (r : ℤ) = ((r % m : ℕ) : ℤ) + ((r / m : ℕ) : ℤ) * (m : ℤ) := by
      exact_mod_cast hnat
    rw [hr_eq, hper_mul]
  have hk_mod : (pushUpLiftInt φ k : ZMod n) = (pushUpLiftInt φ (r : ℤ) : ZMod n) := by
    have hq_eq : (r : ℤ) = k + (q : ℤ) * (m : ℤ) := hqr.symm
    rw [hq_eq, hper_mul]
  rw [hval, ← hr_mod, ← hk_mod]

/-- Canonical monotone push-up homomorphism `φ⁺` of any homomorphism `φ` with
`0 < homIncrease φ`. -/
def monotonePushUp {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) where
  toFun u := φ 0 + (pushUpLiftInt φ (u.val : ℤ) : ZMod n)
  map_rel' {u v} huv := by
    let f : ZMod m → ZMod n := fun z ↦ φ 0 + (pushUpLiftInt φ (z.val : ℤ) : ZMod n)
    have hf_cast : ∀ k : ℤ, f (k : ZMod m) = φ 0 + (pushUpLiftInt φ k : ZMod n) := fun k ↦ by
      simp only [f, pushUpLiftInt_cast_zmod hn φ k]
    have hstep : ∀ a : ZMod m,
        ((reflexiveCycle m x).Adj a (a + 1) → (reflexiveCycle n y).Adj (f a) (f (a + 1))) ∧
        ((reflexiveCycle m x).Adj (a + 1) a → (reflexiveCycle n y).Adj (f (a + 1)) (f a)) := by
      intro a
      have ha1 : a + 1 = (((a.val : ℤ) + 1 : ℤ) : ZMod m) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have ha0 : a = ((a.val : ℤ) : ZMod m) := by simp
      have hb := pushUpLiftInt_step_bounds hn φ hinc (a.val : ℤ)
      rcases le_or_gt (pushUpLiftInt φ ((a.val : ℤ) + 1)) (pushUpLiftInt φ (a.val : ℤ)) with
        hle | hlt
      · have heq : pushUpLiftInt φ ((a.val : ℤ) + 1) = pushUpLiftInt φ (a.val : ℤ) :=
          le_antisymm hle hb.1
        have hfeq : f (a + 1) = f a := by
          conv_lhs => rw [ha1, hf_cast]
          conv_rhs => rw [ha0, hf_cast]
          rw [heq]
        rw [hfeq]
        exact ⟨fun _ ↦ reflexiveCycle_isReflexive n y _, fun _ ↦ reflexiveCycle_isReflexive n y _⟩
      · have hs : pushUpLiftInt φ ((a.val : ℤ) + 1) = pushUpLiftInt φ (a.val : ℤ) + 1 := by omega
        obtain ⟨hL0, hL1⟩ := pushUpLiftInt_eq_of_succ_eq_add_one hn φ hinc (a.val : ℤ) hs
        have hf0 : f a = φ a := by
          conv_lhs => rw [ha0, hf_cast, ← hL0]
          rw [← homLiftInt_cast_zmod hn φ (a.val : ℤ), zmod_int_cast_natCast_val]
        have hf1 : f (a + 1) = φ (a + 1) := by
          conv_lhs => rw [ha1, hf_cast, ← hL1]
          rw [← homLiftInt_cast_zmod hn φ ((a.val : ℤ) + 1), ← ha1]
        rw [hf0, hf1]
        exact ⟨fun h ↦ φ.map_rel h, fun h ↦ φ.map_rel h⟩
    simp only [reflexiveCycle_adj] at huv
    rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
    · exact reflexiveCycle_isReflexive n y _
    · exact (hstep u).1 (by simp [reflexiveCycle_adj, h1])
    · exact (hstep v).2 (by simp [reflexiveCycle_adj, h2])

theorem monotonePushUp_apply_int {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) (k : ℤ) :
    monotonePushUp hn φ hinc (k : ZMod m) = φ 0 + (pushUpLiftInt φ k : ZMod n) := by
  change φ 0 + (pushUpLiftInt φ ((k : ZMod m).val : ℤ) : ZMod n) = _
  rw [pushUpLiftInt_cast_zmod hn φ k]

theorem monotonePushUp_step {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) (k : ℤ) :
    cycleStepSign (monotonePushUp hn φ hinc (k : ZMod m))
        (monotonePushUp hn φ hinc ((k + 1 : ℤ) : ZMod m)) =
      pushUpLiftInt φ (k + 1) - pushUpLiftInt φ k := by
  rw [monotonePushUp_apply_int hn φ hinc k, monotonePushUp_apply_int hn φ hinc (k + 1)]
  have hb := pushUpLiftInt_step_bounds hn φ hinc k
  rcases le_or_gt (pushUpLiftInt φ (k + 1)) (pushUpLiftInt φ k) with hle | hlt
  · have heq : pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k := le_antisymm hle hb.1
    rw [heq, cycleStepSign_self hn]; omega
  · have hs : pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k + 1 := by omega
    rw [hs]
    have hadd : φ 0 + ((pushUpLiftInt φ k + 1 : ℤ) : ZMod n) =
        (φ 0 + (pushUpLiftInt φ k : ZMod n)) + 1 := by push_cast; ring
    rw [hadd, cycleStepSign_succ]
    omega

theorem monotonePushUp_homIncrease {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) :
    homIncrease (monotonePushUp hn φ hinc) = homIncrease φ := by
  let ψ := monotonePushUp hn φ hinc
  let e : Fin m ≃ ZMod m :=
    { toFun := fun t ↦ (t.val : ZMod m)
      invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun t ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt])
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  calc homIncrease ψ
      = ∑ t : Fin m, cycleStepSign (ψ (e t)) (ψ (e t + 1)) :=
          (e.sum_comp (fun i ↦ cycleStepSign (ψ i) (ψ (i + 1)))).symm
    _ = ∑ t ∈ Finset.range m,
          (pushUpLiftInt φ ((t : ℤ) + 1) - pushUpLiftInt φ (t : ℤ)) := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        simp only [ht, ↓reduceDIte]
        change cycleStepSign (ψ (t : ZMod m)) (ψ ((t : ZMod m) + 1)) = _
        have hcast : ((t : ZMod m) + 1) = (((t : ℤ) + 1 : ℤ) : ZMod m) := by push_cast; ring
        have hcast0 : (t : ZMod m) = ((t : ℤ) : ZMod m) := by simp
        rw [hcast, hcast0]
        exact monotonePushUp_step hn φ hinc (t : ℤ)
    _ = pushUpLiftInt φ (m : ℤ) - pushUpLiftInt φ 0 := by
        have htel : ∀ M : ℕ, ∑ t ∈ Finset.range M,
            (pushUpLiftInt φ ((t : ℤ) + 1) - pushUpLiftInt φ (t : ℤ)) =
            pushUpLiftInt φ (M : ℤ) - pushUpLiftInt φ 0 := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        exact htel m
    _ = homIncrease φ := by
        have h0m : (m : ℤ) = 0 + (m : ℤ) := by ring
        rw [h0m, pushUpLiftInt_add_m]; ring

theorem monotonePushUp_homWind {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) :
    homWind (monotonePushUp hn φ hinc) = homWind φ := by
  rw [homWind_def, homWind_def, monotonePushUp_homIncrease hn φ hinc]

theorem monotonePushUp_isIncreasingHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) :
    IsIncreasingHom (monotonePushUp hn φ hinc) := by
  constructor
  · intro u
    have hu1 : u + 1 = (((u.val : ℤ) + 1 : ℤ) : ZMod m) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have hu0 : u = ((u.val : ℤ) : ZMod m) := by simp
    have hs : cycleStepSign (monotonePushUp hn φ hinc u)
        (monotonePushUp hn φ hinc (u + 1)) =
        pushUpLiftInt φ ((u.val : ℤ) + 1) - pushUpLiftInt φ (u.val : ℤ) := by
      simpa [← hu0, ← hu1] using monotonePushUp_step hn φ hinc (u.val : ℤ)
    rw [hs]
    have hb := pushUpLiftInt_step_bounds hn φ hinc (u.val : ℤ)
    rcases le_or_gt (pushUpLiftInt φ ((u.val : ℤ) + 1)) (pushUpLiftInt φ (u.val : ℤ)) with hle | hlt
    · right; omega
    · left; omega
  · by_contra hnone
    push Not at hnone
    have hall0 : ∀ u : ZMod m,
        cycleStepSign (monotonePushUp hn φ hinc u) (monotonePushUp hn φ hinc (u + 1)) = 0 := by
      intro u
      have hu1 : u + 1 = (((u.val : ℤ) + 1 : ℤ) : ZMod m) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have hu0 : u = ((u.val : ℤ) : ZMod m) := by simp
      have hs : cycleStepSign (monotonePushUp hn φ hinc u)
          (monotonePushUp hn φ hinc (u + 1)) =
          pushUpLiftInt φ ((u.val : ℤ) + 1) - pushUpLiftInt φ (u.val : ℤ) := by
        simpa [← hu0, ← hu1] using monotonePushUp_step hn φ hinc (u.val : ℤ)
      rw [hs]
      have hb := pushUpLiftInt_step_bounds hn φ hinc (u.val : ℤ)
      have hne := hnone u
      rw [hs] at hne
      omega
    have hsum0 : homIncrease (monotonePushUp hn φ hinc) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hall0 u
    rw [monotonePushUp_homIncrease hn φ hinc] at hsum0
    omega

theorem monotonePushUp_eq_self_of_isIncreasingHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc_pos : 0 < homIncrease φ)
    (hinc : IsIncreasingHom φ) :
    monotonePushUp hn φ hinc_pos = φ := by
  have hmono : ∀ j k : ℤ, j ≤ k → homLiftInt φ j ≤ homLiftInt φ k := by
    intro j k hjk
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j + (d : ℤ) := ⟨(k - j).toNat, by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ k - j); omega⟩
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : j + ((d + 1 : ℕ) : ℤ) = (j + (d : ℤ)) + 1 := by push_cast; ring
      rw [h1]
      have hstep := homLiftInt_succ φ (j + (d : ℤ))
      have hnonneg : 0 ≤ cycleStepSign (φ ((j + (d : ℤ) : ℤ) : ZMod m))
          (φ (((j + (d : ℤ)) + 1 : ℤ) : ZMod m)) := by
        have hcast :
            (((j + (d : ℤ) : ℤ) : ZMod m) + 1) = (((j + (d : ℤ) + 1 : ℤ) : ZMod m)) := by
          push_cast; ring
        rw [← hcast]
        rcases hinc.1 ((j + (d : ℤ) : ℤ) : ZMod m) with h1 | h0 <;> omega
      have ih' := ih (by omega)
      omega
  ext u
  have heq : pushUpLiftInt φ (u.val : ℤ) = homLiftInt φ (u.val : ℤ) := by
    apply le_antisymm
    · obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt φ (u.val : ℤ)
      rw [hEq]
      exact hmono _ _ (by omega)
    · exact le_pushUpLiftInt_of_le φ hinc_pos le_rfl
  change φ 0 + (pushUpLiftInt φ (u.val : ℤ) : ZMod n) = φ u
  rw [heq, ← homLiftInt_cast_zmod hn φ (u.val : ℤ), zmod_int_cast_natCast_val]

end Papers.arxiv_2501_01599
