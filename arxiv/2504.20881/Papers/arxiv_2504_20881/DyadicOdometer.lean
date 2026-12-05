module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.Defs
public import Papers.arxiv_2504_20881.TilingEntropy
public import PaperLib.Topology.Instances.CantorSpace

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.PiLex
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The `ℤ^d`-Dyadic Odometer, Equivariant Tilings, and the Dyadic Tiling Lemma

This module formalizes Section 3.2 of Chazottes--Kucherenko--Quas (arXiv:2504.20881):

## Main declarations

* `ZdTiling`, `ZdTiling.translate`, `IsEquivariantTiling`: Definitions 3.1--3.2 (tilings of
  $\mathbb{Z}^d$, translations $\mathsf{Tr}_{\mathbf{v}}$, and equivariant tilings).
* `ZdOdometer`, `odometerAction`, `dyadicTileOrigin`, `dyadicGridTile`, `dyadicGridTiling`,
  `isEquivariantTiling_dyadicGridTiling`: Definition 3.3 (the $\mathbb{Z}^d$-dyadic odometer on
  `Fin d → ℕ → Bool` via `PiNat.odometer` and its equivariant dyadic box tilings $\tau_n^y$).
* `odometerCoordMeasure`, `odometerMeasure`, `isFamilyMeasurePreserving_odometerAction`,
  `eq_odometerMeasure_of_invariant`, `isFamilyErgodic_odometerAction`,
  `odometerMeasure_not_isGoodZdOdometer`: unique invariant probability measure $\nu$ on the
  $\mathbb{Z}^d$-dyadic odometer and full-plane growth of dyadic tiles for $\nu$-a.e. $y$.
* `prodAction`, `IsJoining`, `IsErgodicJoining`, `isJoining_prod`, `exists_ergodicJoining`:
  product $\mathbb{Z}^d$-action on $X \times Y$ and existence of ergodic joinings.
* `isAdmissibleDyadicTile`, `dyadicScale`, `dyadicTiling`, `lem_dyadic_tiling`,
  `dyadicAnchorSet`, `dyadicBaseSet`: Lemma 3.4 (`lem:tiling`, the Dyadic Tiling Lemma) and the
  anchor partition $\{E_i\}$ used in Lemma 3.9, Lemma 3.10, and Theorem 3.6.

## Source correspondence

* Definitions 3.1--3.3 and Lemma 3.4 (`lem:tiling`) of `arXiv:2504.20881`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2504_20881

/-! ### 1. Tilings and Equivariant Tilings of `ℤ^d` (Definitions 3.1--3.2) -/

section Tilings

/-- Definition 3.1: a **tiling** of `ℤ^d` is a partition of `ℤ^d` into finite nonempty tiles. -/
@[ext]
structure ZdTiling (d : ℕ) where
  /-- The finite tile containing site `j`. -/
  tile : (Fin d → ℤ) → Finset (Fin d → ℤ)
  /-- Every site lies in its own tile. -/
  mem_tile : ∀ j, j ∈ tile j
  /-- Any two sites in the same tile determine the same tile. -/
  tile_eq_of_mem : ∀ j k, k ∈ tile j → tile k = tile j

lemma ZdTiling.tile_nonempty {d : ℕ} (t : ZdTiling d) (j : Fin d → ℤ) :
    (t.tile j).Nonempty := ⟨j, t.mem_tile j⟩

lemma ZdTiling.mem_tile_iff {d : ℕ} (t : ZdTiling d) (j k : Fin d → ℤ) :
    k ∈ t.tile j ↔ t.tile k = t.tile j :=
  ⟨t.tile_eq_of_mem j k, fun h ↦ h ▸ t.mem_tile k⟩

lemma ZdTiling.disjoint_or_eq {d : ℕ} (t : ZdTiling d) (j k : Fin d → ℤ) :
    Disjoint (t.tile j) (t.tile k) ∨ t.tile j = t.tile k := by
  by_cases h : Disjoint (t.tile j) (t.tile k)
  · exact Or.inl h
  · right
    obtain ⟨u, huj, huk⟩ := Finset.not_disjoint_iff.mp h
    exact (t.tile_eq_of_mem j u huj).symm.trans (t.tile_eq_of_mem k u huk)

/-- Translation `Tr_v(t) = {S - v : S ∈ t}` of a `ℤ^d`-tiling `t` by `v : Fin d → ℤ`. -/
def ZdTiling.translate {d : ℕ} (v : Fin d → ℤ) (t : ZdTiling d) : ZdTiling d where
  tile j := (t.tile (j + v)).image (· - v)
  mem_tile j := Finset.mem_image.mpr ⟨j + v, t.mem_tile (j + v), add_sub_cancel_right j v⟩
  tile_eq_of_mem j k hk := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    rw [sub_add_cancel, t.tile_eq_of_mem (j + v) u hu]

@[simp]
lemma ZdTiling.translate_tile {d : ℕ} (v : Fin d → ℤ) (t : ZdTiling d) (j : Fin d → ℤ) :
    (t.translate v).tile j = (t.tile (j + v)).image (· - v) := by rfl

lemma ZdTiling.translate_zero {d : ℕ} (t : ZdTiling d) : t.translate 0 = t := by
  ext j u; simp [ZdTiling.translate_tile]

lemma ZdTiling.translate_add {d : ℕ} (u v : Fin d → ℤ) (t : ZdTiling d) :
    (t.translate v).translate u = t.translate (u + v) := by
  ext j w
  simp only [ZdTiling.translate_tile, Finset.mem_image]
  exact ⟨fun ⟨a, ⟨y, hy, hya⟩, haw⟩ ↦ ⟨y, by rwa [← add_assoc], by rw [← haw, ← hya]; abel⟩,
    fun ⟨y, hy, hyw⟩ ↦ ⟨y - v, ⟨y, by rwa [add_assoc], rfl⟩, by rw [← hyw]; abel⟩⟩

/-- Definition 3.2: a map `τ : Z → ZdTiling d` is **equivariant** for a `ℤ^d`-action `T` if
`τ (T v z) = (τ z).translate v` for all `v : Fin d → ℤ` and `z : Z`. -/
def IsEquivariantTiling {Z : Type*} {d : ℕ} (T : (Fin d → ℤ) → Z → Z)
    (τ : Z → ZdTiling d) : Prop :=
  ∀ (v : Fin d → ℤ) (z : Z), τ (T v z) = (τ z).translate v

lemma isEquivariantTiling_def {Z : Type*} {d : ℕ} (T : (Fin d → ℤ) → Z → Z)
    (τ : Z → ZdTiling d) :
    IsEquivariantTiling T τ = ∀ (v : Fin d → ℤ) (z : Z), τ (T v z) = (τ z).translate v := by rfl

lemma isEquivariantTiling_iff {Z : Type*} {d : ℕ} {T : (Fin d → ℤ) → Z → Z}
    {τ : Z → ZdTiling d} :
    IsEquivariantTiling T τ ↔ ∀ (v : Fin d → ℤ) (z : Z), τ (T v z) = (τ z).translate v :=
  by exact Iff.rfl

end Tilings

/-! ### 2. Carry Laws for `PiNat.odometer` and the `ℤ^d`-Dyadic Odometer (Definition 3.3) -/

section OdometerAction

private lemma binaryPrefixVal_add_one_eq_pow_iff (n : ℕ) (x : ℕ → Bool) :
    PiNat.binaryPrefixVal n x + 1 = 2 ^ n ↔ ∀ i < n, x i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PiNat.binaryPrefixVal_succ, pow_succ]
    have hlt := PiNat.binaryPrefixVal_lt n x
    constructor
    · intro h
      have hxn : x n = true := by
        cases hx : x n
        · rw [hx] at h; simp only [Bool.cond_false, zero_mul, add_zero] at h; omega
        · rfl
      rw [hxn] at h; simp only [Bool.cond_true, one_mul] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
      · exact (ih.mp (by omega)) i hlt'
      · exact hxn
    · intro hall
      have hprev := ih.mpr fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
      rw [hall n (Nat.lt_succ_self n)]; simp only [Bool.cond_true, one_mul]; omega

private lemma binaryPrefixVal_odometer_eq (n : ℕ) (x : ℕ → Bool) :
    PiNat.binaryPrefixVal n (PiNat.odometer x) = (PiNat.binaryPrefixVal n x + 1) % 2 ^ n := by
  have hmod : PiNat.binaryPrefixVal n (PiNat.odometer x) % 2 ^ n =
      (PiNat.binaryPrefixVal n x + 1) % 2 ^ n := PiNat.binaryPrefixVal_odometer_mod n x
  rwa [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt n _)] at hmod

private lemma shift_iterate_odometer_eq (n : ℕ) (x : ℕ → Bool) :
    PiNat.shift^[n] (PiNat.odometer x) =
      if PiNat.binaryPrefixVal n x + 1 = 2 ^ n then
        PiNat.odometer (PiNat.shift^[n] x)
      else PiNat.shift^[n] x := by
  by_cases hall : PiNat.binaryPrefixVal n x + 1 = 2 ^ n
  · rw [ite_eq_left hall]
    have hlt_all := (binaryPrefixVal_add_one_eq_pow_iff n x).mp hall
    ext k; simp only [PiNat.shift_iterate_apply, PiNat.odometer_def]
    have hiff : (∀ i < k + n, x i = true) ↔ (∀ j < k, x (j + n) = true) :=
      ⟨fun h j hj ↦ h (j + n) (by omega), fun h i hi ↦ if hin : i < n then hlt_all i hin else
        by rw [show i = i - n + n by omega]; exact h (i - n) (by omega)⟩
    by_cases hk : ∀ j < k, x (j + n) = true
    · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
    · rw [ite_eq_right (fun h ↦ hk (hiff.mp h)), ite_eq_right hk]
  · rw [ite_eq_right hall]
    have hnot : ¬ ∀ i < n, x i = true := fun h ↦
      hall ((binaryPrefixVal_add_one_eq_pow_iff n x).mpr h)
    ext k; simp only [PiNat.shift_iterate_apply, PiNat.odometer_def]
    rw [ite_eq_right (fun h ↦ hnot fun i hi ↦ h i (by omega))]

private lemma binaryPrefixVal_and_shift_odometer_nat (n m : ℕ) (x : ℕ → Bool) :
    PiNat.binaryPrefixVal n ((PiNat.odometer ^ m) x) =
        (PiNat.binaryPrefixVal n x + m) % 2 ^ n ∧
      PiNat.shift^[n] ((PiNat.odometer ^ m) x) =
        (PiNat.odometer ^ ((PiNat.binaryPrefixVal n x + m) / 2 ^ n)) (PiNat.shift^[n] x) := by
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  induction m with
  | zero =>
    have hlt := PiNat.binaryPrefixVal_lt n x
    simp [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  | succ m ih =>
    rcases ih with ⟨ihb, ihs⟩
    have hstep : (PiNat.odometer ^ (m + 1)) x = PiNat.odometer ((PiNat.odometer ^ m) x) := by
      rw [pow_succ', Homeomorph.mul_apply]
    set z := (PiNat.odometer ^ m) x
    set q := (PiNat.binaryPrefixVal n x + m) / 2 ^ n
    set r := (PiNat.binaryPrefixVal n x + m) % 2 ^ n
    have hdiv : 2 ^ n * q + r = PiNat.binaryPrefixVal n x + m := Nat.div_add_mod _ _
    have hr_lt : r < 2 ^ n := Nat.mod_lt _ h2n_pos
    rw [hstep]
    constructor
    · rw [binaryPrefixVal_odometer_eq n z, ihb,
        show PiNat.binaryPrefixVal n x + (m + 1) = 2 ^ n * q + (r + 1) by omega,
        Nat.mul_add_mod]
    · rw [shift_iterate_odometer_eq n z, ihs]
      by_cases hcarry : PiNat.binaryPrefixVal n z + 1 = 2 ^ n
      · rw [ite_eq_left hcarry]
        have hq : (PiNat.binaryPrefixVal n x + (m + 1)) / 2 ^ n = q + 1 := by
          have heq : PiNat.binaryPrefixVal n x + (m + 1) = 2 ^ n * (q + 1) := by
            rw [ihb] at hcarry; rw [mul_add_one]; omega
          rw [heq, Nat.mul_div_right _ h2n_pos]
        rw [hq, pow_succ', Homeomorph.mul_apply]
      · rw [ite_eq_right hcarry]
        have hq : (PiNat.binaryPrefixVal n x + (m + 1)) / 2 ^ n = q := by
          rw [show PiNat.binaryPrefixVal n x + (m + 1) = 2 ^ n * q + (r + 1) by omega,
            Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt (by omega), add_zero]
        rw [hq]

/-- Binary prefix value and tail-shift carry law for `PiNat.odometer ^ k` (`k : ℤ`). -/
lemma binaryPrefixVal_and_shift_odometer_zpow (n : ℕ) (k : ℤ) (x : ℕ → Bool) :
    ((PiNat.binaryPrefixVal n ((PiNat.odometer ^ k) x) : ℤ) =
        ((PiNat.binaryPrefixVal n x : ℤ) + k) % (2 ^ n : ℤ)) ∧
      PiNat.shift^[n] ((PiNat.odometer ^ k) x) =
        (PiNat.odometer ^ (((PiNat.binaryPrefixVal n x : ℤ) + k) / (2 ^ n : ℤ)))
          (PiNat.shift^[n] x) := by
  have h2n_pos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  cases k with
  | ofNat m =>
    have ⟨hb, hs⟩ := binaryPrefixVal_and_shift_odometer_nat n m x
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    refine ⟨by exact_mod_cast hb, ?_⟩
    rw [← Nat.cast_add, show (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl,
      ← Int.natCast_ediv, zpow_natCast]
    exact hs
  | negSucc m =>
    set w := (PiNat.odometer ^ Int.negSucc m) x
    have hback : (PiNat.odometer ^ (m + 1)) w = x := by
      change ((PiNat.odometer ^ ((m + 1 : ℕ) : ℤ)) * (PiNat.odometer ^ Int.negSucc m)) x = x
      rw [← zpow_add, show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero]; rfl
    have ⟨hb, hs⟩ := binaryPrefixVal_and_shift_odometer_nat n (m + 1) w
    rw [hback] at hb hs
    set q : ℤ := ((PiNat.binaryPrefixVal n x : ℤ) + Int.negSucc m) / (2 ^ n : ℤ)
    set r : ℤ := ((PiNat.binaryPrefixVal n x : ℤ) + Int.negSucc m) % (2 ^ n : ℤ)
    have hdiv : (2 ^ n : ℤ) * q + r = (PiNat.binaryPrefixVal n x : ℤ) + Int.negSucc m :=
      Int.mul_ediv_add_emod _ _
    have hdiv_w : (2 ^ n : ℤ) * (((PiNat.binaryPrefixVal n w + (m + 1)) / 2 ^ n : ℕ) : ℤ) +
        (PiNat.binaryPrefixVal n x : ℤ) = (PiNat.binaryPrefixVal n w : ℤ) + (m + 1 : ℤ) := by
      have := Nat.div_add_mod (PiNat.binaryPrefixVal n w + (m + 1)) (2 ^ n)
      rw [← hb] at this; exact_mod_cast this
    have hbw_lt : (PiNat.binaryPrefixVal n w : ℤ) < (2 ^ n : ℤ) := by
      exact_mod_cast PiNat.binaryPrefixVal_lt n w
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ h2n_pos.ne'
    have hr_lt : r < (2 ^ n : ℤ) := Int.emod_lt_of_pos _ h2n_pos
    have hq_rel : -(((PiNat.binaryPrefixVal n w + (m + 1)) / 2 ^ n : ℕ) : ℤ) = q := by
      have hdiff : (2 ^ n : ℤ) * (q + ((PiNat.binaryPrefixVal n w + (m + 1)) / 2 ^ n : ℕ)) =
          (PiNat.binaryPrefixVal n w : ℤ) - r := by
        have hneg : Int.negSucc m = -(m + 1 : ℤ) := rfl; linarith
      have h0 : q + ((PiNat.binaryPrefixVal n w + (m + 1)) / 2 ^ n : ℕ) = 0 := by
        nlinarith [Int.natCast_nonneg (PiNat.binaryPrefixVal n w)]
      omega
    have hbw_eq : (PiNat.binaryPrefixVal n w : ℤ) = r := by
      have hneg : Int.negSucc m = -(m + 1 : ℤ) := rfl; nlinarith
    refine ⟨hbw_eq, ?_⟩
    rw [← hq_rel, zpow_neg, zpow_natCast, hs, ← Homeomorph.mul_apply, inv_mul_cancel,
      Homeomorph.one_apply]

lemma binaryPrefixVal_odometer_zpow (n : ℕ) (k : ℤ) (x : ℕ → Bool) :
    (PiNat.binaryPrefixVal n ((PiNat.odometer ^ k) x) : ℤ) =
      ((PiNat.binaryPrefixVal n x : ℤ) + k) % (2 ^ n : ℤ) :=
  (binaryPrefixVal_and_shift_odometer_zpow n k x).1

lemma shift_iterate_odometer_zpow (n : ℕ) (k : ℤ) (x : ℕ → Bool) :
    PiNat.shift^[n] ((PiNat.odometer ^ k) x) =
      (PiNat.odometer ^ (((PiNat.binaryPrefixVal n x : ℤ) + k) / (2 ^ n : ℤ)))
        (PiNat.shift^[n] x) :=
  (binaryPrefixVal_and_shift_odometer_zpow n k x).2

/-- The dyadic odometer `PiNat.odometer` is aperiodic: `(PiNat.odometer ^ k) x = x` iff `k = 0`. -/
lemma odometer_zpow_eq_self_iff {k : ℤ} {x : ℕ → Bool} :
    (PiNat.odometer ^ k) x = x ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hk
  let m : ℕ := k.natAbs + 1
  have hpow_gt : k.natAbs < 2 ^ m := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have hval := congrArg (fun z ↦ (PiNat.binaryPrefixVal m z : ℤ)) h
  rw [binaryPrefixVal_odometer_zpow m k x] at hval
  have hlt : (PiNat.binaryPrefixVal m x : ℤ) < (2 ^ m : ℤ) := by
    exact_mod_cast PiNat.binaryPrefixVal_lt m x
  have hmod : ((PiNat.binaryPrefixVal m x : ℤ) + k) ≡
      (PiNat.binaryPrefixVal m x : ℤ) [ZMOD (2 ^ m : ℤ)] := by
    change _ % _ = _ % _; rw [hval, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
  have hdvd : (2 ^ m : ℤ) ∣ k := by
    have h1 := Int.modEq_iff_dvd.mp hmod.symm
    simpa only [add_sub_cancel_left] using h1
  have hle : 2 ^ m ≤ k.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd)
  omega

/-- Definition 3.3: the `ℤ^d`-dyadic odometer phase space `Y = (ℕ → Bool)^d`. -/
abbrev ZdOdometer (d : ℕ) := Fin d → (ℕ → Bool)

/-- Definition 3.3: the coordinatewise `ℤ^d`-action `T_Y^v(y) = (ι^{v_1}(y_1), …, ι^{v_d}(y_d))`. -/
def odometerAction {d : ℕ} (v : Fin d → ℤ) (y : ZdOdometer d) : ZdOdometer d :=
  fun r ↦ (PiNat.odometer ^ v r) (y r)

lemma odometerAction_def {d : ℕ} (v : Fin d → ℤ) (y : ZdOdometer d) :
    odometerAction v y = fun r ↦ (PiNat.odometer ^ v r) (y r) := by rfl

@[simp]
lemma odometerAction_apply {d : ℕ} (v : Fin d → ℤ) (y : ZdOdometer d) (r : Fin d) :
    odometerAction v y r = (PiNat.odometer ^ v r) (y r) := by rfl

@[simp]
lemma odometerAction_zero {d : ℕ} (y : ZdOdometer d) : odometerAction 0 y = y := by
  ext r; simp [odometerAction_apply]

lemma odometerAction_add {d : ℕ} (u v : Fin d → ℤ) (y : ZdOdometer d) :
    odometerAction (u + v) y = odometerAction u (odometerAction v y) := by
  ext r; simp only [odometerAction_apply, Pi.add_apply, zpow_add, Homeomorph.mul_apply]

lemma continuous_odometerAction {d : ℕ} (v : Fin d → ℤ) :
    Continuous (odometerAction (d := d) v) :=
  continuous_pi fun r ↦ (PiNat.odometer ^ v r).continuous.comp (continuous_apply r)

lemma measurable_odometerAction {d : ℕ} (v : Fin d → ℤ) :
    Measurable (odometerAction (d := d) v) :=
  (continuous_odometerAction v).measurable

/-- Anchor (coordinatewise minimum) of the level-`n` dyadic tile containing `j` at `y`. -/
def dyadicTileOrigin {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) : Fin d → ℤ :=
  fun r ↦ j r - (PiNat.binaryPrefixVal n ((PiNat.odometer ^ j r) (y r)) : ℤ)

lemma dyadicTileOrigin_def {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) :
    dyadicTileOrigin n y j =
      fun r ↦ j r - (PiNat.binaryPrefixVal n ((PiNat.odometer ^ j r) (y r)) : ℤ) := by rfl

lemma dyadicTileOrigin_eq_div {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) (r : Fin d) :
    dyadicTileOrigin n y j r =
      (2 ^ n : ℤ) * (((PiNat.binaryPrefixVal n (y r) : ℤ) + j r) / (2 ^ n : ℤ)) -
        (PiNat.binaryPrefixVal n (y r) : ℤ) := by
  rw [dyadicTileOrigin_def]; dsimp only
  rw [binaryPrefixVal_odometer_zpow n (j r) (y r)]
  linarith [Int.mul_ediv_add_emod ((PiNat.binaryPrefixVal n (y r) : ℤ) + j r) (2 ^ n : ℤ)]

lemma dyadicTileOrigin_zero_eq_zero_iff {d : ℕ} (n : ℕ) (y : ZdOdometer d) :
    dyadicTileOrigin n y 0 = 0 ↔ ∀ r : Fin d, ∀ m < n, y r m = false := by
  simp only [dyadicTileOrigin_def, Pi.zero_apply, zpow_zero, Homeomorph.one_apply, zero_sub,
    funext_iff, neg_eq_zero, Int.natCast_eq_zero]
  refine forall_congr' fun r ↦ ?_
  have h0 : PiNat.binaryPrefixVal n (fun _ ↦ false) = 0 := by simp [PiNat.binaryPrefixVal_def]
  rw [← h0, PiNat.binaryPrefixVal_eq_iff]

lemma dyadicTileOrigin_odometerAction {d : ℕ} (n : ℕ) (v : Fin d → ℤ) (y : ZdOdometer d)
    (j : Fin d → ℤ) :
    dyadicTileOrigin n (odometerAction v y) j = dyadicTileOrigin n y (j + v) - v := by
  ext r; simp only [dyadicTileOrigin_def, odometerAction_apply, Pi.sub_apply, Pi.add_apply]
  rw [← Homeomorph.mul_apply, ← zpow_add]; omega

/-- Level-`n` dyadic grid tile `τ_n^y(j)` of side `2^n` containing `j` (Definition 3.3). -/
def dyadicGridTile {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (ergBox d (2 ^ n)).image (· + dyadicTileOrigin n y j)

lemma dyadicGridTile_def {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) :
    dyadicGridTile n y j = (ergBox d (2 ^ n)).image (· + dyadicTileOrigin n y j) := by rfl

lemma mem_dyadicGridTile_iff_ediv {d : ℕ} {n : ℕ} {y : ZdOdometer d} {j k : Fin d → ℤ} :
    k ∈ dyadicGridTile n y j ↔
      ∀ r : Fin d,
        ((PiNat.binaryPrefixVal n (y r) : ℤ) + k r) / (2 ^ n : ℤ) =
          ((PiNat.binaryPrefixVal n (y r) : ℤ) + j r) / (2 ^ n : ℤ) := by
  have h2n_pos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  simp only [dyadicGridTile_def, Finset.mem_image, mem_ergBox]
  constructor
  · rintro ⟨w, hw, rfl⟩ r
    simp only [Pi.add_apply, dyadicTileOrigin_eq_div n y j r]
    have hwr := hw r; push_cast at hwr
    rw [show (PiNat.binaryPrefixVal n (y r) : ℤ) +
        (w r + ((2 ^ n : ℤ) * (((PiNat.binaryPrefixVal n (y r) : ℤ) + j r) / (2 ^ n : ℤ)) -
          (PiNat.binaryPrefixVal n (y r) : ℤ))) =
        (2 ^ n : ℤ) * (((PiNat.binaryPrefixVal n (y r) : ℤ) + j r) / (2 ^ n : ℤ)) + w r by ring,
      Int.mul_add_ediv_left _ _ h2n_pos.ne', Int.ediv_eq_zero_of_lt hwr.1 hwr.2, add_zero]
  · intro hdiv
    refine ⟨k - dyadicTileOrigin n y j, fun r ↦ ?_, sub_add_cancel _ _⟩
    simp only [Pi.sub_apply, dyadicTileOrigin_eq_div n y j r, ← hdiv r]
    have hmod := Int.mul_ediv_add_emod ((PiNat.binaryPrefixVal n (y r) : ℤ) + k r) (2 ^ n : ℤ)
    have hnn := Int.emod_nonneg ((PiNat.binaryPrefixVal n (y r) : ℤ) + k r) h2n_pos.ne'
    have hlt := Int.emod_lt_of_pos ((PiNat.binaryPrefixVal n (y r) : ℤ) + k r) h2n_pos
    push_cast; omega

/-- Agreement characterization of `dyadicGridTile` (Definition 3.3): `k ∈ τ_n^y(j)` iff
`ι^{k_r}(y_r)` and `ι^{j_r}(y_r)` agree at all coordinates `m ≥ n` for every `r : Fin d`. -/
theorem mem_dyadicGridTile_iff_tail {d : ℕ} {n : ℕ} {y : ZdOdometer d} {j k : Fin d → ℤ} :
    k ∈ dyadicGridTile n y j ↔
      ∀ r : Fin d, ∀ m ≥ n,
        (PiNat.odometer ^ k r) (y r) m = (PiNat.odometer ^ j r) (y r) m := by
  rw [mem_dyadicGridTile_iff_ediv]
  refine forall_congr' fun r ↦ ?_
  have hsh : (∀ m ≥ n, (PiNat.odometer ^ k r) (y r) m = (PiNat.odometer ^ j r) (y r) m) ↔
      PiNat.shift^[n] ((PiNat.odometer ^ k r) (y r)) =
        PiNat.shift^[n] ((PiNat.odometer ^ j r) (y r)) := by
    rw [funext_iff]
    refine ⟨fun h m ↦ by
        simpa only [PiNat.shift_iterate_apply] using h (m + n) (Nat.le_add_left _ _),
      fun h m hm ↦ ?_⟩
    have := h (m - n); simp only [PiNat.shift_iterate_apply] at this
    rwa [Nat.sub_add_cancel hm] at this
  rw [hsh, shift_iterate_odometer_zpow, shift_iterate_odometer_zpow]
  set qk : ℤ := ((PiNat.binaryPrefixVal n (y r) : ℤ) + k r) / (2 ^ n : ℤ)
  set qj : ℤ := ((PiNat.binaryPrefixVal n (y r) : ℤ) + j r) / (2 ^ n : ℤ)
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hdiff : (PiNat.odometer ^ (qk - qj)) (PiNat.shift^[n] (y r)) = PiNat.shift^[n] (y r) := by
    rw [sub_eq_add_neg, add_comm, zpow_add, Homeomorph.mul_apply, h, ← Homeomorph.mul_apply,
      ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  exact sub_eq_zero.mp (odometer_zpow_eq_self_iff.mp hdiff)

@[simp]
lemma dyadicGridTile_zero {d : ℕ} (y : ZdOdometer d) (j : Fin d → ℤ) :
    dyadicGridTile 0 y j = {j} := by
  ext k
  rw [mem_dyadicGridTile_iff_ediv, Finset.mem_singleton, funext_iff]
  simp

lemma card_dyadicGridTile {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) :
    (dyadicGridTile n y j).card = (2 ^ n) ^ d := by
  rw [dyadicGridTile_def, Finset.card_image_of_injective _ (add_left_injective _), card_ergBox]

lemma dyadicGridTile_mono {d : ℕ} {m n : ℕ} (hmn : m ≤ n) (y : ZdOdometer d) (j : Fin d → ℤ) :
    dyadicGridTile m y j ⊆ dyadicGridTile n y j := fun _ hk ↦
  mem_dyadicGridTile_iff_tail.mpr fun r l hl ↦ mem_dyadicGridTile_iff_tail.mp hk r l (hmn.trans hl)

lemma dyadicGridTile_eq_of_mem {d : ℕ} {n : ℕ} {y : ZdOdometer d} {j k : Fin d → ℤ}
    (hk : k ∈ dyadicGridTile n y j) : dyadicGridTile n y k = dyadicGridTile n y j := by
  ext u; rw [mem_dyadicGridTile_iff_tail, mem_dyadicGridTile_iff_tail]
  exact forall_congr' fun r ↦ forall_congr' fun m ↦ forall_congr' fun hm ↦ by
    rw [mem_dyadicGridTile_iff_tail.mp hk r m hm]

lemma dyadicTileOrigin_eq_of_mem {d : ℕ} {n : ℕ} {y : ZdOdometer d} {j k : Fin d → ℤ}
    (hk : k ∈ dyadicGridTile n y j) : dyadicTileOrigin n y k = dyadicTileOrigin n y j := by
  ext r; rw [dyadicTileOrigin_eq_div, dyadicTileOrigin_eq_div, mem_dyadicGridTile_iff_ediv.mp hk r]

lemma dyadicTileOrigin_mem_dyadicGridTile {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) :
    dyadicTileOrigin n y j ∈ dyadicGridTile n y j :=
  Finset.mem_image.mpr ⟨0, zero_mem_ergBox (Nat.two_pow_pos n), zero_add _⟩

lemma dyadicTileOrigin_le {d : ℕ} {n : ℕ} {y : ZdOdometer d} {j u : Fin d → ℤ}
    (hu : u ∈ dyadicGridTile n y j) (r : Fin d) : dyadicTileOrigin n y j r ≤ u r := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  have := (mem_ergBox.mp hw) r; simp only [Pi.add_apply]; omega

lemma dyadicGridTile_subset_statBox {d : ℕ} (n : ℕ) (y : ZdOdometer d) :
    dyadicGridTile n y 0 ⊆ statBox d (2 ^ n) := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  rw [mem_statBox]; intro r
  have hwr := (mem_ergBox.mp hw) r
  have hbr : (PiNat.binaryPrefixVal n (y r) : ℤ) < (2 ^ n : ℤ) := by
    exact_mod_cast PiNat.binaryPrefixVal_lt n (y r)
  simp only [Pi.add_apply, dyadicTileOrigin_def, Pi.zero_apply, zpow_zero, Homeomorph.one_apply,
    zero_sub]
  push_cast at hwr ⊢; omega

/-- The level-`n` dyadic grid tiling `τ_n^y` of `ℤ^d` (Definition 3.3). -/
def dyadicGridTiling {d : ℕ} (n : ℕ) (y : ZdOdometer d) : ZdTiling d where
  tile j := dyadicGridTile n y j
  mem_tile _ := mem_dyadicGridTile_iff_tail.mpr fun _ _ _ ↦ rfl
  tile_eq_of_mem _ _ hk := dyadicGridTile_eq_of_mem hk

lemma dyadicGridTiling_tile {d : ℕ} (n : ℕ) (y : ZdOdometer d) (j : Fin d → ℤ) :
    (dyadicGridTiling n y).tile j = dyadicGridTile n y j := by rfl

/-- Each level-`n` dyadic grid tiling `τ_n` is equivariant for `odometerAction`. -/
theorem isEquivariantTiling_dyadicGridTiling {d : ℕ} (n : ℕ) :
    IsEquivariantTiling (odometerAction (d := d)) (dyadicGridTiling n) := by
  intro v y; ext j u
  simp only [dyadicGridTiling_tile, ZdTiling.translate_tile, dyadicGridTile_def,
    dyadicTileOrigin_odometerAction, Finset.mem_image]
  exact ⟨fun ⟨w, hw, hwu⟩ ↦ ⟨w + dyadicTileOrigin n y (j + v), ⟨w, hw, rfl⟩,
      by rw [← hwu]; abel⟩,
    fun ⟨a, ⟨w, hw, hwa⟩, hau⟩ ↦ ⟨w, hw, by rw [← hau, ← hwa]; abel⟩⟩

end OdometerAction

/-! ### 3. Unique Invariant Measure `odometerMeasure` and Full-Plane Growth -/

section OdometerMeasure

/-- Uniform Bernoulli`(1/2, 1/2)` probability measure on `Bool`. -/
def boolUniformMeasure : Measure Bool := ((2 : ℝ≥0∞)⁻¹) • Measure.count

lemma boolUniformMeasure_def : boolUniformMeasure = ((2 : ℝ≥0∞)⁻¹) • Measure.count := by rfl

instance instIsProbabilityMeasureBoolUniform : IsProbabilityMeasure boolUniformMeasure := ⟨by
  rw [boolUniformMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  simp [ENNReal.inv_mul_cancel]⟩

lemma boolUniformMeasure_singleton (b : Bool) : boolUniformMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [boolUniformMeasure_def]

/-- Product Bernoulli`(1/2, 1/2)` Haar probability measure on Cantor space `ℕ → Bool`. -/
def odometerCoordMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ boolUniformMeasure)

lemma odometerCoordMeasure_def :
    odometerCoordMeasure = Measure.infinitePi (fun _ : ℕ ↦ boolUniformMeasure) := by rfl

instance instIsProbabilityMeasureOdometerCoord : IsProbabilityMeasure odometerCoordMeasure := by
  rw [odometerCoordMeasure_def]; infer_instance

/-- The unique invariant probability measure `ν` on the `ℤ^d`-dyadic odometer `ZdOdometer d`. -/
def odometerMeasure (d : ℕ) : Measure (ZdOdometer d) :=
  Measure.pi (fun _ : Fin d ↦ odometerCoordMeasure)

lemma odometerMeasure_def (d : ℕ) :
    odometerMeasure d = Measure.pi (fun _ : Fin d ↦ odometerCoordMeasure) := by rfl

instance instIsProbabilityMeasureOdometer (d : ℕ) : IsProbabilityMeasure (odometerMeasure d) := by
  rw [odometerMeasure_def]; infer_instance

private def boolPrefixCyl (n : ℕ) (w : Fin n → Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin n, x i.1 = w i}

private lemma measurableSet_boolPrefixCyl (n : ℕ) (w : Fin n → Bool) :
    MeasurableSet (boolPrefixCyl n w) := by
  rw [show boolPrefixCyl n w = ⋂ i : Fin n, (fun x : ℕ → Bool ↦ x i.1) ⁻¹' {w i} by
    ext x; simp [boolPrefixCyl]]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 MeasurableSet.of_discrete

private lemma odometerCoordMeasure_boolPrefixCyl (n : ℕ) (w : Fin n → Bool) :
    odometerCoordMeasure (boolPrefixCyl n w) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  have heq : boolPrefixCyl n w =
      Set.pi (Finset.range n : Set ℕ) (fun i ↦ if hi : i < n then {w ⟨i, hi⟩} else Set.univ) := by
    ext x
    simp only [boolPrefixCyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h ⟨i, hi⟩ ↦ by simpa [hi] using h i hi⟩
  rw [heq, odometerCoordMeasure_def, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ boolUniformMeasure)
    (s := Finset.range n) (t := fun i ↦ if hi : i < n then {w ⟨i, hi⟩} else Set.univ)
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : ∏ i ∈ Finset.range n,
      boolUniformMeasure (if hi : i < n then {w ⟨i, hi⟩} else Set.univ) =
      ∏ _i ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [Finset.mem_range.mp hi, boolUniformMeasure_singleton]
  rw [hprod, Finset.prod_const, Finset.card_range]

private lemma preimage_odometer_boolPrefixCyl (n : ℕ) (w : Fin n → Bool) :
    ∃ w' : Fin n → Bool, PiNat.odometer ⁻¹' boolPrefixCyl n w = boolPrefixCyl n w' := by
  let extW : ℕ → Bool := fun i ↦ if hi : i < n then w ⟨i, hi⟩ else false
  let y₀ : ℕ → Bool := PiNat.odometer.symm extW
  refine ⟨fun i ↦ y₀ i.1, ?_⟩
  ext x; simp only [Set.mem_preimage, boolPrefixCyl, Set.mem_ofPred_eq]
  have hiff1 : (∀ i : Fin n, PiNat.odometer x i.1 = w i) ↔
      PiNat.binaryPrefixVal n (PiNat.odometer x) = PiNat.binaryPrefixVal n extW := by
    rw [PiNat.binaryPrefixVal_eq_iff]
    exact ⟨fun h i hi ↦ by simpa [extW, hi] using h ⟨i, hi⟩,
      fun h ⟨i, hi⟩ ↦ by simpa [extW, hi] using h i hi⟩
  have hiff2 : (∀ i : Fin n, x i.1 = y₀ i.1) ↔
      PiNat.binaryPrefixVal n x = PiNat.binaryPrefixVal n y₀ := by
    rw [PiNat.binaryPrefixVal_eq_iff]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h ⟨i, hi⟩ ↦ h i hi⟩
  rw [hiff1, hiff2]
  have h1 := PiNat.binaryPrefixVal_odometer_mod n x
  have h2 := PiNat.binaryPrefixVal_odometer_mod n y₀
  rw [PiNat.odometer.apply_symm_apply extW] at h2
  constructor
  · intro h; rw [h] at h1
    have hcon : PiNat.binaryPrefixVal n x % 2 ^ n = PiNat.binaryPrefixVal n y₀ % 2 ^ n :=
      Nat.ModEq.add_right_cancel' 1 (h1.symm.trans h2)
    rwa [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt n _),
      Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt n _)] at hcon
  · intro h; rw [h] at h1
    have hcon : PiNat.binaryPrefixVal n (PiNat.odometer x) % 2 ^ n =
        PiNat.binaryPrefixVal n extW % 2 ^ n := h1.trans h2.symm
    rwa [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt n _),
      Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt n _)] at hcon

private lemma measurePreserving_odometer_coord :
    MeasurePreserving PiNat.odometer odometerCoordMeasure odometerCoordMeasure := by
  classical
  have hmeas : Measurable (PiNat.odometer : (ℕ → Bool) → ℕ → Bool) :=
    PiNat.odometer.continuous.measurable
  refine ⟨hmeas, ext_of_generate_finite (MeasureTheory.measurableCylinders fun _ : ℕ ↦ Bool)
    (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : ℕ ↦ Bool)).symm
    MeasureTheory.isPiSystem_measurableCylinders ?_ (by
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ])⟩
  intro s hs
  obtain ⟨Λ, S, -, rfl⟩ := (MeasureTheory.mem_measurableCylinders _).mp hs
  let N : ℕ := 1 + Λ.sup id
  have hΛsub : ∀ i ∈ Λ, i < N := fun i hi ↦ Nat.lt_one_add_iff.mpr (Finset.le_sup (f := id) hi)
  let W : Finset (Fin N → Bool) := Finset.univ.filter fun w ↦
    (fun j : Λ ↦ w ⟨j.1, hΛsub j.1 j.2⟩) ∈ S
  have hcyl : MeasureTheory.cylinder (α := fun _ : ℕ ↦ Bool) Λ S =
      ⋃ w ∈ W, boolPrefixCyl N w := by
    ext x
    simp only [MeasureTheory.mem_cylinder, Set.mem_iUnion, exists_prop, Finset.mem_filter,
      Finset.mem_univ, true_and, boolPrefixCyl, Set.mem_ofPred_eq, W]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i.1, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ by
        have hfun : Λ.restrict x = (fun j : Λ ↦ w ⟨j.1, hΛsub j.1 j.2⟩) :=
          funext fun j ↦ hxw ⟨j.1, hΛsub j.1 j.2⟩
        rwa [hfun]⟩
  have hdisj : (W : Set (Fin N → Bool)).PairwiseDisjoint (boolPrefixCyl N) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (funext fun i ↦ (h1 i).symm.trans (h2 i))
  have hcyl_meas : MeasurableSet (MeasureTheory.cylinder (α := fun _ : ℕ ↦ Bool) Λ S) :=
    hcyl ▸ Finset.measurableSet_biUnion W fun w _ ↦ measurableSet_boolPrefixCyl N w
  rw [Measure.map_apply hmeas hcyl_meas, hcyl, Set.preimage_iUnion₂]
  rw [measure_biUnion_finset (fun w₁ hw₁ w₂ hw₂ hne ↦ (hdisj hw₁ hw₂ hne).preimage _)
      (fun w _ ↦ hmeas (measurableSet_boolPrefixCyl N w)),
    measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_boolPrefixCyl N w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  obtain ⟨w', hw'⟩ := preimage_odometer_boolPrefixCyl N w
  rw [hw', odometerCoordMeasure_boolPrefixCyl, odometerCoordMeasure_boolPrefixCyl]

private lemma measurePreserving_odometer_zpow_coord (k : ℤ) :
    MeasurePreserving (PiNat.odometer ^ k) odometerCoordMeasure odometerCoordMeasure := by
  have hmp1 := measurePreserving_odometer_coord
  have hmpsymm : MeasurePreserving PiNat.odometer.symm odometerCoordMeasure odometerCoordMeasure :=
    ⟨PiNat.odometer.symm.continuous.measurable, by
      conv_lhs => rw [← hmp1.map_eq]
      rw [Measure.map_map PiNat.odometer.symm.continuous.measurable hmp1.measurable,
        show PiNat.odometer.symm ∘ PiNat.odometer = id from funext PiNat.odometer.symm_apply_apply,
        Measure.map_id]⟩
  induction k using Int.induction_on with
  | zero => exact (MeasurePreserving.id odometerCoordMeasure)
  | succ m ih =>
    have heq : ⇑(PiNat.odometer ^ ((m : ℤ) + 1)) =
        PiNat.odometer ∘ ⇑(PiNat.odometer ^ (m : ℤ)) := by
      ext x; rw [add_comm, zpow_add, zpow_one]; rfl
    rw [heq]; exact hmp1.comp ih
  | pred m ih =>
    have heq : ⇑(PiNat.odometer ^ (-(m : ℤ) - 1)) =
        PiNat.odometer.symm ∘ ⇑(PiNat.odometer ^ (-(m : ℤ))) := by
      ext x; rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [heq]; exact hmpsymm.comp ih

/-- `odometerMeasure d` is invariant under the `ℤ^d`-dyadic odometer action `odometerAction`. -/
theorem isFamilyMeasurePreserving_odometerAction (d : ℕ) :
    IsFamilyMeasurePreserving (odometerAction (d := d)) (odometerMeasure d) := fun v ↦
  MeasureTheory.measurePreserving_pi (fun _ : Fin d ↦ odometerCoordMeasure)
    (fun _ : Fin d ↦ odometerCoordMeasure) (fun r ↦ measurePreserving_odometer_zpow_coord (v r))

private def zdPrefixCyl {d : ℕ} (n : ℕ) (w : Fin d → Fin n → Bool) : Set (ZdOdometer d) :=
  Set.univ.pi fun r ↦ boolPrefixCyl n (w r)

private lemma measurableSet_zdPrefixCyl {d : ℕ} (n : ℕ) (w : Fin d → Fin n → Bool) :
    MeasurableSet (zdPrefixCyl n w) :=
  MeasurableSet.univ_pi fun r ↦ measurableSet_boolPrefixCyl n (w r)

private lemma odometerMeasure_zdPrefixCyl {d : ℕ} (n : ℕ) (w : Fin d → Fin n → Bool) :
    odometerMeasure d (zdPrefixCyl n w) = (((2 : ℝ≥0∞) ^ n) ^ d)⁻¹ := by
  rw [odometerMeasure_def, zdPrefixCyl, Measure.pi_pi]
  simp_rw [odometerCoordMeasure_boolPrefixCyl]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow, ← ENNReal.inv_pow]

private lemma exists_shift_zdPrefixCyl {d : ℕ} (n : ℕ) (w₁ w₂ : Fin d → Fin n → Bool) :
    ∃ v : Fin d → ℤ, odometerAction v ⁻¹' zdPrefixCyl n w₂ = zdPrefixCyl n w₁ := by
  let extW : (Fin n → Bool) → ℕ → Bool := fun u i ↦ if hi : i < n then u ⟨i, hi⟩ else false
  let v : Fin d → ℤ := fun r ↦
    (PiNat.binaryPrefixVal n (extW (w₂ r)) : ℤ) - (PiNat.binaryPrefixVal n (extW (w₁ r)) : ℤ)
  refine ⟨v, ?_⟩
  ext y
  simp only [Set.mem_preimage, zdPrefixCyl, Set.mem_univ_pi, odometerAction_apply, boolPrefixCyl,
    Set.mem_ofPred_eq]
  refine forall_congr' fun r ↦ ?_
  have hiff : ∀ (z : ℕ → Bool) (u : Fin n → Bool),
      (∀ i : Fin n, z i.1 = u i) ↔
        (PiNat.binaryPrefixVal n z : ℤ) = (PiNat.binaryPrefixVal n (extW u) : ℤ) := fun z u ↦ by
    rw [Int.ofNat_inj, PiNat.binaryPrefixVal_eq_iff]
    exact ⟨fun h i hi ↦ by simpa [extW, hi] using h ⟨i, hi⟩,
      fun h ⟨i, hi⟩ ↦ by simpa [extW, hi] using h i hi⟩
  rw [hiff _ (w₂ r), hiff _ (w₁ r), binaryPrefixVal_odometer_zpow n (v r) (y r)]
  have h1_lt : (PiNat.binaryPrefixVal n (extW (w₁ r)) : ℤ) < (2 ^ n : ℤ) := by
    exact_mod_cast PiNat.binaryPrefixVal_lt n _
  have h2_lt : (PiNat.binaryPrefixVal n (extW (w₂ r)) : ℤ) < (2 ^ n : ℤ) := by
    exact_mod_cast PiNat.binaryPrefixVal_lt n _
  have hy_lt : (PiNat.binaryPrefixVal n (y r) : ℤ) < (2 ^ n : ℤ) := by
    exact_mod_cast PiNat.binaryPrefixVal_lt n _
  constructor
  · intro h
    have hcon : ((PiNat.binaryPrefixVal n (y r) : ℤ) + v r) ≡
        (PiNat.binaryPrefixVal n (extW (w₂ r)) : ℤ) [ZMOD (2 ^ n : ℤ)] := by
      change _ % _ = _ % _; rw [h, Int.emod_eq_of_lt (Int.natCast_nonneg _) h2_lt]
    have hdvd : (2 ^ n : ℤ) ∣
        ((PiNat.binaryPrefixVal n (y r) : ℤ) - (PiNat.binaryPrefixVal n (extW (w₁ r)) : ℤ)) := by
      have hsub := Int.modEq_iff_dvd.mp hcon.symm
      convert hsub using 1; simp only [v]; ring
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t = 0 := by
      have h1nn : (0 : ℤ) ≤ PiNat.binaryPrefixVal n (extW (w₁ r)) := Int.natCast_nonneg _
      have hynn : (0 : ℤ) ≤ PiNat.binaryPrefixVal n (y r) := Int.natCast_nonneg _
      nlinarith
    rw [ht0, mul_zero] at ht; omega
  · intro h
    rw [h]; simp only [v, add_sub_cancel]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) h2_lt

/-- **Unique ergodicity of the `ℤ^d`-dyadic odometer**: `odometerMeasure d` is the unique
`odometerAction`-invariant probability measure on `ZdOdometer d`. -/
theorem eq_odometerMeasure_of_invariant {d : ℕ} {ν : Measure (ZdOdometer d)}
    [IsProbabilityMeasure ν] (hν : IsFamilyMeasurePreserving (odometerAction (d := d)) ν) :
    ν = odometerMeasure d := by
  classical
  have hcyl_eq : ∀ (n : ℕ) (w : Fin d → Fin n → Bool),
      ν (zdPrefixCyl n w) = odometerMeasure d (zdPrefixCyl n w) := by
    intro n w
    have hconst : ∀ w' : Fin d → Fin n → Bool, ν (zdPrefixCyl n w') = ν (zdPrefixCyl n w) := by
      intro w'; obtain ⟨v, hv⟩ := exists_shift_zdPrefixCyl n w' w
      rw [← hv, (hν v).measure_preimage (measurableSet_zdPrefixCyl n w).nullMeasurableSet]
    have hcov : (⋃ w' : Fin d → Fin n → Bool, zdPrefixCyl n w') = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, zdPrefixCyl, Set.mem_univ_pi,
        boolPrefixCyl, Set.mem_ofPred_eq]
      exact ⟨fun r i ↦ y r i.1, fun _ _ ↦ rfl⟩
    have hdisj : Pairwise (Disjoint on fun w' : Fin d → Fin n → Bool ↦ zdPrefixCyl n w') :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (funext fun r ↦ funext fun i ↦ (h1 r (Set.mem_univ r) i).symm.trans
          (h2 r (Set.mem_univ r) i))
    have hsum1 : (∑ w' : Fin d → Fin n → Bool, ν (zdPrefixCyl n w')) = 1 := by
      rw [← measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj hne)
          (fun w' _ ↦ measurableSet_zdPrefixCyl n w')]
      have hcov' : (⋃ w' ∈ (Finset.univ : Finset (Fin d → Fin n → Bool)), zdPrefixCyl n w') =
          Set.univ := by simpa using hcov
      rw [hcov', measure_univ]
    simp_rw [hconst] at hsum1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat] at hsum1
    have hne0 : (((2 : ℝ≥0∞) ^ n) ^ d) ≠ 0 := by positivity
    have htop : (((2 : ℝ≥0∞) ^ n) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp))
    rw [odometerMeasure_zdPrefixCyl]
    calc
      ν (zdPrefixCyl n w) = (((2 : ℝ≥0∞) ^ n) ^ d)⁻¹ * ((((2 : ℝ≥0∞) ^ n) ^ d) *
          ν (zdPrefixCyl n w)) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 htop, one_mul]
      _ = (((2 : ℝ≥0∞) ^ n) ^ d)⁻¹ := by rw [hsum1, mul_one]
  let C : Set (Set (ZdOdometer d)) :=
    {s | ∃ f : Fin d → Set (ℕ → Bool),
      (∀ r, f r ∈ MeasureTheory.measurableCylinders (fun _ : ℕ ↦ Bool)) ∧ s = Set.univ.pi f}
  refine ext_of_generate_finite C ?_ ?_ ?_ (by simp)
  · refine le_antisymm (iSup_le fun r ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · have hcoord : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) =
          MeasurableSpace.generateFrom (MeasureTheory.measurableCylinders fun _ : ℕ ↦ Bool) :=
        (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : ℕ ↦ Bool)).symm
      change MeasurableSpace.comap (fun y : ZdOdometer d ↦ y r) MeasurableSpace.pi ≤ _
      rw [hcoord, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨fun j ↦ if j = r then t else Set.univ, fun j ↦ ?_, ?_⟩
      · by_cases hj : j = r
        · simpa [hj] using ht
        · simpa [hj] using MeasureTheory.univ_mem_measurableCylinders (α := fun _ : ℕ ↦ Bool)
      · ext y; simp only [Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun h j ↦ by by_cases hj : j = r <;> simp [hj, h], fun h ↦ by simpa using h r⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact MeasurableSet.univ_pi fun r ↦
        (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : ℕ ↦ Bool)).symm ▸
          MeasurableSpace.measurableSet_generateFrom (hf r)
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ ⟨y, hy₁, hy₂⟩
    exact ⟨fun r ↦ f₁ r ∩ f₂ r, fun r ↦ MeasureTheory.isPiSystem_measurableCylinders
      (f₁ r) (hf₁ r) (f₂ r) (hf₂ r) ⟨y r, hy₁ r (Set.mem_univ r), hy₂ r (Set.mem_univ r)⟩,
      by ext z; simp [forall_and]⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hrep : ∀ r : Fin d, ∃ (Λ : Finset ℕ) (S : Set (Λ → Bool)),
        f r = MeasureTheory.cylinder (α := fun _ : ℕ ↦ Bool) Λ S := fun r ↦ by
      obtain ⟨Λ, S, -, heq⟩ := (MeasureTheory.mem_measurableCylinders _).mp (hf r)
      exact ⟨Λ, S, heq⟩
    choose Λ S hS using hrep
    let N : ℕ := 1 + Finset.univ.sup fun r : Fin d ↦ (Λ r).sup id
    have hsub : ∀ r : Fin d, ∀ i ∈ Λ r, i < N := fun r i hi ↦ by
      have h1 : i ≤ (Λ r).sup id := Finset.le_sup (f := id) hi
      have h2 : (Λ r).sup id ≤ Finset.univ.sup fun j : Fin d ↦ (Λ j).sup id :=
        Finset.le_sup (f := fun j : Fin d ↦ (Λ j).sup id) (Finset.mem_univ r)
      omega
    let W : Finset (Fin d → Fin N → Bool) := Finset.univ.filter fun w ↦
      ∀ r : Fin d, (fun j : Λ r ↦ w r ⟨j.1, hsub r j.1 j.2⟩) ∈ S r
    have hdecomp : Set.univ.pi f = ⋃ w ∈ W, zdPrefixCyl N w := by
      ext y
      simp only [Set.mem_univ_pi, hS, MeasureTheory.mem_cylinder, Set.mem_iUnion, exists_prop,
        Finset.mem_filter, Finset.mem_univ, true_and, zdPrefixCyl, boolPrefixCyl,
        Set.mem_ofPred_eq, W]
      refine ⟨fun hy ↦ ⟨fun r i ↦ y r i.1, hy, fun _ _ ↦ rfl⟩, fun ⟨w, hw, hyw⟩ r ↦ ?_⟩
      have hfun : (Λ r).restrict (y r) = (fun j : Λ r ↦ w r ⟨j.1, hsub r j.1 j.2⟩) :=
        funext fun j ↦ hyw r ⟨j.1, hsub r j.1 j.2⟩
      rw [hfun]; exact hw r
    have hdisj : (W : Set (Fin d → Fin N → Bool)).PairwiseDisjoint (zdPrefixCyl N) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (funext fun r ↦ funext fun i ↦ (h1 r (Set.mem_univ r) i).symm.trans
          (h2 r (Set.mem_univ r) i))
    rw [hdecomp, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_zdPrefixCyl N w),
      measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_zdPrefixCyl N w)]
    exact Finset.sum_congr rfl fun w _ ↦ hcyl_eq N w

/-- `odometerMeasure d` is ergodic for `odometerAction`. -/
theorem isFamilyErgodic_odometerAction (d : ℕ) :
    IsFamilyErgodic (odometerAction (d := d)) (odometerMeasure d) := by
  rw [isFamilyErgodic_iff_extreme_convex (isFamilyMeasurePreserving_odometerAction d)]
  intro ν₁ _ _ _ _ hν₁ _ _ _
  exact eq_odometerMeasure_of_invariant hν₁

/-- A binary sequence `z : ℕ → Bool` has infinitely many `true` and infinitely many `false` bits. -/
def IsGoodOdometerSeq (z : ℕ → Bool) : Prop :=
  (∀ N : ℕ, ∃ m ≥ N, z m = true) ∧ (∀ N : ℕ, ∃ m ≥ N, z m = false)

/-- A `ℤ^d`-odometer point `y` is good if every coordinate sequence is good. -/
def IsGoodZdOdometer {d : ℕ} (y : ZdOdometer d) : Prop :=
  ∀ r : Fin d, IsGoodOdometerSeq (y r)

private lemma odometerCoordMeasure_eventually_const (N : ℕ) (b : Bool) :
    odometerCoordMeasure {z : ℕ → Bool | ∀ m ≥ N, z m = b} = 0 := by
  have hle : ∀ k : ℕ, odometerCoordMeasure {z : ℕ → Bool | ∀ m ≥ N, z m = b} ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k := by
    intro k
    have hsub : {z : ℕ → Bool | ∀ m ≥ N, z m = b} ⊆
        Set.pi (Finset.Ico N (N + k) : Set ℕ) (fun _ ↦ {b}) := fun z hz m hm ↦
      hz m (Finset.mem_Ico.mp (Finset.mem_coe.mp hm)).1
    calc
      odometerCoordMeasure {z : ℕ → Bool | ∀ m ≥ N, z m = b}
          ≤ odometerCoordMeasure (Set.pi (Finset.Ico N (N + k) : Set ℕ) (fun _ ↦ {b})) :=
        measure_mono hsub
      _ = ((2 : ℝ≥0∞)⁻¹) ^ k := by
        rw [odometerCoordMeasure_def, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ boolUniformMeasure)
          (s := Finset.Ico N (N + k)) (t := fun _ ↦ {b}) (fun _ _ ↦ MeasurableSet.of_discrete)]
        simp [boolUniformMeasure_singleton]
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

/-- The set of `ZdOdometer d` points failing `IsGoodZdOdometer` has `odometerMeasure d`-measure
zero. -/
theorem odometerMeasure_not_isGoodZdOdometer (d : ℕ) :
    odometerMeasure d {y : ZdOdometer d | IsGoodZdOdometer y}ᶜ = 0 := by
  have hcoord : odometerCoordMeasure {z : ℕ → Bool | IsGoodOdometerSeq z}ᶜ = 0 := by
    have hsub : {z : ℕ → Bool | IsGoodOdometerSeq z}ᶜ ⊆
        (⋃ N : ℕ, {z : ℕ → Bool | ∀ m ≥ N, z m = false}) ∪
          (⋃ N : ℕ, {z : ℕ → Bool | ∀ m ≥ N, z m = true}) := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsGoodOdometerSeq, not_and_or, not_forall,
        not_exists] at hz
      rcases hz with ⟨N, hN⟩ | ⟨N, hN⟩
      · left; exact Set.mem_iUnion.mpr ⟨N, fun m hm ↦
          Bool.eq_false_iff.mpr fun ht ↦ (hN m).elim (fun h ↦ h hm) (fun h ↦ h ht)⟩
      · right; exact Set.mem_iUnion.mpr ⟨N, fun m hm ↦ by
          cases hzm : z m
          · exact (hN m).elim (fun h ↦ absurd hm h) (fun h ↦ absurd hzm h)
          · rfl⟩
    exact measure_mono_null hsub (measure_union_null
      (measure_iUnion_null fun N ↦ odometerCoordMeasure_eventually_const N false)
      (measure_iUnion_null fun N ↦ odometerCoordMeasure_eventually_const N true))
  have hsub : {y : ZdOdometer d | IsGoodZdOdometer y}ᶜ ⊆
      ⋃ r : Fin d, (fun y : ZdOdometer d ↦ y r) ⁻¹' {z : ℕ → Bool | IsGoodOdometerSeq z}ᶜ := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsGoodZdOdometer, not_forall] at hy
    obtain ⟨r, hr⟩ := hy; exact Set.mem_iUnion.mpr ⟨r, hr⟩
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  have heval := MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ odometerCoordMeasure) r
  have hmeas_bad : MeasurableSet {z : ℕ → Bool | IsGoodOdometerSeq z}ᶜ := by
    rw [show {z : ℕ → Bool | IsGoodOdometerSeq z} =
        (⋂ N : ℕ, ⋃ m ≥ N, (fun z : ℕ → Bool ↦ z m) ⁻¹' {true}) ∩
          (⋂ N : ℕ, ⋃ m ≥ N, (fun z : ℕ → Bool ↦ z m) ⁻¹' {false}) by
      ext z; simp [IsGoodOdometerSeq]]
    exact (MeasurableSet.inter
      (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        measurable_pi_apply m MeasurableSet.of_discrete)
      (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        measurable_pi_apply m MeasurableSet.of_discrete)).compl
  rw [odometerMeasure_def]
  change (Measure.pi fun _ : Fin d ↦ odometerCoordMeasure)
    (Function.eval r ⁻¹' {z : ℕ → Bool | IsGoodOdometerSeq z}ᶜ) = 0
  rw [heval.measure_preimage hmeas_bad.nullMeasurableSet, hcoord]

private lemma binaryPrefixVal_mono {z : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) :
    PiNat.binaryPrefixVal a z ≤ PiNat.binaryPrefixVal b z := by
  rw [PiNat.binaryPrefixVal_def, PiNat.binaryPrefixVal_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma two_pow_sub_binaryPrefixVal_mono {z : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) :
    2 ^ a - 1 - PiNat.binaryPrefixVal a z ≤ 2 ^ b - 1 - PiNat.binaryPrefixVal b z := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    have h1 := PiNat.binaryPrefixVal_lt c z
    have h2 := Nat.one_le_pow c 2 (by omega)
    rw [PiNat.binaryPrefixVal_succ, pow_succ]
    cases z c <;> simp <;> omega

/-- At any good odometer point `y`, the nested dyadic tiles `dyadicGridTile n y j` eventually
contain every finite subset `S ⊆ ℤ^d`. -/
theorem exists_subset_dyadicGridTile_of_isGoodZdOdometer {d : ℕ} {y : ZdOdometer d}
    (hy : IsGoodZdOdometer y) (j : Fin d → ℤ) (S : Finset (Fin d → ℤ)) :
    ∃ n : ℕ, S ⊆ dyadicGridTile n y j := by
  have hsite : ∀ u : Fin d → ℤ, ∃ n : ℕ, u ∈ dyadicGridTile n y 0 := by
    intro u
    have hcoord : ∀ r : Fin d, ∃ n : ℕ,
        (u r).natAbs + 1 ≤ PiNat.binaryPrefixVal n (y r) ∧
          (u r).natAbs + 1 ≤ 2 ^ n - 1 - PiNat.binaryPrefixVal n (y r) := by
      intro r
      obtain ⟨m₁, hm₁_ge, hm₁_t⟩ := (hy r).1 ((u r).natAbs + 1)
      obtain ⟨m₂, hm₂_ge, hm₂_f⟩ := (hy r).2 ((u r).natAbs + 1)
      refine ⟨max (m₁ + 1) (m₂ + 1), ?_, ?_⟩
      · have h1 : 2 ^ m₁ ≤ PiNat.binaryPrefixVal (m₁ + 1) (y r) := by
          rw [PiNat.binaryPrefixVal_succ, hm₁_t]; simp
        exact hm₁_ge.trans (Nat.lt_two_pow_self.le.trans
          (h1.trans (binaryPrefixVal_mono (le_max_left _ _))))
      · have h2 : 2 ^ m₂ ≤ 2 ^ (m₂ + 1) - 1 - PiNat.binaryPrefixVal (m₂ + 1) (y r) := by
          rw [PiNat.binaryPrefixVal_succ, hm₂_f, pow_succ]
          have := PiNat.binaryPrefixVal_lt m₂ (y r); simp; omega
        exact hm₂_ge.trans (Nat.lt_two_pow_self.le.trans
          (h2.trans (two_pow_sub_binaryPrefixVal_mono (le_max_right _ _))))
    choose nr hnr using hcoord
    let N : ℕ := Finset.univ.sup nr
    refine ⟨N, Finset.mem_image.mpr ⟨u - dyadicTileOrigin N y 0, mem_ergBox.mpr fun r ↦ ?_,
      sub_add_cancel _ _⟩⟩
    have hleN : nr r ≤ N := Finset.le_sup (Finset.mem_univ r)
    have hlo : (u r).natAbs + 1 ≤ PiNat.binaryPrefixVal N (y r) :=
      (hnr r).1.trans (binaryPrefixVal_mono hleN)
    have hhi : (u r).natAbs + 1 ≤ 2 ^ N - 1 - PiNat.binaryPrefixVal N (y r) :=
      (hnr r).2.trans (two_pow_sub_binaryPrefixVal_mono hleN)
    have hlt_N := PiNat.binaryPrefixVal_lt N (y r)
    have h1_N : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
    have habs1 : -((u r).natAbs : ℤ) ≤ u r := by
      have := neg_abs_le (u r); rwa [Int.abs_eq_natAbs] at this
    have habs2 : u r ≤ ((u r).natAbs : ℤ) := by
      have := le_abs_self (u r); rwa [Int.abs_eq_natAbs] at this
    have hlo_z : ((u r).natAbs : ℤ) + 1 ≤ (PiNat.binaryPrefixVal N (y r) : ℤ) := by
      exact_mod_cast hlo
    have hhi_z : ((u r).natAbs : ℤ) + 1 ≤
        (2 ^ N : ℤ) - 1 - (PiNat.binaryPrefixVal N (y r) : ℤ) := by
      have hcast : ((2 ^ N - 1 - PiNat.binaryPrefixVal N (y r) : ℕ) : ℤ) =
          (2 ^ N : ℤ) - 1 - (PiNat.binaryPrefixVal N (y r) : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub h1_N]; push_cast; ring
      rw [← hcast]; exact_mod_cast hhi
    simp only [Pi.sub_apply, dyadicTileOrigin_def, Pi.zero_apply, zpow_zero,
      Homeomorph.one_apply, zero_sub]
    push_cast; omega
  choose nsite hnsite using hsite
  let N : ℕ := max (nsite j) (S.sup nsite)
  have hjN : j ∈ dyadicGridTile N y 0 := dyadicGridTile_mono (le_max_left _ _) y 0 (hnsite j)
  refine ⟨N, fun u hu ↦ ?_⟩
  rw [dyadicGridTile_eq_of_mem hjN]
  exact dyadicGridTile_mono (le_trans (Finset.le_sup hu) (le_max_right _ _)) y 0 (hnsite u)

end OdometerMeasure

/-! ### 4. Product Action, Ergodic Joinings, and Lemma 3.4 (`lem:tiling`) -/

section DyadicTilingLemma

variable {A : Type*} {d : ℕ}

/-- The product `ℤ^d`-action `T^v (x, y) = (shift v x, odometerAction v y)`. -/
def prodAction (v : Fin d → ℤ) (p : ((Fin d → ℤ) → A) × ZdOdometer d) :
    ((Fin d → ℤ) → A) × ZdOdometer d :=
  (shift v p.1, odometerAction v p.2)

lemma prodAction_def (v : Fin d → ℤ) (p : ((Fin d → ℤ) → A) × ZdOdometer d) :
    prodAction v p = (shift v p.1, odometerAction v p.2) := by rfl

@[simp]
lemma prodAction_zero (p : ((Fin d → ℤ) → A) × ZdOdometer d) :
    prodAction 0 p = p := by
  ext <;> simp [prodAction_def]

lemma prodAction_add (u v : Fin d → ℤ) (p : ((Fin d → ℤ) → A) × ZdOdometer d) :
    prodAction (u + v) p = prodAction u (prodAction v p) := by
  apply Prod.ext
  · ext k; simp only [prodAction_def, shift_apply, add_assoc, add_left_comm u v k]
  · exact odometerAction_add u v p.2

lemma continuous_prodAction [TopologicalSpace A] (v : Fin d → ℤ) :
    Continuous (prodAction (A := A) (d := d) v) :=
  ((continuous_zdShift v).comp continuous_fst).prodMk
    ((continuous_odometerAction v).comp continuous_snd)

lemma measurable_prodAction [MeasurableSpace A] (v : Fin d → ℤ) :
    Measurable (prodAction (A := A) (d := d) v) :=
  ((measurable_zdShift v).comp measurable_fst).prodMk
    ((measurable_odometerAction v).comp measurable_snd)

/-- A `ℤ^d`-invariant joining of a shift-invariant measure `μ` on `A^(ℤ^d)` and `ν` on
`ZdOdometer d`. -/
def IsJoining [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) (ν : Measure (ZdOdometer d))
    (μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)) : Prop :=
  IsProbabilityMeasure μbar ∧
    IsFamilyMeasurePreserving (prodAction (A := A) (d := d)) μbar ∧
    μbar.map Prod.fst = μ ∧ μbar.map Prod.snd = ν

lemma isJoining_def [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A))
    (ν : Measure (ZdOdometer d)) (μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)) :
    IsJoining μ ν μbar = (IsProbabilityMeasure μbar ∧
      IsFamilyMeasurePreserving (prodAction (A := A) (d := d)) μbar ∧
      μbar.map Prod.fst = μ ∧ μbar.map Prod.snd = ν) := by rfl

/-- An ergodic joining of `μ` and `ν` for the product `ℤ^d`-action `prodAction`. -/
def IsErgodicJoining [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A))
    (ν : Measure (ZdOdometer d))
    (μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)) : Prop :=
  IsJoining μ ν μbar ∧ IsFamilyErgodic (prodAction (A := A) (d := d)) μbar

lemma isErgodicJoining_def [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A))
    (ν : Measure (ZdOdometer d)) (μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)) :
    IsErgodicJoining μ ν μbar =
      (IsJoining μ ν μbar ∧ IsFamilyErgodic (prodAction (A := A) (d := d)) μbar) := by rfl

/-- The independent product `μ.prod (odometerMeasure d)` is always an invariant joining. -/
theorem isJoining_prod [MeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)}
    [IsProbabilityMeasure μ] (hμ : IsZdShiftInvariant μ) :
    IsJoining μ (odometerMeasure d) (μ.prod (odometerMeasure d)) :=
  ⟨inferInstance,
    MeasureTheory.IsFamilyMeasurePreserving.prod (isZdShiftInvariant_iff.mp hμ)
      (isFamilyMeasurePreserving_odometerAction d),
    by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩

/-- Existence of an ergodic joining `μ̄` of any ergodic shift-invariant probability measure `μ`
with `odometerMeasure d` (via Krein--Milman extreme points on invariant joinings). -/
theorem exists_ergodicJoining [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ] (hμ : IsZdShiftErgodic μ) :
    ∃ μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d),
      IsErgodicJoining μ (odometerMeasure d) μbar := by
  let Ω := ((Fin d → ℤ) → A) × ZdOdometer d
  have hmet : TopologicalSpace.MetrizableSpace Ω :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Ω
  have houter : HasOuterApproxClosed Ω := inferInstance
  have hmetX : TopologicalSpace.MetrizableSpace ((Fin d → ℤ) → A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have hmetY : TopologicalSpace.MetrizableSpace (ZdOdometer d) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have houterX : HasOuterApproxClosed ((Fin d → ℤ) → A) := inferInstance
  have houterY : HasOuterApproxClosed (ZdOdometer d) := inferInstance
  let μP : ProbabilityMeasure ((Fin d → ℤ) → A) := ⟨μ, inferInstance⟩
  let νP : ProbabilityMeasure (ZdOdometer d) := ⟨odometerMeasure d, inferInstance⟩
  let J : Set (ProbabilityMeasure Ω) := {ρ | IsJoining μ (odometerMeasure d) (ρ : Measure Ω)}
  have hJ_ne : J.Nonempty :=
    ⟨⟨μ.prod (odometerMeasure d), inferInstance⟩, isJoining_prod hμ.isZdShiftInvariant⟩
  have hJ_closed : IsClosed J := by
    have heq : J = (⋂ v : Fin d → ℤ, {ρ : ProbabilityMeasure Ω | ρ.map (prodAction v) = ρ}) ∩
        {ρ : ProbabilityMeasure Ω | ρ.map Prod.fst = μP} ∩
        {ρ : ProbabilityMeasure Ω | ρ.map Prod.snd = νP} := by
      ext ρ
      simp only [J, Set.mem_ofPred_eq, IsJoining, Set.mem_inter_iff, Set.mem_iInter,
        isFamilyMeasurePreserving_iff]
      refine ⟨fun ⟨_, hmp, hfst, hsnd⟩ ↦
        ⟨⟨fun v ↦ ProbabilityMeasure.toMeasure_injective (by
            simpa only [ProbabilityMeasure.toMeasure_map] using (hmp v).map_eq),
          ProbabilityMeasure.toMeasure_injective (by
            simpa only [ProbabilityMeasure.toMeasure_map, μP, ProbabilityMeasure.coe_mk]
              using hfst)⟩,
          ProbabilityMeasure.toMeasure_injective (by
            simpa only [ProbabilityMeasure.toMeasure_map, νP, ProbabilityMeasure.coe_mk]
              using hsnd)⟩,
        fun ⟨⟨hmp, hfst⟩, hsnd⟩ ↦ ⟨ρ.prop, fun v ↦ ⟨measurable_prodAction v, by
            simpa only [ProbabilityMeasure.toMeasure_map] using
              congrArg ProbabilityMeasure.toMeasure (hmp v)⟩,
          by simpa only [ProbabilityMeasure.toMeasure_map, μP, ProbabilityMeasure.coe_mk] using
            congrArg ProbabilityMeasure.toMeasure hfst,
          by simpa only [ProbabilityMeasure.toMeasure_map, νP, ProbabilityMeasure.coe_mk] using
            congrArg ProbabilityMeasure.toMeasure hsnd⟩⟩
    rw [heq]
    exact ((isClosed_iInter fun v ↦ isClosed_eq
      (ProbabilityMeasure.continuous_map (continuous_prodAction v)) continuous_id).inter
      (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const)).inter
      (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Ω →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ω →ᵇ ℝ)
  obtain ⟨w, hw⟩ :=
    (hJ_closed.isCompact.image continuous_toWeakDualBCF).extremePoints_nonempty (hJ_ne.image _)
  obtain ⟨ρ, hρJ, rfl⟩ := hw.1
  refine ⟨(ρ : Measure Ω), hρJ, ?_⟩
  rw [isFamilyErgodic_iff_extreme_convex hρJ.2.1]
  intro ρ₁ ρ₂ t hprob₁ hprob₂ hmp₁ hmp₂ ht hconv
  have hfst_conv : μ = t • (ρ₁.map Prod.fst) + (1 - t) • (ρ₂.map Prod.fst) := by
    rw [← hρJ.2.2.1, hconv]; ext s hs
    simp [Measure.map_apply measurable_fst hs]
  have hprob₁_fst : IsProbabilityMeasure (ρ₁.map Prod.fst) := ⟨by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob₂_fst : IsProbabilityMeasure (ρ₂.map Prod.fst) := ⟨by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp_fst : ∀ (η : Measure Ω), IsFamilyMeasurePreserving (prodAction (A := A)) η →
      IsFamilyMeasurePreserving (shift (A := A)) (η.map Prod.fst) := fun η hη v ↦
    ⟨measurable_zdShift v, by
      rw [Measure.map_map (measurable_zdShift v) measurable_fst,
        show shift v ∘ Prod.fst = Prod.fst ∘ prodAction (A := A) v from rfl,
        ← Measure.map_map measurable_fst (hη v).measurable, (hη v).map_eq]⟩
  have hmp_snd : ∀ (η : Measure Ω), IsFamilyMeasurePreserving (prodAction (A := A)) η →
      IsFamilyMeasurePreserving (odometerAction (d := d)) (η.map Prod.snd) := fun η hη v ↦
    ⟨measurable_odometerAction v, by
      rw [Measure.map_map (measurable_odometerAction v) measurable_snd,
        show odometerAction v ∘ Prod.snd = Prod.snd ∘ prodAction (A := A) v from rfl,
        ← Measure.map_map measurable_snd (hη v).measurable, (hη v).map_eq]⟩
  have hμ_erg : IsFamilyErgodic (shift (A := A)) μ := isZdShiftErgodic_iff.mp hμ
  have hρ₁_fst : ρ₁.map Prod.fst = μ :=
    (isFamilyErgodic_iff_extreme_convex hμ_erg.isFamilyMeasurePreserving).mp hμ_erg
      _ _ t hprob₁_fst hprob₂_fst (hmp_fst ρ₁ hmp₁) (hmp_fst ρ₂ hmp₂) ht hfst_conv
  have hρ₂_fst : ρ₂.map Prod.fst = μ :=
    (isFamilyErgodic_iff_extreme_convex hμ_erg.isFamilyMeasurePreserving).mp hμ_erg
      _ _ (1 - t) hprob₂_fst hprob₁_fst (hmp_fst ρ₂ hmp₂) (hmp_fst ρ₁ hmp₁)
      ⟨tsub_pos_of_lt ht.2, ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ht.1.ne'⟩
      (by rw [add_comm, ENNReal.sub_sub_cancel ENNReal.one_ne_top ht.2.le]; exact hfst_conv)
  have hprob₁_snd : IsProbabilityMeasure (ρ₁.map Prod.snd) := ⟨by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob₂_snd : IsProbabilityMeasure (ρ₂.map Prod.snd) := ⟨by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let p₁ : ProbabilityMeasure Ω := ⟨ρ₁, hprob₁⟩
  let p₂ : ProbabilityMeasure Ω := ⟨ρ₂, hprob₂⟩
  have hp₁J : p₁ ∈ J := ⟨hprob₁, hmp₁, hρ₁_fst, eq_odometerMeasure_of_invariant (hmp_snd ρ₁ hmp₁)⟩
  have hp₂J : p₂ ∈ J := ⟨hprob₂, hmp₂, hρ₂_fst, eq_odometerMeasure_of_invariant (hmp_snd ρ₂ hmp₂)⟩
  have ht_top : t ≠ ⊤ := ne_top_of_lt ht.2
  have ha : 0 < t.toReal := ENNReal.toReal_pos ht.1.ne' ht_top
  have hb : 0 < (1 - t).toReal := ENNReal.toReal_pos (tsub_pos_of_lt ht.2).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hab : t.toReal + (1 - t).toReal = 1 := by
    rw [← ENNReal.toReal_add ht_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
      add_tsub_cancel_of_le ht.2.le, ENNReal.toReal_one]
  have hcomb : t.toReal • p₁.toWeakDualBCF + (1 - t).toReal • p₂.toWeakDualBCF =
      ρ.toWeakDualBCF := by
    refine WeakDual.toStrongDual.injective ?_; ext f
    simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
      ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    rw [hconv, integral_add_measure
        ((BoundedContinuousFunction.integrable ρ₁ f).smul_measure ht_top)
        ((BoundedContinuousFunction.integrable ρ₂ f).smul_measure
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)),
      integral_smul_measure, integral_smul_measure]; rfl
  exact congrArg ProbabilityMeasure.toMeasure (injective_toWeakDualBCF
    ((mem_extremePoints_iff_left.mp hw).2 p₁.toWeakDualBCF ⟨p₁, hp₁J, rfl⟩
      p₂.toWeakDualBCF ⟨p₂, hp₂J, rfl⟩ ⟨t.toReal, (1 - t).toReal, ha, hb, hab, hcomb⟩))

/-- Admissibility predicate: `x|_{τ_n^y(j)} ∈ L(X₀)`. -/
def isAdmissibleDyadicTile [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) (y : ZdOdometer d) (j : Fin d → ℤ) (n : ℕ) : Prop :=
  (fun u : dyadicGridTile n y j ↦ x u.1) ∈ zdBoxPatterns X₀.carrier (dyadicGridTile n y j)

lemma isAdmissibleDyadicTile_iff [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x : (Fin d → ℤ) → A} {y : ZdOdometer d} {j : Fin d → ℤ} {n : ℕ} :
    isAdmissibleDyadicTile X₀ x y j n ↔
      (fun u : dyadicGridTile n y j ↦ x u.1) ∈ zdBoxPatterns X₀.carrier (dyadicGridTile n y j) :=
  Iff.rfl

private lemma mem_zdBoxPatterns_congr {S : Set ((Fin d → ℤ) → A)} {x : (Fin d → ℤ) → A}
    {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (h : Λ₁ = Λ₂) :
    (fun u : Λ₁ ↦ x u.1) ∈ zdBoxPatterns S Λ₁ ↔ (fun u : Λ₂ ↦ x u.1) ∈ zdBoxPatterns S Λ₂ := by
  subst h; rfl

lemma isAdmissibleDyadicTile_mono [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x : (Fin d → ℤ) → A} {y : ZdOdometer d} {j : Fin d → ℤ} {m n : ℕ} (hmn : m ≤ n)
    (h : isAdmissibleDyadicTile X₀ x y j n) : isAdmissibleDyadicTile X₀ x y j m := by
  obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp h
  exact mem_zdBoxPatterns.mpr ⟨z, hzX, fun u ↦ hzx ⟨u.1, dyadicGridTile_mono hmn y j u.2⟩⟩

lemma isAdmissibleDyadicTile_prodAction [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (v : Fin d → ℤ) (x : (Fin d → ℤ) → A) (y : ZdOdometer d) (j : Fin d → ℤ) (n : ℕ) :
    isAdmissibleDyadicTile X₀ (shift v x) (odometerAction v y) j n ↔
      isAdmissibleDyadicTile X₀ x y (j + v) n := by
  have htile : dyadicGridTile n (odometerAction v y) j =
      (dyadicGridTile n y (j + v)).image (· - v) := by
    have := congrArg (fun t ↦ t.tile j) (isEquivariantTiling_dyadicGridTiling n v y)
    simpa only [dyadicGridTiling_tile, ZdTiling.translate_tile] using this
  simp only [isAdmissibleDyadicTile, mem_zdBoxPatterns, shift_apply]
  constructor
  · rintro ⟨z, hzX, hzx⟩
    refine ⟨shift (-v) z, X₀.mapsTo (-v) hzX, fun u ↦ ?_⟩
    have hu' : u.1 - v ∈ dyadicGridTile n (odometerAction v y) j := by
      rw [htile]; exact Finset.mem_image_of_mem (· - v) u.2
    simpa only [shift_apply, show -v + u.1 = u.1 - v by abel,
      show v + (u.1 - v) = u.1 by abel] using hzx ⟨u.1 - v, hu'⟩
  · rintro ⟨z, hzX, hzx⟩
    refine ⟨shift v z, X₀.mapsTo v hzX, fun u ↦ ?_⟩
    have hu_img : u.1 ∈ (dyadicGridTile n y (j + v)).image (· - v) := htile ▸ u.2
    obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp hu_img
    have hu' : u.1 + v ∈ dyadicGridTile n y (j + v) := by rwa [← hwu, sub_add_cancel]
    simpa only [shift_apply, add_comm v u.1] using hzx ⟨u.1 + v, hu'⟩

/-- Equation (3.1) (`eq:def_n(x,y)`): maximal dyadic scale `n^{(x,y)}(j)` for which
`x|_{τ_n^y(j)} ∈ L(X₀)`. -/
def dyadicScale [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) (y : ZdOdometer d) (j : Fin d → ℤ) : ℕ :=
  by classical exact
    if h : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y j N then Nat.find h - 1 else 0

lemma exists_not_isAdmissibleDyadicTile [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x : (Fin d → ℤ) → A} {y : ZdOdometer d} (hx : x ∉ X₀.carrier)
    (hy : IsGoodZdOdometer y) (j : Fin d → ℤ) :
    ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y j N := by
  obtain ⟨k, hnot⟩ := exists_statBox_not_mem_zdBoxPatterns hx
  obtain ⟨N, hsub⟩ := exists_subset_dyadicGridTile_of_isGoodZdOdometer hy j (statBox d k)
  refine ⟨N, fun hadm ↦ hnot ?_⟩
  obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp hadm
  exact mem_zdBoxPatterns.mpr ⟨z, hzX, fun u ↦ hzx ⟨u.1, hsub u.2⟩⟩

lemma isAdmissibleDyadicTile_of_pos_dyadicScale [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x : (Fin d → ℤ) → A} {y : ZdOdometer d} {j : Fin d → ℤ}
    (hpos : 0 < dyadicScale X₀ x y j) :
    isAdmissibleDyadicTile X₀ x y j (dyadicScale X₀ x y j) := by
  classical
  simp only [dyadicScale] at hpos ⊢
  split_ifs at hpos ⊢ with h
  · exact not_not.mp (Nat.find_min h (by omega))
  · omega

lemma not_isAdmissibleDyadicTile_dyadicScale_succ [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x : (Fin d → ℤ) → A} {y : ZdOdometer d} {j : Fin d → ℤ}
    (hfin : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y j N) :
    ¬ isAdmissibleDyadicTile X₀ x y j (dyadicScale X₀ x y j + 1) := by
  classical
  simp only [dyadicScale, hfin, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos (Nat.find hfin) with h0 | hpos
  · exact fun hadm ↦ (h0 ▸ Nat.find_spec hfin) (isAdmissibleDyadicTile_mono (Nat.zero_le _) hadm)
  · rw [Nat.sub_add_cancel hpos]; exact Nat.find_spec hfin

lemma dyadicScale_prodAction [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (v : Fin d → ℤ) (x : (Fin d → ℤ) → A) (y : ZdOdometer d) (j : Fin d → ℤ) :
    dyadicScale X₀ (shift v x) (odometerAction v y) j = dyadicScale X₀ x y (j + v) := by
  classical
  simp only [dyadicScale, isAdmissibleDyadicTile_prodAction]

private lemma dyadicScale_eq_of_mem_tile [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) (y : ZdOdometer d) {j k : Fin d → ℤ}
    (hk : k ∈ dyadicGridTile (dyadicScale X₀ x y j) y j) :
    dyadicScale X₀ x y k = dyadicScale X₀ x y j := by
  classical
  rcases Nat.eq_zero_or_pos (dyadicScale X₀ x y j) with h0 | hpos
  · rw [h0, dyadicGridTile_zero, Finset.mem_singleton] at hk; subst hk; rfl
  · set n := dyadicScale X₀ x y j
    have hadm_j := isAdmissibleDyadicTile_of_pos_dyadicScale hpos
    have hfin_j : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y j N := by
      by_contra hno
      have hzero : dyadicScale X₀ x y j = 0 := by simp [dyadicScale, hno]
      omega
    have hnot_j := not_isAdmissibleDyadicTile_dyadicScale_succ hfin_j
    have hadm_k : isAdmissibleDyadicTile X₀ x y k n :=
      (mem_zdBoxPatterns_congr (dyadicGridTile_eq_of_mem hk)).mpr hadm_j
    have hnot_k : ¬ isAdmissibleDyadicTile X₀ x y k (n + 1) := by
      rwa [isAdmissibleDyadicTile, mem_zdBoxPatterns_congr
        (dyadicGridTile_eq_of_mem (dyadicGridTile_mono (Nat.le_succ n) y j hk))]
    have hfin_k : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y k N := ⟨n + 1, hnot_k⟩
    have hfind : Nat.find hfin_k = n + 1 := le_antisymm (Nat.find_min' hfin_k hnot_k) (by
      by_contra hlt; push Not at hlt
      exact Nat.find_spec hfin_k (isAdmissibleDyadicTile_mono (by omega) hadm_k))
    simp only [dyadicScale, hfin_k, ↓reduceDIte, hfind, Nat.add_sub_cancel]

/-- The equivariant dyadic tiling `τ^{(x,y)}(j) = τ_{n^{(x,y)}(j)}^y(j)` (Lemma 3.4). -/
def dyadicTiling [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (p : ((Fin d → ℤ) → A) × ZdOdometer d) : ZdTiling d where
  tile j := dyadicGridTile (dyadicScale X₀ p.1 p.2 j) p.2 j
  mem_tile j := (dyadicGridTiling (dyadicScale X₀ p.1 p.2 j) p.2).mem_tile j
  tile_eq_of_mem j k hk := by
    rw [dyadicScale_eq_of_mem_tile X₀ p.1 p.2 hk]; exact dyadicGridTile_eq_of_mem hk

lemma dyadicTiling_tile [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (p : ((Fin d → ℤ) → A) × ZdOdometer d) (j : Fin d → ℤ) :
    (dyadicTiling X₀ p).tile j = dyadicGridTile (dyadicScale X₀ p.1 p.2 j) p.2 j := by rfl

/-- `dyadicTiling X₀` is everywhere equivariant under `prodAction`. -/
theorem isEquivariantTiling_dyadicTiling [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    IsEquivariantTiling (prodAction (A := A) (d := d)) (dyadicTiling X₀) := by
  intro v ⟨x, y⟩; ext j u
  simp only [prodAction_def, dyadicTiling_tile, ZdTiling.translate_tile, dyadicScale_prodAction]
  have h := congrArg (fun t ↦ t.tile j)
    (isEquivariantTiling_dyadicGridTiling (dyadicScale X₀ x y (j + v)) v y)
  simp only [dyadicGridTiling_tile, ZdTiling.translate_tile] at h; rw [h]

/-- **Lemma 3.4 (`lem:tiling`, Dyadic Tiling Lemma)**: for any subshift `X₀`, measure `μ` with
`μ(X₀) = 0`, and joining `μ̄` of `μ` with `odometerMeasure d`, `dyadicTiling X₀` is an equivariant
tiling satisfying properties (1)--(3) for `μ̄`-a.e. `(x, y)` and all `j ∈ ℤ^d`. -/
theorem lem_dyadic_tiling [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {X₀ : Subshift A (Fin d → ℤ)} {μ : Measure ((Fin d → ℤ) → A)} (hμ_null : μ X₀.carrier = 0)
    {μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)}
    (hjoin : IsJoining μ (odometerMeasure d) μbar) :
    IsEquivariantTiling (prodAction (A := A) (d := d)) (dyadicTiling X₀) ∧
      ∀ᵐ p ∂μbar, ∀ j : Fin d → ℤ,
        let n := dyadicScale X₀ p.1 p.2 j
        (dyadicTiling X₀ p).tile j = dyadicGridTile n p.2 j ∧
        (0 < n → isAdmissibleDyadicTile X₀ p.1 p.2 j n) ∧
        ¬ isAdmissibleDyadicTile X₀ p.1 p.2 j (n + 1) := by
  refine ⟨isEquivariantTiling_dyadicTiling X₀, ?_⟩
  have h1 : ∀ᵐ p : ((Fin d → ℤ) → A) × ZdOdometer d ∂μbar, p.1 ∉ X₀.carrier := by
    rw [ae_iff, show {p : ((Fin d → ℤ) → A) × ZdOdometer d | ¬ p.1 ∉ X₀.carrier} =
        Prod.fst ⁻¹' X₀.carrier by ext p; simp,
      ← Measure.map_apply measurable_fst X₀.isClosed.measurableSet, hjoin.2.2.1, hμ_null]
  have h2 : ∀ᵐ p : ((Fin d → ℤ) → A) × ZdOdometer d ∂μbar, IsGoodZdOdometer p.2 := by
    rw [ae_iff]
    have hmeas_bad : MeasurableSet {y : ZdOdometer d | IsGoodZdOdometer y}ᶜ := by
      rw [show {y : ZdOdometer d | IsGoodZdOdometer y} =
          ⋂ r : Fin d, (⋂ N : ℕ, ⋃ m ≥ N, (fun y : ZdOdometer d ↦ y r m) ⁻¹' {true}) ∩
            (⋂ N : ℕ, ⋃ m ≥ N, (fun y : ZdOdometer d ↦ y r m) ⁻¹' {false}) by
        ext y; simp [IsGoodZdOdometer, IsGoodOdometerSeq]]
      exact (MeasurableSet.iInter fun r ↦ MeasurableSet.inter
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
          ((measurable_pi_apply m).comp (measurable_pi_apply r)) MeasurableSet.of_discrete)
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
          ((measurable_pi_apply m).comp (measurable_pi_apply r))
            MeasurableSet.of_discrete)).compl
    change μbar (Prod.snd ⁻¹' {y : ZdOdometer d | IsGoodZdOdometer y}ᶜ) = 0
    rw [← Measure.map_apply measurable_snd hmeas_bad, hjoin.2.2.2,
      odometerMeasure_not_isGoodZdOdometer]
  filter_upwards [h1, h2] with p hx hy j
  exact ⟨rfl, fun hpos ↦ isAdmissibleDyadicTile_of_pos_dyadicScale hpos,
    not_isAdmissibleDyadicTile_dyadicScale_succ (exists_not_isAdmissibleDyadicTile hx hy j)⟩

/-! ### 5. Anchor Sets `E` and `E_i` for the Dyadic Tiling -/

/-- Anchor set `E_i = {(x, y) : lexmin τ^{(x,y)}(0) = 0 ∧ n^{(x,y)}(0) = i}` (Section 3.3). -/
def dyadicAnchorSet [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) (i : ℕ) :
    Set (((Fin d → ℤ) → A) × ZdOdometer d) :=
  {p | dyadicTileOrigin i p.2 0 = 0 ∧ dyadicScale X₀ p.1 p.2 0 = i}

lemma dyadicAnchorSet_def [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) (i : ℕ) :
    dyadicAnchorSet X₀ i =
      {p | dyadicTileOrigin i p.2 0 = 0 ∧ dyadicScale X₀ p.1 p.2 0 = i} := by rfl

/-- Base set `E = {(x, y) : lexmin τ^{(x,y)}(0) = 0} = ⋃ i, E_i`. -/
def dyadicBaseSet [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    Set (((Fin d → ℤ) → A) × ZdOdometer d) :=
  ⋃ i : ℕ, dyadicAnchorSet X₀ i

lemma dyadicBaseSet_eq_iUnion [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    dyadicBaseSet X₀ = ⋃ i : ℕ, dyadicAnchorSet X₀ i := by rfl

/-- Characterization of `dyadicBaseSet X₀` via the lexicographic minimum of `τ^{(x,y)}(0)`. -/
lemma mem_dyadicBaseSet_iff_lexmin [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {p : ((Fin d → ℤ) → A) × ZdOdometer d} :
    p ∈ dyadicBaseSet X₀ ↔ ∀ u ∈ (dyadicTiling X₀ p).tile 0, toLex (0 : Fin d → ℤ) ≤ toLex u := by
  set n := dyadicScale X₀ p.1 p.2 0
  set o := dyadicTileOrigin n p.2 0
  have ho_mem : o ∈ (dyadicTiling X₀ p).tile 0 := dyadicTileOrigin_mem_dyadicGridTile n p.2 0
  have ho_le : ∀ u ∈ (dyadicTiling X₀ p).tile 0, toLex o ≤ toLex u := fun u hu ↦
    Pi.toLex_monotone (fun r ↦ dyadicTileOrigin_le hu r)
  constructor
  · intro hp u hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    have ho0 : o = 0 := by simpa only [o, n, ← hi.2] using hi.1
    exact ho0 ▸ ho_le u hu
  · intro hlex
    refine Set.mem_iUnion.mpr ⟨n, ?_, rfl⟩
    exact toLex.injective (le_antisymm (ho_le 0 ((dyadicTiling X₀ p).mem_tile 0)) (hlex o ho_mem))

private lemma measurableSet_isAdmissibleDyadicTile [Finite A] [TopologicalSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (X₀ : Subshift A (Fin d → ℤ)) (n : ℕ) :
    MeasurableSet {p : ((Fin d → ℤ) → A) × ZdOdometer d |
      isAdmissibleDyadicTile X₀ p.1 p.2 0 n} := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let extW : (Fin d → Fin n → Bool) → ZdOdometer d :=
    fun w r i ↦ if hi : i < n then w r ⟨i, hi⟩ else false
  have htile_eq : ∀ (w : Fin d → Fin n → Bool) (y : ZdOdometer d),
      y ∈ zdPrefixCyl n w → dyadicGridTile n y 0 = dyadicGridTile n (extW w) 0 := by
    intro w y hy
    have horig : dyadicTileOrigin n y 0 = dyadicTileOrigin n (extW w) 0 := by
      ext r
      simp only [dyadicTileOrigin_def, Pi.zero_apply, zpow_zero, Homeomorph.one_apply, zero_sub,
        neg_inj, Int.ofNat_inj, PiNat.binaryPrefixVal_eq_iff]
      intro i hi; simpa [extW, hi] using hy r (Set.mem_univ r) ⟨i, hi⟩
    simp only [dyadicGridTile_def, horig]
  have heq : {p : ((Fin d → ℤ) → A) × ZdOdometer d | isAdmissibleDyadicTile X₀ p.1 p.2 0 n} =
      ⋃ w : Fin d → Fin n → Bool,
        (⋃ pat ∈ (Finset.univ.filter
          (· ∈ zdBoxPatterns X₀.carrier (dyadicGridTile n (extW w) 0))),
          boxCylinder (dyadicGridTile n (extW w) 0) pat) ×ˢ zdPrefixCyl n w := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_boxCylinder]
    constructor
    · intro hadm
      let w : Fin d → Fin n → Bool := fun r i ↦ y r i.1
      have hyw : y ∈ zdPrefixCyl n w := fun _ _ _ ↦ rfl
      refine ⟨w, ⟨fun u ↦ x u.1, ?_, fun _ ↦ rfl⟩, hyw⟩
      exact (mem_zdBoxPatterns_congr (htile_eq w y hyw)).mp hadm
    · rintro ⟨w, ⟨pat, hpat, hxp⟩, hyw⟩
      have hpat' : (fun u : dyadicGridTile n (extW w) 0 ↦ x u.1) ∈
          zdBoxPatterns X₀.carrier (dyadicGridTile n (extW w) 0) :=
        (funext hxp : (fun u ↦ x u.1) = pat) ▸ hpat
      exact (mem_zdBoxPatterns_congr (htile_eq w y hyw)).mpr hpat'
  rw [heq]
  exact MeasurableSet.iUnion fun w ↦ MeasurableSet.prod
    (Finset.measurableSet_biUnion _ fun pat _ ↦ measurableSet_boxCylinder _ pat)
    (measurableSet_zdPrefixCyl n w)

/-- Each anchor set `dyadicAnchorSet X₀ i` is measurable. -/
theorem measurableSet_dyadicAnchorSet [Finite A] [TopologicalSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (X₀ : Subshift A (Fin d → ℤ)) (i : ℕ) :
    MeasurableSet (dyadicAnchorSet X₀ i) := by
  have horig : MeasurableSet {p : ((Fin d → ℤ) → A) × ZdOdometer d |
      dyadicTileOrigin i p.2 0 = 0} := by
    rw [show {p : ((Fin d → ℤ) → A) × ZdOdometer d | dyadicTileOrigin i p.2 0 = 0} =
        Prod.snd ⁻¹' zdPrefixCyl i (fun _ _ ↦ false) by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, dyadicTileOrigin_zero_eq_zero_iff,
        zdPrefixCyl, Set.mem_univ_pi, boolPrefixCyl]
      exact forall_congr' fun r ↦ ⟨fun h k ↦ h k.1 k.2, fun h m hm ↦ h ⟨m, hm⟩⟩]
    exact measurable_snd (measurableSet_zdPrefixCyl i _)
  have hscale : MeasurableSet {p : ((Fin d → ℤ) → A) × ZdOdometer d |
      dyadicScale X₀ p.1 p.2 0 = i} := by
    classical
    rcases i with _ | m
    · rw [show {p : ((Fin d → ℤ) → A) × ZdOdometer d | dyadicScale X₀ p.1 p.2 0 = 0} =
          {p | isAdmissibleDyadicTile X₀ p.1 p.2 0 1}ᶜ ∪
            ⋂ N : ℕ, {p | isAdmissibleDyadicTile X₀ p.1 p.2 0 N} by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_iInter, dyadicScale]
        by_cases hfin : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y 0 N
        · simp only [hfin, ↓reduceDIte]
          exact ⟨fun h0 ↦ Or.inl fun hadm1 ↦
              Nat.find_spec hfin (isAdmissibleDyadicTile_mono (by omega) hadm1),
            fun h ↦ h.elim (fun hnot1 ↦ by have := Nat.find_min' hfin hnot1; omega)
              (fun hall ↦ let ⟨N, hN⟩ := hfin; absurd (hall N) hN)⟩
        · simp only [hfin, ↓reduceDIte, true_iff]; right; push Not at hfin; exact hfin]
      exact (measurableSet_isAdmissibleDyadicTile X₀ 1).compl.union
        (MeasurableSet.iInter fun N ↦ measurableSet_isAdmissibleDyadicTile X₀ N)
    · rw [show {p : ((Fin d → ℤ) → A) × ZdOdometer d | dyadicScale X₀ p.1 p.2 0 = m + 1} =
          {p | isAdmissibleDyadicTile X₀ p.1 p.2 0 (m + 1)} ∩
            {p | isAdmissibleDyadicTile X₀ p.1 p.2 0 (m + 2)}ᶜ by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · intro h
          have hfin : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y 0 N := by
            by_contra hno
            have hzero : dyadicScale X₀ x y 0 = 0 := by simp [dyadicScale, hno]
            omega
          exact ⟨h ▸ isAdmissibleDyadicTile_of_pos_dyadicScale (by omega), by
            have := not_isAdmissibleDyadicTile_dyadicScale_succ hfin; rwa [h] at this⟩
        · rintro ⟨hadm, hnot⟩
          have hfin : ∃ N : ℕ, ¬ isAdmissibleDyadicTile X₀ x y 0 N := ⟨m + 2, hnot⟩
          have hfind : Nat.find hfin = m + 2 := le_antisymm (Nat.find_min' hfin hnot) (by
            by_contra hlt; push Not at hlt
            exact Nat.find_spec hfin (isAdmissibleDyadicTile_mono (by omega) hadm))
          simp only [dyadicScale, hfin, ↓reduceDIte, hfind]; omega]
      exact (measurableSet_isAdmissibleDyadicTile X₀ (m + 1)).inter
        (measurableSet_isAdmissibleDyadicTile X₀ (m + 2)).compl
  exact horig.inter hscale

/-- If `p ∈ prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i` with `v ∈ ergBox d (2 ^ i)`, then
`dyadicScale X₀ p.1 p.2 0 = i` and `dyadicTileOrigin i p.2 0 = -v`. -/
lemma dyadicScale_and_origin_of_mem_preimage [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {i : ℕ} {v : Fin d → ℤ} (hv : v ∈ ergBox d (2 ^ i))
    {p : ((Fin d → ℤ) → A) × ZdOdometer d}
    (hp : p ∈ prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i) :
    dyadicScale X₀ p.1 p.2 0 = i ∧ dyadicTileOrigin i p.2 0 = -v := by
  rcases p with ⟨x, y⟩; rcases hp with ⟨horig, hscale⟩
  simp only [prodAction_def, dyadicScale_prodAction, zero_add] at hscale
  simp only [prodAction_def, dyadicTileOrigin_odometerAction, zero_add] at horig
  have horig_mv : dyadicTileOrigin i y (-v) = -v := sub_eq_zero.mp horig
  have h0_mem : (0 : Fin d → ℤ) ∈ dyadicGridTile (dyadicScale X₀ x y (-v)) y (-v) := by
    rw [hscale, dyadicGridTile_def, horig_mv]
    exact Finset.mem_image.mpr ⟨v, hv, add_neg_cancel v⟩
  exact ⟨by rw [dyadicScale_eq_of_mem_tile X₀ x y h0_mem, hscale],
    (dyadicTileOrigin_eq_of_mem (hscale ▸ h0_mem)).trans horig_mv⟩

/-- Pairwise disjointness of `prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i`. -/
theorem disjoint_prodAction_dyadicAnchorSet [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    ∀ i₁ i₂ (v₁ : ergBox d (2 ^ i₁)) (v₂ : ergBox d (2 ^ i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) →
      Disjoint (prodAction (-v₁.1) ⁻¹' dyadicAnchorSet X₀ i₁)
        (prodAction (-v₂.1) ⁻¹' dyadicAnchorSet X₀ i₂) := by
  intro i₁ i₂ v₁ v₂ hne
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  obtain ⟨hs₁, ho₁⟩ := dyadicScale_and_origin_of_mem_preimage v₁.2 hp₁
  obtain ⟨hs₂, ho₂⟩ := dyadicScale_and_origin_of_mem_preimage v₂.2 hp₂
  have hi : i₁ = i₂ := hs₁.symm.trans hs₂; subst hi
  exact hne (Prod.ext rfl (neg_injective (ho₁.symm.trans ho₂)))

/-- The shifted anchor sets `prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i` cover `A^(ℤ^d) × Y`. -/
theorem iUnion_prodAction_dyadicAnchorSet_eq_univ [TopologicalSpace A]
    (X₀ : Subshift A (Fin d → ℤ)) :
    (⋃ i : ℕ, ⋃ v ∈ ergBox d (2 ^ i), prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i) = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true, Set.mem_preimage]
  set i := dyadicScale X₀ x y 0
  set o := dyadicTileOrigin i y 0
  obtain ⟨v, hv, hvo⟩ := Finset.mem_image.mp ((dyadicGridTiling i y).mem_tile 0)
  have ho_eq : o = -v := by
    ext r
    have hr := congrFun hvo r
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hr ⊢
    change dyadicTileOrigin i y 0 r = -v r
    omega
  have hmv_mem : -v ∈ dyadicGridTile i y 0 := ho_eq ▸ dyadicTileOrigin_mem_dyadicGridTile i y 0
  refine ⟨i, v, hv, ?_, ?_⟩
  · simp only [prodAction_def, dyadicTileOrigin_odometerAction, zero_add]
    rw [dyadicTileOrigin_eq_of_mem hmv_mem]
    change o - -v = 0; rw [ho_eq, sub_self]
  · simp only [prodAction_def, dyadicScale_prodAction, zero_add]
    exact dyadicScale_eq_of_mem_tile X₀ x y hmv_mem

end DyadicTilingLemma

end Papers.arxiv_2504_20881
