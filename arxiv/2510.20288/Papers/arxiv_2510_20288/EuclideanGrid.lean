module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.EuclideanCube

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Hierarchical Grid Embedding and HST Lifting (`arXiv:2510.20288`, Section 5.1)

Formalizes the hierarchical grid reduction of Section 5.1 of `arXiv:2510.20288` (*Smoothed Analysis
of Online Metric Matching with a Single Sample: Beyond Metric Distortion*):

* Constructs the dyadic hierarchical grid embedding `dyadicLeaf d h : EuclideanSpace ℝ (Fin d) →
  HSTLeaf (2 ^ d) h 2 _` (`main.tex` lines 807–831) and proves the deterministic distance
  distortion bound `euclidean_dist_le_dyadicLeaf`.
* Constructs the causal lifting operator `liftOnlineAlg` and proves **Lemma `lem:hg-to-hst`**
  (`hg_to_hst`, `expAlgCostBoth_liftOnlineAlg_le`, `main.tex` lines 833–854) together with
  server-order invariance preservation (`serverPermInvariant_liftOnlineAlg`) and all Bochner
  integrability properties needed for `stochastic_to_semi`.

## Main definitions

* `Papers.arxiv_2510_20288.dyadicLeaf`: dyadic hierarchical grid embedding `[0, 1]^d → HSTLeaf`.
* `Papers.arxiv_2510_20288.liftOnlineAlg`: causal lifting of an HST online algorithm to
  `[0, 1]^d`.

## Main results

* `Papers.arxiv_2510_20288.euclidean_dist_le_dyadicLeaf`: pointwise Euclidean-to-HST bound.
* `Papers.arxiv_2510_20288.hg_to_hst`: deterministic **Lemma `lem:hg-to-hst`**.
* `Papers.arxiv_2510_20288.expAlgCostBoth_liftOnlineAlg_le`: distributional **Lemma
  `lem:hg-to-hst`**.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Dyadic Hierarchical Grid Embedding (`main.tex` lines 807–831) -/

section DyadicGrid

/-- 1D dyadic cell index in `{0, ..., 2^h - 1}` for `x ∈ [0, 1]` at resolution `2^(-h)`. -/
noncomputable def dyadicIndex (h : ℕ) (x : ℝ) : Fin (2 ^ h) :=
  ⟨min (2 ^ h - 1) (Nat.floor (x * (2 : ℝ) ^ h)), by
    have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
    have hle : min (2 ^ h - 1) (Nat.floor (x * (2 : ℝ) ^ h)) ≤ 2 ^ h - 1 := min_le_left _ _
    omega⟩

/-- The `k`-th most significant binary digit (`k = 0` is top split) of `dyadicIndex h x`. -/
noncomputable def dyadicBit (h : ℕ) (x : ℝ) (k : Fin h) : Fin 2 :=
  ⟨((dyadicIndex h x).1 / 2 ^ (h - 1 - k.1)) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Canonical bijection `(Fin d → Fin 2) ≃ Fin (2 ^ d)` encoding `d`-bit octants. -/
noncomputable def bitVecEquiv (d : ℕ) : (Fin d → Fin 2) ≃ Fin (2 ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Dyadic hierarchical grid map `\calT : EuclideanSpace ℝ (Fin d) → HSTLeaf (2 ^ d) h 2 _`
assigning each point in `[0, 1]^d` to the leaf of its containing `2^(-h)`-grid cube. -/
noncomputable def dyadicLeaf (d h : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HSTLeaf (2 ^ d) h 2 (by norm_num) :=
  ⟨fun k ↦ bitVecEquiv d (fun i : Fin d ↦ dyadicBit h (x i) k)⟩

lemma measurable_dyadicLeaf (d h : ℕ) : Measurable (dyadicLeaf d h) := by
  have hbit : ∀ (i : Fin d) (k : Fin h),
      Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ dyadicBit h (x i) k) := by
    intro i k
    have hfl : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Nat.floor (x i * (2 : ℝ) ^ h)) :=
      (((EuclideanSpace.proj i).continuous.measurable.mul_const ((2 : ℝ) ^ h)).nat_floor)
    exact (measurable_of_countable fun m : ℕ ↦
      (⟨(min (2 ^ h - 1) m / 2 ^ (h - 1 - k.1)) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)).comp hfl
  have hcoord : ∀ k : Fin h,
      Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        bitVecEquiv d (fun i : Fin d ↦ dyadicBit h (x i) k)) := fun k ↦
    (measurable_of_countable (bitVecEquiv d)).comp (measurable_pi_iff.2 fun i ↦ hbit i k)
  exact (measurable_of_countable (HSTLeaf.mk : (Fin h → Fin (2 ^ d)) →
    HSTLeaf (2 ^ d) h 2 (by norm_num))).comp (measurable_pi_iff.2 hcoord)

/-- The pushforward of a probability measure on `EuclideanSpace ℝ (Fin d)` along `dyadicLeaf d h`
is a probability measure on `HSTLeaf (2 ^ d) h 2 _`. -/
lemma isProbabilityMeasure_map_dyadicLeaf {d h : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (dyadicLeaf d h)) :=
  ⟨by rw [Measure.map_apply (measurable_dyadicLeaf d h) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma measurable_comp_dyadicLeaf (d h n : ℕ) :
    Measurable (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ dyadicLeaf d h ∘ R) :=
  measurable_pi_iff.2 fun i ↦ (measurable_dyadicLeaf d h).comp (measurable_pi_apply i)

private lemma dyadicIndex_bounds {h : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((dyadicIndex h x).1 : ℝ) ≤ x * (2 : ℝ) ^ h ∧
      x * (2 : ℝ) ^ h ≤ ((dyadicIndex h x).1 : ℝ) + 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hnn : 0 ≤ x * (2 : ℝ) ^ h := mul_nonneg hx.1 h2pos.le
  unfold dyadicIndex
  dsimp only
  set f := Nat.floor (x * (2 : ℝ) ^ h)
  by_cases hlt : f < 2 ^ h - 1
  · have hmin : min (2 ^ h - 1) f = f := min_eq_right (le_of_lt hlt)
    rw [hmin]
    exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  · have hge : 2 ^ h - 1 ≤ f := Nat.le_of_not_lt hlt
    have hmin : min (2 ^ h - 1) f = 2 ^ h - 1 := min_eq_left hge
    rw [hmin]
    have h1 : ((2 ^ h - 1 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast hge
    have h2 : (f : ℝ) ≤ x * (2 : ℝ) ^ h := Nat.floor_le hnn
    have hpos_nat : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
    have hcast : ((2 ^ h - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ h := by
      rw [Nat.cast_sub hpos_nat, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      ring
    have h3 : x * (2 : ℝ) ^ h ≤ (2 : ℝ) ^ h := by nlinarith [hx.2]
    exact ⟨h1.trans h2, by linarith⟩

private lemma div_two_pow_eq_of_msb_eq {h a b : ℕ} (ha : a < 2 ^ h) (hb : b < 2 ^ h) :
    ∀ t : ℕ, t ≤ h →
      (∀ k : Fin h, k.1 < t → (a / 2 ^ (h - 1 - k.1)) % 2 = (b / 2 ^ (h - 1 - k.1)) % 2) →
      a / 2 ^ (h - t) = b / 2 ^ (h - t) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    rw [Nat.sub_zero, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
  | succ t ih =>
    intro hth hbits
    have hprev := ih (Nat.le_of_succ_le hth) fun k hk ↦ hbits k (Nat.lt_succ_of_lt hk)
    have hlast := hbits ⟨t, hth⟩ (Nat.lt_succ_self t)
    dsimp only at hlast
    have hexp : h - t = (h - (t + 1)) + 1 := by omega
    have hexp2 : h - 1 - t = h - (t + 1) := by omega
    rw [hexp2] at hlast
    have hda : a / 2 ^ (h - (t + 1)) =
        2 * (a / 2 ^ (h - t)) + (a / 2 ^ (h - (t + 1))) % 2 := by
      have hdiv2 : a / 2 ^ (h - t) = (a / 2 ^ (h - (t + 1))) / 2 := by
        rw [hexp, pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv2]
      exact (Nat.div_add_mod _ 2).symm
    have hdb : b / 2 ^ (h - (t + 1)) =
        2 * (b / 2 ^ (h - t)) + (b / 2 ^ (h - (t + 1))) % 2 := by
      have hdiv2 : b / 2 ^ (h - t) = (b / 2 ^ (h - (t + 1))) / 2 := by
        rw [hexp, pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv2]
      exact (Nat.div_add_mod _ 2).symm
    rw [hda, hdb, hprev, hlast]

private lemma sum_two_zpow_Ico (h : ℕ) :
    ∀ t : ℕ, t ≤ h →
      2 * ∑ j ∈ Finset.Ico t h, (2 : ℝ) ^ (-(j : ℤ)) =
        4 * ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(h : ℤ))) := by
  intro t hth
  obtain ⟨k, hk⟩ : ∃ k, h = t + k := ⟨h - t, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hico : Finset.Ico t (t + (k + 1)) = insert (t + k) (Finset.Ico t (t + k)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : t + k ∉ Finset.Ico t (t + k) := by simp
    rw [hico, Finset.sum_insert hnot, mul_add, ih (by omega)]
    have hstep : (2 : ℝ) ^ (-((t + (k + 1) : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((t + k : ℕ) : ℤ)) / 2 := by
      rw [show -((t + (k + 1) : ℕ) : ℤ) = -((t + k : ℕ) : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num), zpow_one]
    rw [hstep]
    ring

/-- Core geometric inequality of **Lemma `lem:hg-to-hst`** (`main.tex` line 840):
for any `s, r ∈ [0, 1]^d`,
`dist s r ≤ √d * (dist (dyadicLeaf d h s) (dyadicLeaf d h r) / 4 + 2^(-h))`. -/
theorem euclidean_dist_le_dyadicLeaf (d h : ℕ) {s r : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ unitCube d) (hr : r ∈ unitCube d) :
    dist s r ≤
      Real.sqrt d * (dist (dyadicLeaf d h s) (dyadicLeaf d h r) / 4 + (2 : ℝ) ^ (-(h : ℤ))) := by
  set t := HSTLeaf.lcaDepth (dyadicLeaf d h s) (dyadicLeaf d h r)
  have hth : t ≤ h := HSTLeaf.lcaDepth_le _ _
  have hdist_hst : dist (dyadicLeaf d h s) (dyadicLeaf d h r) / 4 + (2 : ℝ) ^ (-(h : ℤ)) =
      (2 : ℝ) ^ (-(t : ℤ)) := by
    rw [HSTLeaf.dist_eq, sum_two_zpow_Ico h t hth]
    ring
  rw [hdist_hst]
  have hcoord_le : ∀ i : Fin d, dist (s i) (r i) ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
    intro i
    have hbits : ∀ k : Fin h, k.1 < t →
        ((dyadicIndex h (s i)).1 / 2 ^ (h - 1 - k.1)) % 2 =
          ((dyadicIndex h (r i)).1 / 2 ^ (h - 1 - k.1)) % 2 := by
      intro k hk
      have heq := HSTLeaf.coords_eq_of_lt_lcaDepth (u := dyadicLeaf d h s)
        (v := dyadicLeaf d h r) (i := k) hk
      have hvec : (fun j : Fin d ↦ dyadicBit h (s j) k) =
          (fun j : Fin d ↦ dyadicBit h (r j) k) :=
        (bitVecEquiv d).injective heq
      exact congrArg Fin.val (congrFun hvec i)
    have hdiv :=
      div_two_pow_eq_of_msb_eq (dyadicIndex h (s i)).2 (dyadicIndex h (r i)).2 t hth hbits
    set q := (dyadicIndex h (s i)).1 / 2 ^ (h - t)
    have hs_q : q * 2 ^ (h - t) ≤ (dyadicIndex h (s i)).1 ∧
        (dyadicIndex h (s i)).1 + 1 ≤ (q + 1) * 2 ^ (h - t) := by
      have hdm := Nat.div_add_mod (dyadicIndex h (s i)).1 (2 ^ (h - t))
      have hmod := Nat.mod_lt (dyadicIndex h (s i)).1 (Nat.two_pow_pos (h - t))
      rw [mul_comm] at hdm
      dsimp only [q] at hdm ⊢; rw [Nat.add_mul, one_mul]; omega
    have hr_q : q * 2 ^ (h - t) ≤ (dyadicIndex h (r i)).1 ∧
        (dyadicIndex h (r i)).1 + 1 ≤ (q + 1) * 2 ^ (h - t) := by
      have hdm := Nat.div_add_mod (dyadicIndex h (r i)).1 (2 ^ (h - t))
      have hmod := Nat.mod_lt (dyadicIndex h (r i)).1 (Nat.two_pow_pos (h - t))
      rw [mul_comm, ← hdiv] at hdm
      rw [Nat.add_mul, one_mul]; omega
    have hs_b := dyadicIndex_bounds (h := h) (mem_unitCube_iff.1 hs i)
    have hr_b := dyadicIndex_bounds (h := h) (mem_unitCube_iff.1 hr i)
    have hs_lo : (q : ℝ) * (2 : ℝ) ^ (h - t) ≤ s i * (2 : ℝ) ^ h :=
      (by exact_mod_cast hs_q.1 : (q : ℝ) * (2 : ℝ) ^ (h - t) ≤ ((dyadicIndex h (s i)).1 : ℝ)).trans
        hs_b.1
    have hs_hi : s i * (2 : ℝ) ^ h ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ (h - t) :=
      hs_b.2.trans (by exact_mod_cast hs_q.2)
    have hr_lo : (q : ℝ) * (2 : ℝ) ^ (h - t) ≤ r i * (2 : ℝ) ^ h :=
      (by exact_mod_cast hr_q.1 : (q : ℝ) * (2 : ℝ) ^ (h - t) ≤ ((dyadicIndex h (r i)).1 : ℝ)).trans
        hr_b.1
    have hr_hi : r i * (2 : ℝ) ^ h ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ (h - t) :=
      hr_b.2.trans (by exact_mod_cast hr_q.2)
    have habs : |s i - r i| * (2 : ℝ) ^ h ≤ (2 : ℝ) ^ (h - t) := by
      have hmul : |s i - r i| * (2 : ℝ) ^ h = |s i * (2 : ℝ) ^ h - r i * (2 : ℝ) ^ h| := by
        calc
          |s i - r i| * (2 : ℝ) ^ h
            = |s i - r i| * |(2 : ℝ) ^ h| := by
              rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ h)]
          _ = |(s i - r i) * (2 : ℝ) ^ h| := (abs_mul _ _).symm
          _ = |s i * (2 : ℝ) ^ h - r i * (2 : ℝ) ^ h| := by rw [sub_mul]
      rw [hmul, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hpow : (2 : ℝ) ^ (h - t) / (2 : ℝ) ^ h = (2 : ℝ) ^ (-(t : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (h - t), ← zpow_natCast (2 : ℝ) h, ← zpow_sub₀ (by norm_num)]
      congr 1; omega
    rw [Real.dist_eq, ← hpow, le_div_iff₀ (by positivity)]
    exact habs
  rw [EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin d, dist (s i) (r i) ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (-(t : ℤ))) ^ 2 := by
    calc
      ∑ i : Fin d, dist (s i) (r i) ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-(t : ℤ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := hcoord_le i
          have h0 : 0 ≤ dist (s i) (r i) := dist_nonneg
          nlinarith
      _ = (d : ℝ) * ((2 : ℝ) ^ (-(t : ℤ))) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    Real.sqrt (∑ i : Fin d, dist (s i) (r i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (-(t : ℤ))) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * Real.sqrt (((2 : ℝ) ^ (-(t : ℤ))) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * (2 : ℝ) ^ (-(t : ℤ)) := by rw [Real.sqrt_sq (by positivity)]

end DyadicGrid

/-! ### Algorithm Lifting and Lemma `lem:hg-to-hst` (`main.tex` lines 833–854) -/

section LiftAlg

private lemma runPrefix_lift {X Y State : Type*} {n : ℕ} (φ : X → Y)
    (init : (Fin n → Y) → PMF State)
    (step : (t : Fin n) → (Fin n → Y) → State → Y → PMF (Fin n × State))
    (S R : Fin n → X) :
    ∀ (k : ℕ) (hk : k ≤ n),
      runPrefix (fun S' ↦ init (φ ∘ S')) (fun t S' st r ↦ step t (φ ∘ S') st (φ r)) S R k hk =
        runPrefix init step (φ ∘ S) (φ ∘ R) k hk
  | 0, hk => by rw [runPrefix_zero, runPrefix_zero]
  | k + 1, hk => by
    rw [runPrefix_succ, runPrefix_succ, runPrefix_lift φ init step S R k (Nat.le_of_succ_le hk)]
    rfl

/-- Lift any causal online matching algorithm `A` on `Y` along a map `φ : X → Y` to a causal
online matching algorithm on `X` (`main.tex` lines 838–839). -/
noncomputable def liftOnlineAlg {X Y : Type*} {n : ℕ} (φ : X → Y) (A : OnlineMatchingAlg Y n) :
    OnlineMatchingAlg X n where
  State := A.State
  init S := A.init (φ ∘ S)
  step t S st r := A.step t (φ ∘ S) st (φ r)
  valid S R f hf := by
    have hseq : runSeq (fun S' ↦ A.init (φ ∘ S'))
        (fun t S' st r ↦ A.step t (φ ∘ S') st (φ r)) S R =
        runSeq A.init A.step (φ ∘ S) (φ ∘ R) := by
      rw [runSeq_eq, runPrefix_lift, ← runSeq_eq]
    rw [hseq] at hf
    exact A.valid (φ ∘ S) (φ ∘ R) f hf

lemma run_liftOnlineAlg {X Y : Type*} {n : ℕ} (φ : X → Y) (A : OnlineMatchingAlg Y n)
    (S R : Fin n → X) :
    (liftOnlineAlg φ A).run S R = A.run (φ ∘ S) (φ ∘ R) := by
  rw [OnlineMatchingAlg.run_eq, OnlineMatchingAlg.run_eq, runSeq_eq, runSeq_eq]
  change PMF.map Prod.fst (runPrefix (fun S' ↦ A.init (φ ∘ S'))
    (fun t S' st r ↦ A.step t (φ ∘ S') st (φ r)) S R n le_rfl) = _
  rw [runPrefix_lift]

lemma runPerm_liftOnlineAlg {X Y : Type*} {n : ℕ} (φ : X → Y) (A : OnlineMatchingAlg Y n)
    (S R : Fin n → X) :
    (liftOnlineAlg φ A).runPerm S R = A.runPerm (φ ∘ S) (φ ∘ R) := by
  ext π
  rw [OnlineMatchingAlg.runPerm_apply, OnlineMatchingAlg.runPerm_apply, run_liftOnlineAlg]

/-- Lifting any distributionally server-permutation-equivariant algorithm preserves
`ServerPermInvariant`. -/
theorem serverPermInvariant_liftOnlineAlg {X Y : Type*} [PseudoMetricSpace X] {n : ℕ}
    (φ : X → Y) (A : OnlineMatchingAlg Y n)
    (hrun : ∀ (S' R' : Fin n → Y) (τ : Equiv.Perm (Fin n)),
      A.run S' R' = (A.run (S' ∘ τ) R').map (fun f ↦ τ ∘ f)) :
    ServerPermInvariant (liftOnlineAlg φ A) := by
  intro S R τ
  have h : (liftOnlineAlg φ A).run S R =
      ((liftOnlineAlg φ A).run (S ∘ τ) R).map (fun f ↦ τ ∘ f) := by
    rw [run_liftOnlineAlg, run_liftOnlineAlg]
    exact hrun (φ ∘ S) (φ ∘ R) τ
  rw [algCost_eq, algCost_eq, h, Cslib.Probability.PMF.sum_map_mul]
  rfl

private lemma pmf_runPerm_sum_toReal_eq_one {X : Type*} {n : ℕ} (A : OnlineMatchingAlg X n)
    (S R : Fin n → X) :
    ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal = 1 := by
  have ht := (A.runPerm S R).tsum_coe
  rw [tsum_fintype] at ht
  have hto := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_sum (fun π _ ↦ PMF.apply_ne_top _ π), ENNReal.toReal_one] at hto
  exact hto

/-- **Lemma `lem:hg-to-hst`** (`main.tex` lines 833–854, deterministic version):
for any online algorithm `A` on the `2^d`-ary `2`-HST of height `h` and all `S, R` in `[0, 1]^d`,
`cost(A'; S, R) ≤ √d * (cost(A; T(S), T(R)) / 4 + n * 2^(-h))`. -/
theorem hg_to_hst (d h n : ℕ)
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    {S R : Fin n → EuclideanSpace ℝ (Fin d)}
    (hS : ∀ i, S i ∈ unitCube d) (hR : ∀ i, R i ∈ unitCube d) :
    algCost (liftOnlineAlg (dyadicLeaf d h) A) S R ≤
      Real.sqrt d *
        (algCost A (dyadicLeaf d h ∘ S) (dyadicLeaf d h ∘ R) / 4 +
          (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
  rw [algCost_eq_sum_runPerm, algCost_eq_sum_runPerm, runPerm_liftOnlineAlg]
  set φ := dyadicLeaf d h
  have hmc : ∀ π : Equiv.Perm (Fin n),
      matchingCost S R π ≤
        Real.sqrt d * (matchingCost (φ ∘ S) (φ ∘ R) π / 4 + (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
    intro π
    rw [matchingCost_eq, matchingCost_eq]
    calc
      ∑ i : Fin n, dist (S (π i)) (R i)
        ≤ ∑ i : Fin n, Real.sqrt d *
            (dist (φ (S (π i))) (φ (R i)) / 4 + (2 : ℝ) ^ (-(h : ℤ))) :=
          Finset.sum_le_sum fun i _ ↦ euclidean_dist_le_dyadicLeaf d h (hS (π i)) (hR i)
      _ = Real.sqrt d *
            ((∑ i : Fin n, dist ((φ ∘ S) (π i)) ((φ ∘ R) i)) / 4 +
              (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
  calc
    ∑ π : Equiv.Perm (Fin n), (A.runPerm (φ ∘ S) (φ ∘ R) π).toReal * matchingCost S R π
      ≤ ∑ π : Equiv.Perm (Fin n), (A.runPerm (φ ∘ S) (φ ∘ R) π).toReal *
          (Real.sqrt d * (matchingCost (φ ∘ S) (φ ∘ R) π / 4 + (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ)))) :=
        Finset.sum_le_sum fun π _ ↦
          mul_le_mul_of_nonneg_left (hmc π) ENNReal.toReal_nonneg
    _ = Real.sqrt d *
          ((∑ π : Equiv.Perm (Fin n),
              (A.runPerm (φ ∘ S) (φ ∘ R) π).toReal * matchingCost (φ ∘ S) (φ ∘ R) π) / 4 +
            (∑ π : Equiv.Perm (Fin n), (A.runPerm (φ ∘ S) (φ ∘ R) π).toReal) *
              ((n : ℝ) * (2 : ℝ) ^ (-(h : ℤ)))) := by
        rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ ↦ by ring
    _ = Real.sqrt d *
          ((∑ π : Equiv.Perm (Fin n),
              (A.runPerm (φ ∘ S) (φ ∘ R) π).toReal * matchingCost (φ ∘ S) (φ ∘ R) π) / 4 +
            (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
        rw [pmf_runPerm_sum_toReal_eq_one, one_mul]

/-- The pushforward of a product measure under coordinatewise `dyadicLeaf d h` is the product of
the coordinate pushforward measures. -/
lemma measure_pi_map_dyadicLeaf {d h n : ℕ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)] :
    Measure.pi (fun i ↦ (D i).map (dyadicLeaf d h)) =
      (Measure.pi D).map (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ dyadicLeaf d h ∘ R) := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf d h)) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_comp_dyadicLeaf d h n) (MeasurableSet.univ_pi hs)]
  have hpre : (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ dyadicLeaf d h ∘ R) ⁻¹'
        Set.univ.pi s = Set.univ.pi (fun i ↦ dyadicLeaf d h ⁻¹' s i) := by
    ext R; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (measurable_dyadicLeaf d h) (hs i)]

private lemma algCost_le_sum_dist_zero_add {d n : ℕ}
    (A : OnlineMatchingAlg (EuclideanSpace ℝ (Fin d)) n)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) {R : Fin n → EuclideanSpace ℝ (Fin d)}
    (hR : ∀ i, R i ∈ unitCube d) :
    algCost A S R ≤ (∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d := by
  rw [algCost_eq_sum_runPerm]
  have hmc : ∀ π : Equiv.Perm (Fin n),
      matchingCost S R π ≤ (∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d := by
    intro π
    rw [matchingCost_eq]
    calc
      ∑ i : Fin n, dist (S (π i)) (R i)
        ≤ ∑ i : Fin n, (dist (S (π i)) 0 + Real.sqrt d) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri := dist_triangle (S (π i)) 0 (R i)
          rw [dist_comm 0 (R i)] at htri
          linarith [dist_zero_le_sqrt_dim_of_mem_unitCube (hR i)]
      _ = (∑ i : Fin n, dist (S (π i)) 0) + (n : ℝ) * Real.sqrt d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d := by
          rw [Equiv.sum_comp π (fun j : Fin n ↦ dist (S j) 0)]
  calc
    ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal * matchingCost S R π
      ≤ ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal *
          ((∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d) :=
        Finset.sum_le_sum fun π _ ↦
          mul_le_mul_of_nonneg_left (hmc π) ENNReal.toReal_nonneg
    _ = (∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal) *
          ((∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d) := by rw [← Finset.sum_mul]
    _ = (∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d := by
        rw [pmf_runPerm_sum_toReal_eq_one, one_mul]

private lemma measurable_uncurry_algCost_lift {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n) :
    Measurable (Function.uncurry (algCost (liftOnlineAlg (dyadicLeaf d h) A))) := by
  let g : Equiv.Perm (Fin n) →
      (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) ×
        (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) → ℝ :=
    fun π q ↦ (A.runPerm q.1 q.2 π).toReal
  have hrew : Function.uncurry (algCost (liftOnlineAlg (dyadicLeaf d h) A)) =
      fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ∑ π : Equiv.Perm (Fin n),
          g π (dyadicLeaf d h ∘ p.1, dyadicLeaf d h ∘ p.2) * matchingCost p.1 p.2 π := by
    funext ⟨S, R⟩
    rw [Function.uncurry_apply_pair, algCost_eq_sum_runPerm, runPerm_liftOnlineAlg]
  rw [hrew]
  refine Finset.measurable_sum _ fun π _ ↦ Measurable.mul ?_ ?_
  · exact (measurable_of_countable (g π)).comp
      (((measurable_comp_dyadicLeaf d h n).comp measurable_fst).prodMk
        ((measurable_comp_dyadicLeaf d h n).comp measurable_snd))
  · have hcost : Continuous
        (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          matchingCost p.1 p.2 π) := by
      have hmc : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
            matchingCost p.1 p.2 π) =
          fun p ↦ ∑ i : Fin n, dist (p.1 (π i)) (p.2 i) := by
        funext p; exact matchingCost_eq p.1 p.2 π
      rw [hmc]
      fun_prop
    exact hcost.measurable

lemma integrable_algCost_liftOnlineAlg {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    Integrable (fun R ↦ algCost (liftOnlineAlg (dyadicLeaf d h) A) S R) (Measure.pi D) := by
  have hm : Measurable (fun R ↦ algCost (liftOnlineAlg (dyadicLeaf d h) A) S R) :=
    (measurable_uncurry_algCost_lift A).comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d) ?_
  filter_upwards [ae_mem_unitCube_pi D hsupp] with R hR
  rw [Real.norm_eq_abs, abs_of_nonneg (algCost_nonneg _ S R)]
  exact algCost_le_sum_dist_zero_add _ S hR

lemma integrable_expAlgCost_liftOnlineAlg {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    Integrable (fun S ↦ expAlgCost (liftOnlineAlg (dyadicLeaf d h) A) S (Measure.pi D))
      (Measure.pi D) := by
  have hsm : StronglyMeasurable
      (fun S ↦ expAlgCost (liftOnlineAlg (dyadicLeaf d h) A) S (Measure.pi D)) := by
    simp_rw [expAlgCost_eq]
    exact (measurable_uncurry_algCost_lift A).stronglyMeasurable.integral_prod_right
  refine Integrable.of_bound hsm.aestronglyMeasurable (2 * (n : ℝ) * Real.sqrt d) ?_
  filter_upwards [ae_mem_unitCube_pi D hsupp] with S hS
  have hnn : 0 ≤ expAlgCost (liftOnlineAlg (dyadicLeaf d h) A) S (Measure.pi D) := by
    rw [expAlgCost_eq]
    exact integral_nonneg fun R ↦ algCost_nonneg _ S R
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, expAlgCost_eq]
  have hsumS : ∑ i : Fin n, dist (S i) 0 ≤ (n : ℝ) * Real.sqrt d := by
    calc
      ∑ i : Fin n, dist (S i) 0 ≤ ∑ _i : Fin n, Real.sqrt d :=
        Finset.sum_le_sum fun i _ ↦ dist_zero_le_sqrt_dim_of_mem_unitCube (hS i)
      _ = (n : ℝ) * Real.sqrt d := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∫ R, algCost (liftOnlineAlg (dyadicLeaf d h) A) S R ∂Measure.pi D
      ≤ ∫ _R, (2 * (n : ℝ) * Real.sqrt d) ∂Measure.pi D := by
        refine integral_mono_ae (integrable_algCost_liftOnlineAlg A S D hsupp)
          (integrable_const _) ?_
        filter_upwards [ae_mem_unitCube_pi D hsupp] with R hR
        linarith [algCost_le_sum_dist_zero_add (liftOnlineAlg (dyadicLeaf d h) A) S hR]
    _ = 2 * (n : ℝ) * Real.sqrt d := by simp [integral_const, probReal_univ]

private lemma measurable_uncurry_algCost_sampleReduce_lift {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (τ : Equiv.Perm (Fin n)) :
    Measurable (Function.uncurry fun sample R ↦
      algCost ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample (sample ∘ τ))
        S R) := by
  let g : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) ×
        (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) → ℝ :=
    fun π π₀ q ↦ (PMF.map (fun σ ↦ π₀ * σ) (A.runPerm q.1 q.2) π).toReal
  let emb : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) ×
        (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) :=
    fun q ↦ (dyadicLeaf d h ∘ (q.1 ∘ τ), dyadicLeaf d h ∘ q.2)
  have hrew : (Function.uncurry fun sample R ↦
        algCost ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample (sample ∘ τ))
          S R) =
      fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ∑ π : Equiv.Perm (Fin n),
          (∑ π₀ : Equiv.Perm (Fin n),
            {q : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) |
              chooseMinCostMatching S (q.1 ∘ τ) = π₀}.indicator
              (fun q ↦ g π π₀ (emb q)) p) *
            matchingCost S p.2 π := by
    funext ⟨sample, R⟩
    rw [Function.uncurry_apply_pair, algCost_eq_sum_runPerm, sampleReduceAlg_runPerm,
      runPerm_liftOnlineAlg]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single (chooseMinCostMatching S (sample ∘ τ))]
    · rw [Set.indicator_of_mem rfl]
    · intro π₀ _ hne
      rw [Set.indicator_of_notMem (by simpa using Ne.symm hne)]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hrew]
  have hperm_meas : Measurable (fun sample : Fin n → EuclideanSpace ℝ (Fin d) ↦ sample ∘ τ) :=
    (continuous_pi fun i ↦ continuous_apply (τ i)).measurable
  have hemb_meas : Measurable emb :=
    (((measurable_comp_dyadicLeaf d h n).comp hperm_meas).comp measurable_fst).prodMk
      ((measurable_comp_dyadicLeaf d h n).comp measurable_snd)
  refine Finset.measurable_sum _ fun π _ ↦ Measurable.mul ?_ ?_
  · refine Finset.measurable_sum _ fun π₀ _ ↦ Measurable.indicator ?_ ?_
    · exact (measurable_of_countable (g π π₀)).comp hemb_meas
    · exact (measurableSet_chooseMinCostMatching_eq S π₀).preimage
        (hperm_meas.comp measurable_fst)
  · exact (continuous_matchingCost_right S π).measurable.comp measurable_snd

lemma integrable_algCost_sampleReduceAlg_liftOnlineAlg {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    (S sample : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    Integrable (fun R ↦
        algCost ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample sample) S R)
      (Measure.pi D) := by
  have hm : Measurable (fun R ↦
      algCost ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample sample) S R) := by
    have h1 := (measurable_uncurry_algCost_sampleReduce_lift A S 1).comp
      (measurable_const.prodMk measurable_id :
        Measurable fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ (sample, R))
    have hrew : ((Function.uncurry fun sample' R ↦
          algCost ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample
            (sample' ∘ (1 : Equiv.Perm (Fin n)))) S R) ∘
          fun R ↦ (sample, R)) =
        fun R ↦ algCost
          ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample sample) S R := by
      funext R
      simp [Function.uncurry]
    rwa [hrew] at h1
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d) ?_
  filter_upwards [ae_mem_unitCube_pi D hsupp] with R hR
  rw [Real.norm_eq_abs, abs_of_nonneg (algCost_nonneg _ S R)]
  exact algCost_le_sum_dist_zero_add _ S hR

lemma integrable_expAlgCost_sampleReduceAlg_liftOnlineAlg {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1)
    (τ : Equiv.Perm (Fin n)) :
    Integrable (fun sample ↦
        expAlgCost
          ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample (sample ∘ τ))
          S (Measure.pi D))
      (Measure.pi D) := by
  have hsm : StronglyMeasurable (fun sample ↦
      expAlgCost
        ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample (sample ∘ τ))
        S (Measure.pi D)) := by
    simp_rw [expAlgCost_eq]
    exact (measurable_uncurry_algCost_sampleReduce_lift A S τ).stronglyMeasurable
      |>.integral_prod_right
  refine Integrable.of_bound hsm.aestronglyMeasurable
    ((∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d)
    (Filter.Eventually.of_forall fun sample ↦ ?_)
  have hnn : 0 ≤ expAlgCost
      ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample (sample ∘ τ))
      S (Measure.pi D) := by
    rw [expAlgCost_eq]
    exact integral_nonneg fun R ↦ algCost_nonneg _ S R
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, expAlgCost_eq]
  calc
    ∫ R, algCost ((sampleReduceAlg (liftOnlineAlg (dyadicLeaf d h) A)).withSample (sample ∘ τ))
        S R ∂Measure.pi D
      ≤ ∫ _R, ((∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d) ∂Measure.pi D := by
        refine integral_mono_ae
          (integrable_algCost_sampleReduceAlg_liftOnlineAlg A S (sample ∘ τ) D hsupp)
          (integrable_const _) ?_
        filter_upwards [ae_mem_unitCube_pi D hsupp] with R hR
        exact algCost_le_sum_dist_zero_add _ S hR
    _ = (∑ i : Fin n, dist (S i) 0) + (n : ℝ) * Real.sqrt d := by
        simp [integral_const, probReal_univ]

/-- Distributional form of **Lemma `lem:hg-to-hst`**:
for any product distribution `D` supported on `[0, 1]^d`,
`cost(A'; D, D) ≤ √d * (cost(A; T_* D, T_* D) / 4 + n * 2^(-h))`. -/
theorem expAlgCostBoth_liftOnlineAlg_le {d h n : ℕ}
    (A : OnlineMatchingAlg (HSTLeaf (2 ^ d) h 2 (by norm_num)) n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    expAlgCostBoth (liftOnlineAlg (dyadicLeaf d h) A) (Measure.pi D) ≤
      Real.sqrt d *
        (expAlgCostBoth A (Measure.pi fun i ↦ (D i).map (dyadicLeaf d h)) / 4 +
          (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf d h)) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hne_leaf : (Finset.univ : Finset (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨fun _ ↦ ⟨fun _ ↦ ⟨0, Nat.two_pow_pos d⟩⟩⟩
  set D' : Fin n → Measure (HSTLeaf (2 ^ d) h 2 (by norm_num)) :=
    fun i ↦ (D i).map (dyadicLeaf d h)
  have hmap := measure_pi_map_dyadicLeaf (h := h) D
  have hinner : ∀ S : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, S i ∈ unitCube d) →
      expAlgCost (liftOnlineAlg (dyadicLeaf d h) A) S (Measure.pi D) ≤
        Real.sqrt d *
          (expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D') / 4 +
            (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
    intro S hS
    have hcomp_int : Integrable (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦
        algCost A (dyadicLeaf d h ∘ S) (dyadicLeaf d h ∘ R)) (Measure.pi D) := by
      have hm : Measurable (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦
          algCost A (dyadicLeaf d h ∘ S) (dyadicLeaf d h ∘ R)) :=
        (measurable_of_countable _).comp (measurable_comp_dyadicLeaf d h n)
      let C : ℝ := Finset.univ.sup' hne_leaf
        (fun R' : Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num) ↦
          algCost A (dyadicLeaf d h ∘ S) R')
      refine Integrable.of_bound hm.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun R ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (algCost_nonneg A _ _)]
      exact Finset.le_sup' (f := fun R' ↦ algCost A (dyadicLeaf d h ∘ S) R') (Finset.mem_univ _)
    have hpush : ∫ R, algCost A (dyadicLeaf d h ∘ S) (dyadicLeaf d h ∘ R) ∂Measure.pi D =
        expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D') := by
      rw [expAlgCost_eq, hmap, integral_map (measurable_comp_dyadicLeaf d h n).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    rw [expAlgCost_eq]
    calc
      ∫ R, algCost (liftOnlineAlg (dyadicLeaf d h) A) S R ∂Measure.pi D
        ≤ ∫ R, Real.sqrt d *
            (algCost A (dyadicLeaf d h ∘ S) (dyadicLeaf d h ∘ R) / 4 +
              (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) ∂Measure.pi D := by
          refine integral_mono_ae (integrable_algCost_liftOnlineAlg A S D hsupp)
            (((hcomp_int.div_const 4).add (integrable_const _)).const_mul _) ?_
          filter_upwards [ae_mem_unitCube_pi D hsupp] with R hR
          exact hg_to_hst d h n A hS hR
      _ = Real.sqrt d *
            (expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D') / 4 +
              (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
          rw [integral_const_mul, integral_add (hcomp_int.div_const 4) (integrable_const _),
            integral_div, hpush, integral_const, probReal_univ, one_smul]
  have houter_int : Integrable (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦
      expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D')) (Measure.pi D) := by
    have hm : Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦
        expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D')) := by
      let g : (Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num)) → ℝ :=
        fun S' ↦ expAlgCost A S' (Measure.pi D')
      exact (measurable_of_countable g).comp (measurable_comp_dyadicLeaf d h n)
    let C : ℝ := Finset.univ.sup' hne_leaf
      (fun S' : Fin n → HSTLeaf (2 ^ d) h 2 (by norm_num) ↦ expAlgCost A S' (Measure.pi D'))
    refine Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun S ↦ ?_)
    have hnn : 0 ≤ expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D') := by
      rw [expAlgCost_eq]
      exact integral_nonneg fun R' ↦ algCost_nonneg A _ R'
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact Finset.le_sup' (f := fun S' ↦ expAlgCost A S' (Measure.pi D')) (Finset.mem_univ _)
  have hpush_outer : ∫ S, expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D') ∂Measure.pi D =
      expAlgCostBoth A (Measure.pi D') := by
    rw [expAlgCostBoth_eq, hmap, integral_map (measurable_comp_dyadicLeaf d h n).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [expAlgCostBoth_eq]
  calc
    ∫ S, expAlgCost (liftOnlineAlg (dyadicLeaf d h) A) S (Measure.pi D) ∂Measure.pi D
      ≤ ∫ S, Real.sqrt d *
          (expAlgCost A (dyadicLeaf d h ∘ S) (Measure.pi D') / 4 +
            (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) ∂Measure.pi D := by
        refine integral_mono_ae (integrable_expAlgCost_liftOnlineAlg A D hsupp)
          (((houter_int.div_const 4).add (integrable_const _)).const_mul _) ?_
        filter_upwards [ae_mem_unitCube_pi D hsupp] with S hS
        exact hinner S hS
    _ = Real.sqrt d *
          (expAlgCostBoth A (Measure.pi D') / 4 + (n : ℝ) * (2 : ℝ) ^ (-(h : ℤ))) := by
        rw [integral_const_mul, integral_add (houter_int.div_const 4) (integrable_const _),
          integral_div, hpush_outer, integral_const, probReal_univ, one_smul]

end LiftAlg

end Papers.arxiv_2510_20288
