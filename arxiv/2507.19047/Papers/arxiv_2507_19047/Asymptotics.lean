module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, Armin Straub, "Partitions
   with Durfee triangles of fixed size", arXiv:2507.19047v1, https://arxiv.org/abs/2507.19047v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2507_19047.Decomposition
public import Papers.arxiv_2507_19047.Defs

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Partitions into Boundedly Many Parts and $q$-Pochhammer Asymptotics

Generating function and first-order asymptotics for partitions with at most $d$ parts, rational
generating functions $\gamma_d(q) / (q; q)_d$, and comparison bounds yielding the first-order
asymptotic for $a_d(n)$ (`arXiv:2507.19047`, Section 3).

## Main declarations

- `partBoundedCount`, `partBoundedCount_def`, `partBoundedSeries`, `coeff_partBoundedSeries`,
  `partBoundedCount_eq_card_restricted`, `polyQPochhammer_mul_partBoundedSeries`: partitions into
  at most $d$ parts and their generating series.
- `pow_add_const_sub_pow_isBigO`, `qPochhammer_rational_coeff_isBigO`,
  `partBoundedCount_isBigO`, `partBoundedCount_add_const_isBigO`: asymptotic difference and
  $q$-Pochhammer partial-fraction estimates.
- `partBoundedCount_le_stepCount`, `stepCount_le_partBoundedCount_add`, `stepCount_isBigO`:
  sandwich bounds $p_d(n) \le a_d(n) \le p_d(n + T_d)$ and first-order asymptotic for $a_d(n)$.

## Source correspondence

Compiled source `partitions-rook-decomposition.tex`:
- Section 3 (`sec:Ad`), `\label{eq:pd:gf}`: `partBoundedCount`, `partBoundedSeries`,
  `partBoundedCount_eq_card_restricted`, `polyQPochhammer_mul_partBoundedSeries`.
- Section 3 (`sec:Ad`), `\label{eq:cd:asy:first}`: `qPochhammer_rational_coeff_isBigO`.
- Section 3 (`sec:Ad`), `\label{eq:pd:asy:first}`: `partBoundedCount_isBigO`.
- Section 3 (`sec:Ad`), `\label{eq:ad:pd:bounds}`: `partBoundedCount_le_stepCount`,
  `stepCount_le_partBoundedCount_add`.
- Section 3 (`sec:Ad`), Lemma 3.6 (`\label{eq:ad:asy:first}`): `stepCount_isBigO`.
-/

public section

namespace Papers.arxiv_2507_19047

open Filter Finset
open scoped Polynomial

/-! ### Partitions with at most $d$ parts and generating function -/

/-- $p_d(n)$, the number of partitions of `n` into at most `d` parts. -/
def partBoundedCount (d n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card ≤ d}

/-- Unfolding of `partBoundedCount`. -/
theorem partBoundedCount_def (d n : ℕ) :
    partBoundedCount d n = #{p : n.Partition | p.parts.card ≤ d} := by
  unfold partBoundedCount
  rfl

/-- Generating series $\sum_{n=0}^{\infty} p_d(n) q^n$ over a semiring `R`. -/
noncomputable def partBoundedSeries (R : Type*) [Semiring R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (partBoundedCount d n : R)

/-- Coefficient extraction for `partBoundedSeries`. -/
@[simp, grind =]
theorem coeff_partBoundedSeries (R : Type*) [Semiring R] (d n : ℕ) :
    PowerSeries.coeff n (partBoundedSeries R d) = (partBoundedCount d n : R) := by
  unfold partBoundedSeries
  exact PowerSeries.coeff_mk n _

private lemma card_parts_le_iff_conjugate {n d : ℕ} (p : n.Partition) :
    p.parts.card ≤ d ↔ ∀ i ∈ p.conjugate.parts, i ≤ d := by
  constructor
  · intro hp i hi
    rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens] at hi
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_range] at hi
    obtain ⟨j, _, rfl⟩ := hi
    rw [YoungDiagram.rowLen_transpose]
    exact ((YoungDiagram.ofPartition p).colLen_anti 0 j (Nat.zero_le j)).trans
      ((YoungDiagram.colLen_zero_ofPartition p).le.trans hp)
  · intro h
    rcases Nat.eq_zero_or_pos p.parts.card with h0 | hpos
    · omega
    · have hcol0 : 0 < (YoungDiagram.ofPartition p).colLen 0 := by
        rwa [YoungDiagram.colLen_zero_ofPartition]
      have hcolT : 0 < (YoungDiagram.ofPartition p).transpose.colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_transpose.mpr (YoungDiagram.mem_iff_lt_colLen.mpr hcol0))
      have hpart : p.parts.card ∈ p.conjugate.parts := by
        rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens]
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_range]
        exact ⟨0, hcolT,
          by rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition]⟩
      exact h _ hpart

/-- Conjugation bijection $p_d(n) = \#\mathrm{restricted}(n, \le d)$. -/
theorem partBoundedCount_eq_card_restricted (d n : ℕ) :
    partBoundedCount d n = #(Nat.Partition.restricted n (· ≤ d)) := by
  rw [partBoundedCount_def, Nat.Partition.restricted]
  refine Finset.card_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (card_parts_le_iff_conjugate p).mp hp
  · intro p₁ _ p₂ _ h
    simpa using congrArg Nat.Partition.conjugate h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Nat.Partition.conjugate_conjugate q⟩
    rw [card_parts_le_iff_conjugate, Nat.Partition.conjugate_conjugate]
    exact hq

private lemma card_restricted_succ (d n : ℕ) :
    #(Nat.Partition.restricted n (· ≤ d + 1)) =
      #(Nat.Partition.restricted n (· ≤ d)) +
        if d + 1 ≤ n then #(Nat.Partition.restricted (n - (d + 1)) (· ≤ d + 1)) else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun x ↦ d + 1 ∈ x.parts), add_comm]
  congr 1
  · refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Nat.Partition.restricted, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, hn⟩ i hi ↦ have := hx i hi; by
        have hne : i ≠ d + 1 := fun e ↦ hn (e ▸ hi)
        omega,
      fun hx ↦ ⟨fun i hi ↦ (hx i hi).trans (Nat.le_succ d), fun hm ↦ by have := hx _ hm; omega⟩⟩
  · split_ifs with hle
    · let e := Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ d + 1) hle
      refine Finset.card_bij (fun x hx ↦ e ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hx.1 i (Multiset.erase_subset _ _ hi)
      · exact fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective heq)
      · intro y hy
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(e.symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (e.symm y).2⟩, e.apply_symm_apply y⟩
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
        rcases hi with rfl | hi <;> [exact le_rfl; exact hy i hi]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hmem ↦ hle (Nat.Partition.le_of_mem_parts hmem)

/-- Generating function identity $(q; q)_d \sum_{n \ge 0} p_d(n) q^n = 1$ (`\label{eq:pd:gf}`). -/
theorem polyQPochhammer_mul_partBoundedSeries (R : Type*) [CommRing R] (d : ℕ) :
    (QAnalogue.polyQPochhammer R d : PowerSeries R) * partBoundedSeries R d = 1 := by
  induction d with
  | zero =>
    have hs0 : partBoundedSeries R 0 = 1 := by
      ext n
      rw [coeff_partBoundedSeries, partBoundedCount_def, PowerSeries.coeff_one]
      split_ifs with hn
      · subst hn; have hu : (Finset.univ.filter fun p : (0 : ℕ).Partition ↦ p.parts.card ≤ 0) =
          Finset.univ := by ext p; simp
        rw [hu, Finset.card_univ, Fintype.card_unique, Nat.cast_one]
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hn <| by
          have h0 : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
          simpa [h0] using p.parts_sum.symm), Nat.cast_zero]
    rw [QAnalogue.polyQPochhammer_zero, Polynomial.coe_one, hs0, mul_one]
  | succ d ih =>
    have hstep : (1 - PowerSeries.X ^ (d + 1) : PowerSeries R) * partBoundedSeries R (d + 1) =
        partBoundedSeries R d := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_partBoundedSeries,
        coeff_partBoundedSeries, coeff_partBoundedSeries, partBoundedCount_eq_card_restricted,
        partBoundedCount_eq_card_restricted, card_restricted_succ,
        ← partBoundedCount_eq_card_restricted]
      split_ifs with hle
      · rw [← partBoundedCount_eq_card_restricted]; push_cast; ring
      · simp
    have hpoch : (QAnalogue.polyQPochhammer R (d + 1) : PowerSeries R) =
        (QAnalogue.polyQPochhammer R d : PowerSeries R) * (1 - PowerSeries.X ^ (d + 1)) := by
      rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_succ_right,
        ← QAnalogue.polyQPochhammer_def, ← pow_succ']; simp
    rw [hpoch, mul_assoc, hstep, ih]

/-! ### Asymptotic difference and $q$-Pochhammer partial-fraction estimates -/

/-- Difference asymptotic $((n + c)^m - n^m) = O(n^{m - 1})$ as $n \to \infty$ for all
`m c : ℕ` (with `zpow` exponent `(m : ℤ) - 1`). -/
theorem pow_add_const_sub_pow_isBigO (m c : ℕ) :
    (fun n : ℕ ↦ ((n : ℝ) + (c : ℝ)) ^ m - (n : ℝ) ^ m) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((m : ℤ) - 1)) := by
  cases m with
  | zero => simpa using (Asymptotics.isBigO_zero (g := fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℤ)) (l := atTop))
  | succ m =>
    refine Asymptotics.IsBigO.of_bound ((m + 1 : ℝ) * (2 : ℝ) ^ m * (c : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (max c 1)] with n hn
    have hcn : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left c 1) hn
    have hdiff := (geom_sum₂_mul ((n : ℝ) + (c : ℝ)) (n : ℝ) (m + 1)).symm
    rw [show ((n : ℝ) + (c : ℝ)) - (n : ℝ) = (c : ℝ) by ring] at hdiff
    simp only [Nat.succ_sub_one] at hdiff
    have hsum : ∑ i ∈ Finset.range (m + 1), ((n : ℝ) + (c : ℝ)) ^ i * (n : ℝ) ^ (m - i) ≤
        (m + 1 : ℝ) * (2 : ℝ) ^ m * (n : ℝ) ^ m := by
      calc ∑ i ∈ Finset.range (m + 1), ((n : ℝ) + (c : ℝ)) ^ i * (n : ℝ) ^ (m - i)
          ≤ ∑ _i ∈ Finset.range (m + 1), (2 : ℝ) ^ m * (n : ℝ) ^ m := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc ((n : ℝ) + (c : ℝ)) ^ i * (n : ℝ) ^ (m - i)
                ≤ (2 * (n : ℝ)) ^ i * (n : ℝ) ^ (m - i) := by gcongr; linarith
              _ = (2 : ℝ) ^ i * ((n : ℝ) ^ i * (n : ℝ) ^ (m - i)) := by rw [mul_pow]; ring
              _ = (2 : ℝ) ^ i * (n : ℝ) ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
              _ ≤ (2 : ℝ) ^ m * (n : ℝ) ^ m := by gcongr; norm_num
        _ = (m + 1 : ℝ) * (2 : ℝ) ^ m * (n : ℝ) ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by gcongr; linarith)),
      abs_of_nonneg (by positivity), hdiff]
    calc _ ≤ ((m + 1 : ℝ) * (2 : ℝ) ^ m * (n : ℝ) ^ m) * (c : ℝ) := by gcongr
      _ = ((m + 1 : ℝ) * (2 : ℝ) ^ m * (c : ℝ)) * (n : ℝ) ^ m := by ring

private lemma isBigO_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ i ∈ s, f i =O[Filter.atTop] g) : (fun n ↦ ∑ i ∈ s, f i n) =O[Filter.atTop] g := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Asymptotics.isBigO_zero (g := g) (l := atTop))
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert ha] using h.1.add (ih h.2)

private lemma choose_add_isBigO_zpow {k m : ℕ} (hkm : k ≤ m) :
    (fun n : ℕ ↦ ((n + k).choose k : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (m : ℤ)) := by
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ k / (k.factorial : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left k 1) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right k 1) hn
  have hle : ((n + k).choose k : ℝ) ≤ ((n : ℝ) + (k : ℝ)) ^ k / (k.factorial : ℝ) := by
    simpa [Nat.cast_add] using (Nat.choose_le_pow_div k (n + k) : _)
  rw [zpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  calc ((n + k).choose k : ℝ) ≤ ((n : ℝ) + (k : ℝ)) ^ k / (k.factorial : ℝ) := hle
    _ ≤ (2 * (n : ℝ)) ^ k / (k.factorial : ℝ) := by gcongr; linarith
    _ = ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ k := by rw [mul_pow]; ring
    _ ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ m := by
        gcongr

private noncomputable def stretch (m : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if m ∣ n then PowerSeries.coeff (n / m) f else 0

private lemma coeff_stretch (m : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (stretch m f) = if m ∣ n then PowerSeries.coeff (n / m) f else 0 :=
  PowerSeries.coeff_mk n _

private lemma stretch_one {m : ℕ} (hm : 1 ≤ m) : stretch m (1 : PowerSeries ℚ) = 1 := by
  ext n; rw [coeff_stretch, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · split_ifs with hdvd heq
    · exact absurd heq (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hm).ne'
    · rfl
    · rfl

private lemma stretch_mul {m : ℕ} (hm : 1 ≤ m) (f g : PowerSeries ℚ) :
    stretch m (f * g) = stretch m f * stretch m g := by
  ext n; rw [coeff_stretch, PowerSeries.coeff_mul, PowerSeries.coeff_mul]; simp only [coeff_stretch]
  split_ifs with hdvd
  · have hfilt : ∑ x ∈ Finset.antidiagonal n,
        (if m ∣ x.1 then PowerSeries.coeff (x.1 / m) f else 0) *
          (if m ∣ x.2 then PowerSeries.coeff (x.2 / m) g else 0) =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ m ∣ x.1 ∧ m ∣ x.2),
          PowerSeries.coeff (x.1 / m) f * PowerSeries.coeff (x.2 / m) g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : m ∣ x.1 <;> by_cases h2 : m ∣ x.2 <;> simp [h1, h2]
    rw [hfilt]
    refine Finset.sum_bij' (fun ij _ ↦ (m * ij.1, m * ij.2)) (fun ab _ ↦ (ab.1 / m, ab.2 / m))
      ?_ ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij; rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by calc m * ij.1 + m * ij.2 = m * (ij.1 + ij.2) := by ring
        _ = m * (n / m) := by rw [hij]
        _ = n := Nat.mul_div_cancel' hdvd, dvd_mul_right m ij.1, dvd_mul_right m ij.2⟩
    · intro ab hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab; rw [Finset.mem_antidiagonal]
      obtain ⟨a, ha⟩ := hab.2.1; obtain ⟨b, hb⟩ := hab.2.2
      rw [ha, hb, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]
      have hab1 : m * a + m * b = n := by simpa [ha, hb] using hab.1
      exact mul_left_cancel₀ (Nat.ne_of_gt hm) (by rw [mul_add, hab1, Nat.mul_div_cancel' hdvd])
    · intro ij _; ext <;> dsimp <;> rw [Nat.mul_div_right _ hm]
    · intro ab hab; rw [Finset.mem_filter] at hab
      ext <;> simp [Nat.mul_div_cancel' hab.2.1, Nat.mul_div_cancel' hab.2.2]
    · intro ij _; simp [Nat.mul_div_right _ hm]
  · symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    split_ifs with h1 h2
    · exact absurd (hx ▸ dvd_add h1 h2) hdvd
    · simp
    · simp
    · simp

private lemma stretch_pow {m : ℕ} (hm : 1 ≤ m) (f : PowerSeries ℚ) (k : ℕ) :
    stretch m (f ^ k) = (stretch m f) ^ k := by
  induction k with
  | zero => simpa using stretch_one hm
  | succ k ih => rw [pow_succ, pow_succ, stretch_mul hm, ih]

private lemma stretch_one_sub_X {m : ℕ} (hm : 1 ≤ m) :
    stretch m (1 - PowerSeries.X : PowerSeries ℚ) = 1 - PowerSeries.X ^ m := by
  ext n; rw [coeff_stretch, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
    map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [show (0 : ℕ) ≠ m by omega]
  · rcases eq_or_ne n m with rfl | hnm
    · simp [Nat.div_self hm, hn0]
    · by_cases hdvd : m ∣ n
      · have h0 : n / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hm).ne'
        have h1 : n / m ≠ 1 := fun heq ↦
          hnm ((Nat.mul_div_cancel' hdvd).symm.trans (by rw [heq, mul_one]))
        simp [hdvd, hn0, hnm, h0, h1]
      · simp [hdvd, hn0, hnm]

private lemma coeff_poly_mul_stretch_invOneSubPow_isBigO (H : ℚ[X]) (m : ℕ) {k d : ℕ}
    (hk : k ≤ d) :
    (fun n : ℕ ↦ ((PowerSeries.coeff n
        ((H : PowerSeries ℚ) * stretch m (PowerSeries.invOneSubPow ℚ (k + 1)).val) : ℚ) : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d : ℤ)) := by
  let C : ℝ := ∑ i ∈ Finset.range (H.natDegree + 1), |(H.coeff i : ℝ)|
  have hbound : ∀ n : ℕ, |((PowerSeries.coeff n ((H : PowerSeries ℚ) *
        stretch m (PowerSeries.invOneSubPow ℚ (k + 1)).val) : ℚ) : ℝ)| ≤
      C * ((n + k).choose k : ℝ) := by
    intro n; rw [PowerSeries.coeff_mul, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∑ ab ∈ Finset.antidiagonal n,
        |(↑(PowerSeries.coeff ab.1 (H : PowerSeries ℚ) *
          PowerSeries.coeff ab.2 (stretch m (PowerSeries.invOneSubPow ℚ (k + 1)).val)) : ℝ)| ≤
        ∑ ab ∈ Finset.antidiagonal n, |(H.coeff ab.1 : ℝ)| * ((n + k).choose k : ℝ) := by
      refine Finset.sum_le_sum fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab; rw [Rat.cast_mul, abs_mul, Polynomial.coeff_coe]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [coeff_stretch, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
      split_ifs with hdvd
      · rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.choose_le_choose k
          (show k + ab.2 / m ≤ n + k by have := Nat.div_le_self ab.2 m; omega)
      · simp [Nat.cast_nonneg]
    refine hterm.trans ?_; rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let filt := (Finset.antidiagonal n).filter (fun ab : ℕ × ℕ ↦ ab.1 ≤ H.natDegree)
    have hsplit : ∑ ab ∈ Finset.antidiagonal n, |(H.coeff ab.1 : ℝ)| =
        ∑ ab ∈ filt, |(H.coeff ab.1 : ℝ)| := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ab _ ↦ ?_
      split_ifs with hle
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hle), Rat.cast_zero,
          abs_zero]
    rw [hsplit]
    have hinj : Set.InjOn Prod.fst (filt : Set (ℕ × ℕ)) := fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at ha hb; ext <;> omega
    rw [← Finset.sum_image (f := fun i ↦ |(H.coeff i : ℝ)|) (g := Prod.fst) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hab).2)
  have hbo : (fun n : ℕ ↦ ((PowerSeries.coeff n ((H : PowerSeries ℚ) *
        stretch m (PowerSeries.invOneSubPow ℚ (k + 1)).val) : ℚ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((n + k).choose k : ℝ)) :=
    Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n ↦ by
      have hnn : |((n + k).choose k : ℝ)| = ((n + k).choose k : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hnn]
      exact hbound n)
  exact hbo.trans (choose_add_isBigO_zpow hk)

private lemma succ_div_eq_div_add_ite {m d : ℕ} (hm : 0 < m) :
    (d + 1) / m = d / m + if m ∣ d + 1 then 1 else 0 := by
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · have hkm : m * k = m * (k - 1) + m := by
        calc m * k = m * (k - 1 + 1) := by rw [Nat.sub_add_cancel hkpos]
        _ = m * (k - 1) + m := by rw [Nat.mul_succ]
      have hd : d = m * (k - 1) + (m - 1) := by omega
      rw [hk, Nat.mul_div_right _ hm, hd, Nat.mul_add_div hm,
        Nat.div_eq_of_lt (Nat.sub_lt hm Nat.one_pos)]
      omega
  · have hmod : d % m + 1 < m := by
      have hlt := Nat.mod_lt d hm
      have hne : d % m + 1 ≠ m := fun h ↦ hdvd ⟨d / m + 1, by
        have := Nat.div_add_mod d m; rw [Nat.mul_add, mul_one]; omega⟩
      omega
    have hd : d + 1 = m * (d / m) + (d % m + 1) := by linarith [Nat.div_add_mod d m]
    rw [hd, Nat.mul_add_div hm, Nat.div_eq_of_lt hmod]

private lemma polyQFactorial_eq_prod_cyclotomic (d : ℕ) :
    QAnalogue.polyQFactorial ℚ d =
      ∏ m ∈ Finset.Icc 2 d, (Polynomial.cyclotomic m ℚ) ^ (d / m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [QAnalogue.polyQFactorial_succ, ih, QAnalogue.polyQInt_def, QAnalogue.qInt_def,
      ← Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos d) ℚ]
    have hdiv : (d + 1).divisors.erase 1 = (Finset.Icc 2 (d + 1)).filter (· ∣ d + 1) := by
      ext m
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq]
      exact ⟨fun ⟨hm1, hdvd, _⟩ ↦ ⟨⟨by
          have := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos d); omega,
          Nat.le_of_dvd (Nat.succ_pos d) hdvd⟩, hdvd⟩,
        fun ⟨⟨hm2, _⟩, hdvd⟩ ↦ ⟨by omega, hdvd, Nat.succ_ne_zero d⟩⟩
    have hlift : ∏ m ∈ Finset.Icc 2 d, (Polynomial.cyclotomic m ℚ) ^ (d / m) =
        ∏ m ∈ Finset.Icc 2 (d + 1), (Polynomial.cyclotomic m ℚ) ^ (d / m) := by
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ d + 1),
          Nat.div_eq_of_lt (Nat.lt_succ_self d), pow_zero, mul_one]
    have hite : ∏ m ∈ Finset.Icc 2 (d + 1),
          (if m ∣ d + 1 then Polynomial.cyclotomic m ℚ else 1) =
        ∏ m ∈ Finset.Icc 2 (d + 1),
          (Polynomial.cyclotomic m ℚ) ^ (if m ∣ d + 1 then 1 else 0) :=
      Finset.prod_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [hdiv, Finset.prod_filter, hlift, hite, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m hm ↦ by
      rw [← pow_add, succ_div_eq_div_add_ite (by have := (Finset.mem_Icc.mp hm).1; omega)]

private lemma invOneSubPow_choose_isBigO {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦ (((n + (d - 1)).choose (d - 1) : ℕ) : ℝ) -
        (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simpa using (Asymptotics.isBigO_zero (g := fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℤ) - 2)) (l := atTop))
  · have hd2 : 2 ≤ d := by omega
    have hexp : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    have h1 := (Real.isBigO_choose_sub_pow_div_factorial (d - 1)).comp_tendsto
      (Filter.tendsto_add_atTop_nat (d - 1))
    have hshift : (fun n : ℕ ↦ ((n + (d - 1) : ℕ) : ℝ) ^ (d - 2)) =O[atTop]
        (fun n ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (d - 2)) ?_
      filter_upwards [eventually_ge_atTop (max (d - 1) 1)] with n hn
      have hn1 : ((d - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      rw [← hexp, zpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Nat.cast_add]
      calc ((n : ℝ) + ((d - 1 : ℕ) : ℝ)) ^ (d - 2) ≤ (2 * (n : ℝ)) ^ (d - 2) := by
            gcongr; linarith
        _ = (2 : ℝ) ^ (d - 2) * (n : ℝ) ^ (d - 2) := by rw [mul_pow]
    have h1' : (fun n : ℕ ↦ (((n + (d - 1)).choose (d - 1) : ℕ) : ℝ) -
          ((n + (d - 1) : ℕ) : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) =O[atTop]
        (fun n ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
      simpa [Function.comp_def, show (d - 1) - 1 = d - 2 by omega] using h1.trans hshift
    have h2 : (fun n : ℕ ↦ ((n + (d - 1) : ℕ) : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) -
          (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) =O[atTop]
        (fun n ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
      have hpow := (pow_add_const_sub_pow_isBigO (d - 1) (d - 1)).const_mul_left
        (((d - 1).factorial : ℝ)⁻¹)
      have hexp2 : ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 := by omega
      exact hpow.congr (fun n ↦ by simp only [Nat.cast_add, div_eq_inv_mul, mul_sub])
        (fun n ↦ by rw [hexp2])
    simpa [sub_add_sub_cancel] using h1'.add h2

/-- First-order asymptotic (`\label{eq:cd:asy:first}`) for coefficients of any rational generating
series $\gamma(q) / (q; q)_d$ with $d \ge 1$ and $\gamma \in \mathbb{Q}[q]$. -/
theorem qPochhammer_rational_coeff_isBigO {d : ℕ} (hd : 1 ≤ d) (γ : ℚ[X]) (c : ℕ → ℚ)
    (hc : (QAnalogue.polyQPochhammer ℚ d : PowerSeries ℚ) * PowerSeries.mk c =
      (γ : PowerSeries ℚ)) :
    (fun n : ℕ ↦ (c n : ℝ) -
        ((γ.eval 1 : ℚ) : ℝ) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)) *
          (n : ℝ) ^ (d - 1)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
  let s : Finset ℕ := Finset.Icc 1 d
  let g : ℕ → ℚ[X] := fun m ↦ Polynomial.cyclotomic m ℚ
  let nexp : ℕ → ℕ := fun m ↦ d / m
  have hs1 : (1 : ℕ) ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  have hn1 : nexp 1 = d := Nat.div_one d
  obtain ⟨q, r, hr, hf⟩ := Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow
    (s := s) (g := g) (n := nexp) ((-1 : ℚ[X]) ^ d * γ)
    (fun m _ ↦ Polynomial.cyclotomic.monic m ℚ)
    (fun i _ j _ hij ↦ Polynomial.cyclotomic.isCoprime_rat hij)
  let j0 : Fin (nexp 1) := ⟨0, by omega⟩
  have heval_c1 : (g 1).eval 1 = 0 := by simp [g, Polynomial.cyclotomic_one]
  have heval : (-1 : ℚ) ^ d * γ.eval 1 = (r 1 j0).eval 1 * (d.factorial : ℚ) := by
    have h0 := congrArg (Polynomial.evalRingHom (1 : ℚ)) hf
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_sum, map_prod,
      Polynomial.coe_evalRingHom] at h0
    have hq0 : ∏ m ∈ s, ((g m).eval 1) ^ (nexp m) = 0 :=
      Finset.prod_eq_zero hs1 (by simp [heval_c1, hn1, Nat.ne_of_gt hd])
    have hrem0 : ∀ m ∈ s, m ≠ 1 → (∑ j : Fin (nexp m), (r m j).eval 1 * ((g m).eval 1) ^ j.1 *
        ∏ k ∈ s.erase m, ((g k).eval 1) ^ (nexp k)) = 0 := fun m _ hm1 ↦
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm1.symm, hs1⟩)
          (by simp [heval_c1, hn1, Nat.ne_of_gt hd]), mul_zero]
    have hm1_sum : (∑ j : Fin (nexp 1), (r 1 j).eval 1 * ((g 1).eval 1) ^ j.1 *
        ∏ k ∈ s.erase 1, ((g k).eval 1) ^ (nexp k)) =
        (r 1 j0).eval 1 * ∏ k ∈ s.erase 1, ((g k).eval 1) ^ (nexp k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have htail : ∑ j ∈ Finset.univ.erase j0, (r 1 j).eval 1 * ((g 1).eval 1) ^ j.1 *
          ∏ k ∈ s.erase 1, ((g k).eval 1) ^ (nexp k) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          simp [heval_c1, zero_pow hj0]
      simp [j0, htail]
    have hfac : ∏ k ∈ s.erase 1, ((g k).eval 1) ^ (nexp k) = (d.factorial : ℚ) := by
      have hs_erase : s.erase 1 = Finset.Icc 2 d := by
        ext m; simp only [s, Finset.mem_erase, Finset.mem_Icc]; omega
      rw [hs_erase]; simp_rw [← Polynomial.eval_pow]
      rw [← Polynomial.eval_prod, ← polyQFactorial_eq_prod_cyclotomic d,
        QAnalogue.eval_polyQFactorial, QAnalogue.qFactorial_one_left]
    rw [Finset.sum_eq_single_of_mem 1 hs1 hrem0, hm1_sum, hfac, hq0, mul_zero, zero_add] at h0
    exact h0
  have hr1_eq : r 1 j0 = Polynomial.C ((r 1 j0).eval 1) := by
    have hlt := hr 1 hs1 j0
    rw [show g 1 = Polynomial.X - Polynomial.C 1 by simp [g, Polynomial.cyclotomic_one],
      Polynomial.degree_X_sub_C] at hlt
    by_cases h0 : r 1 j0 = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      have hdeg0 : (r 1 j0).natDegree = 0 := Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hev : (r 1 j0).eval 1 = (r 1 j0).coeff 0 := by nth_rw 1 [hC]; simp
      rwa [← hev] at hC
  choose qm hqm using fun m : ℕ ↦ Polynomial.cyclotomic.dvd_X_pow_sub_one m ℚ
  let gi : ℕ → PowerSeries ℚ := fun m ↦
    -((qm m : PowerSeries ℚ) * stretch m (PowerSeries.invOneSubPow ℚ 1).val)
  have hgi_mul : ∀ m ∈ s, gi m * (g m : PowerSeries ℚ) = 1 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmul : (qm m : PowerSeries ℚ) * (g m : PowerSeries ℚ) = PowerSeries.X ^ m - 1 := by
      rw [← Polynomial.coe_mul, mul_comm, ← hqm m]; simp
    calc gi m * (g m : PowerSeries ℚ)
        = -((qm m : PowerSeries ℚ) * (g m : PowerSeries ℚ)) *
            stretch m (PowerSeries.invOneSubPow ℚ 1).val := by dsimp [gi]; ring
      _ = (1 - PowerSeries.X ^ m) * stretch m (PowerSeries.invOneSubPow ℚ 1).val := by
          rw [hmul]; ring
      _ = stretch m ((1 - PowerSeries.X) * (PowerSeries.invOneSubPow ℚ 1).val) := by
          rw [stretch_mul hm1, stretch_one_sub_X hm1]
      _ = 1 := by
          rw [← pow_one (1 - PowerSeries.X : PowerSeries ℚ),
            ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
            (PowerSeries.invOneSubPow ℚ 1).inv_val, stretch_one hm1]
  have hseries : PowerSeries.mk c = (q : PowerSeries ℚ) +
      ∑ m ∈ s, ∑ j : Fin (nexp m), (r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1) := by
    have hf_ps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hf
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_sum, map_prod,
      Polynomial.coeToPowerSeries.ringHom_apply] at hf_ps
    have hf_mul := congrArg (· * ∏ m ∈ s, (gi m) ^ (nexp m)) hf_ps
    have hcancel : (∏ m ∈ s, (g m : PowerSeries ℚ) ^ (nexp m)) *
        ∏ m ∈ s, (gi m) ^ (nexp m) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun m hm ↦ by rw [← mul_pow, mul_comm, hgi_mul m hm, one_pow]
    have hpoch : (QAnalogue.polyQPochhammer ℚ d : PowerSeries ℚ) =
        (-1 : PowerSeries ℚ) ^ d * ∏ m ∈ s, (g m : PowerSeries ℚ) ^ (nexp m) := by
      rw [QAnalogue.polyQPochhammer_def,
        QAnalogue.qPochhammer_self_eq_neg_one_pow_mul_sub_one_pow_mul_qFactorial,
        ← QAnalogue.polyQFactorial_def, polyQFactorial_eq_prod_cyclotomic d]
      have h1 : s = insert 1 (Finset.Icc 2 d) := by
        ext m; simp only [s, Finset.mem_Icc, Finset.mem_insert]; omega
      dsimp only [g, nexp]
      rw [h1, Finset.prod_insert (by simp), Polynomial.cyclotomic_one, Nat.div_one]
      have hcp := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
        (fun m ↦ (Polynomial.cyclotomic m ℚ) ^ (d / m)) (Finset.Icc 2 d)
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow] at hcp
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_neg, Polynomial.coe_one,
        Polynomial.coe_sub, Polynomial.coe_X, hcp]
      ring
    have hlhs : ((-1 : PowerSeries ℚ) ^ d * (γ : PowerSeries ℚ)) *
        ∏ m ∈ s, (gi m) ^ (nexp m) = PowerSeries.mk c := by
      calc ((-1 : PowerSeries ℚ) ^ d * (γ : PowerSeries ℚ)) * ∏ m ∈ s, (gi m) ^ (nexp m)
          = ((-1 : PowerSeries ℚ) ^ d *
              ((QAnalogue.polyQPochhammer ℚ d : PowerSeries ℚ) * PowerSeries.mk c)) *
              ∏ m ∈ s, (gi m) ^ (nexp m) := by rw [hc]
        _ = ((-1 : PowerSeries ℚ) ^ d * (-1 : PowerSeries ℚ) ^ d) *
              ((∏ m ∈ s, (g m : PowerSeries ℚ) ^ (nexp m)) * ∏ m ∈ s, (gi m) ^ (nexp m)) *
              PowerSeries.mk c := by rw [hpoch]; ring
        _ = PowerSeries.mk c := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, hcancel, one_mul]
    rw [hlhs, add_mul, mul_assoc, hcancel, mul_one, Finset.sum_mul] at hf_mul
    rw [hf_mul]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_erase_mul s _ hm]
    have hinner : (∏ k ∈ s.erase m, (g k : PowerSeries ℚ) ^ (nexp k)) *
        ∏ k ∈ s.erase m, (gi k) ^ (nexp k) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k hk ↦ by
        rw [← mul_pow, mul_comm, hgi_mul k (Finset.mem_of_mem_erase hk), one_pow]
    have hpow_m : (g m : PowerSeries ℚ) ^ j.1 * (gi m) ^ (nexp m) = (gi m) ^ (nexp m - j.1) := by
      calc (g m : PowerSeries ℚ) ^ j.1 * (gi m) ^ (nexp m)
          = (g m : PowerSeries ℚ) ^ j.1 * (gi m ^ j.1 * gi m ^ (nexp m - j.1)) := by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt j.2)]
        _ = ((gi m * (g m : PowerSeries ℚ)) ^ j.1) * (gi m) ^ (nexp m - j.1) := by
            rw [mul_pow]; ring
        _ = (gi m) ^ (nexp m - j.1) := by rw [hgi_mul m hm, one_pow, one_mul]
    calc (r m j : PowerSeries ℚ) * (g m : PowerSeries ℚ) ^ j.1 *
          (∏ k ∈ s.erase m, (g k : PowerSeries ℚ) ^ (nexp k)) *
          ((∏ k ∈ s.erase m, (gi k) ^ (nexp k)) * (gi m) ^ (nexp m))
        = (r m j : PowerSeries ℚ) * ((g m : PowerSeries ℚ) ^ j.1 * (gi m) ^ (nexp m)) *
            ((∏ k ∈ s.erase m, (g k : PowerSeries ℚ) ^ (nexp k)) *
              ∏ k ∈ s.erase m, (gi k) ^ (nexp k)) := by ring
      _ = (r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1) := by rw [hinner, hpow_m, mul_one]
  have hgi1 : gi 1 = -(PowerSeries.invOneSubPow ℚ 1).val := by
    have hq1 : qm 1 = 1 := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℚ)) (by
      have h := hqm 1
      rw [pow_one, Polynomial.cyclotomic_one] at h
      simpa using h.symm)
    simp only [gi, hq1, Polynomial.coe_one, one_mul]
    congr 1; ext n; simp [stretch]
  have hval_pow : ∀ t : ℕ, ((PowerSeries.invOneSubPow ℚ 1).val) ^ t =
      (PowerSeries.invOneSubPow ℚ t).val := fun t ↦ by
    rw [← Units.val_pow_eq_pow_val, PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
      PowerSeries.invOneSubPow_eq_inv_one_sub_pow, ← pow_mul, one_mul]
  have hmain_term : (r 1 j0 : PowerSeries ℚ) * (gi 1) ^ (nexp 1 - j0.1) =
      PowerSeries.C (γ.eval 1 / (d.factorial : ℚ)) * (PowerSeries.invOneSubPow ℚ d).val := by
    have hdf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hr1_val : (r 1 j0).eval 1 = (-1 : ℚ) ^ d * γ.eval 1 / (d.factorial : ℚ) := by
      field_simp [hdf]; linarith [heval]
    have hj0v : (j0 : ℕ) = 0 := rfl
    have hc_pow : (-1 : PowerSeries ℚ) ^ d = PowerSeries.C ((-1 : ℚ) ^ d) := by
      rw [← map_one PowerSeries.C, ← map_neg, ← map_pow]
    rw [hr1_eq, Polynomial.coe_C, hr1_val, hgi1, hj0v, Nat.sub_zero, hn1,
      neg_pow (PowerSeries.invOneSubPow ℚ 1).val d, hval_pow d, ← mul_assoc,
      hc_pow, ← map_mul]
    congr 2
    rw [show ((-1 : ℚ) ^ d * γ.eval 1 / (d.factorial : ℚ)) * (-1 : ℚ) ^ d =
        ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) * (γ.eval 1 / (d.factorial : ℚ)) by ring,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hq_bigO : (fun n : ℕ ↦ ((PowerSeries.coeff n (q : PowerSeries ℚ) : ℚ) : ℝ)) =O[atTop]
      (fun n ↦ (n : ℝ) ^ ((d : ℤ) - 2)) :=
    Asymptotics.IsBigO.of_bound 0 (by
      filter_upwards [eventually_gt_atTop q.natDegree] with n hn
      simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn])
  have herr_bigO : (fun n : ℕ ↦ ∑ m ∈ s, ∑ j : Fin (nexp m),
        if m = 1 ∧ j.1 = 0 then (0 : ℝ) else
          ((PowerSeries.coeff n ((r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1)) : ℚ) : ℝ))
      =O[atTop] (fun n ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
    refine isBigO_sum s _ _ fun m hm ↦ isBigO_sum Finset.univ _ _ fun j _ ↦ ?_
    split_ifs with h10
    · simpa using (Asymptotics.isBigO_zero (g := fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) (l := atTop))
    · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmd : m ≤ d := (Finset.mem_Icc.mp hm).2
      have hd2 : 2 ≤ d := by rcases eq_or_ne m 1 with rfl | hm_ne <;> omega
      have hpow_le : nexp m - j.1 - 1 ≤ d - 2 := by
        rcases eq_or_ne m 1 with rfl | hm_ne
        · have hj0 : j.1 ≠ 0 := fun h0 ↦ h10 ⟨rfl, h0⟩
          omega
        · have hdiv := Nat.div_le_div_left (a := d) (show 2 ≤ m by omega) (by positivity : 0 < 2)
          have hdiv2 : d / 2 ≤ d - 1 := by have := Nat.div_mul_le_self d 2; omega
          have hj := j.2
          dsimp only [nexp] at hj ⊢
          omega
      let H : ℚ[X] := r m j * (-qm m) ^ (nexp m - j.1)
      have heq_ps : (r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1) =
          (H : PowerSeries ℚ) * stretch m (PowerSeries.invOneSubPow ℚ (nexp m - j.1)).val := by
        simp only [gi, H]
        rw [neg_mul_eq_neg_mul, mul_pow, ← Polynomial.coe_neg, ← Polynomial.coe_pow,
          ← stretch_pow hm1, hval_pow, ← mul_assoc, ← Polynomial.coe_mul]
      have hbo := coeff_poly_mul_stretch_invOneSubPow_isBigO H m hpow_le
      rw [show nexp m - j.1 - 1 + 1 = nexp m - j.1 by have := j.2; omega,
        show ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 by omega] at hbo
      simpa only [heq_ps] using hbo
  have hmain_bigO : (fun n : ℕ ↦
        ((PowerSeries.coeff n (PowerSeries.C (γ.eval 1 / (d.factorial : ℚ)) *
          (PowerSeries.invOneSubPow ℚ d).val) : ℚ) : ℝ) -
        ((γ.eval 1 : ℚ) : ℝ) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)) *
          (n : ℝ) ^ (d - 1)) =O[atTop] (fun n ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
    have hcoeff_eq : ∀ n : ℕ,
        ((PowerSeries.coeff n (PowerSeries.C (γ.eval 1 / (d.factorial : ℚ)) *
            (PowerSeries.invOneSubPow ℚ d).val) : ℚ) : ℝ) -
          ((γ.eval 1 : ℚ) : ℝ) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)) *
            (n : ℝ) ^ (d - 1) =
          (((γ.eval 1 : ℚ) : ℝ) / (d.factorial : ℝ)) *
            ((((n + (d - 1)).choose (d - 1) : ℕ) : ℝ) -
              (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
      intro n
      rw [PowerSeries.coeff_C_mul,
        PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ d hd,
        PowerSeries.coeff_mk, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
        add_comm (d - 1) n]
      ring
    simp_rw [hcoeff_eq]
    exact (invOneSubPow_choose_isBigO hd).const_mul_left (((γ.eval 1 : ℚ) : ℝ) / (d.factorial : ℝ))
  refine ((hq_bigO.add herr_bigO).add hmain_bigO).congr (fun n ↦ ?_) (fun _ ↦ rfl)
  have hc_n : (c n : ℝ) = ((PowerSeries.coeff n (PowerSeries.mk c) : ℚ) : ℝ) := by
    rw [PowerSeries.coeff_mk]
  rw [hc_n, hseries, map_add, map_sum, Rat.cast_add, Rat.cast_sum]
  simp only [map_sum, Rat.cast_sum]
  have hsplit : (∑ m ∈ s, ∑ j : Fin (nexp m),
        ((PowerSeries.coeff n ((r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1)) : ℚ) : ℝ)) =
      ((PowerSeries.coeff n (PowerSeries.C (γ.eval 1 / (d.factorial : ℚ)) *
          (PowerSeries.invOneSubPow ℚ d).val) : ℚ) : ℝ) +
        ∑ m ∈ s, ∑ j : Fin (nexp m), if m = 1 ∧ j.1 = 0 then (0 : ℝ) else
          ((PowerSeries.coeff n ((r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1)) : ℚ) : ℝ) := by
    rw [← Finset.add_sum_erase s _ hs1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
      hmain_term]
    have hrem : (∑ m ∈ s, ∑ j : Fin (nexp m), if m = 1 ∧ j.1 = 0 then (0 : ℝ) else
          ((PowerSeries.coeff n ((r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1)) : ℚ) : ℝ)) =
        (∑ j ∈ (Finset.univ : Finset (Fin (nexp 1))).erase j0,
          ((PowerSeries.coeff n ((r 1 j : PowerSeries ℚ) * (gi 1) ^ (nexp 1 - j.1)) : ℚ) : ℝ)) +
        ∑ m ∈ s.erase 1, ∑ j : Fin (nexp m),
          ((PowerSeries.coeff n ((r m j : PowerSeries ℚ) * (gi m) ^ (nexp m - j.1)) : ℚ) : ℝ) := by
      rw [← Finset.add_sum_erase s _ hs1]; congr 1
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
        have hj00 : j0.1 = 0 := rfl
        rw [ite_eq_left ⟨rfl, hj00⟩, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ite_eq_right fun h ↦ absurd h.2 hne
      · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact ite_eq_right fun h ↦ absurd h.1 (Finset.mem_erase.mp hm).1
    rw [hrem]; ring
  rw [hsplit]; ring

/-- First-order asymptotic $p_d(n) = n^{d-1} / (d! (d-1)!) + O(n^{d-2})$ (`\label{eq:pd:asy:first}`)
for all $d \ge 1$. -/
theorem partBoundedCount_isBigO {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦ (partBoundedCount d n : ℝ) -
        (n : ℝ) ^ (d - 1) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
  have hc : (QAnalogue.polyQPochhammer ℚ d : PowerSeries ℚ) *
      PowerSeries.mk (fun n ↦ (partBoundedCount d n : ℚ)) = ((1 : ℚ[X]) : PowerSeries ℚ) := by
    rw [Polynomial.coe_one]; exact polyQPochhammer_mul_partBoundedSeries ℚ d
  refine (qPochhammer_rational_coeff_isBigO hd 1 (fun n ↦ (partBoundedCount d n : ℚ)) hc).congr
    (fun n ↦ ?_) (fun _ ↦ rfl)
  simp only [Polynomial.eval_one, Rat.cast_one, Rat.cast_natCast]; ring

/-! ### Comparison bounds and first-order asymptotic for $a_d(n)$ -/

/-- Lower bound $p_d(n) \le a_d(n)$ (`\label{eq:ad:pd:bounds}`) via padding the decreasingly
sorted parts of a partition into at most `d` parts with trailing zeros. -/
theorem partBoundedCount_le_stepCount (d n : ℕ) : partBoundedCount d n ≤ stepCount d n := by
  rw [partBoundedCount_def, stepCount_def]
  let toStep (p : n.Partition) : Fin d → ℕ := fun i ↦ (p.parts.sort (· ≥ ·)).getD i.1 0
  have hlist (p : n.Partition) (hp : p.parts.card ≤ d) :
      List.ofFn (toStep p) =
        p.parts.sort (· ≥ ·) ++ List.replicate (d - (p.parts.sort (· ≥ ·)).length) 0 := by
    set l := p.parts.sort (· ≥ ·)
    have hlen : l.length ≤ d := by simpa [l] using hp
    refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn, toStep]
    by_cases hj : j < l.length
    · rw [List.getElem_append_left hj, List.getD_eq_getElem _ _ hj]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hj), List.getElem_replicate,
        List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
  refine Finset.card_le_card_of_injOn toStep ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_coe, mem_stepTuples]
    refine ⟨(isStepTuple_def _).mpr fun i ↦ ?_, ?_⟩
    · set l := p.parts.sort (· ≥ ·)
      dsimp only [toStep]
      by_cases hi1 : i.1 + 1 < l.length
      · have hi0 : i.1 < l.length := by omega
        rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi0]
        have hge : l[i.1] ≥ l[i.1 + 1] :=
          (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _)) i.1 (i.1 + 1) hi0 hi1
            (by omega)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi1)]; omega
    · calc ∑ i : Fin d, toStep p i
          = (List.ofFn (toStep p)).sum := List.sum_ofFn.symm
        _ = (p.parts.sort (· ≥ ·) ++
              List.replicate (d - (p.parts.sort (· ≥ ·)).length) 0).sum := by rw [hlist p hp]
        _ = (p.parts.sort (· ≥ ·)).sum := by simp
        _ = n := Nat.Partition.sum_sort_parts p
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hparts (p : n.Partition) (hp : p.parts.card ≤ d) :
        (↑(List.ofFn (toStep p)) : Multiset ℕ).filter (· ≠ 0) = p.parts := by
      rw [hlist p hp, ← Multiset.coe_add, Multiset.filter_add, Multiset.sort_eq,
        Multiset.filter_eq_self.mpr fun x hx ↦ (p.parts_pos hx).ne',
        Multiset.filter_eq_nil.mpr (by simp), add_zero]
    exact Nat.Partition.ext (by rw [← hparts p₁ hp₁, ← hparts p₂ hp₂, congrArg List.ofFn heq])

/-- Upper bound $a_d(n) \le p_d(n + T_d)$ (`\label{eq:ad:pd:bounds}`) for $d \ge 1$. -/
theorem stepCount_le_partBoundedCount_add {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    stepCount d n ≤ partBoundedCount d (n + triangularNumber d) := by
  rw [stepCount_eq_card_partition_durfeeTriangle hd n, partBoundedCount_def]
  exact Finset.card_le_card fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1.le

/-- Shifted asymptotic $p_d(n + c) = n^{d-1} / (d! (d-1)!) + O(n^{d-2})$ for any $d \ge 1$ and
constant $c \in \mathbb{N}$. -/
theorem partBoundedCount_add_const_isBigO {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    (fun n : ℕ ↦ (partBoundedCount d (n + c) : ℝ) -
        (n : ℝ) ^ (d - 1) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
  have h1 := (partBoundedCount_isBigO hd).comp_tendsto (Filter.tendsto_add_atTop_nat c)
  have hshift : (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) ^ ((d : ℤ) - 2)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
    rcases eq_or_ne d 1 with rfl | hd1
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [show ((1 : ℕ) : ℤ) - 2 = (-1 : ℤ) by norm_num, zpow_neg_one, zpow_neg_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), one_mul]
      exact inv_anti₀ hn0 (by exact_mod_cast Nat.le_add_right n c)
    · have hexp : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (d - 2)) ?_
      filter_upwards [eventually_ge_atTop (max c 1)] with n hn
      have hcn : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left c 1) hn
      rw [← hexp, zpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Nat.cast_add]
      calc ((n : ℝ) + (c : ℝ)) ^ (d - 2) ≤ (2 * (n : ℝ)) ^ (d - 2) := by gcongr; linarith
        _ = (2 : ℝ) ^ (d - 2) * (n : ℝ) ^ (d - 2) := by rw [mul_pow]
  have h1' : (fun n : ℕ ↦ (partBoundedCount d (n + c) : ℝ) -
        ((n + c : ℕ) : ℝ) ^ (d - 1) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
    simpa [Function.comp_def] using h1.trans hshift
  have h2 : (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) ^ (d - 1) /
          ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)) -
        (n : ℝ) ^ (d - 1) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
    have hpow := (pow_add_const_sub_pow_isBigO (d - 1) c).const_mul_left
      (((d.factorial : ℝ) * ((d - 1).factorial : ℝ))⁻¹)
    have hexp2 : ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 := by omega
    exact hpow.congr (fun n ↦ by simp only [Nat.cast_add, div_eq_inv_mul, mul_sub])
      (fun n ↦ by rw [hexp2])
  simpa [sub_add_sub_cancel] using h1'.add h2

/-- First-order asymptotic $a_d(n) = n^{d-1} / (d! (d-1)!) + O(n^{d-2})$ (`\label{eq:ad:asy:first}`)
for all $d \ge 1$. -/
theorem stepCount_isBigO {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦ (stepCount d n : ℝ) -
        (n : ℝ) ^ (d - 1) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) := by
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (d - 1) / ((d.factorial : ℝ) * ((d - 1).factorial : ℝ))
  refine (Asymptotics.IsBigO.of_norm_le fun n ↦ ?_).trans
    ((partBoundedCount_isBigO hd).norm_left.add
      (partBoundedCount_add_const_isBigO hd (triangularNumber d)).norm_left)
  have hlo : (partBoundedCount d n : ℝ) ≤ (stepCount d n : ℝ) :=
    Nat.cast_le.mpr (partBoundedCount_le_stepCount d n)
  have hhi : (stepCount d n : ℝ) ≤ (partBoundedCount d (n + triangularNumber d) : ℝ) :=
    Nat.cast_le.mpr (stepCount_le_partBoundedCount_add hd n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le ((partBoundedCount d n : ℝ) - M n),
        abs_nonneg ((partBoundedCount d (n + triangularNumber d) : ℝ) - M n)],
     by linarith [le_abs_self ((partBoundedCount d (n + triangularNumber d) : ℝ) - M n),
        abs_nonneg ((partBoundedCount d n : ℝ) - M n)]⟩

end Papers.arxiv_2507_19047
