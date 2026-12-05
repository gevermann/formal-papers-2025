module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.Phase2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Results and Benchmark Lower Bounds

Formalization of the benchmark scheduling policies (`MC-SF` and `MC-SF_2`) and the unbounded
approximation ratio theorems (`thm:benchmark` and `thm:benchmark2`) from Wang, Ye, and Zhou
(`arXiv:2508.06133v5`).

## Main declarations

- `Instance.mcSFOrder`, `Instance.mcSFSchedule`, `Instance.mcSFSchedule_isFeasible`,
  `totalSizeLe`, `Instance.mcSF2Order`, `Instance.mcSF2Schedule`,
  `Instance.mcSF2Schedule_isFeasible`: benchmark policies prioritizing by $o_i$ and $s_i + o_i$.
- `mcSFCounterexample`, `mcSFCounterexample_isValid`, `thm_benchmark`, `thm_benchmark_ratio`,
  `thm_benchmark_family`: unbounded approximation ratio of `MC-SF` (`model.tex`,
  `\label{thm:benchmark}`).
- `mcSF2Counterexample`, `mcSF2Counterexample_isValid`, `thm_benchmark2`, `thm_benchmark2_ratio`,
  `thm_benchmark2_family`: unbounded approximation ratio of `MC-SF_2` (`appendmodel.tex`,
  `\label{thm:benchmark2}`).

## Source correspondence

- `model.tex` (`\label{thm:benchmark}`),
  `appendmodel.tex` (`\label{thm:benchmark}`,
  `\label{thm:benchmark2}`).
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Benchmark Policies `MC-SF` and `MC-SF_2` -/

/-- Priority request ordering of `MC-SF`: ascending decode length $o_i$ with index tie-breaking. -/
def Instance.mcSFOrder (I : Instance) : List (Fin I.n) :=
  I.sortBatchByOutput Finset.univ

/-- Definitional unfolding of `Instance.mcSFOrder`. -/
lemma Instance.mcSFOrder_def (I : Instance) :
    I.mcSFOrder = I.sortBatchByOutput Finset.univ := by
  rfl

/-- The `MC-SF` benchmark schedule (Phase 2 prefix-admission along `mcSFOrder`). -/
def Instance.mcSFSchedule (I : Instance) : Schedule I :=
  I.phase2Schedule I.mcSFOrder

/-- Definitional unfolding of `Instance.mcSFSchedule`. -/
lemma Instance.mcSFSchedule_def (I : Instance) :
    I.mcSFSchedule = I.phase2Schedule I.mcSFOrder := by
  rfl

/-- `MC-SF` produces a feasible schedule on every valid instance. -/
theorem Instance.mcSFSchedule_isFeasible {I : Instance} (hI : I.IsValid) :
    I.mcSFSchedule.IsFeasible :=
  I.phase2Schedule_isFeasible hI (I.sortBatchByOutput_nodup Finset.univ)
    (fun i ↦ (I.mem_sortBatchByOutput Finset.univ i).mpr (Finset.mem_univ i))

/-- Total order on requests by nondecreasing total size $s_i + o_i$ with index tie-breaking. -/
def totalSizeLe (I : Instance) (a b : Fin I.n) : Prop :=
  (I.req a).s + (I.req a).o < (I.req b).s + (I.req b).o ∨
    ((I.req a).s + (I.req a).o = (I.req b).s + (I.req b).o ∧ a ≤ b)

/-- Definitional unfolding of `totalSizeLe`. -/
lemma totalSizeLe_def (I : Instance) (a b : Fin I.n) :
    totalSizeLe I a b =
      ((I.req a).s + (I.req a).o < (I.req b).s + (I.req b).o ∨
        ((I.req a).s + (I.req a).o = (I.req b).s + (I.req b).o ∧ a ≤ b)) := by
  rfl

/-- Decidability of `totalSizeLe`. -/
instance instDecidableRelTotalSizeLe (I : Instance) : DecidableRel (totalSizeLe I) :=
  fun a b ↦ by
    rw [totalSizeLe_def]
    infer_instance

/-- Totality of `totalSizeLe`. -/
instance instStdTotalTotalSizeLe (I : Instance) : Std.Total (totalSizeLe I) where
  total a b := by
    rcases lt_trichotomy ((I.req a).s + (I.req a).o) ((I.req b).s + (I.req b).o) with
      hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

/-- Transitivity of `totalSizeLe`. -/
instance instIsTransTotalSizeLe (I : Instance) : IsTrans (Fin I.n) (totalSizeLe I) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, a1⟩ <;> rcases hbc with h2 | ⟨h2, a2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, a1.trans a2⟩

/-- Antisymmetry of `totalSizeLe`. -/
instance instStdAntisymmTotalSizeLe (I : Instance) : Std.Antisymm (totalSizeLe I) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, a1⟩ <;> rcases hba with h2 | ⟨h2, a2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h2 (ne_of_gt h1)
    · exact absurd h1 (ne_of_gt h2)
    · exact le_antisymm a1 a2

/-- Priority request ordering of `MC-SF_2`: ascending total size $s_i + o_i$ with index
tie-breaking. -/
def Instance.mcSF2Order (I : Instance) : List (Fin I.n) :=
  (Finset.univ : Finset (Fin I.n)).sort (totalSizeLe I)

/-- Definitional unfolding of `Instance.mcSF2Order`. -/
lemma Instance.mcSF2Order_def (I : Instance) :
    I.mcSF2Order = (Finset.univ : Finset (Fin I.n)).sort (totalSizeLe I) := by
  rfl

/-- The `MC-SF_2` benchmark schedule (Phase 2 prefix-admission along `mcSF2Order`). -/
def Instance.mcSF2Schedule (I : Instance) : Schedule I :=
  I.phase2Schedule I.mcSF2Order

/-- Definitional unfolding of `Instance.mcSF2Schedule`. -/
lemma Instance.mcSF2Schedule_def (I : Instance) :
    I.mcSF2Schedule = I.phase2Schedule I.mcSF2Order := by
  rfl

/-- `MC-SF_2` produces a feasible schedule on every valid instance. -/
theorem Instance.mcSF2Schedule_isFeasible {I : Instance} (hI : I.IsValid) :
    I.mcSF2Schedule.IsFeasible :=
  I.phase2Schedule_isFeasible hI (Finset.sort_nodup Finset.univ (totalSizeLe I))
    (fun i ↦ (Finset.mem_sort (totalSizeLe I)).mpr (Finset.mem_univ i))

/-! ### Private Combinatorial Helpers -/

private lemma card_fin_filter_lt (X Y : ℕ) :
    (Finset.univ.filter fun i : Fin (X + Y) ↦ i.1 < X).card = X := by
  have hbij : (Finset.univ.filter fun i : Fin (X + Y) ↦ i.1 < X) =
      (Finset.univ : Finset (Fin X)).image
        (fun j : Fin X ↦ (⟨j.1, by omega⟩ : Fin (X + Y))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, Finset.card_image_of_injective _
    (fun u v h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
  simp

private lemma card_fin_filter_not_lt (X Y : ℕ) :
    (Finset.univ.filter fun i : Fin (X + Y) ↦ ¬ i.1 < X).card = Y := by
  have hbij : (Finset.univ.filter fun i : Fin (X + Y) ↦ ¬ i.1 < X) =
      (Finset.univ : Finset (Fin Y)).image
        (fun j : Fin Y ↦ (⟨X + j.1, by omega⟩ : Fin (X + Y))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hi ↦ ⟨⟨i.1 - X, by omega⟩, Fin.ext (by dsimp only; omega)⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    have := congrArg Fin.val hj; dsimp only at this; omega
  rw [hbij, Finset.card_image_of_injective _ (fun u v h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp only at this; omega))]
  simp

private lemma card_fin_div_eq {n d : ℕ} (hd : 0 < d) (offset b : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ offset ≤ i.1 ∧ (i.1 - offset) / d = b).card ≤ d := by
  set S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ offset ≤ i.1 ∧ (i.1 - offset) / d = b
  have hle : S.card ≤ (Finset.range d).card :=
    Finset.card_le_card_of_injOn (fun i : Fin n ↦ (i.1 - offset) % d)
      (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd))
      (fun i hi j hj heq ↦ by
        dsimp only at heq
        obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have h1 := Nat.div_add_mod (i.1 - offset) d
        have h2 := Nat.div_add_mod (j.1 - offset) d
        rw [hi2] at h1
        rw [hj2] at h2
        exact Fin.ext (by omega))
  simpa using hle

private lemma memAt_le_of_subset {I : Instance} (sched : Schedule I) (t c : ℕ)
    (S : Finset (Fin I.n))
    (hact : ∀ i : Fin I.n, sched.start i < t → t ≤ sched.start i + (I.req i).o →
      i ∈ S ∧ (I.req i).s + (t - sched.start i) ≤ c) :
    sched.memAt t ≤ S.card * c := by
  rw [Schedule.memAt_def]
  calc ∑ i : Fin I.n,
        (if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o
         then (I.req i).s + (t - sched.start i) else 0)
      = ∑ i ∈ S,
          (if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o
           then (I.req i).s + (t - sched.start i) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (hact i h.1 h.2).1 hiS
    _ ≤ ∑ _i ∈ S, c := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h
        · exact (hact i h.1 h.2).2
        · exact Nat.zero_le _
    _ = S.card * c := by simp

private lemma phase2_start_le_of_lt_key {I : Instance} (hI : I.IsValid)
    {ord : List (Fin I.n)} (hnd : ord.Nodup) (hcov : ∀ i : Fin I.n, i ∈ ord)
    {f : Fin I.n → ℕ} (hpw : ord.Pairwise fun a b ↦ f a ≤ f b)
    {x y : Fin I.n} (hxy : f x < f y) :
    (I.phase2Schedule ord).start x ≤ (I.phase2Schedule ord).start y := by
  obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem (hcov x)
  obtain ⟨k, hk, hyk⟩ := List.getElem_of_mem (hcov y)
  have hjk : j ≤ k := by
    by_contra hlt
    push Not at hlt
    have hle := List.pairwise_iff_getElem.mp hpw k j hk hj hlt
    rw [hxj, hyk] at hle
    omega
  have hmono := (I.phase2Schedule_spec hI hnd).1 j k hj hk hjk
  rwa [hxj, hyk] at hmono

private lemma mcSF_start_le_of_o_lt {I : Instance} (hI : I.IsValid)
    {x y : Fin I.n} (hxy : (I.req x).o < (I.req y).o) :
    I.mcSFSchedule.start x ≤ I.mcSFSchedule.start y :=
  phase2_start_le_of_lt_key hI (I.sortBatchByOutput_nodup Finset.univ)
    (fun i ↦ (I.mem_sortBatchByOutput Finset.univ i).mpr (Finset.mem_univ i))
    (I.sortBatchByOutput_pairwise Finset.univ) hxy

private lemma mcSF2_start_le_of_total_lt {I : Instance} (hI : I.IsValid)
    {x y : Fin I.n} (hxy : (I.req x).s + (I.req x).o < (I.req y).s + (I.req y).o) :
    I.mcSF2Schedule.start x ≤ I.mcSF2Schedule.start y := by
  have hpw : I.mcSF2Order.Pairwise
      (fun a b ↦ (I.req a).s + (I.req a).o ≤ (I.req b).s + (I.req b).o) :=
    (Finset.pairwise_sort (Finset.univ : Finset (Fin I.n)) (totalSizeLe I)).imp fun {a b} h ↦ by
      rcases h with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  exact phase2_start_le_of_lt_key hI (Finset.sort_nodup Finset.univ (totalSizeLe I))
    (fun i ↦ (Finset.mem_sort (totalSizeLe I)).mpr (Finset.mem_univ i)) hpw hxy

private lemma sum_range_add_two_mul_two (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (j + 2) = m * (m + 3) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_Icc_active_mem {I : Instance} (sched : Schedule I) (T : ℕ) (i : Fin I.n)
    (hfin : sched.start i + (I.req i).o ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
      (if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o
       then (I.req i).s + (t - sched.start i) else 0) =
      ∑ j ∈ Finset.range (I.req i).o, ((I.req i).s + (j + 1)) := by
  have hsub : (Finset.range (I.req i).o).image (fun j ↦ sched.start i + j + 1) ⊆
      Finset.Icc 1 T := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hact : sched.start i < sched.start i + j + 1 ∧
        sched.start i + j + 1 ≤ sched.start i + (I.req i).o := ⟨by omega, by omega⟩
    simp only [hact, and_self, ↓reduceIte]
    omega
  · intro t _ htnot
    simp only [ite_eq_right_iff]
    intro h
    exfalso
    apply htnot
    rw [Finset.mem_image]
    exact ⟨t - sched.start i - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### Theorem `thm:benchmark`: Unbounded Approximation Ratio of `MC-SF` -/

/-- Explicit two-type family for Theorem `thm:benchmark` (`M = (3a)^4`, `X = M` Type 1 requests
`(9a^2 - 1, 1)`, and `Y = (3a)^5` Type 2 requests `(1, 2)`). -/
def mcSFCounterexample (a : ℕ) : Instance where
  n := (3 * a) ^ 4 + (3 * a) ^ 5
  req i := if i.1 < (3 * a) ^ 4 then ⟨(3 * a) ^ 2 - 1, 1⟩ else ⟨1, 2⟩
  M := (3 * a) ^ 4

/-- Definitional unfolding of `mcSFCounterexample`. -/
lemma mcSFCounterexample_def (a : ℕ) :
    mcSFCounterexample a =
      ⟨(3 * a) ^ 4 + (3 * a) ^ 5,
        fun i ↦ if i.1 < (3 * a) ^ 4 then ⟨(3 * a) ^ 2 - 1, 1⟩ else ⟨1, 2⟩,
        (3 * a) ^ 4⟩ := by
  rfl

private lemma mcSF_req_lt {a : ℕ} {i : Fin (mcSFCounterexample a).n}
    (hi : i.1 < (3 * a) ^ 4) : (mcSFCounterexample a).req i = ⟨(3 * a) ^ 2 - 1, 1⟩ := by
  simp [mcSFCounterexample, hi]

private lemma mcSF_req_ge {a : ℕ} {i : Fin (mcSFCounterexample a).n}
    (hi : ¬ i.1 < (3 * a) ^ 4) : (mcSFCounterexample a).req i = ⟨1, 2⟩ := by
  simp [mcSFCounterexample, hi]

/-- For every `a ≥ 2`, `mcSFCounterexample a` is a valid instance. -/
theorem mcSFCounterexample_isValid {a : ℕ} (ha : 2 ≤ a) :
    (mcSFCounterexample a).IsValid := by
  rw [Instance.isValid_iff]
  have _h3a : 6 ≤ 3 * a := by omega
  have hq : 36 ≤ (3 * a) ^ 2 := by nlinarith
  have hM : (3 * a) ^ 2 ≤ (3 * a) ^ 4 := by
    have : (3 * a) ^ 4 = (3 * a) ^ 2 * (3 * a) ^ 2 := by ring
    nlinarith
  refine ⟨by change 0 < (3 * a) ^ 4; omega, fun i ↦ ?_⟩
  by_cases hi : i.1 < (3 * a) ^ 4
  · rw [mcSF_req_lt hi]; change 1 ≤ (3 * a) ^ 2 - 1 ∧ 1 ≤ 1 ∧ (3 * a) ^ 2 - 1 + 1 ≤ (3 * a) ^ 4
    omega
  · rw [mcSF_req_ge hi]; change 1 ≤ 1 ∧ 1 ≤ 2 ∧ 1 + 2 ≤ (3 * a) ^ 4; omega

private lemma mcSFCounterexample_mcSF_tel_ge {a : ℕ} (ha : 2 ≤ a) :
    2187 * a ^ 7 ≤ (mcSFCounterexample a).mcSFSchedule.tel := by
  set I := mcSFCounterexample a
  set q := (3 * a) ^ 2
  set X := (3 * a) ^ 4
  set Y := (3 * a) ^ 5
  have hI : I.IsValid := mcSFCounterexample_isValid ha
  have hfeas : I.mcSFSchedule.IsFeasible := I.mcSFSchedule_isFeasible hI
  have hq_pos : 0 < q := by positivity
  have hX_eq : X = q * q := by simp [X, q]; ring
  set T1 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ i.1 < X
  set T2 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ ¬ i.1 < X
  have hT1_card : T1.card = X := card_fin_filter_lt X Y
  have hT2_card : T2.card = Y := card_fin_filter_not_lt X Y
  have hper_step : ∀ t : ℕ, (T1.filter fun i ↦ I.mcSFSchedule.start i = t).card ≤ q := by
    intro t
    set At := T1.filter fun i ↦ I.mcSFSchedule.start i = t
    have hmem : At.card * q ≤ I.mcSFSchedule.memAt (t + 1) := by
      rw [Schedule.memAt_def]
      calc At.card * q = ∑ _i ∈ At, q := by simp
        _ ≤ ∑ i ∈ At,
              (if I.mcSFSchedule.start i < t + 1 ∧ t + 1 ≤ I.mcSFSchedule.start i + (I.req i).o
               then (I.req i).s + (t + 1 - I.mcSFSchedule.start i) else 0) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            obtain ⟨hiT1, hstart⟩ := Finset.mem_filter.mp hi
            have hiX : i.1 < X := (Finset.mem_filter.mp hiT1).2
            rw [hstart, mcSF_req_lt hiX]
            simp only [Nat.lt_succ_self, le_refl, and_self, ↓reduceIte]
            omega
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hleM : I.mcSFSchedule.memAt (t + 1) ≤ q * q := by
      have := (Schedule.isFeasible_iff.mp hfeas) (t + 1)
      simpa [I, mcSFCounterexample, ← hX_eq] using this
    exact Nat.le_of_mul_le_mul_right (hmem.trans hleM) hq_pos
  have hex : ∃ i₁ ∈ T1, q - 1 ≤ I.mcSFSchedule.start i₁ := by
    by_contra hno
    push Not at hno
    have hsub : T1 ⊆ (Finset.range (q - 1)).biUnion
        (fun t ↦ T1.filter fun i ↦ I.mcSFSchedule.start i = t) := fun i hi ↦
      Finset.mem_biUnion.mpr ⟨I.mcSFSchedule.start i, Finset.mem_range.mpr (hno i hi),
        Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hcard_le : q * q ≤ (q - 1) * q := by
      rw [← hX_eq, ← hT1_card]
      calc T1.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ Finset.range (q - 1), (T1.filter fun i ↦ I.mcSFSchedule.start i = t).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.range (q - 1), q := Finset.sum_le_sum fun t _ ↦ hper_step t
        _ = (q - 1) * q := by simp
    have := Nat.le_of_mul_le_mul_right hcard_le hq_pos
    omega
  obtain ⟨i₁, hi₁T1, hi₁start⟩ := hex
  have hi₁X : i₁.1 < X := (Finset.mem_filter.mp hi₁T1).2
  have htel : Y * q ≤ I.mcSFSchedule.tel := by
    rw [Schedule.tel_def]
    calc Y * q = ∑ _i ∈ T2, q := by rw [Finset.sum_const, smul_eq_mul, hT2_card]
      _ ≤ ∑ i ∈ T2, I.mcSFSchedule.completionTime i := by
          refine Finset.sum_le_sum fun i₂ hi₂ ↦ ?_
          have hi₂X : ¬ i₂.1 < X := (Finset.mem_filter.mp hi₂).2
          have ho_lt : (I.req i₁).o < (I.req i₂).o := by
            rw [mcSF_req_lt hi₁X, mcSF_req_ge hi₂X]; dsimp only; omega
          have hle := mcSF_start_le_of_o_lt hI ho_lt
          rw [Schedule.completionTime_apply, mcSF_req_ge hi₂X]
          dsimp only; omega
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have heq : Y * q = 2187 * a ^ 7 := by simp [Y, q]; ring
  omega

private lemma mcSFCounterexample_optTel_le {a : ℕ} (ha : 2 ≤ a) :
    (mcSFCounterexample a).optTel ≤ 5832 * a ^ 6 := by
  set I := mcSFCounterexample a
  set q := (3 * a) ^ 2
  set X := (3 * a) ^ 4
  set Y := (3 * a) ^ 5
  set B₂ := 27 * a ^ 4
  have hB₂_pos : 0 < B₂ := by positivity
  have hq_pos : 0 < q := by positivity
  have h3B₂ : B₂ * 3 = X := by simp [B₂, X]; ring
  have hY_eq : Y = (9 * a) * B₂ := by simp [Y, B₂]; ring
  have hX_eq : q * q = X := by simp [X, q]; ring
  let alt : Schedule I :=
    ⟨fun i ↦ if i.1 < X then 18 * a + i.1 / q else 2 * ((i.1 - X) / B₂)⟩
  have hfeas : alt.IsFeasible := by
    rw [Schedule.isFeasible_iff]
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp
    by_cases ht : t ≤ 18 * a
    · set S := Finset.univ.filter fun i : Fin I.n ↦ X ≤ i.1 ∧ (i.1 - X) / B₂ = (t - 1) / 2
      have h1 : alt.memAt t ≤ S.card * 3 := memAt_le_of_subset alt t 3 S fun i hlt hle ↦ by
        by_cases hiX : i.1 < X
        · exfalso
          have hge : 18 * a ≤ alt.start i := by simp [alt, hiX]
          omega
        · have hst : alt.start i = 2 * ((i.1 - X) / B₂) := by simp [alt, hiX]
          rw [mcSF_req_ge hiX] at hle ⊢
          dsimp only at hle ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩
      exact h1.trans ((Nat.mul_le_mul_right 3 (card_fin_div_eq hB₂_pos X _)).trans (by
        change B₂ * 3 ≤ X; omega))
    · set S := Finset.univ.filter fun i : Fin I.n ↦ 0 ≤ i.1 ∧ (i.1 - 0) / q = t - 18 * a - 1
      have h1 : alt.memAt t ≤ S.card * q := memAt_le_of_subset alt t q S fun i hlt hle ↦ by
        by_cases hiX : i.1 < X
        · have hst : alt.start i = 18 * a + i.1 / q := by simp [alt, hiX]
          rw [mcSF_req_lt hiX] at hle ⊢
          dsimp only at hle ⊢
          have hdiv_eq : (i.1 - 0) / q = t - 18 * a - 1 := by simp only [Nat.sub_zero]; omega
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hdiv_eq⟩, by omega⟩
        · have hst : alt.start i = 2 * ((i.1 - X) / B₂) := by simp [alt, hiX]
          have hltY : i.1 - X < Y := by have := i.2; change i.1 < X + Y at this; omega
          have hdivlt : (i.1 - X) / B₂ < 9 * a := by
            rw [Nat.div_lt_iff_lt_mul hB₂_pos]; linarith [hY_eq]
          rw [mcSF_req_ge hiX] at hle; dsimp only at hle; omega
      exact h1.trans ((Nat.mul_le_mul_right q (card_fin_div_eq hq_pos 0 _)).trans (by
        change q * q ≤ X; omega))
  have htel : alt.tel ≤ 5832 * a ^ 6 := by
    set T1 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ i.1 < X
    set T2 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ ¬ i.1 < X
    have hT1_card : T1.card = X := card_fin_filter_lt X Y
    have hT2_card : T2.card = Y := card_fin_filter_not_lt X Y
    rw [Schedule.tel_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin I.n ↦ i.1 < X)]
    have h1 : ∑ i ∈ T1, alt.completionTime i ≤ X * (18 * a ^ 2) := by
      calc ∑ i ∈ T1, alt.completionTime i ≤ ∑ _i ∈ T1, (18 * a ^ 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiX : i.1 < X := (Finset.mem_filter.mp hi).2
            have hdivlt : i.1 / q < q := by
              rw [Nat.div_lt_iff_lt_mul hq_pos]; linarith [hX_eq]
            have hst : alt.start i = 18 * a + i.1 / q := by simp [alt, hiX]
            rw [Schedule.completionTime_apply, hst, mcSF_req_lt hiX]
            have hq9 : q = 9 * a ^ 2 := by simp [q]; ring
            dsimp only; nlinarith
        _ = X * (18 * a ^ 2) := by rw [Finset.sum_const, smul_eq_mul, hT1_card]
    have h2 : ∑ i ∈ T2, alt.completionTime i ≤ Y * (18 * a) := by
      calc ∑ i ∈ T2, alt.completionTime i ≤ ∑ _i ∈ T2, (18 * a) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiX : ¬ i.1 < X := (Finset.mem_filter.mp hi).2
            have hltY : i.1 - X < Y := by have := i.2; change i.1 < X + Y at this; omega
            have hdivlt : (i.1 - X) / B₂ < 9 * a := by
              rw [Nat.div_lt_iff_lt_mul hB₂_pos]; linarith [hY_eq]
            have hst : alt.start i = 2 * ((i.1 - X) / B₂) := by simp [alt, hiX]
            rw [Schedule.completionTime_apply, hst, mcSF_req_ge hiX]
            dsimp only; omega
        _ = Y * (18 * a) := by rw [Finset.sum_const, smul_eq_mul, hT2_card]
    have hcomb : X * (18 * a ^ 2) + Y * (18 * a) = 5832 * a ^ 6 := by simp [X, Y]; ring
    exact (Nat.add_le_add h1 h2).trans (le_of_eq hcomb)
  exact (I.optTel_le_tel alt hfeas).trans htel

private lemma mcSFCounterexample_ratio_ge {a : ℕ} (ha : 2 ≤ a) :
    3 * (a : ℝ) / 8 ≤
      ((mcSFCounterexample a).mcSFSchedule.tel : ℝ) / ((mcSFCounterexample a).optTel : ℝ) := by
  have hI : (mcSFCounterexample a).IsValid := mcSFCounterexample_isValid ha
  have hn : 0 < (mcSFCounterexample a).n := by
    change 0 < (3 * a) ^ 4 + (3 * a) ^ 5
    positivity
  have hopt : (0 : ℝ) < (mcSFCounterexample a).optTel :=
    Nat.cast_pos.mpr ((mcSFCounterexample a).optTel_pos hI hn)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hopt]
  have hlo : (2187 * a ^ 7 : ℝ) ≤ ((mcSFCounterexample a).mcSFSchedule.tel : ℝ) := by
    exact_mod_cast mcSFCounterexample_mcSF_tel_ge ha
  have hhi : ((mcSFCounterexample a).optTel : ℝ) ≤ (5832 * a ^ 6 : ℝ) := by
    exact_mod_cast mcSFCounterexample_optTel_le ha
  have ha_nonneg : (0 : ℝ) ≤ 3 * (a : ℝ) := by positivity
  calc 3 * (a : ℝ) * ((mcSFCounterexample a).optTel : ℝ)
      ≤ 3 * (a : ℝ) * (5832 * (a : ℝ) ^ 6) := mul_le_mul_of_nonneg_left hhi ha_nonneg
    _ = 8 * (2187 * (a : ℝ) ^ 7) := by ring
    _ ≤ 8 * ((mcSFCounterexample a).mcSFSchedule.tel : ℝ) := by linarith
    _ = ((mcSFCounterexample a).mcSFSchedule.tel : ℝ) * 8 := by ring

/-- Family form of Theorem `thm:benchmark` (`model.tex`): there is a sequence of nonempty valid
instances with strictly increasing capacities whose `MC-SF` approximation ratio diverges to `∞`. -/
theorem thm_benchmark_family :
    ∃ I : ℕ → Instance, StrictMono (fun m ↦ (I m).M) ∧
      (∀ m, (I m).IsValid ∧ 0 < (I m).n) ∧
      ∀ C : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
        C < ((I m).mcSFSchedule.tel : ℝ) / ((I m).optTel : ℝ) := by
  refine ⟨fun m ↦ mcSFCounterexample (m + 2), ?_, ?_, ?_⟩
  · intro i j hij
    change (3 * (i + 2)) ^ 4 < (3 * (j + 2)) ^ 4
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  · intro m
    refine ⟨mcSFCounterexample_isValid (by omega), ?_⟩
    change 0 < (3 * (m + 2)) ^ 4 + (3 * (m + 2)) ^ 5
    positivity
  · intro C
    refine ⟨Nat.ceil (8 * C / 3) + 1, fun m hm ↦ ?_⟩
    have hCm : 8 * C / 3 < ((m + 2 : ℕ) : ℝ) := by
      have hceil : 8 * C / 3 ≤ (Nat.ceil (8 * C / 3) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (8 * C / 3) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (8 * C / 3) < m + 2 by omega)
      exact lt_of_le_of_lt hceil hlt
    exact lt_of_lt_of_le (by linarith) (mcSFCounterexample_ratio_ge (a := m + 2) (by omega))

/-- Ratio form of Theorem `thm:benchmark`: for every `C : ℝ`, there is a nonempty valid instance
with `C < TEL(MC-SF) / TEL(OPT)`. -/
theorem thm_benchmark_ratio :
    ∀ C : ℝ, ∃ I : Instance, I.IsValid ∧ 0 < I.n ∧
      C < (I.mcSFSchedule.tel : ℝ) / (I.optTel : ℝ) := by
  obtain ⟨I, _, hvalid, hdiv⟩ := thm_benchmark_family
  intro C
  obtain ⟨m₀, hm₀⟩ := hdiv C
  exact ⟨I m₀, (hvalid m₀).1, (hvalid m₀).2, hm₀ m₀ le_rfl⟩

/-- Theorem `thm:benchmark` (`model.tex`, `appendmodel.tex`): `MC-SF` has an unbounded
approximation ratio over valid instances. -/
theorem thm_benchmark :
    ∀ C : ℝ, ∃ I : Instance, I.IsValid ∧ 0 < I.n ∧
      C * (I.optTel : ℝ) < (I.mcSFSchedule.tel : ℝ) := by
  intro C
  obtain ⟨I, hI, hn, hlt⟩ := thm_benchmark_ratio C
  have hopt : (0 : ℝ) < I.optTel := Nat.cast_pos.mpr (I.optTel_pos hI hn)
  exact ⟨I, hI, hn, (lt_div_iff₀ hopt).mp hlt⟩

/-! ### Theorem `thm:benchmark2`: Unbounded Approximation Ratio of `MC-SF_2` -/

/-- Explicit two-type family for Theorem `thm:benchmark2` (`M = a^4`, `a^4` Type-A requests
`(1, a^2 - 1)`, and `a^5` Type-B requests `(a^2, 1)`). -/
def mcSF2Counterexample (a : ℕ) : Instance where
  n := a ^ 4 + a ^ 5
  req i := if i.1 < a ^ 4 then ⟨1, a ^ 2 - 1⟩ else ⟨a ^ 2, 1⟩
  M := a ^ 4

/-- Definitional unfolding of `mcSF2Counterexample`. -/
lemma mcSF2Counterexample_def (a : ℕ) :
    mcSF2Counterexample a =
      ⟨a ^ 4 + a ^ 5, fun i ↦ if i.1 < a ^ 4 then ⟨1, a ^ 2 - 1⟩ else ⟨a ^ 2, 1⟩, a ^ 4⟩ := by
  rfl

private lemma mcSF2_req_lt {a : ℕ} {i : Fin (mcSF2Counterexample a).n} (hi : i.1 < a ^ 4) :
    (mcSF2Counterexample a).req i = ⟨1, a ^ 2 - 1⟩ := by
  simp [mcSF2Counterexample, hi]

private lemma mcSF2_req_ge {a : ℕ} {i : Fin (mcSF2Counterexample a).n} (hi : ¬ i.1 < a ^ 4) :
    (mcSF2Counterexample a).req i = ⟨a ^ 2, 1⟩ := by
  simp [mcSF2Counterexample, hi]

/-- For every `a ≥ 2`, `mcSF2Counterexample a` is a valid instance. -/
theorem mcSF2Counterexample_isValid {a : ℕ} (ha : 2 ≤ a) :
    (mcSF2Counterexample a).IsValid := by
  rw [Instance.isValid_iff]
  have ha2 : 4 ≤ a ^ 2 := by nlinarith
  have ha4 : a ^ 2 + 1 ≤ a ^ 4 := by
    have : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    nlinarith
  refine ⟨by change 0 < a ^ 4; omega, fun i ↦ ?_⟩
  by_cases hi : i.1 < a ^ 4
  · rw [mcSF2_req_lt hi]; change 1 ≤ 1 ∧ 1 ≤ a ^ 2 - 1 ∧ 1 + (a ^ 2 - 1) ≤ a ^ 4; omega
  · rw [mcSF2_req_ge hi]; change 1 ≤ a ^ 2 ∧ 1 ≤ 1 ∧ a ^ 2 + 1 ≤ a ^ 4; omega

private lemma mcSF2Counterexample_mcSF2_tel_ge {a : ℕ} (ha : 2 ≤ a) :
    a ^ 9 ≤ 4 * (mcSF2Counterexample a).mcSF2Schedule.tel := by
  set I := mcSF2Counterexample a
  set X := a ^ 4
  set Y := a ^ 5
  have hI : I.IsValid := mcSF2Counterexample_isValid ha
  have hfeas : I.mcSF2Schedule.IsFeasible := I.mcSF2Schedule_isFeasible hI
  set T1 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ i.1 < X
  set T2 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ ¬ i.1 < X
  have hT1_card : T1.card = X := card_fin_filter_lt X Y
  have hT2_card : T2.card = Y := card_fin_filter_not_lt X Y
  have hT1_ne : T1.Nonempty := Finset.card_pos.mp (by rw [hT1_card]; positivity)
  obtain ⟨i₁, hi₁T1, hi₁max⟩ := Finset.exists_max_image T1 I.mcSF2Schedule.start hT1_ne
  set P := I.mcSF2Schedule.start i₁
  set m := a ^ 2 - 1
  set T := P + m
  have hvol : X * (m * (m + 3)) ≤ 2 * (T * X) := by
    have h1 : 2 * ∑ t ∈ Finset.Icc 1 T, I.mcSF2Schedule.memAt t ≤ 2 * (T * X) := by
      refine Nat.mul_le_mul_left 2 ?_
      calc ∑ t ∈ Finset.Icc 1 T, I.mcSF2Schedule.memAt t
          ≤ ∑ _t ∈ Finset.Icc 1 T, X :=
            Finset.sum_le_sum fun t _ ↦ (Schedule.isFeasible_iff.mp hfeas) t
        _ = T * X := by simp
    have h2 : X * (m * (m + 3)) ≤ 2 * ∑ t ∈ Finset.Icc 1 T, I.mcSF2Schedule.memAt t := by
      have hswap : ∑ t ∈ Finset.Icc 1 T, I.mcSF2Schedule.memAt t =
          ∑ i : Fin I.n, ∑ t ∈ Finset.Icc 1 T,
            (if I.mcSF2Schedule.start i < t ∧ t ≤ I.mcSF2Schedule.start i + (I.req i).o
             then (I.req i).s + (t - I.mcSF2Schedule.start i) else 0) := by
        simp only [Schedule.memAt_def]
        exact Finset.sum_comm
      rw [hswap]
      have hT1_sum : ∑ i ∈ T1, ∑ t ∈ Finset.Icc 1 T,
            (if I.mcSF2Schedule.start i < t ∧ t ≤ I.mcSF2Schedule.start i + (I.req i).o
             then (I.req i).s + (t - I.mcSF2Schedule.start i) else 0) =
          X * ∑ j ∈ Finset.range m, (j + 2) := by
        calc _ = ∑ _i ∈ T1, ∑ j ∈ Finset.range m, (j + 2) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hiX : i.1 < X := (Finset.mem_filter.mp hi).2
              have hfin : I.mcSF2Schedule.start i + (I.req i).o ≤ T := by
                rw [mcSF2_req_lt hiX]; dsimp only; have := hi₁max i hi; omega
              rw [sum_Icc_active_mem I.mcSF2Schedule T i hfin, mcSF2_req_lt hiX]
              refine Finset.sum_congr rfl fun j _ ↦ by dsimp only; omega
          _ = X * ∑ j ∈ Finset.range m, (j + 2) := by
              rw [Finset.sum_const, smul_eq_mul, hT1_card]
      calc X * (m * (m + 3)) = X * (2 * ∑ j ∈ Finset.range m, (j + 2)) := by
            rw [sum_range_add_two_mul_two]
        _ = 2 * (X * ∑ j ∈ Finset.range m, (j + 2)) := by ring
        _ = 2 * ∑ i ∈ T1, _ := by rw [hT1_sum]
        _ ≤ 2 * ∑ i : Fin I.n, _ :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    exact h2.trans h1
  have hX_pos : 0 < X := by positivity
  have hm_le : m * (m + 3) ≤ 2 * T := by
    have : X * (m * (m + 3)) ≤ X * (2 * T) := by linarith
    exact Nat.le_of_mul_le_mul_left this hX_pos
  have ha2 : 4 ≤ a ^ 2 := by nlinarith
  have h4P : a ^ 4 ≤ 4 * P := by
    have h2P : m * (m + 1) ≤ 2 * P := by
      have : m * (m + 3) = m * (m + 1) + 2 * m := by ring
      omega
    have hm1 : m + 1 = a ^ 2 := by omega
    have h2m : a ^ 2 ≤ 2 * m := by omega
    calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ (2 * m) * (m + 1) := by rw [hm1]; exact Nat.mul_le_mul_right _ h2m
      _ = 2 * (m * (m + 1)) := by ring
      _ ≤ 2 * (2 * P) := Nat.mul_le_mul_left 2 h2P
      _ = 4 * P := by ring
  have hi₁X : i₁.1 < X := (Finset.mem_filter.mp hi₁T1).2
  have htel : Y * P ≤ I.mcSF2Schedule.tel := by
    rw [Schedule.tel_def]
    calc Y * P = ∑ _i ∈ T2, P := by rw [Finset.sum_const, smul_eq_mul, hT2_card]
      _ ≤ ∑ i ∈ T2, I.mcSF2Schedule.completionTime i := by
          refine Finset.sum_le_sum fun i₂ hi₂ ↦ ?_
          have hi₂X : ¬ i₂.1 < X := (Finset.mem_filter.mp hi₂).2
          have hlt : (I.req i₁).s + (I.req i₁).o < (I.req i₂).s + (I.req i₂).o := by
            rw [mcSF2_req_lt hi₁X, mcSF2_req_ge hi₂X]; dsimp only; omega
          have hle := mcSF2_start_le_of_total_lt hI hlt
          rw [Schedule.completionTime_apply]; omega
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  calc a ^ 9 = Y * a ^ 4 := by simp [Y]; ring
    _ ≤ Y * (4 * P) := Nat.mul_le_mul_left Y h4P
    _ = 4 * (Y * P) := by ring
    _ ≤ 4 * I.mcSF2Schedule.tel := Nat.mul_le_mul_left 4 htel

private lemma mcSF2Counterexample_optTel_le {a : ℕ} (ha : 2 ≤ a) :
    (mcSF2Counterexample a).optTel ≤ 4 * a ^ 8 := by
  set I := mcSF2Counterexample a
  set X := a ^ 4
  set Y := a ^ 5
  set B₂ := a ^ 2 - 1
  have ha2 : 4 ≤ a ^ 2 := by nlinarith
  have hB₂_pos : 0 < B₂ := by omega
  have ha2_pos : 0 < a ^ 2 := by omega
  have hdivY : ∀ m, m < Y → m / B₂ < 2 * a ^ 3 := by
    intro m hm
    rw [Nat.div_lt_iff_lt_mul hB₂_pos]
    have h2B : a ^ 2 ≤ 2 * B₂ := by omega
    calc m < a ^ 5 := hm
      _ = a ^ 3 * a ^ 2 := by ring
      _ ≤ a ^ 3 * (2 * B₂) := Nat.mul_le_mul_left _ h2B
      _ = 2 * a ^ 3 * B₂ := by ring
  let alt : Schedule I :=
    ⟨fun i ↦ if i.1 < X then 2 * a ^ 3 + (i.1 / a ^ 2) * B₂ else (i.1 - X) / B₂⟩
  have hfeas : alt.IsFeasible := by
    rw [Schedule.isFeasible_iff]
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp
    by_cases ht : t ≤ 2 * a ^ 3
    · set S := Finset.univ.filter fun i : Fin I.n ↦ X ≤ i.1 ∧ (i.1 - X) / B₂ = t - 1
      have h1 : alt.memAt t ≤ S.card * (a ^ 2 + 1) :=
        memAt_le_of_subset alt t (a ^ 2 + 1) S fun i hlt hle ↦ by
          by_cases hiX : i.1 < X
          · have hst : alt.start i = 2 * a ^ 3 + (i.1 / a ^ 2) * B₂ := by simp [alt, hiX]
            exfalso; rw [hst] at hlt; omega
          · have hst : alt.start i = (i.1 - X) / B₂ := by simp [alt, hiX]
            rw [mcSF2_req_ge hiX] at hle ⊢; dsimp only at hle ⊢
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩
      have hprod : B₂ * (a ^ 2 + 1) ≤ a ^ 4 := by
        have : (a ^ 2 - 1) * (a ^ 2 + 1) + 1 = a ^ 4 := by
          zify [show 1 ≤ a ^ 2 by omega]; ring
        change (a ^ 2 - 1) * (a ^ 2 + 1) ≤ a ^ 4; omega
      exact h1.trans ((Nat.mul_le_mul_right _ (card_fin_div_eq hB₂_pos X _)).trans hprod)
    · set b := (t - 2 * a ^ 3 - 1) / B₂
      set S := Finset.univ.filter fun i : Fin I.n ↦ 0 ≤ i.1 ∧ (i.1 - 0) / a ^ 2 = b
      have h1 : alt.memAt t ≤ S.card * a ^ 2 :=
        memAt_le_of_subset alt t (a ^ 2) S fun i hlt hle ↦ by
          by_cases hiX : i.1 < X
          · have hst : alt.start i = 2 * a ^ 3 + (i.1 / a ^ 2) * B₂ := by simp [alt, hiX]
            rw [mcSF2_req_lt hiX] at hle ⊢; dsimp only at hle ⊢
            have hbe : (t - 2 * a ^ 3 - 1) / B₂ = i.1 / a ^ 2 := by
              have hlo : (i.1 / a ^ 2) * B₂ ≤ t - 2 * a ^ 3 - 1 := by omega
              have hhi : t - 2 * a ^ 3 - 1 < (i.1 / a ^ 2 + 1) * B₂ := by
                have : (i.1 / a ^ 2 + 1) * B₂ = (i.1 / a ^ 2) * B₂ + B₂ := by ring
                omega
              exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB₂_pos).mpr hhi))
                ((Nat.le_div_iff_mul_le hB₂_pos).mpr hlo)
            exact ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.zero_le _, by simpa using hbe.symm⟩, by omega⟩
          · have hst : alt.start i = (i.1 - X) / B₂ := by simp [alt, hiX]
            have hltY : i.1 - X < Y := by have := i.2; change i.1 < X + Y at this; omega
            have := hdivY (i.1 - X) hltY
            rw [mcSF2_req_ge hiX] at hle; dsimp only at hle; omega
      exact h1.trans ((Nat.mul_le_mul_right _ (card_fin_div_eq ha2_pos 0 _)).trans (by
        change a ^ 2 * a ^ 2 ≤ a ^ 4; nlinarith))
  have htel : alt.tel ≤ 4 * a ^ 8 := by
    set T1 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ i.1 < X
    set T2 : Finset (Fin I.n) := Finset.univ.filter fun i ↦ ¬ i.1 < X
    have hT1_card : T1.card = X := card_fin_filter_lt X Y
    have hT2_card : T2.card = Y := card_fin_filter_not_lt X Y
    rw [Schedule.tel_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin I.n ↦ i.1 < X)]
    have h1 : ∑ i ∈ T1, alt.completionTime i ≤ X * (2 * a ^ 4) := by
      calc ∑ i ∈ T1, alt.completionTime i ≤ ∑ _i ∈ T1, (2 * a ^ 4) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiX : i.1 < X := (Finset.mem_filter.mp hi).2
            have hdivlt : i.1 / a ^ 2 < a ^ 2 := by
              rw [Nat.div_lt_iff_lt_mul ha2_pos]
              have : a ^ 2 * a ^ 2 = X := by simp [X]; ring
              omega
            have hst : alt.start i = 2 * a ^ 3 + (i.1 / a ^ 2) * B₂ := by simp [alt, hiX]
            rw [Schedule.completionTime_apply, hst, mcSF2_req_lt hiX]; dsimp only
            have h2a3 : 2 * a ^ 3 ≤ a ^ 4 := by
              calc 2 * a ^ 3 ≤ a * a ^ 3 := Nat.mul_le_mul_right _ ha
                _ = a ^ 4 := by ring
            have hmul : (i.1 / a ^ 2 + 1) * B₂ ≤ a ^ 4 := by
              calc (i.1 / a ^ 2 + 1) * B₂ ≤ a ^ 2 * a ^ 2 :=
                    Nat.mul_le_mul hdivlt (Nat.sub_le _ _)
                _ = a ^ 4 := by ring
            nlinarith
        _ = X * (2 * a ^ 4) := by rw [Finset.sum_const, smul_eq_mul, hT1_card]
    have h2 : ∑ i ∈ T2, alt.completionTime i ≤ Y * (2 * a ^ 3) := by
      calc ∑ i ∈ T2, alt.completionTime i ≤ ∑ _i ∈ T2, (2 * a ^ 3) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiX : ¬ i.1 < X := (Finset.mem_filter.mp hi).2
            have hltY : i.1 - X < Y := by have := i.2; change i.1 < X + Y at this; omega
            have hdivlt := hdivY (i.1 - X) hltY
            have hst : alt.start i = (i.1 - X) / B₂ := by simp [alt, hiX]
            rw [Schedule.completionTime_apply, hst, mcSF2_req_ge hiX]; dsimp only; omega
        _ = Y * (2 * a ^ 3) := by rw [Finset.sum_const, smul_eq_mul, hT2_card]
    have hcomb : X * (2 * a ^ 4) + Y * (2 * a ^ 3) = 4 * a ^ 8 := by simp [X, Y]; ring
    exact (Nat.add_le_add h1 h2).trans (le_of_eq hcomb)
  exact (I.optTel_le_tel alt hfeas).trans htel

private lemma mcSF2Counterexample_ratio_ge {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) / 16 ≤
      ((mcSF2Counterexample m).mcSF2Schedule.tel : ℝ) /
        ((mcSF2Counterexample m).optTel : ℝ) := by
  have hI : (mcSF2Counterexample m).IsValid := mcSF2Counterexample_isValid hm
  have hn : 0 < (mcSF2Counterexample m).n := by
    change 0 < m ^ 4 + m ^ 5
    positivity
  have hopt : (0 : ℝ) < (mcSF2Counterexample m).optTel :=
    Nat.cast_pos.mpr ((mcSF2Counterexample m).optTel_pos hI hn)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hopt]
  have hlo : (m : ℝ) ^ 9 ≤ 4 * ((mcSF2Counterexample m).mcSF2Schedule.tel : ℝ) := by
    exact_mod_cast mcSF2Counterexample_mcSF2_tel_ge hm
  have hhi : ((mcSF2Counterexample m).optTel : ℝ) ≤ 4 * (m : ℝ) ^ 8 := by
    exact_mod_cast mcSF2Counterexample_optTel_le hm
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  calc (m : ℝ) * ((mcSF2Counterexample m).optTel : ℝ)
      ≤ (m : ℝ) * (4 * (m : ℝ) ^ 8) := mul_le_mul_of_nonneg_left hhi hm_nonneg
    _ = 4 * (m : ℝ) ^ 9 := by ring
    _ ≤ 4 * (4 * ((mcSF2Counterexample m).mcSF2Schedule.tel : ℝ)) := by linarith
    _ = ((mcSF2Counterexample m).mcSF2Schedule.tel : ℝ) * 16 := by ring

/-- Family form of Theorem `thm:benchmark2` (`appendmodel.tex`): there is a family of nonempty
valid instances indexed by `m ≥ 2` whose `MC-SF_2` approximation ratio diverges to `∞`. -/
theorem thm_benchmark2_family :
    ∃ I : ℕ → Instance, (∀ m ≥ 2, (I m).IsValid ∧ 0 < (I m).n) ∧
      ∀ C : ℝ, ∃ m₀ ≥ 2, ∀ m ≥ m₀,
        C < ((I m).mcSF2Schedule.tel : ℝ) / ((I m).optTel : ℝ) := by
  refine ⟨mcSF2Counterexample, ?_, ?_⟩
  · intro m hm
    refine ⟨mcSF2Counterexample_isValid hm, ?_⟩
    change 0 < m ^ 4 + m ^ 5
    positivity
  · intro C
    refine ⟨Nat.ceil (16 * C) + 2, by omega, fun m hm ↦ ?_⟩
    have hCm : 16 * C < (m : ℝ) := by
      have hceil : 16 * C ≤ (Nat.ceil (16 * C) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (16 * C) : ℝ) < (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (16 * C) < m by omega)
      exact lt_of_le_of_lt hceil hlt
    exact lt_of_lt_of_le (by linarith) (mcSF2Counterexample_ratio_ge (by omega))

/-- Ratio form of Theorem `thm:benchmark2`: for every `C : ℝ`, there is a nonempty valid instance
with `C < TEL(MC-SF_2) / TEL(OPT)`. -/
theorem thm_benchmark2_ratio :
    ∀ C : ℝ, ∃ I : Instance, I.IsValid ∧ 0 < I.n ∧
      C < (I.mcSF2Schedule.tel : ℝ) / (I.optTel : ℝ) := by
  obtain ⟨I, hvalid, hdiv⟩ := thm_benchmark2_family
  intro C
  obtain ⟨m₀, hm₀2, hm₀⟩ := hdiv C
  exact ⟨I m₀, (hvalid m₀ hm₀2).1, (hvalid m₀ hm₀2).2, hm₀ m₀ le_rfl⟩

/-- Theorem `thm:benchmark2` (`appendmodel.tex`): `MC-SF_2` (prioritizing by $s_i + o_i$) has an
unbounded approximation ratio over valid instances. -/
theorem thm_benchmark2 :
    ∀ C : ℝ, ∃ I : Instance, I.IsValid ∧ 0 < I.n ∧
      C * (I.optTel : ℝ) < (I.mcSF2Schedule.tel : ℝ) := by
  intro C
  obtain ⟨I, hI, hn, hlt⟩ := thm_benchmark2_ratio C
  have hopt : (0 : ℝ) < I.optTel := Nat.cast_pos.mpr (I.optTel_pos hI hn)
  exact ⟨I, hI, hn, (lt_div_iff₀ hopt).mp hlt⟩

end Papers.arxiv_2508_06133
