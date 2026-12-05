module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash.PStable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_08957.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: QuadTree Correctness

Formalization of the correctness analysis of the `QuadTree` algorithm (Section 3 of
Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer Distance*, `arXiv:2505.08957`):
Claim 3.1 (`Claim:prefix`), Claim 3.2 (`Claim:cite`, Lemma A.4 of [BIJ24]),
Lemma 3.3 (`Lemma:cube`), Lemma 3.4 (`Lemma:logn`), and Theorem 3.5 (`Theorem:quadtree`).
Compiling counterexamples to the literal source edge cases live in `SourceNotes.lean`.

## Main definitions

* `Papers.arxiv_2505_08957.quadHashNat`: the `t`-bit natural-number hash `⌊x_j + z_j⌋₊`.
* `Papers.arxiv_2505_08957.quadShiftMeasure`: the uniform probability measure on `[0, 2^(t-1))^d`.
* `Papers.arxiv_2505_08957.quadLogNGood`: the `3 log n` diameter good event of Lemma 3.4.
* `Papers.arxiv_2505_08957.quadTreeMaxLcp`, `Papers.arxiv_2505_08957.quadTreeWorstDist`:
  the longest common prefix maximized over `P` and worst-case tie-broken `QuadTree` output.

## Main results

* `Papers.arxiv_2505_08957.claim_prefix_iff` (Claim 3.1, floor hash).
* `Papers.arxiv_2505_08957.claim_cite_ne_le` & `claim_cite_eq_le` (Claim 3.2, `0 ≤ k < t`).
* `Papers.arxiv_2505_08957.lemma_cube` & `lemma_cube_ceil` (Lemma 3.3).
* `Papers.arxiv_2505_08957.lemma_logn_below_top` & `lemma_logn` (Lemma 3.4).
* `Papers.arxiv_2505_08957.theorem_quadtree` (Theorem 3.5).
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory Finset Real Set
open scoped ENNReal

/-! ### Helper Lemmas -/

private theorem measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private theorem measurable_finset_sup' {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [LinearOrder β] [MeasurableSup₂ β] (s : Finset ι) (hs : s.Nonempty) (f : ι → α → β)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.sup' hs (fun i ↦ f i a) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    simpa using hf x (Finset.mem_singleton_self x)
  | cons x t hx ht ih =>
    have hfun : (fun a ↦ (Finset.cons x t hx).sup' (Finset.cons_nonempty hx) (fun i ↦ f i a)) =
        fun a ↦ f x a ⊔ t.sup' ht (fun i ↦ f i a) := by
      funext a
      exact Finset.sup'_cons ht (f := fun i ↦ f i a)
    rw [hfun]
    exact (hf x (Finset.mem_cons_self x t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### Claim 3.1 (`Claim:prefix`): Prefix Equivalence -/

/-- The natural-number hash `h(x)_j = ⌊x_j + z_j⌋₊` used in the repaired floor formulation of
`QuadTree`. For `x_j ∈ [0, 2^(t-1)]` and `z_j ∈ [0, 2^(t-1))`, this lies in `{0, ..., 2^t - 1}`. -/
noncomputable def quadHashNat {d : ℕ} (z x : Fin d → ℝ) : Fin d → ℕ :=
  fun j ↦ ⌊x j + z j⌋₊

/-- Coordinatewise formula for `quadHashNat`. -/
theorem quadHashNat_apply {d : ℕ} (z x : Fin d → ℝ) (j : Fin d) :
    quadHashNat z x j = ⌊x j + z j⌋₊ := by rfl

/-- Helper: two natural numbers `< 2^t` have equal quotients by `2^k` (`k ≤ t`) iff they agree
on all bits at positions `t - 1 - c` for `0 ≤ c < t - k`. -/
private theorem nat_div_two_pow_eq_iff_testBit {t k u v : ℕ} (hk : k ≤ t)
    (hu : u < 2 ^ t) (hv : v < 2 ^ t) :
    u / 2 ^ k = v / 2 ^ k ↔ ∀ c : ℕ, c < t - k → u.testBit (t - 1 - c) = v.testBit (t - 1 - c) := by
  have hu' : u / 2 ^ k < 2 ^ (t - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hk]
    exact hu
  have hv' : v / 2 ^ k < 2 ^ (t - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hk]
    exact hv
  constructor
  · intro heq c hc
    have hidx : t - 1 - c = (t - 1 - c - k) + k := by omega
    rw [hidx, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, heq]
  · intro hbits
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < t - k
    · rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have hc : t - 1 - (m + k) < t - k := by omega
      have heq := hbits (t - 1 - (m + k)) hc
      have hidx : t - 1 - (t - 1 - (m + k)) = m + k := by omega
      rwa [hidx] at heq
    · have hmu : u / 2 ^ k < 2 ^ m :=
        lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hmv : v / 2 ^ k < 2 ^ m :=
        lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hmu, Nat.testBit_lt_two_pow hmv]

/-- Helper: for nonnegative `y`, `⌊y / 2^k⌋ = (⌊y⌋₊ / 2^k : ℤ)`. -/
private theorem floor_div_two_pow_eq_natFloor_div {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ⌊y / (2 : ℝ) ^ k⌋ = ((⌊y⌋₊ / 2 ^ k : ℕ) : ℤ) := by
  have h1 : ⌊y / ((2 ^ k : ℕ) : ℝ)⌋ = ⌊y⌋ / (2 ^ k : ℕ) := Int.floor_div_natCast y (2 ^ k)
  have h2 : (⌊y⌋ : ℤ) = (⌊y⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hy).symm
  push_cast at h1
  rw [h1, h2]
  exact_mod_cast Int.natCast_ediv ⌊y⌋₊ (2 ^ k)

/-- **Claim 3.1 (`Claim:prefix`, repaired with floor hash)**:
For any `q, p ∈ [0, α]^d`, `z ∈ [0, 2^(t-1))^d` with `α ≤ 2^(t-1)`, and `0 ≤ k ≤ t`,
`quadHashFloor k z q = quadHashFloor k z p` if and only if `h(q)ᵀ` and `h(p)ᵀ` share a common
prefix of length at least `d * (t - k)`. -/
theorem claim_prefix_iff {d t k : ℕ} {α : ℝ} {q p z : Fin d → ℝ}
    (hk : k ≤ t) (hα : α ≤ (2 : ℝ) ^ (t - 1))
    (hq : ∀ j, q j ∈ Set.Icc 0 α) (hp : ∀ j, p j ∈ Set.Icc 0 α)
    (hz : ∀ j, z j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1))) (ht : 1 ≤ t) :
    quadHashFloor k z q = quadHashFloor k z p ↔
      d * (t - k) ≤ lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) := by
  have h2t : (2 : ℝ) ^ (t - 1) + (2 : ℝ) ^ (t - 1) = (2 : ℝ) ^ t := by
    have : t = (t - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hq_nonneg : ∀ j, 0 ≤ q j + z j := fun j ↦ add_nonneg (hq j).1 (hz j).1
  have hp_nonneg : ∀ j, 0 ≤ p j + z j := fun j ↦ add_nonneg (hp j).1 (hz j).1
  have hq_lt : ∀ j, quadHashNat z q j < 2 ^ t := fun j ↦ by
    unfold quadHashNat
    rw [Nat.floor_lt (hq_nonneg j)]
    have : q j + z j < (2 : ℝ) ^ (t - 1) + (2 : ℝ) ^ (t - 1) :=
      add_lt_add_of_le_of_lt ((hq j).2.trans hα) (hz j).2
    simpa [h2t] using this
  have hp_lt : ∀ j, quadHashNat z p j < 2 ^ t := fun j ↦ by
    unfold quadHashNat
    rw [Nat.floor_lt (hp_nonneg j)]
    have : p j + z j < (2 : ℝ) ^ (t - 1) + (2 : ℝ) ^ (t - 1) :=
      add_lt_add_of_le_of_lt ((hp j).2.trans hα) (hz j).2
    simpa [h2t] using this
  have hL : d * (t - k) ≤ d * t := Nat.mul_le_mul_left d (Nat.sub_le t k)
  rw [le_lcpLen_iff _ _ hL]
  constructor
  · intro heq idx hidx
    by_cases hd : 0 < d
    · set c := idx.val / d
      set r := idx.val % d
      have hidx_val : idx.val < d * (t - k) := hidx
      have hc_lt : c < t - k := Nat.div_lt_of_lt_mul hidx_val
      have hc : c < t := lt_of_lt_of_le hc_lt (Nat.sub_le t k)
      have hr : r < d := Nat.mod_lt idx.val hd
      have hidx_eq : idx = ⟨c * d + r, by
          have h1 : c * d + r < (c + 1) * d := by rw [add_mul, one_mul]; omega
          have h2 : (c + 1) * d ≤ t * d := Nat.mul_le_mul_right d hc
          have h3 : c * d + r < t * d := lt_of_lt_of_le h1 h2
          rw [Nat.mul_comm d t]; exact h3⟩ := by
        apply Fin.ext
        change idx.val = c * d + r
        rw [Nat.mul_comm c d]
        exact (Nat.div_add_mod idx.val d).symm
      rw [hidx_eq, quadHashTransposeString_apply _ hc hr, quadHashTransposeString_apply _ hc hr]
      have hcoord := congrFun heq ⟨r, hr⟩
      rw [quadHashFloor_apply, quadHashFloor_apply,
        floor_div_two_pow_eq_natFloor_div (hq_nonneg _),
        floor_div_two_pow_eq_natFloor_div (hp_nonneg _)] at hcoord
      have hcoord' : quadHashNat z q ⟨r, hr⟩ / 2 ^ k = quadHashNat z p ⟨r, hr⟩ / 2 ^ k := by
        exact_mod_cast hcoord
      exact (nat_div_two_pow_eq_iff_testBit hk (hq_lt _) (hp_lt _)).mp hcoord' c hc_lt
    · have hd0 : d = 0 := by omega
      subst hd0
      simp only [zero_mul] at hidx
      omega
  · intro hall
    funext j
    rw [quadHashFloor_apply, quadHashFloor_apply,
      floor_div_two_pow_eq_natFloor_div (hq_nonneg j),
      floor_div_two_pow_eq_natFloor_div (hp_nonneg j)]
    congr 1
    change quadHashNat z q j / 2 ^ k = quadHashNat z p j / 2 ^ k
    rw [nat_div_two_pow_eq_iff_testBit hk (hq_lt j) (hp_lt j)]
    intro c hc
    have hc_t : c < t := lt_of_lt_of_le hc (Nat.sub_le t k)
    have hlt_mul : c * d + j.val < d * (t - k) := by
      have h1 : c * d + j.val < (c + 1) * d := by rw [add_mul, one_mul]; omega
      have h2 : (c + 1) * d ≤ (t - k) * d := Nat.mul_le_mul_right d hc
      have h3 : c * d + j.val < (t - k) * d := lt_of_lt_of_le h1 h2
      rw [Nat.mul_comm d (t - k)]
      exact h3
    have hlt_dt : c * d + j.val < d * t := lt_of_lt_of_le hlt_mul hL
    have heq := hall ⟨c * d + j.val, hlt_dt⟩ hlt_mul
    rw [quadHashTransposeString_apply _ hc_t j.isLt,
      quadHashTransposeString_apply _ hc_t j.isLt] at heq
    exact heq

/-! ### Claim 3.2 (`Claim:cite`, Lemma A.4 of [BIJ24]): Locality-Sensitive Grid Hash -/

/-- The uniform shift probability measure on `[0, 2^(t-1))^d`, modeled as the product of
`Cslib.Probability.uniformInterval (2^(t-1))` over coordinates `Fin d`. -/
noncomputable def quadShiftMeasure (d t : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))

/-- Explicit product-measure representation of `quadShiftMeasure`. -/
theorem quadShiftMeasure_eq_pi (d t : ℕ) :
    quadShiftMeasure d t =
      Measure.pi fun _ : Fin d ↦ Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1)) := by rfl

/-- `quadShiftMeasure d t` is a probability measure for all `d` and `t`. -/
theorem isProbabilityMeasure_quadShiftMeasure (d t : ℕ) :
    IsProbabilityMeasure (quadShiftMeasure d t) := by
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  unfold quadShiftMeasure
  infer_instance

/-- Periodicity of `⌊(x + b) / r⌋ = ⌊(y + b) / r⌋` over integer multiples of the grid width:
under `uniformInterval (m * r)` (`m ≥ 1`, `r > 0`), the collision probability is identically
`max 0 (1 - |x - y| / r)`. -/
theorem measureReal_uniformInterval_mul_floor_eq {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (x y : ℝ) :
    (Cslib.Probability.uniformInterval ((m : ℝ) * r)).real
        {b : ℝ | ⌊(x + b) / r⌋ = ⌊(y + b) / r⌋} =
      max 0 (1 - |x - y| / r) := by
  set S : Set ℝ := {b : ℝ | ⌊(x + b) / r⌋ = ⌊(y + b) / r⌋}
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr_pos : 0 < (m : ℝ) * r := mul_pos hm_pos hr
  have hsplit : Set.Ico (0 : ℝ) ((m : ℝ) * r) =
      ⋃ j ∈ Finset.range m, Set.Ico ((j : ℝ) * r) (((j + 1 : ℕ) : ℝ) * r) := by
    ext b
    simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro ⟨hb0, hbm⟩
      refine ⟨⌊b / r⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt (div_nonneg hb0 hr.le), div_lt_iff₀ hr]
        exact hbm
      · have hle : (⌊b / r⌋₊ : ℝ) ≤ b / r := Nat.floor_le (div_nonneg hb0 hr.le)
        exact (le_div_iff₀ hr).mp hle
      · have hlt : b / r < (⌊b / r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (b / r)
        have hlt' : b < ((⌊b / r⌋₊ : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hlt
        simpa [Nat.cast_add, Nat.cast_one] using hlt'
    · rintro ⟨j, hj, hlo, hhi⟩
      refine ⟨le_trans (by positivity) hlo, lt_of_lt_of_le hhi ?_⟩
      gcongr
      exact_mod_cast hj
  have hmeas_piece : ∀ j : ℕ,
      MeasurableSet (Set.Ico ((j : ℝ) * r) (((j + 1 : ℕ) : ℝ) * r) ∩ S) := fun j ↦ by
    refine measurableSet_Ico.inter ?_
    exact measurableSet_eq_fun
      (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const r))
      (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const r))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ)
      (fun j ↦ Set.Ico ((j : ℝ) * r) (((j + 1 : ℕ) : ℝ) * r) ∩ S) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro b hb1 hb2
    have h1 := hb1.1
    have h2 := hb2.1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      have : ((i + 1 : ℕ) : ℝ) * r ≤ (j : ℝ) * r := mul_le_mul_of_nonneg_right hle hr.le
      linarith [h1.2, h2.1]
    · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
      have : ((j + 1 : ℕ) : ℝ) * r ≤ (i : ℝ) * r := mul_le_mul_of_nonneg_right hle hr.le
      linarith [h2.2, h1.1]
  have hshift : ∀ j : ℕ,
      volume (Set.Ico ((j : ℝ) * r) (((j + 1 : ℕ) : ℝ) * r) ∩ S) =
        volume (Set.Ico 0 r ∩ S) := fun j ↦ by
    have hpre : (fun b : ℝ ↦ b + (j : ℝ) * r) ⁻¹'
        (Set.Ico ((j : ℝ) * r) (((j + 1 : ℕ) : ℝ) * r) ∩ S) = Set.Ico 0 r ∩ S := by
      ext b
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, S, Set.mem_ofPred_eq]
      have hdiv_add : ∀ u : ℝ, (u + (b + (j : ℝ) * r)) / r = (u + b) / r + (j : ℤ) := fun u ↦ by
        push_cast; field_simp [hr.ne']; ring
      constructor
      · intro ⟨⟨h1, h2⟩, hfl⟩
        refine ⟨⟨by linarith, ?_⟩, ?_⟩
        · push_cast at h2; nlinarith
        · rw [hdiv_add x, hdiv_add y, Int.floor_add_intCast, Int.floor_add_intCast] at hfl
          omega
      · intro ⟨⟨h1, h2⟩, hfl⟩
        refine ⟨⟨by linarith, ?_⟩, ?_⟩
        · push_cast; nlinarith
        · rw [hdiv_add x, hdiv_add y, Int.floor_add_intCast, Int.floor_add_intCast, hfl]
    rw [← hpre, measure_preimage_add_right]
  have hvol_eq : volume (Set.Ico (0 : ℝ) ((m : ℝ) * r) ∩ S) =
      (m : ℝ≥0∞) * volume (Set.Ico 0 r ∩ S) := by
    rw [hsplit, Set.iUnion₂_inter, measure_biUnion_finset hdisj (fun j _ ↦ hmeas_piece j)]
    have hcongr : ∑ j ∈ Finset.range m,
        volume (Set.Ico ((j : ℝ) * r) (((j + 1 : ℕ) : ℝ) * r) ∩ S) =
        ∑ _j ∈ Finset.range m, volume (Set.Ico 0 r ∩ S) :=
      Finset.sum_congr rfl fun j _ ↦ hshift j
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvol_real : volume.real (Set.Ico (0 : ℝ) ((m : ℝ) * r) ∩ S) =
      (m : ℝ) * volume.real (Set.Ico 0 r ∩ S) := by
    simp only [measureReal_def, hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [Cslib.Probability.uniformInterval_real_apply hmr_pos, hvol_real,
    ← Cslib.Probability.measureReal_uniformInterval_floor_eq hr x y,
    Cslib.Probability.uniformInterval_real_apply hr]
  change ((m : ℝ) * r)⁻¹ * ((m : ℝ) * volume.real (Set.Ico 0 r ∩ S)) =
    r⁻¹ * volume.real (Set.Ico 0 r ∩ S)
  field_simp [hm_pos.ne', hr.ne']

/-- Exact collision probability of `quadHashFloor k` under `quadShiftMeasure d t` for `k < t`. -/
theorem quadHashFloor_eq_prob {d t k : ℕ} (hk : k < t) (q p : Fin d → ℝ) :
    (quadShiftMeasure d t).real {z | quadHashFloor k z q = quadHashFloor k z p} =
      ∏ j : Fin d, max 0 (1 - |q j - p j| / (2 : ℝ) ^ k) := by
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  have hset : {z : Fin d → ℝ | quadHashFloor k z q = quadHashFloor k z p} =
      Set.univ.pi (fun j : Fin d ↦
        {b : ℝ | ⌊(q j + b) / (2 : ℝ) ^ k⌋ = ⌊(p j + b) / (2 : ℝ) ^ k⌋}) := by
    ext z
    simp [funext_iff, quadHashFloor_apply]
  have hpow : (2 : ℝ) ^ (t - 1) = ((2 ^ (t - 1 - k) : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    push_cast
    rw [← pow_add]
    congr 1
    omega
  rw [hset, measureReal_def, quadShiftMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, hpow]
  exact measureReal_uniformInterval_mul_floor_eq (Nat.one_le_two_pow) (by positivity) (q j) (p j)

/-- **Claim 3.2, Part 2 (`Claim:cite`, Lemma A.4 of [BIJ24])**:
For `0 ≤ k < t` and any `q, p ∈ ℝ^d`,
`Pr_{z ~ [0, 2^(t-1))^d}[h_k(q) = h_k(p)] ≤ exp(-‖q - p‖₁ / 2^k)`. -/
theorem claim_cite_eq_le {d t k : ℕ} (hk : k < t) (q p : Fin d → ℝ) :
    (quadShiftMeasure d t).real {z | quadHashFloor k z q = quadHashFloor k z p} ≤
      Real.exp (-(l1Dist q p / (2 : ℝ) ^ k)) := by
  rw [quadHashFloor_eq_prob hk q p]
  have hterm : ∀ j : Fin d,
      max (0 : ℝ) (1 - |q j - p j| / (2 : ℝ) ^ k) ≤ Real.exp (-(|q j - p j| / (2 : ℝ) ^ k)) :=
    fun j ↦ max_le (Real.exp_pos _).le
      (by linarith [Real.add_one_le_exp (-(|q j - p j| / (2 : ℝ) ^ k))])
  calc ∏ j : Fin d, max (0 : ℝ) (1 - |q j - p j| / (2 : ℝ) ^ k)
      ≤ ∏ j : Fin d, Real.exp (-(|q j - p j| / (2 : ℝ) ^ k)) := by
        gcongr with j _
        exact hterm j
    _ = Real.exp (∑ j : Fin d, -(|q j - p j| / (2 : ℝ) ^ k)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(l1Dist q p / (2 : ℝ) ^ k)) := by
        congr 1
        rw [l1Dist_eq_sum, Finset.sum_neg_distrib, Finset.sum_div]

/-- Helper: single-coordinate collision set for `quadHashFloor k` is measurable. -/
private theorem measurableSet_quadHashFloor_coord_eq {d : ℕ} (k : ℕ) (q p : Fin d → ℝ)
    (j : Fin d) :
    MeasurableSet {z : Fin d → ℝ | quadHashFloor k z q j = quadHashFloor k z p j} := by
  have hrew : {z : Fin d → ℝ | quadHashFloor k z q j = quadHashFloor k z p j} =
      {z : Fin d → ℝ | ⌊(q j + z j) / (2 : ℝ) ^ k⌋ = ⌊(p j + z j) / (2 : ℝ) ^ k⌋} := by
    ext z; simp [quadHashFloor_apply]
  rw [hrew]
  exact measurableSet_eq_fun
    (Int.measurable_floor.comp ((measurable_const.add (measurable_pi_apply j)).div_const _))
    (Int.measurable_floor.comp ((measurable_const.add (measurable_pi_apply j)).div_const _))

/-- Helper: full collision set for `quadHashFloor k` is measurable. -/
theorem measurableSet_quadHashFloor_eq {d : ℕ} (k : ℕ) (q p : Fin d → ℝ) :
    MeasurableSet {z : Fin d → ℝ | quadHashFloor k z q = quadHashFloor k z p} := by
  have : {z : Fin d → ℝ | quadHashFloor k z q = quadHashFloor k z p} =
      ⋂ j : Fin d, {z : Fin d → ℝ | quadHashFloor k z q j = quadHashFloor k z p j} := by
    ext z; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun j ↦ measurableSet_quadHashFloor_coord_eq k q p j

/-- **Claim 3.2, Part 1 (`Claim:cite`, Lemma A.4 of [BIJ24])**:
For `0 ≤ k < t` and any `q, p ∈ ℝ^d`,
`Pr_{z ~ [0, 2^(t-1))^d}[h_k(q) ≠ h_k(p)] ≤ ‖q - p‖₁ / 2^k`. -/
theorem claim_cite_ne_le {d t k : ℕ} (hk : k < t) (q p : Fin d → ℝ) :
    (quadShiftMeasure d t).real {z | quadHashFloor k z q ≠ quadHashFloor k z p} ≤
      l1Dist q p / (2 : ℝ) ^ k := by
  have := isProbabilityMeasure_quadShiftMeasure d t
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  have hunion : {z : Fin d → ℝ | quadHashFloor k z q ≠ quadHashFloor k z p} =
      ⋃ j : Fin d, {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j} := by
    ext z; simp [funext_iff]
  rw [hunion]
  have hsub : (quadShiftMeasure d t).real
      (⋃ j : Fin d, {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j}) ≤
      ∑ j : Fin d, (quadShiftMeasure d t).real
        {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j} :=
    measureReal_iUnion_fintype_le _
  have hpow : (2 : ℝ) ^ (t - 1) = ((2 ^ (t - 1 - k) : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hcoord : ∀ j : Fin d,
      (quadShiftMeasure d t).real
        {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j} ≤
      |q j - p j| / (2 : ℝ) ^ k := fun j ↦ by
    have hcomp : {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j} =
        {z : Fin d → ℝ | quadHashFloor k z q j = quadHashFloor k z p j}ᶜ := rfl
    rw [hcomp, probReal_compl_eq_one_sub (measurableSet_quadHashFloor_coord_eq k q p j)]
    have hpre : {z : Fin d → ℝ | quadHashFloor k z q j = quadHashFloor k z p j} =
        Function.eval j ⁻¹' {b : ℝ | ⌊(q j + b) / (2 : ℝ) ^ k⌋ = ⌊(p j + b) / (2 : ℝ) ^ k⌋} := by
      ext z; simp [quadHashFloor_apply]
    have hmeas_b : MeasurableSet
        {b : ℝ | ⌊(q j + b) / (2 : ℝ) ^ k⌋ = ⌊(p j + b) / (2 : ℝ) ^ k⌋} :=
      measurableSet_eq_fun
        (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const _))
        (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const _))
    have hmp := measurePreserving_eval
      (fun _ : Fin d ↦ Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))) j
    have heq_prob : (quadShiftMeasure d t).real
        {z : Fin d → ℝ | quadHashFloor k z q j = quadHashFloor k z p j} =
        (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))).real
          {b : ℝ | ⌊(q j + b) / (2 : ℝ) ^ k⌋ = ⌊(p j + b) / (2 : ℝ) ^ k⌋} := by
      rw [hpre, measureReal_def, measureReal_def, quadShiftMeasure,
        hmp.measure_preimage hmeas_b.nullMeasurableSet]
    rw [heq_prob, hpow,
      measureReal_uniformInterval_mul_floor_eq (Nat.one_le_two_pow) (by positivity) (q j) (p j)]
    linarith [le_max_right (0 : ℝ) (1 - |q j - p j| / (2 : ℝ) ^ k)]
  calc (quadShiftMeasure d t).real
        (⋃ j : Fin d, {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j})
      ≤ ∑ j : Fin d, (quadShiftMeasure d t).real
          {z : Fin d → ℝ | quadHashFloor k z q j ≠ quadHashFloor k z p j} := hsub
    _ ≤ ∑ j : Fin d, |q j - p j| / (2 : ℝ) ^ k := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = l1Dist q p / (2 : ℝ) ^ k := by rw [l1Dist_eq_sum, Finset.sum_div]

/-! ### Lemma 3.3 (`Lemma:cube`): Diameter Bound from Hash Collision -/

/-- **Lemma 3.3 (`Lemma:cube`, L489–491)**:
For all `q, p ∈ ℝ^d`, shift `z ∈ ℝ^d`, and `k : ℕ`, if `quadHashFloor k z q = quadHashFloor k z p`,
then `‖q - p‖₁ ≤ 2^k * d`. -/
theorem lemma_cube {d k : ℕ} {q p z : Fin d → ℝ}
    (h : quadHashFloor k z q = quadHashFloor k z p) :
    l1Dist q p ≤ (2 : ℝ) ^ k * d := by
  rw [l1Dist_eq_sum]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcoord : ∀ j : Fin d, |q j - p j| ≤ (2 : ℝ) ^ k := fun j ↦ by
    have hj : ⌊(q j + z j) / (2 : ℝ) ^ k⌋ = ⌊(p j + z j) / (2 : ℝ) ^ k⌋ := by
      simpa only [quadHashFloor_apply] using congrFun h j
    have hq1 := Int.floor_le ((q j + z j) / (2 : ℝ) ^ k)
    have hq2 := Int.lt_floor_add_one ((q j + z j) / (2 : ℝ) ^ k)
    have hp1 := Int.floor_le ((p j + z j) / (2 : ℝ) ^ k)
    have hp2 := Int.lt_floor_add_one ((p j + z j) / (2 : ℝ) ^ k)
    rw [hj] at hq1 hq2
    have hdiff : |(q j - p j) / (2 : ℝ) ^ k| ≤ 1 := by
      rw [abs_le]
      have heq : (q j - p j) / (2 : ℝ) ^ k =
          (q j + z j) / (2 : ℝ) ^ k - (p j + z j) / (2 : ℝ) ^ k := by ring
      rw [heq]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hpos, div_le_one hpos] at hdiff
    exact hdiff
  calc ∑ j : Fin d, |q j - p j|
      ≤ ∑ _j : Fin d, (2 : ℝ) ^ k := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (2 : ℝ) ^ k * d := by simp [mul_comm]

/-- Lemma 3.3 also holds identically for the ceiling hash `quadHashCeil`. -/
theorem lemma_cube_ceil {d k : ℕ} {q p z : Fin d → ℝ}
    (h : quadHashCeil k z q = quadHashCeil k z p) :
    l1Dist q p ≤ (2 : ℝ) ^ k * d := by
  rw [l1Dist_eq_sum]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcoord : ∀ j : Fin d, |q j - p j| ≤ (2 : ℝ) ^ k := fun j ↦ by
    have hj : ⌈(q j + z j) / (2 : ℝ) ^ k⌉ = ⌈(p j + z j) / (2 : ℝ) ^ k⌉ := by
      simpa only [quadHashCeil_apply] using congrFun h j
    have hq1 := Int.le_ceil ((q j + z j) / (2 : ℝ) ^ k)
    have hq2 := Int.ceil_lt_add_one ((q j + z j) / (2 : ℝ) ^ k)
    have hp1 := Int.le_ceil ((p j + z j) / (2 : ℝ) ^ k)
    have hp2 := Int.ceil_lt_add_one ((p j + z j) / (2 : ℝ) ^ k)
    rw [hj] at hq1 hq2
    have hdiff : |(q j - p j) / (2 : ℝ) ^ k| ≤ 1 := by
      rw [abs_le]
      have heq : (q j - p j) / (2 : ℝ) ^ k =
          (q j + z j) / (2 : ℝ) ^ k - (p j + z j) / (2 : ℝ) ^ k := by ring
      rw [heq]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hpos, div_le_one hpos] at hdiff
    exact hdiff
  calc ∑ j : Fin d, |q j - p j|
      ≤ ∑ _j : Fin d, (2 : ℝ) ^ k := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (2 : ℝ) ^ k * d := by simp [mul_comm]

/-! ### Lemma 3.4 (`Lemma:logn`): High-Probability `3 log n` Diameter Bound -/

/-- Monotonicity of `quadHashFloor`: colliding at level `k` implies colliding at any coarser
level `k' ≥ k`. -/
theorem quadHashFloor_eq_of_le {d : ℕ} {k k' : ℕ} (hk : k ≤ k') {z q p : Fin d → ℝ}
    (heq : quadHashFloor k z q = quadHashFloor k z p) :
    quadHashFloor k' z q = quadHashFloor k' z p := by
  ext j
  have hj : ⌊(q j + z j) / (2 : ℝ) ^ k⌋ = ⌊(p j + z j) / (2 : ℝ) ^ k⌋ := by
    simpa only [quadHashFloor_apply] using congrFun heq j
  rw [quadHashFloor_apply, quadHashFloor_apply]
  have hdiv : ∀ y : ℝ, ⌊y / (2 : ℝ) ^ k'⌋ = ⌊y / (2 : ℝ) ^ k⌋ / (2 ^ (k' - k) : ℕ) := fun y ↦ by
    have hpow : (2 : ℝ) ^ k' = (2 : ℝ) ^ k * ((2 ^ (k' - k) : ℕ) : ℝ) := by
      push_cast; rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow, ← div_div, Int.floor_div_natCast]
  rw [hdiv, hdiv, hj]

/-- The good event of Lemma 3.4 for levels `0 ≤ k ≤ t` on a shift `z`. -/
def quadLogNGood {d : ℕ} (t n : ℕ) (Q P : Finset (Fin d → ℝ)) (z : Fin d → ℝ) : Prop :=
  ∀ q ∈ Q, ∀ p ∈ P, ∀ k ≤ t,
    quadHashFloor k z q = quadHashFloor k z p → l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n)

/-- Elimination lemma for `quadLogNGood`. -/
theorem quadLogNGood_apply {d t n : ℕ} {Q P : Finset (Fin d → ℝ)} {z : Fin d → ℝ}
    (hz : quadLogNGood t n Q P z) {q p : Fin d → ℝ} (hq : q ∈ Q) (hp : p ∈ P)
    {k : ℕ} (hkt : k ≤ t) (hcol : quadHashFloor k z q = quadHashFloor k z p) :
    l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n) :=
  hz q hq p hp k hkt hcol

/-- Measurability of the Lemma 3.4 good event `quadLogNGood`. -/
theorem measurableSet_quadLogNGood {d : ℕ} (t n : ℕ) (Q P : Finset (Fin d → ℝ)) :
    MeasurableSet {z : Fin d → ℝ | quadLogNGood t n Q P z} := by
  have hrew : {z : Fin d → ℝ | quadLogNGood t n Q P z} =
      ⋂ q ∈ Q, ⋂ p ∈ P, ⋂ k ∈ Finset.range (t + 1),
        ({z : Fin d → ℝ | quadHashFloor k z q = quadHashFloor k z p}ᶜ ∪
          {z : Fin d → ℝ | l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n)}) := by
    ext z
    simp [quadLogNGood, imp_iff_not_or]
  rw [hrew]
  refine Finset.measurableSet_biInter Q fun q _ ↦
    Finset.measurableSet_biInter P fun p _ ↦
    Finset.measurableSet_biInter (Finset.range (t + 1)) fun k _ ↦ ?_
  exact (measurableSet_quadHashFloor_eq k q p).compl.union (MeasurableSet.const _)

/-- **Lemma 3.4 for all proper grid levels `k < t`**:
For `|Q|, |P| ≤ n` (`n ≥ 2`), with probability at least `1 - 1 / n` over `z ~ [0, 2^(t-1))^d`,
simultaneously for all `q ∈ Q`, `p ∈ P`, and `0 ≤ k < t`:
if `quadHashFloor k z q = quadHashFloor k z p`, then `‖q - p‖₁ ≤ 2^k * 3 log n`. -/
theorem lemma_logn_below_top {d t n : ℕ} (hn : 2 ≤ n)
    (Q P : Finset (Fin d → ℝ)) (hQ : Q.card ≤ n) (hP : P.card ≤ n) :
    1 - 1 / (n : ℝ) ≤ (quadShiftMeasure d t).real
      {z | ∀ q ∈ Q, ∀ p ∈ P, ∀ k < t,
        quadHashFloor k z q = quadHashFloor k z p →
        l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n)} := by
  have := isProbabilityMeasure_quadShiftMeasure d t
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let badPair (q p : Fin d → ℝ) : Set (Fin d → ℝ) :=
    {z | ∃ k < t, quadHashFloor k z q = quadHashFloor k z p ∧
      (2 : ℝ) ^ k * (3 * Real.log n) < l1Dist q p}
  have hpair_le : ∀ q p : Fin d → ℝ,
      (quadShiftMeasure d t).real (badPair q p) ≤ 1 / (n : ℝ) ^ 3 := by
    intro q p
    classical
    let ks : Finset ℕ := (Finset.range t).filter fun k ↦ (2 : ℝ) ^ k * (3 * Real.log n) < l1Dist q p
    by_cases hks : ks.Nonempty
    · set k₀ := ks.max' hks
      have hk₀_mem : k₀ ∈ ks := Finset.max'_mem ks hks
      have hk₀_lt : k₀ < t := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
      have hk₀_gt : (2 : ℝ) ^ k₀ * (3 * Real.log n) < l1Dist q p := (Finset.mem_filter.mp hk₀_mem).2
      have hsub : badPair q p ⊆ {z | quadHashFloor k₀ z q = quadHashFloor k₀ z p} := by
        intro z ⟨k, hkt, hcol, hgt⟩
        have hk_mem : k ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkt, hgt⟩
        exact quadHashFloor_eq_of_le (Finset.le_max' ks k hk_mem) hcol
      calc (quadShiftMeasure d t).real (badPair q p)
          ≤ (quadShiftMeasure d t).real {z | quadHashFloor k₀ z q = quadHashFloor k₀ z p} :=
            measureReal_mono hsub
        _ ≤ Real.exp (-(l1Dist q p / (2 : ℝ) ^ k₀)) := claim_cite_eq_le hk₀_lt q p
        _ ≤ Real.exp (-(3 * Real.log n)) := by
            apply Real.exp_le_exp.mpr
            rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
            linarith
        _ = 1 / (n : ℝ) ^ 3 := by
            rw [Real.exp_neg, ← Real.log_rpow hn_pos, Real.exp_log (by positivity)]
            norm_cast
            rw [one_div]
    · have hemp : badPair q p = ∅ := by
        ext z
        simp only [badPair, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and, not_lt]
        intro k hkt _
        by_contra hlt
        push Not at hlt
        exact hks ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkt, hlt⟩⟩
      rw [hemp, measureReal_empty]
      positivity
  let good : Set (Fin d → ℝ) :=
    {z | ∀ q ∈ Q, ∀ p ∈ P, ∀ k < t,
      quadHashFloor k z q = quadHashFloor k z p → l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n)}
  have hmeas_good : MeasurableSet good := by
    have hrew : good = ⋂ q ∈ Q, ⋂ p ∈ P, ⋂ k ∈ Finset.range t,
        ({z | quadHashFloor k z q = quadHashFloor k z p}ᶜ ∪
          {z | l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n)}) := by
      ext z; simp [good, imp_iff_not_or]
    rw [hrew]
    refine Finset.measurableSet_biInter Q fun q _ ↦
      Finset.measurableSet_biInter P fun p _ ↦
      Finset.measurableSet_biInter (Finset.range t) fun k _ ↦
      (measurableSet_quadHashFloor_eq k q p).compl.union (MeasurableSet.const _)
  have hcompl_sub : goodᶜ ⊆ ⋃ qp ∈ Q ×ˢ P, badPair qp.1 qp.2 := by
    intro z hz
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨q, hq, p, hp, k, hkt, hcol, hgt⟩ := hz
    exact Set.mem_biUnion (x := (q, p)) (Finset.mem_product.mpr ⟨hq, hp⟩) ⟨k, hkt, hcol, hgt⟩
  have hbad_le : (quadShiftMeasure d t).real goodᶜ ≤ 1 / (n : ℝ) := by
    calc (quadShiftMeasure d t).real goodᶜ
        ≤ (quadShiftMeasure d t).real (⋃ qp ∈ Q ×ˢ P, badPair qp.1 qp.2) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ ∑ qp ∈ Q ×ˢ P, (quadShiftMeasure d t).real (badPair qp.1 qp.2) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _qp ∈ Q ×ˢ P, (1 / (n : ℝ) ^ 3) :=
          Finset.sum_le_sum fun qp _ ↦ hpair_le qp.1 qp.2
      _ = ((Q.card * P.card : ℕ) : ℝ) * (1 / (n : ℝ) ^ 3) := by
          simp [Finset.card_product]
      _ ≤ ((n * n : ℕ) : ℝ) * (1 / (n : ℝ) ^ 3) := by
          gcongr
      _ = 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']
  rw [probReal_compl_eq_one_sub hmeas_good] at hbad_le
  linarith

/-- **Lemma 3.4 (`Lemma:logn`, L499–501, repaired with top-level diameter condition)**:
For `Q, P ⊂ [0, α]^d` of size `≤ n` (`n ≥ 2`) and `t` satisfying `d * α ≤ 2^t * (3 * log n)`
(for example `t ≥ ⌈log₂(d * α)⌉ + 1`), with probability at least `1 - 1 / n` over
`z ~ [0, 2^(t-1))^d`, simultaneously for all `q ∈ Q`, `p ∈ P`, and `0 ≤ k ≤ t`:
if `quadHashFloor k z q = quadHashFloor k z p`, then `‖q - p‖₁ ≤ 2^k * 3 log n`. -/
theorem lemma_logn {d t n : ℕ} {α : ℝ} (hn : 2 ≤ n)
    (Q P : Finset (Fin d → ℝ)) (hQ : Q.card ≤ n) (hP : P.card ≤ n)
    (hQ_box : ∀ q ∈ Q, ∀ j, q j ∈ Set.Icc 0 α) (hP_box : ∀ p ∈ P, ∀ j, p j ∈ Set.Icc 0 α)
    (ht_diam : (d : ℝ) * α ≤ (2 : ℝ) ^ t * (3 * Real.log n)) :
    1 - 1 / (n : ℝ) ≤ (quadShiftMeasure d t).real {z | quadLogNGood t n Q P z} := by
  have := isProbabilityMeasure_quadShiftMeasure d t
  have hsub : {z | ∀ q ∈ Q, ∀ p ∈ P, ∀ k < t,
        quadHashFloor k z q = quadHashFloor k z p →
        l1Dist q p ≤ (2 : ℝ) ^ k * (3 * Real.log n)} ⊆
      {z | quadLogNGood t n Q P z} := by
    intro z hz q hq p hp k hkt hcol
    rcases lt_or_eq_of_le hkt with hlt | rfl
    · exact hz q hq p hp k hlt hcol
    · exact (l1Dist_le_mul_of_mem_Icc (hQ_box q hq) (hP_box p hp)).trans ht_diam
  exact (lemma_logn_below_top hn Q P hQ hP).trans (measureReal_mono hsub (measure_ne_top _ _))

/-! ### Theorem 3.5 (`Theorem:quadtree`): Expected Distortion of `QuadTree` -/

/-- The maximum longest common prefix length `l = max_{p ∈ P} lcp(h(q)ᵀ, h(p)ᵀ)` attained
between `q` and points of `P` under shift `z`. -/
noncomputable def quadTreeMaxLcp {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (z q : Fin d → ℝ) : ℕ :=
  P.sup' hP fun p ↦
    lcpLen (quadHashTransposeString t (quadHashNat z q))
      (quadHashTransposeString t (quadHashNat z p))

/-- Explicit `Finset.sup'` representation of `quadTreeMaxLcp`. -/
theorem quadTreeMaxLcp_eq_sup' {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (z q : Fin d → ℝ) :
    quadTreeMaxLcp t P hP z q = P.sup' hP fun p ↦
      lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) := by rfl

/-- The worst-case distance over all tie-breaking choices of `p ∈ P` attaining `quadTreeMaxLcp`
under shift `z`. -/
noncomputable def quadTreeSingleWorstDist {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (z q : Fin d → ℝ) : ℝ :=
  let S := P.filter fun p ↦
    lcpLen (quadHashTransposeString t (quadHashNat z q))
      (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q
  if hS : S.Nonempty then S.sup' hS (fun p ↦ l1Dist q p) else 0

/-- The worst-case output `D_i` of the two-tree `QuadTree` algorithm (Figure 1, Line 4) over all
possible tie-breaking choices of maximizing `p, p' ∈ P`: if `l ≥ l'`, take the maximum `‖q - p‖₁`
over all `p` achieving `l`; otherwise take the maximum `‖q - p'‖₁` over all `p'` achieving `l'`.
Any valid tie-breaking execution of `QuadTree` produces an output in
`[optDist P hP q, quadTreeWorstDist t P hP q z z']`. -/
noncomputable def quadTreeWorstDist {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (q z z' : Fin d → ℝ) : ℝ :=
  if quadTreeMaxLcp t P hP z' q ≤ quadTreeMaxLcp t P hP z q then
    quadTreeSingleWorstDist t P hP z q
  else
    quadTreeSingleWorstDist t P hP z' q

/-- When every point in `P` has `lcp = 0` with `q` under both `z` and `z'`,
`quadTreeWorstDist` equals the maximum distance `P.sup' hP (l1Dist q)`. -/
theorem quadTreeWorstDist_eq_sup'_of_lcp_zero {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ))
    (hP : P.Nonempty) (q z z' : Fin d → ℝ)
    (hz : ∀ p ∈ P, lcpLen (quadHashTransposeString t (quadHashNat z q))
      (quadHashTransposeString t (quadHashNat z p)) = 0)
    (hz' : ∀ p ∈ P, lcpLen (quadHashTransposeString t (quadHashNat z' q))
      (quadHashTransposeString t (quadHashNat z' p)) = 0) :
    quadTreeWorstDist t P hP q z z' = P.sup' hP (fun p ↦ l1Dist q p) := by
  have hmax_z : quadTreeMaxLcp t P hP z q = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup'_le hP _ fun p hp ↦ (hz p hp).le)
  have hmax_z' : quadTreeMaxLcp t P hP z' q = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup'_le hP _ fun p hp ↦ (hz' p hp).le)
  unfold quadTreeWorstDist
  rw [hmax_z, hmax_z', ite_eq_left (by omega)]
  classical
  unfold quadTreeSingleWorstDist
  dsimp only
  have hfilt : (P.filter fun p ↦
      lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q) = P := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    rw [hz p hp, hmax_z]
  rw [hfilt]
  simp only [hP, ↓reduceDIte]

/-- The set of points in `P` achieving `quadTreeMaxLcp` is always nonempty. -/
private theorem quadTreeMaxLcp_attained {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (z q : Fin d → ℝ) :
    ∃ p ∈ P, lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image P
    (fun p ↦ lcpLen (quadHashTransposeString t (quadHashNat z q))
      (quadHashTransposeString t (quadHashNat z p))) hP
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup' (f := fun p ↦ lcpLen (quadHashTransposeString t (quadHashNat z q))
      (quadHashTransposeString t (quadHashNat z p))) hp
  · exact Finset.sup'_le hP _ fun y hy ↦ hmax y hy

/-- `quadTreeSingleWorstDist` is at least `optDist P hP q`. -/
theorem optDist_le_quadTreeSingleWorstDist {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ))
    (hP : P.Nonempty) (z q : Fin d → ℝ) :
    optDist P hP q ≤ quadTreeSingleWorstDist t P hP z q := by
  classical
  obtain ⟨p, hp, heq⟩ := quadTreeMaxLcp_attained t P hP z q
  unfold quadTreeSingleWorstDist
  dsimp only
  have hmem : p ∈ P.filter (fun p ↦
      lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q) :=
    Finset.mem_filter.mpr ⟨hp, heq⟩
  have hne : (P.filter fun p ↦
      lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q).Nonempty :=
    ⟨p, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact (optDist_le hP q hp).trans (Finset.le_sup' (f := fun p ↦ l1Dist q p) hmem)

/-- `quadTreeWorstDist` is always at least `optDist P hP q` (Figure 1 Output Guarantee). -/
theorem optDist_le_quadTreeWorstDist {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (q z z' : Fin d → ℝ) :
    optDist P hP q ≤ quadTreeWorstDist t P hP q z z' := by
  unfold quadTreeWorstDist
  split_ifs
  · exact optDist_le_quadTreeSingleWorstDist t P hP z q
  · exact optDist_le_quadTreeSingleWorstDist t P hP z' q

/-- `quadTreeWorstDist` is always nonnegative. -/
theorem quadTreeWorstDist_nonneg {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (q z z' : Fin d → ℝ) :
    0 ≤ quadTreeWorstDist t P hP q z z' :=
  (optDist_nonneg P hP q).trans (optDist_le_quadTreeWorstDist t P hP q z z')

/-- `quadTreeWorstDist` is bounded above by the maximum distance from `q` to `P`. -/
theorem quadTreeWorstDist_le_max {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ))
    (hP : P.Nonempty) (q z z' : Fin d → ℝ) :
    quadTreeWorstDist t P hP q z z' ≤ P.sup' hP (fun p ↦ l1Dist q p) := by
  classical
  have hsingle : ∀ u : Fin d → ℝ,
      quadTreeSingleWorstDist t P hP u q ≤ P.sup' hP (fun p ↦ l1Dist q p) := fun u ↦ by
    unfold quadTreeSingleWorstDist
    dsimp only
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun p hp ↦ ?_
      exact Finset.le_sup' (f := fun p ↦ l1Dist q p) (Finset.mem_filter.mp hp).1
    · obtain ⟨p, hp⟩ := hP
      exact (l1Dist_nonneg q p).trans (Finset.le_sup' (f := fun p ↦ l1Dist q p) hp)
  unfold quadTreeWorstDist
  split_ifs
  · exact hsingle z
  · exact hsingle z'

/-- Measurability of `z ↦ quadHashNat z x`. -/
private theorem measurable_quadHashNat {d : ℕ} (x : Fin d → ℝ) :
    Measurable fun z : Fin d → ℝ ↦ quadHashNat z x := by
  rw [measurable_pi_iff]
  intro j
  exact Nat.measurable_floor.comp (measurable_const.add (measurable_pi_apply j))

/-- Measurability of `z ↦ lcpLen (h(q)ᵀ) (h(p)ᵀ)`. -/
private theorem measurable_quadLcpPair {d : ℕ} (t : ℕ) (q p : Fin d → ℝ) :
    Measurable fun z : Fin d → ℝ ↦
      lcpLen (quadHashTransposeString t (quadHashNat z q))
        (quadHashTransposeString t (quadHashNat z p)) := by
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℕ := fun uv ↦
    lcpLen (quadHashTransposeString t uv.1) (quadHashTransposeString t uv.2)
  change Measurable (g ∘ fun z ↦ (quadHashNat z q, quadHashNat z p))
  exact (measurable_of_countable g).comp
    ((measurable_quadHashNat q).prodMk (measurable_quadHashNat p))

/-- Measurability of `quadTreeMaxLcp t P hP · q`. -/
private theorem measurable_quadTreeMaxLcp {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ))
    (hP : P.Nonempty) (q : Fin d → ℝ) :
    Measurable fun z : Fin d → ℝ ↦ quadTreeMaxLcp t P hP z q :=
  measurable_finset_sup' P hP _ fun p _ ↦ measurable_quadLcpPair t q p

/-- Measurability of `quadTreeSingleWorstDist t P hP · q`. -/
private theorem measurable_quadTreeSingleWorstDist {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ))
    (hP : P.Nonempty) (q : Fin d → ℝ) :
    Measurable fun z : Fin d → ℝ ↦ quadTreeSingleWorstDist t P hP z q := by
  classical
  have hfin_eq : ∀ z : Fin d → ℝ, quadTreeSingleWorstDist t P hP z q =
      P.sup' hP fun p ↦
        if lcpLen (quadHashTransposeString t (quadHashNat z q))
            (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q
        then l1Dist q p else 0 := fun z ↦ by
    obtain ⟨p₀, hp₀, heq₀⟩ := quadTreeMaxLcp_attained t P hP z q
    unfold quadTreeSingleWorstDist
    dsimp only
    have hne : (P.filter fun p ↦
        lcpLen (quadHashTransposeString t (quadHashNat z q))
          (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q).Nonempty :=
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, heq₀⟩⟩
    simp only [hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun p hp ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have hpeq := (Finset.mem_filter.mp hp).2
      have hle := Finset.le_sup' (f := fun p ↦
        if lcpLen (quadHashTransposeString t (quadHashNat z q))
            (quadHashTransposeString t (quadHashNat z p)) = quadTreeMaxLcp t P hP z q
        then l1Dist q p else 0) hpP
      simp only [hpeq, ↓reduceIte] at hle
      exact hle
    · refine Finset.sup'_le hP _ fun p hp ↦ ?_
      split_ifs with heq
      · exact Finset.le_sup' (f := fun p ↦ l1Dist q p) (Finset.mem_filter.mpr ⟨hp, heq⟩)
      · exact (l1Dist_nonneg q p₀).trans
          (Finset.le_sup' (f := fun p ↦ l1Dist q p) (Finset.mem_filter.mpr ⟨hp₀, heq₀⟩))
  rw [funext hfin_eq]
  refine measurable_finset_sup' P hP _ fun p _ ↦ ?_
  exact Measurable.ite
    (measurableSet_eq_fun (measurable_quadLcpPair t q p) (measurable_quadTreeMaxLcp t P hP q))
    measurable_const measurable_const

/-- Measurability of `quadTreeWorstDist t P hP q` on the product shift space. -/
theorem measurable_quadTreeWorstDist {d : ℕ} (t : ℕ) (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (q : Fin d → ℝ) :
    Measurable fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦ quadTreeWorstDist t P hP q ω.1 ω.2 := by
  unfold quadTreeWorstDist
  refine Measurable.ite ?_
    ((measurable_quadTreeSingleWorstDist t P hP q).comp measurable_fst)
    ((measurable_quadTreeSingleWorstDist t P hP q).comp measurable_snd)
  exact measurableSet_le
    ((measurable_quadTreeMaxLcp t P hP q).comp measurable_snd)
    ((measurable_quadTreeMaxLcp t P hP q).comp measurable_fst)

/-- Key algebraic step in Theorem 3.5: for any `opt ≥ 1` and `k* : ℕ` with `opt ≤ 2^k*` and
`k* = 0 ∨ 2^(k* - 1) < opt`, we have `2^k* + 4 * opt^2 / 2^k* ≤ 5 * opt`. -/
private theorem quadtree_geom_algebra {opt : ℝ} {kstar : ℕ}
    (hopt : 1 ≤ opt) (hle : opt ≤ (2 : ℝ) ^ kstar)
    (hmin : kstar = 0 ∨ (2 : ℝ) ^ (kstar - 1) < opt) :
    (2 : ℝ) ^ kstar + 4 * opt ^ 2 / (2 : ℝ) ^ kstar ≤ 5 * opt := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ kstar := by positivity
  have h2opt : (2 : ℝ) ^ kstar ≤ 2 * opt := by
    rcases hmin with rfl | hlt
    · simp only [pow_zero]; linarith
    · have hk : kstar = (kstar - 1) + 1 := by
        by_contra h
        have : kstar = 0 := by omega
        subst this
        simp only [Nat.zero_sub, pow_zero] at hlt
        linarith
      conv_lhs => rw [hk, pow_succ]
      linarith
  have hmul : ((2 : ℝ) ^ kstar + 4 * opt ^ 2 / (2 : ℝ) ^ kstar) * (2 : ℝ) ^ kstar ≤
      (5 * opt) * (2 : ℝ) ^ kstar := by
    rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne']
    nlinarith
  exact le_of_mul_le_mul_right hmul hpow_pos

/-- Helper: geometric sum bound `∑ k ∈ Ioc k* t, 2^k * (opt / 2^(k-1))^2 ≤ 4 * opt^2 / 2^k*`. -/
private theorem quadtree_tail_sum_le (kstar t : ℕ) (opt : ℝ) :
    ∑ k ∈ Finset.Ioc kstar t, (opt / (2 : ℝ) ^ (k - 1)) ^ 2 * (2 : ℝ) ^ k ≤
      4 * opt ^ 2 / (2 : ℝ) ^ kstar := by
  have hterm : ∀ k ∈ Finset.Ioc kstar t,
      (opt / (2 : ℝ) ^ (k - 1)) ^ 2 * (2 : ℝ) ^ k =
        2 * opt ^ 2 / (2 : ℝ) ^ kstar * ((1 / 2 : ℝ) ^ (k - (kstar + 1))) := fun k hk ↦ by
    have hk1 : kstar + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
    have hpow1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have hkeq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hkeq, pow_succ, mul_comm]
    have hpow2 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ kstar * (2 : ℝ) ^ (k - (kstar + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hinv : (1 / 2 : ℝ) ^ (k - (kstar + 1)) = ((2 : ℝ) ^ (k - (kstar + 1)))⁻¹ := by
      rw [one_div, inv_pow]
    rw [div_pow, hpow1, hpow2, hinv]
    have hp1 : (2 : ℝ) ^ kstar ≠ 0 := by positivity
    have hp2 : (2 : ℝ) ^ (k - (kstar + 1)) ≠ 0 := by positivity
    field_simp [hp1, hp2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.Ioc kstar t, (1 / 2 : ℝ) ^ (k - (kstar + 1)) ≤ 2 := by
    by_cases hle : kstar ≤ t
    · have hbij : ∑ k ∈ Finset.Ioc kstar t, (1 / 2 : ℝ) ^ (k - (kstar + 1)) =
          ∑ j ∈ Finset.range (t - kstar), (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_bij (fun k _ ↦ k - (kstar + 1)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Ioc] at hk
          rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Ioc] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨j + kstar + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (t - kstar) := by positivity
      have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hden]
      linarith
    · have hemp : Finset.Ioc kstar t = ∅ := Finset.Ioc_eq_empty (by omega)
      simp [hemp]
  have hfac_nn : 0 ≤ 2 * opt ^ 2 / (2 : ℝ) ^ kstar := by positivity
  calc 2 * opt ^ 2 / (2 : ℝ) ^ kstar * ∑ k ∈ Finset.Ioc kstar t, (1 / 2 : ℝ) ^ (k - (kstar + 1))
      ≤ 2 * opt ^ 2 / (2 : ℝ) ^ kstar * 2 :=
        mul_le_mul_of_nonneg_left hgeom hfac_nn
    _ = 4 * opt ^ 2 / (2 : ℝ) ^ kstar := by ring

/-- Helper: existence of the minimal `k* : ℕ` with `opt ≤ 2^k*`. -/
private theorem exists_min_two_pow_ge (opt : ℝ) :
    ∃ kstar : ℕ, opt ≤ (2 : ℝ) ^ kstar ∧ (kstar = 0 ∨ (2 : ℝ) ^ (kstar - 1) < opt) := by
  classical
  have hex : ∃ k : ℕ, opt ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt opt
    exact ⟨k, le_trans hk.le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)⟩
  let kstar := Nat.find hex
  refine ⟨kstar, Nat.find_spec hex, ?_⟩
  by_cases h0 : kstar = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hnot := Nat.find_min hex (show kstar - 1 < kstar by omega)
    exact lt_of_not_ge hnot

/-- **Theorem 3.5 (`Theorem:quadtree`, L523–525, repaired with floor hash and top-level diameter
condition)**:
Let `Q, P ⊂ [0, α]^d` be nonempty finite integer-coordinate point sets of sizes `≤ n` (`n ≥ 2`,
`d ≥ 1`), and let `t ≥ 1` satisfy `α ≤ 2^(t-1)` and `d * α ≤ 2^t * (3 * log n)`.
Under the product shift measure `μ := (quadShiftMeasure d t).prod (quadShiftMeasure d t)`,
let `G` be the good event where Lemma 3.4 holds for both `z` and `z'`. Then:
1. `Pr[G] ≥ 1 - 2 / n`, and
2. For every `q ∈ Q`, the truncated expectation of the worst-case `QuadTree` output satisfies
   `∫ ω in G, quadTreeWorstDist t P hP q ω.1 ω.2 ∂μ ≤ 5 * min(d, 3 log n) * opt_q^P`. -/
theorem theorem_quadtree {d t n : ℕ} {α : ℝ} (hd : 1 ≤ d) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (Q P : Finset (Fin d → ℝ)) (hP : P.Nonempty) (hQ_card : Q.card ≤ n) (hP_card : P.card ≤ n)
    (hQ_box : ∀ q ∈ Q, ∀ j, q j ∈ Set.Icc 0 α) (hP_box : ∀ p ∈ P, ∀ j, p j ∈ Set.Icc 0 α)
    (hQ_int : ∀ q ∈ Q, ∀ j, ∃ m : ℤ, q j = m) (hP_int : ∀ p ∈ P, ∀ j, ∃ m : ℤ, p j = m)
    (hα : α ≤ (2 : ℝ) ^ (t - 1)) (ht_diam : (d : ℝ) * α ≤ (2 : ℝ) ^ t * (3 * Real.log n)) :
    let μ := (quadShiftMeasure d t).prod (quadShiftMeasure d t)
    let G : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      {ω | quadLogNGood t n Q P ω.1 ∧ quadLogNGood t n Q P ω.2 ∧
        (∀ j, ω.1 j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1))) ∧
        (∀ j, ω.2 j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1)))}
    1 - 2 / (n : ℝ) ≤ μ.real G ∧
    ∀ q ∈ Q,
      ∫ ω in G, quadTreeWorstDist t P hP q ω.1 ω.2 ∂μ ≤
        5 * distortionBound d n * optDist P hP q := by
  intro μ G
  have := isProbabilityMeasure_quadShiftMeasure d t
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure (Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1))) :=
    Cslib.Probability.isProbabilityMeasure_uniformInterval (by positivity)
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ico 0 ((2 : ℝ) ^ (t - 1))
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hbox_prob : (quadShiftMeasure d t).real box = 1 := by
    rw [measureReal_def, quadShiftMeasure, Measure.pi_pi, ENNReal.toReal_prod]
    have h1 : ((Cslib.Probability.uniformInterval ((2 : ℝ) ^ (t - 1)))
          (Set.Ico 0 ((2 : ℝ) ^ (t - 1)))).toReal = 1 := by
      rw [← measureReal_def, Cslib.Probability.uniformInterval_real_apply (by positivity),
        Set.inter_self, Real.volume_real_Ico_of_le (by positivity), sub_zero]
      field_simp [show ((2 : ℝ) ^ (t - 1)) ≠ 0 by positivity]
    simp [h1]
  have hbox_compl : (quadShiftMeasure d t).real boxᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hbox_meas, hbox_prob, sub_self]
  let G₁ : Set (Fin d → ℝ) := {z | quadLogNGood t n Q P z} ∩ box
  have hG₁_meas : MeasurableSet G₁ := (measurableSet_quadLogNGood t n Q P).inter hbox_meas
  have hG₁_compl : (quadShiftMeasure d t).real G₁ᶜ ≤ 1 / (n : ℝ) := by
    rw [Set.compl_inter]
    calc (quadShiftMeasure d t).real ({z | quadLogNGood t n Q P z}ᶜ ∪ boxᶜ)
        ≤ (quadShiftMeasure d t).real {z | quadLogNGood t n Q P z}ᶜ +
            (quadShiftMeasure d t).real boxᶜ := measureReal_union_le _ _
      _ = (quadShiftMeasure d t).real {z | quadLogNGood t n Q P z}ᶜ := by rw [hbox_compl, add_zero]
      _ ≤ 1 / (n : ℝ) := by
          rw [probReal_compl_eq_one_sub (measurableSet_quadLogNGood t n Q P)]
          linarith [lemma_logn hn Q P hQ_card hP_card hQ_box hP_box ht_diam]
  have hG_eq : G = G₁ ×ˢ G₁ := by
    ext ⟨z, z'⟩
    simp only [G, G₁, box, Set.mem_prod, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi]
    tauto
  have hG_meas : MeasurableSet G := hG_eq ▸ hG₁_meas.prod hG₁_meas
  have hG_prob : 1 - 2 / (n : ℝ) ≤ μ.real G := by
    have hcompl_sub : Gᶜ ⊆ (G₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ G₁ᶜ) := by
      intro ⟨z, z'⟩ h
      rw [hG_eq] at h
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at h
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and]
      exact h
    have hbad : μ.real Gᶜ ≤ 2 / (n : ℝ) := by
      calc μ.real Gᶜ
          ≤ μ.real ((G₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ G₁ᶜ)) := measureReal_mono hcompl_sub
        _ ≤ μ.real (G₁ᶜ ×ˢ Set.univ) + μ.real (Set.univ ×ˢ G₁ᶜ) := measureReal_union_le _ _
        _ = (quadShiftMeasure d t).real G₁ᶜ + (quadShiftMeasure d t).real G₁ᶜ := by
            simp [μ, measureReal_def, Measure.prod_prod]
        _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hG₁_compl hG₁_compl
        _ = 2 / (n : ℝ) := by ring
    rw [probReal_compl_eq_one_sub hG_meas] at hbad
    linarith
  refine ⟨hG_prob, fun q hq ↦ ?_⟩
  set D := distortionBound d n
  have hD_pos : 0 < D := distortionBound_pos hd hn
  by_cases hqP : q ∈ P
  · have hopt0 : optDist P hP q = 0 := (optDist_eq_zero_iff P hP q).mpr hqP
    rw [hopt0, mul_zero]
    have hzero : ∀ ω ∈ G, quadTreeWorstDist t P hP q ω.1 ω.2 = 0 := by
      intro ⟨z, z'⟩ hω
      dsimp only at hω ⊢
      have hz := hω.2.2.1
      have hz' := hω.2.2.2
      have hsingle0 : ∀ u : Fin d → ℝ, (∀ j, u j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1))) →
          quadTreeMaxLcp t P hP u q = d * t ∧ quadTreeSingleWorstDist t P hP u q = 0 := by
        intro u hu
        have hmax_ge : d * t ≤ quadTreeMaxLcp t P hP u q := by
          have hsup := Finset.le_sup' (f := fun p ↦
            lcpLen (quadHashTransposeString t (quadHashNat u q))
              (quadHashTransposeString t (quadHashNat u p))) hqP
          rw [lcpLen_self] at hsup
          exact hsup
        have hmax_le : quadTreeMaxLcp t P hP u q ≤ d * t :=
          Finset.sup'_le hP _ fun p _ ↦ lcpLen_le _ _
        have hmax_eq : quadTreeMaxLcp t P hP u q = d * t := le_antisymm hmax_le hmax_ge
        refine ⟨hmax_eq, ?_⟩
        classical
        unfold quadTreeSingleWorstDist
        dsimp only
        rw [hmax_eq]
        split_ifs with hne
        · refine le_antisymm ?_ (by
            obtain ⟨p, hp⟩ := hne
            exact (l1Dist_nonneg q p).trans (Finset.le_sup' (f := fun p ↦ l1Dist q p) hp))
          refine Finset.sup'_le hne _ fun p hp ↦ ?_
          have hpP := (Finset.mem_filter.mp hp).1
          have hlcp := (Finset.mem_filter.mp hp).2
          have hcol0 : quadHashFloor 0 u q = quadHashFloor 0 u p := by
            rw [claim_prefix_iff (Nat.zero_le t) hα (hQ_box q hq) (hP_box p hpP) hu ht]
            simpa using hlcp.ge
          have hqp : q = p := by
            ext j
            obtain ⟨mq, hmq⟩ := hQ_int q hq j
            obtain ⟨mp, hmp⟩ := hP_int p hpP j
            have hj := congrFun hcol0 j
            rw [quadHashFloor_apply, quadHashFloor_apply] at hj
            simp only [pow_zero, div_one, hmq, hmp, Int.floor_intCast_add] at hj
            have : mq = mp := by omega
            rw [hmq, hmp, this]
          rw [hqp, l1Dist_self]
        · rfl
      have h1 := hsingle0 z hz
      have h2 := hsingle0 z' hz'
      unfold quadTreeWorstDist
      rw [h1.1, h2.1, ite_eq_left (by omega), h1.2]
    have hint : ∫ ω in G, quadTreeWorstDist t P hP q ω.1 ω.2 ∂μ = ∫ _ω in G, (0 : ℝ) ∂μ :=
      setIntegral_congr_fun hG_meas hzero
    rw [hint, integral_zero]
  · obtain ⟨pstar, hpstar, hpstar_eq⟩ := exists_nearestNeighbor P hP q
    have hne_qp : q ≠ pstar := fun h ↦ hqP (h ▸ hpstar)
    have hopt_ge_one : 1 ≤ optDist P hP q := by
      rw [← hpstar_eq, l1Dist_eq_sum]
      have hex : ∃ j, q j ≠ pstar j := by
        by_contra hall; push Not at hall; exact hne_qp (funext hall)
      obtain ⟨j, hj⟩ := hex
      obtain ⟨mq, hmq⟩ := hQ_int q hq j
      obtain ⟨mp, hmp⟩ := hP_int pstar hpstar j
      have hmne : mq ≠ mp := fun h ↦ hj (by rw [hmq, hmp, h])
      have h1 : (1 : ℝ) ≤ |q j - pstar j| := by
        rw [hmq, hmp]
        have : (1 : ℤ) ≤ |mq - mp| := Int.one_le_abs (sub_ne_zero.mpr hmne)
        exact_mod_cast this
      exact h1.trans (Finset.single_le_sum (f := fun i ↦ |q i - pstar i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j))
    let M (ω : (Fin d → ℝ) × (Fin d → ℝ)) : ℕ :=
      max (quadTreeMaxLcp t P hP ω.1 q) (quadTreeMaxLcp t P hP ω.2 q)
    let E (k : ℕ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      {ω | d * (t - k) ≤ M ω ∧ M ω < d * (t - k + 1)}
    have hM_meas : Measurable M :=
      ((measurable_quadTreeMaxLcp t P hP q).comp measurable_fst).max
        ((measurable_quadTreeMaxLcp t P hP q).comp measurable_snd)
    have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
      (measurableSet_le measurable_const hM_meas).inter (measurableSet_lt hM_meas measurable_const)
    have hbound_on_Ek : ∀ k ≤ t, ∀ ω ∈ G ∩ E k,
        quadTreeWorstDist t P hP q ω.1 ω.2 ≤ (2 : ℝ) ^ k * D := by
      intro k hkt ⟨z, z'⟩ ⟨hωG, hωE⟩
      have hz_box : ∀ j, z j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1)) := hωG.2.2.1
      have hz'_box : ∀ j, z' j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1)) := hωG.2.2.2
      have hM_ge : d * (t - k) ≤ max (quadTreeMaxLcp t P hP z q) (quadTreeMaxLcp t P hP z' q) :=
        hωE.1
      unfold quadTreeWorstDist
      split_ifs with hge
      · have hl_ge : d * (t - k) ≤ quadTreeMaxLcp t P hP z q := by
          rwa [max_eq_left hge] at hM_ge
        classical
        unfold quadTreeSingleWorstDist
        dsimp only
        split_ifs with hne
        · refine Finset.sup'_le hne _ fun p hp ↦ ?_
          have hpP := (Finset.mem_filter.mp hp).1
          have hlcp := (Finset.mem_filter.mp hp).2
          have hcol : quadHashFloor k z q = quadHashFloor k z p := by
            rw [claim_prefix_iff hkt hα (hQ_box q hq) (hP_box p hpP) hz_box ht]
            omega
          have hmin := le_min (lemma_cube hcol) (hωG.1 q hq p hpP k hkt hcol)
          simpa [D, distortionBound_eq_min,
            mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ k)] using hmin
        · positivity
      · have hlt : quadTreeMaxLcp t P hP z q < quadTreeMaxLcp t P hP z' q := not_le.mp hge
        have hl'_ge : d * (t - k) ≤ quadTreeMaxLcp t P hP z' q := by
          rwa [max_eq_right hlt.le] at hM_ge
        classical
        unfold quadTreeSingleWorstDist
        dsimp only
        split_ifs with hne
        · refine Finset.sup'_le hne _ fun p hp ↦ ?_
          have hpP := (Finset.mem_filter.mp hp).1
          have hlcp := (Finset.mem_filter.mp hp).2
          have hcol : quadHashFloor k z' q = quadHashFloor k z' p := by
            rw [claim_prefix_iff hkt hα (hQ_box q hq) (hP_box p hpP) hz'_box ht]
            omega
          have hmin := le_min (lemma_cube hcol) (hωG.2.1 q hq p hpP k hkt hcol)
          simpa [D, distortionBound_eq_min,
            mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ k)] using hmin
        · positivity
    have hcover : ∀ ω ∈ G, ∃ k ∈ Finset.range (t + 1), ω ∈ E k := by
      intro ⟨z, z'⟩ _
      have hM_le : M (z, z') ≤ d * t :=
        max_le (Finset.sup'_le hP _ fun _ _ ↦ lcpLen_le _ _)
          (Finset.sup'_le hP _ fun _ _ ↦ lcpLen_le _ _)
      have hd_pos : 0 < d := by omega
      set b := M (z, z') / d
      have hb_le : b ≤ t := Nat.div_le_of_le_mul hM_le
      refine ⟨t - b, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le t b)), ?_, ?_⟩
      · rw [Nat.sub_sub_self hb_le]
        exact Nat.mul_div_le (M (z, z')) d
      · rw [Nat.sub_sub_self hb_le]
        have hlt := Nat.lt_div_mul_add (a := M (z, z')) hd_pos
        rw [mul_add, mul_one, Nat.mul_comm d b]
        omega
    have hdisj_E : Set.PairwiseDisjoint (↑(Finset.range (t + 1)) : Set ℕ) E := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have ⟨h1a, h1b⟩ := h1
      have ⟨h2a, h2b⟩ := h2
      have hk1 : k₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hk2 : k₂ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t - k₂ + 1 ≤ t - k₁ := by omega
        have : d * (t - k₂ + 1) ≤ d * (t - k₁) := Nat.mul_le_mul_left d hle
        omega
      · have hle : t - k₁ + 1 ≤ t - k₂ := by omega
        have : d * (t - k₁ + 1) ≤ d * (t - k₂) := Nat.mul_le_mul_left d hle
        omega
    have hdom : ∀ ω ∈ G, quadTreeWorstDist t P hP q ω.1 ω.2 ≤
        ∑ k ∈ Finset.range (t + 1), (E k).indicator (fun _ ↦ (2 : ℝ) ^ k * D) ω := by
      intro ω hω
      obtain ⟨k₀, hk₀, hωE⟩ := hcover ω hω
      have hterm_le : quadTreeWorstDist t P hP q ω.1 ω.2 ≤
          (E k₀).indicator (fun _ ↦ (2 : ℝ) ^ k₀ * D) ω := by
        rw [Set.indicator_of_mem hωE]
        exact hbound_on_Ek k₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)) ω ⟨hω, hωE⟩
      refine hterm_le.trans (Finset.single_le_sum
        (f := fun k ↦ (E k).indicator (fun _ ↦ (2 : ℝ) ^ k * D) ω) ?_ hk₀)
      intro k _
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    have hint_lhs : IntegrableOn (fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦
        quadTreeWorstDist t P hP q ω.1 ω.2) G μ := by
      refine Integrable.integrableOn ?_
      exact Integrable.of_mem_Icc 0 (P.sup' hP fun p ↦ l1Dist q p)
        (measurable_quadTreeWorstDist t P hP q).aemeasurable
        (ae_of_all _ fun ω ↦ ⟨quadTreeWorstDist_nonneg t P hP q ω.1 ω.2,
          quadTreeWorstDist_le_max t P hP q ω.1 ω.2⟩)
    have hint_ind : ∀ k : ℕ, IntegrableOn ((E k).indicator fun _ ↦ (2 : ℝ) ^ k * D) G μ :=
      fun k ↦ (integrable_const ((2 : ℝ) ^ k * D)).indicator (hE_meas k) |>.integrableOn
    have hint_step1 : ∫ ω in G, quadTreeWorstDist t P hP q ω.1 ω.2 ∂μ ≤
        ∑ k ∈ Finset.range (t + 1), μ.real (G ∩ E k) * ((2 : ℝ) ^ k * D) := by
      calc ∫ ω in G, quadTreeWorstDist t P hP q ω.1 ω.2 ∂μ
          ≤ ∫ ω in G, ∑ k ∈ Finset.range (t + 1),
              (E k).indicator (fun _ ↦ (2 : ℝ) ^ k * D) ω ∂μ :=
            setIntegral_mono_on hint_lhs
              (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_ind k) hG_meas hdom
        _ = ∑ k ∈ Finset.range (t + 1),
              ∫ ω in G, (E k).indicator (fun _ ↦ (2 : ℝ) ^ k * D) ω ∂μ :=
            MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_ind k
        _ = ∑ k ∈ Finset.range (t + 1), μ.real (G ∩ E k) * ((2 : ℝ) ^ k * D) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [setIntegral_indicator (hE_meas k), setIntegral_const, smul_eq_mul]
    have hEk_prob : ∀ k : ℕ, 1 ≤ k → k ≤ t →
        μ.real (G ∩ E k) ≤ (optDist P hP q / (2 : ℝ) ^ (k - 1)) ^ 2 := by
      intro k hk1 hkt
      let bad (z : Fin d → ℝ) : Prop :=
        quadHashFloor (k - 1) z q ≠ quadHashFloor (k - 1) z pstar
      have hsub : G ∩ E k ⊆ {z | bad z} ×ˢ {z' | bad z'} := by
        intro ⟨z, z'⟩ ⟨hωG, hωE⟩
        have hz_box : ∀ j, z j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1)) := hωG.2.2.1
        have hz'_box : ∀ j, z' j ∈ Set.Ico 0 ((2 : ℝ) ^ (t - 1)) := hωG.2.2.2
        have hlt : max (quadTreeMaxLcp t P hP z q) (quadTreeMaxLcp t P hP z' q) <
            d * (t - k + 1) := hωE.2
        have hsub_eq : t - (k - 1) = t - k + 1 := by omega
        constructor
        · intro heq
          have hlcp := (claim_prefix_iff (show k - 1 ≤ t by omega) hα
            (hQ_box q hq) (hP_box pstar hpstar) hz_box ht).mp heq
          rw [hsub_eq] at hlcp
          have hle_max : lcpLen (quadHashTransposeString t (quadHashNat z q))
              (quadHashTransposeString t (quadHashNat z pstar)) ≤ quadTreeMaxLcp t P hP z q :=
            Finset.le_sup' (f := fun p ↦ lcpLen (quadHashTransposeString t (quadHashNat z q))
              (quadHashTransposeString t (quadHashNat z p))) hpstar
          omega
        · intro heq
          have hlcp := (claim_prefix_iff (show k - 1 ≤ t by omega) hα
            (hQ_box q hq) (hP_box pstar hpstar) hz'_box ht).mp heq
          rw [hsub_eq] at hlcp
          have hle_max : lcpLen (quadHashTransposeString t (quadHashNat z' q))
              (quadHashTransposeString t (quadHashNat z' pstar)) ≤ quadTreeMaxLcp t P hP z' q :=
            Finset.le_sup' (f := fun p ↦ lcpLen (quadHashTransposeString t (quadHashNat z' q))
              (quadHashTransposeString t (quadHashNat z' p))) hpstar
          omega
      have hprod_prob : μ.real ({z | bad z} ×ˢ {z' | bad z'}) =
          ((quadShiftMeasure d t).real {z | bad z}) ^ 2 := by
        simp [μ, measureReal_def, Measure.prod_prod, sq]
      have hsingle_le : (quadShiftMeasure d t).real {z | bad z} ≤
          optDist P hP q / (2 : ℝ) ^ (k - 1) := by
        rw [← hpstar_eq]
        exact claim_cite_ne_le (show k - 1 < t by omega) q pstar
      calc μ.real (G ∩ E k)
          ≤ μ.real ({z | bad z} ×ˢ {z' | bad z'}) := measureReal_mono hsub
        _ = ((quadShiftMeasure d t).real {z | bad z}) ^ 2 := hprod_prob
        _ ≤ (optDist P hP q / (2 : ℝ) ^ (k - 1)) ^ 2 := by
            gcongr
    obtain ⟨kstar, hkstar_ge, hkstar_min⟩ := exists_min_two_pow_ge (optDist P hP q)
    have hsum_prob_le_one :
        ∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k) ≤ 1 := by
      have hdisj_sub : Set.PairwiseDisjoint
          (↑((Finset.range (t + 1)).filter (· ≤ kstar)) : Set ℕ) (fun k ↦ G ∩ E k) := by
        intro k₁ hk₁ k₂ hk₂ hne
        have hk1' := (Finset.mem_filter.mp hk₁).1
        have hk2' := (Finset.mem_filter.mp hk₂).1
        exact (hdisj_E hk1' hk2' hne).mono Set.inter_subset_right Set.inter_subset_right
      have hsum_eq : ∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k) =
          μ.real (⋃ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), G ∩ E k) := by
        rw [measureReal_biUnion_finset hdisj_sub (fun k _ ↦ hG_meas.inter (hE_meas k))]
      rw [hsum_eq]
      exact measureReal_le_one_of_prob _ _
    have hsplit_sum :
        ∑ k ∈ Finset.range (t + 1), μ.real (G ∩ E k) * ((2 : ℝ) ^ k * D) =
        D * (∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k) * (2 : ℝ) ^ k +
          ∑ k ∈ (Finset.range (t + 1)).filter (fun k ↦ ¬ k ≤ kstar),
            μ.real (G ∩ E k) * (2 : ℝ) ^ k) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (t + 1)) (· ≤ kstar),
        mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ by ring)
    have hpart1 :
        ∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k) * (2 : ℝ) ^ k ≤
          (2 : ℝ) ^ kstar := by
      calc ∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k) * (2 : ℝ) ^ k
          ≤ ∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar),
              μ.real (G ∩ E k) * (2 : ℝ) ^ kstar := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hle : k ≤ kstar := (Finset.mem_filter.mp hk).2
            gcongr
            norm_num
        _ = (∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k)) *
              (2 : ℝ) ^ kstar := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 : ℝ) ^ kstar := mul_le_mul_of_nonneg_right hsum_prob_le_one (by positivity)
        _ = (2 : ℝ) ^ kstar := one_mul _
    have hpart2 :
        ∑ k ∈ (Finset.range (t + 1)).filter (fun k ↦ ¬ k ≤ kstar),
          μ.real (G ∩ E k) * (2 : ℝ) ^ k ≤ 4 * (optDist P hP q) ^ 2 / (2 : ℝ) ^ kstar := by
      have hfilt_eq : (Finset.range (t + 1)).filter (fun k ↦ ¬ k ≤ kstar) = Finset.Ioc kstar t := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, not_le]
        omega
      rw [hfilt_eq]
      calc ∑ k ∈ Finset.Ioc kstar t, μ.real (G ∩ E k) * (2 : ℝ) ^ k
          ≤ ∑ k ∈ Finset.Ioc kstar t, (optDist P hP q / (2 : ℝ) ^ (k - 1)) ^ 2 * (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_mem := Finset.mem_Ioc.mp hk
            exact mul_le_mul_of_nonneg_right (hEk_prob k (by omega) hk_mem.2) (by positivity)
        _ ≤ 4 * (optDist P hP q) ^ 2 / (2 : ℝ) ^ kstar :=
            quadtree_tail_sum_le kstar t (optDist P hP q)
    have halg := quadtree_geom_algebra hopt_ge_one hkstar_ge hkstar_min
    calc ∫ ω in G, quadTreeWorstDist t P hP q ω.1 ω.2 ∂μ
        ≤ ∑ k ∈ Finset.range (t + 1), μ.real (G ∩ E k) * ((2 : ℝ) ^ k * D) := hint_step1
      _ = D * (∑ k ∈ (Finset.range (t + 1)).filter (· ≤ kstar), μ.real (G ∩ E k) * (2 : ℝ) ^ k +
            ∑ k ∈ (Finset.range (t + 1)).filter (fun k ↦ ¬ k ≤ kstar),
              μ.real (G ∩ E k) * (2 : ℝ) ^ k) := hsplit_sum
      _ ≤ D * ((2 : ℝ) ^ kstar + 4 * (optDist P hP q) ^ 2 / (2 : ℝ) ^ kstar) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hD_pos.le
      _ ≤ D * (5 * optDist P hP q) := mul_le_mul_of_nonneg_left halg hD_pos.le
      _ = 5 * D * optDist P hP q := by ring

end Papers.arxiv_2505_08957
