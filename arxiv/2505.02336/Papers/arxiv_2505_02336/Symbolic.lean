module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2505_02336.SymbolicWords
import Mathlib.Analysis.Real.OfDigits

/-!
# Geometric `b`-Adic Coding, Cantor Properties, and Dynamical Survivor Sets

Geometric `b`-adic interval coding, base-`b` projection `MovingHole.baseProj`, Cantor-set
properties of `MovingHole.survivorSet`, countable symmetric difference with the dynamical survivor
set `MovingHole.dynSurvivorSet`, and invariance of Hausdorff and packing dimensions for open
dynamical systems with a moving hole (`arXiv:2505.02336`). Re-exports
`Papers.arxiv_2505_02336.SymbolicWords`.

## Main declarations

- `MovingHole.timesModOne`, `MovingHole.wordNatVal`, `MovingHole.basicLeftEnd`,
  `MovingHole.basicInterval`, `MovingHole.dynInterval`, `MovingHole.baseProj`:
  expanding map `T_b`, basic `b`-adic intervals, and symbolic projection.
- `MovingHole.card_filter_inter_basicInterval_le_two`,
  `MovingHole.card_filter_closedBall_inter_basicInterval_le_three`:
  basic-interval intersection multiplicity bounds.
- `MovingHole.survivorSet`, `MovingHole.isClosed_survivorSet`, `MovingHole.isCompact_survivorSet`,
  `MovingHole.survivorSet_eq_image_baseProj`, `MovingHole.survivorSet_nonempty`,
  `MovingHole.interior_survivorSet_eq_empty`, `MovingHole.perfect_survivorSet`:
  geometric survivor set and Cantor-set topology.
- `MovingHole.dynSurvivorSet`, `MovingHole.countable_symmDiff_survivorSet_dynSurvivorSet`,
  `MovingHole.dimH_dynSurvivorSet_eq`, `MovingHole.packingDim_dynSurvivorSet_eq`:
  dynamical survivor set and Hausdorff/packing dimension coincidence.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  Section 1.1.

## Formalization Notes

None.
-/

@[expose] public section
open Filter Function Metric Set
open scoped ENNReal Topology

namespace MovingHole

/-! ### Geometric `b`-adic coding, Cantor properties, and dimension equality -/

section GeometricCoding

/-- The expanding map `T_b(x) = b x mod 1` on `ℝ`. -/
noncomputable def timesModOne (b : ℕ) (x : ℝ) : ℝ := Int.fract ((b : ℝ) * x)

theorem timesModOne_def (b : ℕ) (x : ℝ) : timesModOne b x = Int.fract ((b : ℝ) * x) := rfl

@[simp, grind =]
theorem timesModOne_apply (b : ℕ) (x : ℝ) : timesModOne b x = Int.fract ((b : ℝ) * x) := rfl

/-- `timesModOne b x` is always nonnegative. -/
theorem timesModOne_nonneg (b : ℕ) (x : ℝ) : 0 ≤ timesModOne b x := Int.fract_nonneg _

/-- `timesModOne b x` is strictly less than `1`. -/
theorem timesModOne_lt_one (b : ℕ) (x : ℝ) : timesModOne b x < 1 := Int.fract_lt_one _

/-- `timesModOne b x` lies in `[0, 1)`. -/
theorem timesModOne_mem_Ico (b : ℕ) (x : ℝ) : timesModOne b x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨timesModOne_nonneg b x, timesModOne_lt_one b x⟩

/-- The integer `∑ i, c_i * b^(k - 1 - i)` encoded by a length-`k` digit word. -/
def wordNatVal {b k : ℕ} (c : Fin k → Fin b) : ℕ := ∑ i : Fin k, (c i).1 * b ^ (k - 1 - i.1)

theorem wordNatVal_def {b k : ℕ} (c : Fin k → Fin b) :
    wordNatVal c = ∑ i : Fin k, (c i).1 * b ^ (k - 1 - i.1) := rfl

private lemma wordNatVal_snoc {b k : ℕ} (c : Fin (k + 1) → Fin b) :
    wordNatVal c = wordNatVal (wordSubword c 0 k (by omega)) * b + (c ⟨k, by omega⟩).1 := by
  simp only [wordNatVal_def, Fin.sum_univ_castSucc, wordSubword_apply, Fin.val_castSucc,
    Fin.val_last, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show k + 1 - 1 - i.1 = (k - 1 - i.1) + 1 by omega, pow_succ, mul_assoc]
    exact congrArg (fun idx ↦ (c idx).1 * (b ^ (k - 1 - i.1) * b)) (Fin.ext (by simp))
  · rw [show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
    exact congrArg (fun idx ↦ (c idx).1) (Fin.ext (by simp))

/-- The base-`b` integer value of a length-`k` digit word is strictly less than `b ^ k`. -/
theorem wordNatVal_lt_pow {b k : ℕ} (c : Fin k → Fin b) : wordNatVal c < b ^ k := by
  induction k with
  | zero => simp [wordNatVal_def]
  | succ k ih =>
    rw [wordNatVal_snoc]
    have h1 := ih (wordSubword c 0 k (by omega)); have h2 : (c ⟨k, by omega⟩).1 < b := (c _).2
    calc _ < wordNatVal (wordSubword c 0 k (by omega)) * b + b := Nat.add_lt_add_left h2 _
      _ = (wordNatVal (wordSubword c 0 k (by omega)) + 1) * b := by ring
      _ ≤ b ^ k * b := Nat.mul_le_mul_right b h1
      _ = b ^ (k + 1) := by rw [pow_succ]

/-- For `0 < b`, `wordNatVal` is injective on length-`k` base-`b` digit words. -/
theorem wordNatVal_injective {b k : ℕ} (hb : 0 < b) :
    Function.Injective (wordNatVal (b := b) (k := k)) := by
  induction k with
  | zero => intro _ _ _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro c₁ c₂ h; rw [wordNatVal_snoc, wordNatVal_snoc] at h
    have h1 : (c₁ ⟨k, by omega⟩).1 < b := (c₁ _).2; have h2 : (c₂ ⟨k, by omega⟩).1 < b := (c₂ _).2
    have hmod := congrArg (· % b) h; have hdiv := congrArg (· / b) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    rw [add_comm _ (c₁ _).1, add_comm _ (c₂ _).1, Nat.add_mul_div_right _ _ hb,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hdiv
    simp only [Nat.zero_add] at hdiv
    have hpre := ih hdiv; funext i; by_cases hi : i.1 < k
    · simpa [wordSubword_apply] using congr_fun hpre ⟨i.1, hi⟩
    · rw [show i = ⟨k, by omega⟩ from Fin.ext (by simp; omega)]; exact Fin.ext hmod

/-- The left endpoint `∑ i, c_i / b^(i+1)` of the basic `b`-adic interval for `c`. -/
noncomputable def basicLeftEnd (b : ℕ) {k : ℕ} (c : Fin k → Fin b) : ℝ :=
  ∑ i : Fin k, ((c i).1 : ℝ) / (b : ℝ) ^ (i.1 + 1)

theorem basicLeftEnd_def (b : ℕ) {k : ℕ} (c : Fin k → Fin b) :
    basicLeftEnd b c = ∑ i : Fin k, ((c i).1 : ℝ) / (b : ℝ) ^ (i.1 + 1) := rfl

@[simp, grind =]
theorem basicLeftEnd_apply (b : ℕ) {k : ℕ} (c : Fin k → Fin b) :
    basicLeftEnd b c = ∑ i : Fin k, ((c i).1 : ℝ) / (b : ℝ) ^ (i.1 + 1) := rfl

/-- For `0 < b`, `basicLeftEnd b c = wordNatVal c / b ^ k`. -/
theorem basicLeftEnd_eq_wordNatVal_div {b k : ℕ} (hb : 0 < b) (c : Fin k → Fin b) :
    basicLeftEnd b c = (wordNatVal c : ℝ) / (b : ℝ) ^ k := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [basicLeftEnd_def, wordNatVal_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast
  have hpow : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1 - i.1) * (b : ℝ) ^ (i.1 + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_comm ((c i).1 : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hb0)]

/-- Every basic interval left endpoint is nonnegative. -/
theorem basicLeftEnd_nonneg (b : ℕ) {k : ℕ} (c : Fin k → Fin b) : 0 ≤ basicLeftEnd b c :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For `0 < b`, the right endpoint `basicLeftEnd b c + (b ^ k)⁻¹` is at most `1`. -/
theorem basicLeftEnd_add_inv_pow_le_one {b k : ℕ} (hb : 0 < b) (c : Fin k → Fin b) :
    basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
  rw [basicLeftEnd_eq_wordNatVal_div hb, inv_eq_one_div, ← add_div, div_le_one (by positivity)]
  exact_mod_cast wordNatVal_lt_pow c

private lemma basicLeftEnd_wordAppend {b k n : ℕ} (c : Fin k → Fin b) (d : Fin n → Fin b) :
    basicLeftEnd b (wordAppend c d) = basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹ * basicLeftEnd b d := by
  simp only [basicLeftEnd_def, Fin.sum_univ_add, wordAppend_apply_castAdd,
    wordAppend_apply_natAdd, Fin.val_castAdd, Fin.val_natAdd, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show k + j.1 + 1 = k + (j.1 + 1) by omega, pow_add, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

private lemma basicLeftEnd_fin_one {b : ℕ} (d : Fin 1 → Fin b) :
    basicLeftEnd b d = ((d 0).1 : ℝ) / (b : ℝ) := by simp

private lemma basicLeftEnd_wordAppend_one {b k : ℕ} (c : Fin k → Fin b) (d : Fin 1 → Fin b) :
    basicLeftEnd b (wordAppend c d) = basicLeftEnd b c + ((d 0).1 : ℝ) / (b : ℝ) ^ (k + 1) := by
  rw [basicLeftEnd_wordAppend, basicLeftEnd_fin_one, pow_succ]; ring

/-- The closed `b`-adic basic interval `I(c) = [basicLeftEnd b c, basicLeftEnd b c + b^{-k}]`. -/
noncomputable def basicInterval (b : ℕ) {k : ℕ} (c : Fin k → Fin b) : Set ℝ :=
  Set.Icc (basicLeftEnd b c) (basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹)

theorem basicInterval_def (b : ℕ) {k : ℕ} (c : Fin k → Fin b) :
    basicInterval b c = Set.Icc (basicLeftEnd b c) (basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹) := rfl

@[simp, grind =]
theorem mem_basicInterval_iff (b : ℕ) {k : ℕ} (c : Fin k → Fin b) (x : ℝ) :
    x ∈ basicInterval b c ↔
      basicLeftEnd b c ≤ x ∧ x ≤ basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹ := Iff.rfl

/-- The topological interior of `basicInterval b c` is the corresponding open interval. -/
theorem interior_basicInterval (b : ℕ) {k : ℕ} (c : Fin k → Fin b) :
    interior (basicInterval b c) =
      Set.Ioo (basicLeftEnd b c) (basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹) := by
  rw [basicInterval_def, interior_Icc]

/-- For `0 < b`, every basic interval lies inside `[0, 1]`. -/
theorem basicInterval_subset_Icc {b k : ℕ} (hb : 0 < b) (c : Fin k → Fin b) :
    basicInterval b c ⊆ Set.Icc (0 : ℝ) 1 := fun _ ⟨hx0, hx1⟩ ↦
  ⟨(basicLeftEnd_nonneg b c).trans hx0, hx1.trans (basicLeftEnd_add_inv_pow_le_one hb c)⟩

/-- Extending a digit word refines its basic interval: `I(c ++ d) ⊆ I(c)`. -/
theorem basicInterval_wordAppend_subset {b k n : ℕ} (hb : 0 < b)
    (c : Fin k → Fin b) (d : Fin n → Fin b) :
    basicInterval b (wordAppend c d) ⊆ basicInterval b c := by
  rintro x ⟨hx0, hx1⟩; rw [basicLeftEnd_wordAppend] at hx0 hx1; rw [pow_add, mul_inv] at hx1
  have h0 : 0 ≤ ((b : ℝ) ^ k)⁻¹ * basicLeftEnd b d :=
    mul_nonneg (by positivity) (basicLeftEnd_nonneg b d)
  have hmul : ((b : ℝ) ^ k)⁻¹ * (basicLeftEnd b d + ((b : ℝ) ^ n)⁻¹) ≤ ((b : ℝ) ^ k)⁻¹ := by
    nlinarith [basicLeftEnd_add_inv_pow_le_one hb d, show (0 : ℝ) ≤ ((b : ℝ) ^ k)⁻¹ by positivity]
  exact ⟨by linarith, by linarith⟩

/-- For `0 < b`, the interior of `basicInterval b c₁` is disjoint from `basicInterval b c₂`
whenever `c₁ ≠ c₂`. -/
theorem disjoint_interior_basicInterval_of_ne {b k : ℕ} (hb : 0 < b)
    {c₁ c₂ : Fin k → Fin b} (hne : c₁ ≠ c₂) :
    Disjoint (interior (basicInterval b c₁)) (basicInterval b c₂) := by
  rw [interior_basicInterval, Set.disjoint_iff]; rintro x ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hnv : wordNatVal c₁ ≠ wordNatVal c₂ := fun h ↦ hne (wordNatVal_injective hb h)
  have hpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  rw [basicLeftEnd_eq_wordNatVal_div hb] at hx1 hx2 hy1 hy2
  rw [inv_eq_one_div, ← add_div] at hx2 hy2
  rcases lt_or_gt_of_ne hnv with hlt | hgt
  · have := div_le_div_of_nonneg_right (by exact_mod_cast hlt :
      ((wordNatVal c₁ : ℝ) + 1 ≤ wordNatVal c₂)) hpos.le; linarith
  · have := div_le_div_of_nonneg_right (by exact_mod_cast hgt :
      ((wordNatVal c₂ : ℝ) + 1 ≤ wordNatVal c₁)) hpos.le; linarith

/-- The half-open `b`-adic interval `[basicLeftEnd b c, basicLeftEnd b c + b^{-k})`. -/
noncomputable def dynInterval (b : ℕ) {k : ℕ} (c : Fin k → Fin b) : Set ℝ :=
  Set.Ico (basicLeftEnd b c) (basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹)

theorem dynInterval_def (b : ℕ) {k : ℕ} (c : Fin k → Fin b) :
    dynInterval b c = Set.Ico (basicLeftEnd b c) (basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹) := rfl

@[simp, grind =]
theorem mem_dynInterval_iff (b : ℕ) {k : ℕ} (c : Fin k → Fin b) (x : ℝ) :
    x ∈ dynInterval b c ↔
      basicLeftEnd b c ≤ x ∧ x < basicLeftEnd b c + ((b : ℝ) ^ k)⁻¹ := Iff.rfl

private lemma card_filter_inter_basicInterval_le_of_gap {b k : ℕ} (hb : 0 < b) (S : Set ℝ)
    [DecidablePred fun c : Fin k → Fin b ↦ (S ∩ basicInterval b c).Nonempty] (N : ℕ)
    (hgap : ∀ c₁ c₂ : Fin k → Fin b,
      (S ∩ basicInterval b c₁).Nonempty → (S ∩ basicInterval b c₂).Nonempty →
        wordNatVal c₂ < wordNatVal c₁ + N) :
    (Finset.univ.filter fun c : Fin k → Fin b ↦ (S ∩ basicInterval b c).Nonempty).card ≤ N := by
  let T := Finset.univ.filter fun c : Fin k → Fin b ↦ (S ∩ basicInterval b c).Nonempty
  change T.card ≤ N
  by_cases hT : T.Nonempty
  · let M := T.image wordNatVal; have hM : M.Nonempty := hT.image wordNatVal
    obtain ⟨c₀, hc₀, hm₀⟩ := Finset.mem_image.mp (Finset.min'_mem M hM)
    obtain ⟨c₁, hc₁, hm₁⟩ := Finset.mem_image.mp (Finset.max'_mem M hM)
    rw [Finset.mem_filter] at hc₀ hc₁
    have hlt : M.max' hM < M.min' hM + N := by simpa [hm₀, hm₁] using hgap c₀ c₁ hc₀.2 hc₁.2
    calc T.card = M.card := (Finset.card_image_of_injective T (wordNatVal_injective hb)).symm
      _ ≤ (Finset.Icc (M.min' hM) (M.max' hM)).card := Finset.card_le_card fun m hm ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le M m hm, Finset.le_max' M m hm⟩
      _ = M.max' hM + 1 - M.min' hM := Nat.card_Icc _ _
      _ ≤ N := by omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hT; simp [hT]

/-- Any set `S ⊆ ℝ` with diameter `< b^{-k}` intersects at most two level-`k` basic intervals. -/
theorem card_filter_inter_basicInterval_le_two {b k : ℕ} (hb : 0 < b) (S : Set ℝ)
    [DecidablePred fun c : Fin k → Fin b ↦ (S ∩ basicInterval b c).Nonempty]
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y < ((b : ℝ) ^ k)⁻¹) :
    (Finset.univ.filter fun c : Fin k → Fin b ↦ (S ∩ basicInterval b c).Nonempty).card ≤ 2 := by
  refine card_filter_inter_basicInterval_le_of_gap hb S 2 fun c₁ c₂ ⟨x, hxS, hxI⟩ ⟨y, hyS, hyI⟩ ↦ ?_
  by_contra! hge; have hpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  rw [mem_basicInterval_iff, basicLeftEnd_eq_wordNatVal_div hb] at hxI hyI
  rw [inv_eq_one_div, ← add_div] at hxI
  have hy' : ((wordNatVal c₁ : ℝ) + 2) / (b : ℝ) ^ k ≤ y :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hge) hpos.le).trans hyI.1
  have hdiff : ((b : ℝ) ^ k)⁻¹ =
      ((wordNatVal c₁ : ℝ) + 2) / (b : ℝ) ^ k - ((wordNatVal c₁ : ℝ) + 1) / (b : ℝ) ^ k := by
    field_simp; ring
  have hdist := hS x hxS y hyS; rw [Real.dist_eq, abs_sub_comm] at hdist
  linarith [le_abs_self (y - x), hxI.2]

/-- Any closed ball of radius `r < b^{-k}` intersects at most three level-`k` basic intervals. -/
theorem card_filter_closedBall_inter_basicInterval_le_three {b k : ℕ} (hb : 0 < b)
    (x : ℝ) {r : ℝ}
    [DecidablePred fun c : Fin k → Fin b ↦ (Metric.closedBall x r ∩ basicInterval b c).Nonempty]
    (hr : r < ((b : ℝ) ^ k)⁻¹) :
    (Finset.univ.filter fun c : Fin k → Fin b ↦
      (Metric.closedBall x r ∩ basicInterval b c).Nonempty).card ≤ 3 := by
  refine card_filter_inter_basicInterval_le_of_gap hb (Metric.closedBall x r) 3
    fun c₁ c₂ ⟨y₁, hy₁B, hy₁I⟩ ⟨y₂, hy₂B, hy₂I⟩ ↦ ?_
  by_contra! hge; have hpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  rw [mem_basicInterval_iff, basicLeftEnd_eq_wordNatVal_div hb,
    inv_eq_one_div, ← add_div] at hy₁I hy₂I
  have hy₂' : ((wordNatVal c₁ : ℝ) + 3) / (b : ℝ) ^ k ≤ y₂ :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hge) hpos.le).trans hy₂I.1
  have hdiff : 2 * ((b : ℝ) ^ k)⁻¹ =
      ((wordNatVal c₁ : ℝ) + 3) / (b : ℝ) ^ k - ((wordNatVal c₁ : ℝ) + 1) / (b : ℝ) ^ k := by
    field_simp; ring
  have hd1 := Metric.mem_closedBall.mp hy₁B; have hd2 := Metric.mem_closedBall.mp hy₂B
  rw [Real.dist_eq] at hd1 hd2; linarith [(abs_le.mp hd1).1, (abs_le.mp hd2).2, hy₁I.2]

/-- The base-`b` projection map `π_b(x) = ∑_{i=0}^∞ x_i / b^{i+1}`. -/
noncomputable def baseProj (b : ℕ) (x : ℕ → Fin b) : ℝ :=
  ∑' i : ℕ, ((x i).1 : ℝ) / (b : ℝ) ^ (i + 1)

theorem baseProj_def (b : ℕ) (x : ℕ → Fin b) :
    baseProj b x = ∑' i : ℕ, ((x i).1 : ℝ) / (b : ℝ) ^ (i + 1) := rfl

@[simp, grind =] theorem baseProj_apply (b : ℕ) (x : ℕ → Fin b) :
    baseProj b x = ∑' i : ℕ, ((x i).1 : ℝ) / (b : ℝ) ^ (i + 1) := rfl

private lemma baseProj_eq_ofDigits (b : ℕ) (x : ℕ → Fin b) : baseProj b x = Real.ofDigits x := by
  simp only [baseProj, Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv]

/-- The base-`b` projection `baseProj b` is continuous on the product space `ℕ → Fin b`. -/
theorem continuous_baseProj (b : ℕ) : Continuous (baseProj b) := by
  simpa only [funext (baseProj_eq_ofDigits b)] using Real.continuous_ofDigits

/-- Every base-`b` expansion lies in `[0, 1]`. -/
theorem baseProj_mem_Icc (b : ℕ) (x : ℕ → Fin b) : baseProj b x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [baseProj_eq_ofDigits]; exact ⟨Real.ofDigits_nonneg x, Real.ofDigits_le_one x⟩

/-- Prefix-tail decomposition of `baseProj b x` at level `k`. -/
theorem baseProj_eq_add_shift (b : ℕ) (x : ℕ → Fin b) (k : ℕ) :
    baseProj b x =
      basicLeftEnd b (prefixWord k x) + ((b : ℝ) ^ k)⁻¹ * baseProj b (shift^[k] x) := by
  rw [baseProj_eq_ofDigits, Real.ofDigits_eq_sum_add_ofDigits x k, basicLeftEnd_def]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.ofDigitsTerm, div_eq_mul_inv]
  · congr 1; rw [baseProj_eq_ofDigits]; congr 1; ext i; simp [Nat.add_comm]

/-- `baseProj b x` lies in the level-`k` basic interval determined by `prefixWord k x`. -/
theorem baseProj_mem_basicInterval (b : ℕ) (x : ℕ → Fin b) (k : ℕ) :
    baseProj b x ∈ basicInterval b (prefixWord k x) := by
  rw [mem_basicInterval_iff, baseProj_eq_add_shift b x k]
  have hx := baseProj_mem_Icc b (shift^[k] x)
  exact ⟨by linarith [mul_nonneg (show (0 : ℝ) ≤ ((b : ℝ) ^ k)⁻¹ by positivity) hx.1],
    by linarith [mul_le_of_le_one_right (show (0 : ℝ) ≤ ((b : ℝ) ^ k)⁻¹ by positivity) hx.2]⟩

/-- Two sequences sharing a length-`k` prefix project within distance `(b ^ k)⁻¹`. -/
theorem abs_baseProj_sub_le {b k : ℕ} {x y : ℕ → Fin b}
    (hxy : prefixWord k x = prefixWord k y) :
    |baseProj b x - baseProj b y| ≤ ((b : ℝ) ^ k)⁻¹ := by
  rw [baseProj_eq_ofDigits, baseProj_eq_ofDigits]
  exact Real.abs_ofDigits_sub_ofDigits_le fun i hi ↦ congr_fun hxy ⟨i, hi⟩

/-- For `2 ≤ b`, `baseProj b` maps the cylinder of prefix `c` onto `basicInterval b c`. -/
theorem image_baseProj_cylinder_eq_basicInterval {b : ℕ} (hb : 2 ≤ b) {k : ℕ}
    (c : Fin k → Fin b) :
    baseProj b '' {x | prefixWord k x = c} = basicInterval b c := by
  ext y; refine ⟨by rintro ⟨x, rfl, rfl⟩; exact baseProj_mem_basicInterval b x k, fun hy ↦ ?_⟩
  have hpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  let t : ℝ := (b : ℝ) ^ k * (y - basicLeftEnd b c)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [mem_basicInterval_iff] at hy
    refine ⟨mul_nonneg hpos.le (sub_nonneg.mpr hy.1), (mul_le_mul_of_nonneg_left (by linarith)
      hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')⟩
  obtain ⟨z, _, hz⟩ := Real.ofDigits_SurjOn (by omega : 1 < b) ht
  let x : ℕ → Fin b := fun i ↦ if hi : i < k then c ⟨i, hi⟩ else z (i - k)
  refine ⟨x, funext fun i ↦ by simp [x, i.2], ?_⟩
  have hpref : prefixWord k x = c := funext fun i ↦ by simp [x, i.2]
  have hsh : shift^[k] x = z := funext fun i ↦ by simp [x, show ¬ (k + i < k) by omega]
  rw [baseProj_eq_add_shift b x k, hpref, hsh, baseProj_eq_ofDigits, hz]
  dsimp only [t]; field_simp [hpos.ne']; ring

/-- The geometric survivor set `K^ω = ⋂ k, ⋃ c ∈ Σ_k^ω, I(c)`. -/
noncomputable def survivorSet (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) : Set ℝ :=
  ⋂ k : ℕ, ⋃ c ∈ survivorWords ω k, basicInterval b c

theorem survivorSet_def (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) :
    survivorSet b ω = ⋂ k : ℕ, ⋃ c ∈ survivorWords ω k, basicInterval b c := rfl

@[simp, grind =]
theorem mem_survivorSet_iff (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (y : ℝ) :
    y ∈ survivorSet b ω ↔ ∀ k : ℕ, ∃ c ∈ survivorWords ω k, y ∈ basicInterval b c := by
  simp only [survivorSet_def, Set.mem_iInter, Set.mem_iUnion, exists_prop]

/-- `survivorSet b ω` is closed in `ℝ`. -/
theorem isClosed_survivorSet (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) :
    IsClosed (survivorSet b ω) :=
  isClosed_iInter fun k ↦ (survivorWords ω k).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc

/-- `survivorSet b ω` is compact in `ℝ`. -/
theorem isCompact_survivorSet (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) :
    IsCompact (survivorSet b ω) :=
  ((survivorWords ω 0).finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_survivorSet b ω) (Set.iInter_subset _ 0)

/-- For `0 < b`, `survivorSet b ω ⊆ [0, 1]`. -/
theorem survivorSet_subset_Icc {b m : ℕ} (hb : 0 < b) (ω : ℕ → Fin m → Fin b) :
    survivorSet b ω ⊆ Set.Icc (0 : ℝ) 1 :=
  (Set.iInter_subset _ 0).trans (Set.iUnion₂_subset fun c _ ↦ basicInterval_subset_Icc hb c)

/-- For `2 ≤ b` and `1 ≤ m`, `survivorSet b ω = baseProj b '' symbolicSurvivor ω`. -/
theorem survivorSet_eq_image_baseProj {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    survivorSet b ω = baseProj b '' symbolicSurvivor ω := by
  apply Set.Subset.antisymm
  · have hclosed_sym : IsClosed (symbolicSurvivor ω) := by
      rw [show symbolicSurvivor ω = ⋂ n : ℕ, {x : ℕ → Fin b | subword x n m ≠ ω n} by ext; simp]
      exact isClosed_iInter fun n ↦
        (isClosed_discrete {ω n}ᶜ).preimage (continuous_pi fun j ↦ continuous_apply (n + j.1))
    intro y hy
    rw [← (hclosed_sym.isCompact.image (continuous_baseProj b)).isClosed.closure_eq,
      Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b) : (1 : ℝ) < b))
    obtain ⟨c, hc, hyc⟩ := (mem_survivorSet_iff b ω y).mp hy k
    obtain ⟨x, hx, rfl⟩ := exists_mem_symbolicSurvivor_prefixWord hb hm hc
    have hxI := baseProj_mem_basicInterval b x k
    rw [mem_basicInterval_iff] at hyc hxI
    have hlen : ((b : ℝ) ^ k)⁻¹ < ε := by simpa [inv_pow] using hk
    exact ⟨baseProj b x, ⟨x, hx, rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  · exact fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_survivorSet_iff b ω _).mpr fun k ↦
      ⟨prefixWord k x, prefixWord_mem_survivorWords hx k, baseProj_mem_basicInterval b x k⟩

/-- For `2 ≤ b` and `1 ≤ m`, `survivorSet b ω` is nonempty. -/
theorem survivorSet_nonempty {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    (survivorSet b ω).Nonempty := by
  rw [survivorSet_eq_image_baseProj hb hm]; exact (symbolicSurvivor_nonempty hb hm ω).image _

/-- For `2 ≤ b` and `1 ≤ m`, `survivorSet b ω` has empty interior. -/
theorem interior_survivorSet_eq_empty {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    interior (survivorSet b ω) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b) : (1 : ℝ) < b))
  obtain ⟨c, _, hyc⟩ := (mem_survivorSet_iff b ω y).mp (hball (Metric.mem_ball_self hr)) k
  let c' : Fin (k + m) → Fin b := wordAppend c (ω k)
  let z : ℝ := basicLeftEnd b c' + 2⁻¹ * ((b : ℝ) ^ (k + m))⁻¹
  have hz_int : z ∈ interior (basicInterval b c') := by
    rw [interior_basicInterval]; have hpow : (0 : ℝ) < ((b : ℝ) ^ (k + m))⁻¹ := by positivity
    exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hz_ball : z ∈ Metric.ball y r := by
    have hz_c := basicInterval_wordAppend_subset (by omega) c (ω k) (interior_subset hz_int)
    rw [mem_basicInterval_iff] at hyc hz_c
    have hlen : ((b : ℝ) ^ k)⁻¹ < r := by simpa [inv_pow] using hk
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨x, hx, hxz⟩ := (survivorSet_eq_image_baseProj hb hm ω).symm ▸ hball hz_ball
  have hx_pre : prefixWord (k + m) x = c' := by
    by_contra hne
    exact (Set.disjoint_iff.mp (disjoint_interior_basicInterval_of_ne (by omega) (Ne.symm hne)))
      ⟨hxz ▸ hz_int, baseProj_mem_basicInterval b x (k + m)⟩
  exact hx k (funext fun j ↦ by
    rw [← wordSubword_prefixWord x k m le_rfl, hx_pre, wordSubword_apply]
    dsimp only [c']; rw [wordAppend_apply_ge c (ω k) (by omega) (by omega)]; congr 1; ext; simp)

/-- For `3 ≤ b` and `1 ≤ m`, `survivorSet b ω` is a perfect set (closed with no isolated points). -/
theorem perfect_survivorSet {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    Perfect (survivorSet b ω) := by
  refine ⟨isClosed_survivorSet b ω, preperfect_iff_nhds.mpr fun y hy U hU ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b) : (1 : ℝ) < b))
  rw [survivorSet_eq_image_baseProj (by omega) hm] at hy; obtain ⟨x, hx, rfl⟩ := hy
  let c : Fin k → Fin b := prefixWord k x
  have hcard1 : 2 ≤ (survivorWordsExt ω c 1).card := (by omega : 2 ≤ b - 1).trans
    (le_card_survivorWordsExt_one hm (prefixWord_mem_survivorWords hx k))
  obtain ⟨d₁, hd₁, hd₁_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (survivorWordsExt ω c 1).card)
    (fun _ ↦ x k)
  let c₁ : Fin (k + 1) → Fin b := wordAppend c d₁
  have hcard2 : 2 ≤ (survivorWordsExt ω c₁ 1).card := (by omega : 2 ≤ b - 1).trans
    (le_card_survivorWordsExt_one hm ((mem_survivorWordsExt_iff ω c d₁).mp hd₁))
  have hd₁_val : d₁ 0 ≠ x k := fun h ↦ hd₁_ne (funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact h)
  have hpref1 : basicLeftEnd b (prefixWord (k + 1) x) =
      basicLeftEnd b c + ((x k).1 : ℝ) / (b : ℝ) ^ (k + 1) := by simp [Fin.sum_univ_castSucc, c]
  have step : ∀ d₂ : Fin 1 → Fin b, d₂ ∈ survivorWordsExt ω c₁ 1 →
      ∃ x' ∈ symbolicSurvivor ω, baseProj b x' ∈ Metric.ball (baseProj b x) r ∧
        basicLeftEnd b c + ((d₁ 0).1 : ℝ) / (b : ℝ) ^ (k + 1) +
          ((d₂ 0).1 : ℝ) / (b : ℝ) ^ (k + 2) ≤ baseProj b x' ∧
        baseProj b x' ≤ basicLeftEnd b c + ((d₁ 0).1 : ℝ) / (b : ℝ) ^ (k + 1) +
          ((d₂ 0).1 : ℝ) / (b : ℝ) ^ (k + 2) + ((b : ℝ) ^ (k + 2))⁻¹ := by
    intro d₂ hd₂
    obtain ⟨x', hx', hx'pre⟩ := exists_mem_symbolicSurvivor_prefixWord (by omega) hm
      ((mem_survivorWordsExt_iff ω c₁ d₂).mp hd₂)
    have hx'k : prefixWord k x' = c := funext fun i ↦ by
      have h1 := congr_fun hx'pre ⟨i.1, by omega⟩
      rw [prefixWord_apply] at h1 ⊢
      rw [h1, wordAppend_apply_lt c₁ d₂ (by omega)]
      dsimp only [c₁]; exact wordAppend_apply_lt c d₁ i.2
    have hI := baseProj_mem_basicInterval b x' (k + 2)
    rw [hx'pre, mem_basicInterval_iff, basicLeftEnd_wordAppend_one,
      basicLeftEnd_wordAppend_one] at hI
    exact ⟨x', hx', (abs_baseProj_sub_le hx'k).trans_lt (by simpa [inv_pow, Metric.mem_ball,
      Real.dist_eq] using hk), hI.1, hI.2⟩
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hxI := (mem_basicInterval_iff b _ _).mp (baseProj_mem_basicInterval b x (k + 1))
  rw [hpref1] at hxI
  by_cases hlt : d₁ 0 < x k
  · obtain ⟨d₂, hd₂, hd₂_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (survivorWordsExt ω c₁ 1).card)
      (fun _ ↦ (⟨b - 1, by omega⟩ : Fin b))
    obtain ⟨x', hx', hx'mem, _, hup⟩ := step d₂ hd₂
    have hd2_lt : (d₂ 0).1 < b - 1 := by
      have hne : (d₂ 0).1 ≠ b - 1 := fun h ↦ hd₂_ne (funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0; exact Fin.ext h)
      have := (d₂ 0).2; omega
    have hd2_le : ((d₂ 0).1 : ℝ) + 1 ≤ (b : ℝ) - 1 := by
      have : ((d₂ 0).1 : ℝ) + 1 ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hd2_lt
      rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at this
    have hdiff : ((d₁ 0).1 : ℝ) / (b : ℝ) ^ (k + 1) + ((d₂ 0).1 : ℝ) / (b : ℝ) ^ (k + 2) +
        ((b : ℝ) ^ (k + 2))⁻¹ < ((x k).1 : ℝ) / (b : ℝ) ^ (k + 1) := by
      rw [inv_eq_one_div, add_assoc, ← add_div]
      have hlt1 : (((d₂ 0).1 : ℝ) + 1) / (b : ℝ) ^ (k + 2) < (b : ℝ) / (b : ℝ) ^ (k + 2) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have h2 : (b : ℝ) / (b : ℝ) ^ (k + 2) = 1 / (b : ℝ) ^ (k + 1) := by
        rw [pow_succ _ (k + 1)]; field_simp
      have h3 : (((d₁ 0).1 : ℝ) + 1) / (b : ℝ) ^ (k + 1) ≤ ((x k).1 : ℝ) / (b : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp hlt) (by positivity)
      rw [add_div] at h3; linarith
    exact ⟨baseProj b x', ⟨hball hx'mem, (survivorSet_eq_image_baseProj (by omega) hm ω).symm ▸
      ⟨x', hx', rfl⟩⟩, (by linarith [hxI.1] : baseProj b x' < baseProj b x).ne⟩
  · have hgt : x k < d₁ 0 := lt_of_le_of_ne (not_lt.mp hlt) hd₁_val.symm
    obtain ⟨d₂, hd₂, hd₂_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (survivorWordsExt ω c₁ 1).card)
      (fun _ ↦ (⟨0, by omega⟩ : Fin b))
    obtain ⟨x', hx', hx'mem, hlow, _⟩ := step d₂ hd₂
    have hd2_pos : (0 : ℝ) < ((d₂ 0).1 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hd₂_ne (funext fun i ↦
        (Subsingleton.elim i 0).symm ▸ Fin.ext h)
    have h1 : ((x k).1 : ℝ) / (b : ℝ) ^ (k + 1) + ((b : ℝ) ^ (k + 1))⁻¹ ≤
        ((d₁ 0).1 : ℝ) / (b : ℝ) ^ (k + 1) := by
      rw [inv_eq_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp hgt) (by positivity)
    have h2 : (0 : ℝ) < ((d₂ 0).1 : ℝ) / (b : ℝ) ^ (k + 2) := div_pos hd2_pos (by positivity)
    exact ⟨baseProj b x', ⟨hball hx'mem, (survivorSet_eq_image_baseProj (by omega) hm ω).symm ▸
      ⟨x', hx', rfl⟩⟩, (by linarith [hxI.2] : baseProj b x < baseProj b x').ne'⟩

/-- The dynamical survivor set `\widetilde{K}^ω = {x ∈ [0, 1) | ∀ n, T_b^n(x) ∉ int(I(ω^n))}`. -/
noncomputable def dynSurvivorSet (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ n : ℕ, (timesModOne b)^[n] x ∉ interior (basicInterval b (ω n))}

theorem dynSurvivorSet_def (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) :
    dynSurvivorSet b ω = {x ∈ Set.Ico (0 : ℝ) 1 |
      ∀ n : ℕ, (timesModOne b)^[n] x ∉ interior (basicInterval b (ω n))} := rfl

@[simp, grind =]
theorem mem_dynSurvivorSet_iff (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (x : ℝ) :
    x ∈ dynSurvivorSet b ω ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, (timesModOne b)^[n] x ∉ interior (basicInterval b (ω n)) :=
  Iff.rfl

private lemma baseProj_shift_mem_Ioo_of_not_rat {b : ℕ} (hb : 2 ≤ b) (y : ℕ → Fin b)
    (hnot : ∀ (n : ℕ) (z : ℤ), baseProj b y ≠ (z : ℝ) / (b : ℝ) ^ n) (k : ℕ) :
    baseProj b (shift^[k] y) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hy_icc := baseProj_mem_Icc b (shift^[k] y); have heq := baseProj_eq_add_shift b y k
  refine ⟨lt_of_le_of_ne hy_icc.1 fun h0 ↦ ?_, lt_of_le_of_ne hy_icc.2 fun h1 ↦ ?_⟩
  · rw [← h0, mul_zero, add_zero, basicLeftEnd_eq_wordNatVal_div (by omega)] at heq
    exact hnot k (wordNatVal (prefixWord k y) : ℤ) (by simpa using heq)
  · rw [h1, mul_one, basicLeftEnd_eq_wordNatVal_div (by omega), inv_eq_one_div, ← add_div] at heq
    exact hnot k ((wordNatVal (prefixWord k y) : ℤ) + 1) (by push_cast; simpa using heq)

private lemma timesModOne_iterate_baseProj_of_not_rat {b : ℕ} (hb : 2 ≤ b) (y : ℕ → Fin b)
    (hnot : ∀ (n : ℕ) (z : ℤ), baseProj b y ≠ (z : ℝ) / (b : ℝ) ^ n) (k : ℕ) :
    (timesModOne b)^[k] (baseProj b y) = baseProj b (shift^[k] y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, timesModOne_apply]
    have hstep := baseProj_eq_add_shift b (shift^[k] y) 1
    have hsh : shift^[1] (shift^[k] y) = shift^[k + 1] y := funext fun i ↦ by
      simp only [shift_iterate_apply]; exact congrArg y (by omega)
    rw [hsh, basicLeftEnd_fin_one, pow_one] at hstep
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (b : ℝ) * baseProj b (shift^[k] y) =
        (((y k).1 : ℤ) : ℝ) + baseProj b (shift^[k + 1] y) := by
      rw [hstep, mul_add, mul_div_cancel₀ _ hb0, mul_inv_cancel_left₀ hb0]
      simp [prefixWord_apply, shift_iterate_apply]
    rw [hmul, Int.fract_intCast_add]
    have hmem := baseProj_shift_mem_Ioo_of_not_rat hb y hnot (k + 1)
    exact Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩

/-- For `2 ≤ b` and `1 ≤ m`, `survivorSet b ω` and `dynSurvivorSet b ω` differ by at most a
countable set of `b`-adic rationals. -/
theorem countable_symmDiff_survivorSet_dynSurvivorSet {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    (symmDiff (survivorSet b ω) (dynSurvivorSet b ω)).Countable := by
  refine (Set.countable_iUnion fun (n : ℕ) ↦ Set.countable_iUnion fun (z : ℤ) ↦
    Set.countable_singleton ((z : ℝ) / (b : ℝ) ^ n)).mono fun x hx ↦ ?_
  by_contra hxQ
  have hnot : ∀ (n : ℕ) (z : ℤ), x ≠ (z : ℝ) / (b : ℝ) ^ n := fun n z heq ↦
    hxQ (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨z, heq⟩⟩)
  have hsub_iff : ∀ y : ℕ → Fin b, baseProj b y = x → ∀ n : ℕ, (subword y n m = ω n ↔
      (timesModOne b)^[n] x ∈ interior (basicInterval b (ω n))) := by
    intro y hy n
    have hy' : ∀ (r : ℕ) (z : ℤ), baseProj b y ≠ (z : ℝ) / (b : ℝ) ^ r :=
      fun r z ↦ hy.symm ▸ hnot r z
    rw [← hy, timesModOne_iterate_baseProj_of_not_rat hb y hy' n]; constructor
    · intro heq; have hdecomp := baseProj_eq_add_shift b (shift^[n] y) m
      rw [show prefixWord m (shift^[n] y) = subword y n m by funext; simp, heq,
        show shift^[m] (shift^[n] y) = shift^[n + m] y from funext fun i ↦ by
          simp only [shift_iterate_apply]; exact congrArg y (by omega)] at hdecomp
      have hmem := baseProj_shift_mem_Ioo_of_not_rat hb y hy' (n + m)
      have hpow : (0 : ℝ) < ((b : ℝ) ^ m)⁻¹ := by positivity
      rw [interior_basicInterval, hdecomp]
      exact ⟨by linarith [mul_pos hpow hmem.1], by linarith [mul_lt_of_lt_one_right hpow hmem.2]⟩
    · intro hint; by_contra hne
      have hmem := (show prefixWord m (shift^[n] y) = subword y n m by funext; simp) ▸
        baseProj_mem_basicInterval b (shift^[n] y) m
      exact (Set.disjoint_iff.mp (disjoint_interior_basicInterval_of_ne (by omega)
        (fun h ↦ hne h.symm))) ⟨hint, hmem⟩
  have heqv : x ∈ survivorSet b ω ↔ x ∈ dynSurvivorSet b ω := by
    constructor
    · intro hxS; have hxIcc := survivorSet_subset_Icc (by omega) ω hxS
      have hxIco : x ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨hxIcc.1, lt_of_le_of_ne hxIcc.2 fun h1 ↦ hnot 0 1 (by simpa using h1)⟩
      rw [survivorSet_eq_image_baseProj hb hm] at hxS; obtain ⟨y, hy_surv, hyx⟩ := hxS
      exact ⟨hxIco, fun n hn ↦ hy_surv n ((hsub_iff y hyx n).mpr hn)⟩
    · rintro ⟨hxIco, hx_dyn⟩; have : NeZero b := ⟨by omega⟩; let y := Real.digits x b
      have hyx : baseProj b y = x := by
        rw [baseProj_eq_ofDigits]; exact Real.ofDigits_digits (by omega : 1 < b) hxIco
      rw [survivorSet_eq_image_baseProj hb hm]
      exact ⟨y, fun n heq ↦ hx_dyn n ((hsub_iff y hyx n).mp heq), hyx⟩
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 (by tauto)

private lemma eq_of_symmDiff_zero {f : Set ℝ → ℝ≥0∞} (hf_mono : Monotone f)
    (hf_union : ∀ A B, f (A ∪ B) = max (f A) (f B)) {A B : Set ℝ}
    (h1 : f (A \ B) = 0) (h2 : f (B \ A) = 0) : f A = f B :=
  le_antisymm
    ((hf_mono (a := A) (b := (A \ B) ∪ B) fun x hx ↦ by
      by_cases h : x ∈ B; exacts [Or.inr h, Or.inl ⟨hx, h⟩]).trans
      (by rw [hf_union, h1]; exact max_le zero_le le_rfl))
    ((hf_mono (a := B) (b := (B \ A) ∪ A) fun x hx ↦ by
      by_cases h : x ∈ A; exacts [Or.inr h, Or.inl ⟨hx, h⟩]).trans
      (by rw [hf_union, h2]; exact max_le zero_le le_rfl))

/-- For `2 ≤ b` and `1 ≤ m`, `dynSurvivorSet b ω` and `survivorSet b ω` have equal Hausdorff
dimension. -/
theorem dimH_dynSurvivorSet_eq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    dimH (dynSurvivorSet b ω) = dimH (survivorSet b ω) := by
  have hcnt := countable_symmDiff_survivorSet_dynSurvivorSet hb hm ω
  exact eq_of_symmDiff_zero (fun _ _ h ↦ dimH_mono h) dimH_union
    (hcnt.mono fun _ hx ↦ Or.inr hx).dimH_zero (hcnt.mono fun _ hx ↦ Or.inl hx).dimH_zero

/-- For `2 ≤ b` and `1 ≤ m`, `dynSurvivorSet b ω` and `survivorSet b ω` have equal packing
dimension. -/
theorem packingDim_dynSurvivorSet_eq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    Metric.packingDim (dynSurvivorSet b ω) = Metric.packingDim (survivorSet b ω) := by
  have hcnt := countable_symmDiff_survivorSet_dynSurvivorSet hb hm ω
  exact eq_of_symmDiff_zero (fun _ _ h ↦ Metric.packingDim_mono h) Metric.packingDim_union
    (hcnt.mono fun _ hx ↦ Or.inr hx).packingDim_eq_zero
    (hcnt.mono fun _ hx ↦ Or.inl hx).packingDim_eq_zero

end GeometricCoding

end MovingHole
