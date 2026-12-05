module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A note on Automatic Baire
   property", arXiv:2505.18626, https://arxiv.org/abs/2505.18626. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18626.Lukasiewicz
public import Mathlib.NumberTheory.Real.Irrational

import Cslib.Computability.Languages.Language
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Baire.Lemmas

/-!
# Equation (3), Irrationality, and One-Counter Counterexamples (Examples 1 and 2)

This module completes Section 4 (`Simple counter-examples`, `sec.ctr`) of Ludwig Staiger,
*A note on Automatic Baire property* (`arXiv:2505.18626`):

* Equation (3) (`eq.V3`) characterizing `σ_k(V_3) = t_k` as the minimum positive solution of
  `t = k^{-1} (1 + t^3)` and irrationality of `t_2 = (√5 - 1) / 2` and `t_3`.
* Example 1 (`ex.open`): `F_1 = V_3 · c · {a, b, c}^ω` is an open one-counter ω-language without
  the Automatic Baire property.
* Example 2 (`ex.closed`): `F_2 = {a, b}^ω \ V_3 · {a, b}^ω` is a closed nowhere dense one-counter
  ω-language with `μ_=(F_2) = (3 - √5)/2 > 0` without the Automatic Baire property.
* Public counterexamples documenting the two Case-1 repaired typos in `main.tex:360` and
  `main.tex:410`, plus a joint non-vacuity witness on `{a, b}^ω`.

## Main definitions

* `Papers.arxiv_2505_18626.lukasiewicz3Stage`, `lukasiewicz3StageSum`, `lukasiewicz3Weight`.
* `Papers.arxiv_2505_18626.t2`, `t3`: the minimum positive roots of `t = k^{-1}(1 + t^3)` for
  `k = 2, 3`.
* `Papers.arxiv_2505_18626.bStarA`: the language `b* · a` solving the literal linear equation
  of `main.tex:360`.

## Main results

* `Papers.arxiv_2505_18626.lukasiewicz3Weight_isMinPosRoot`, `lukasiewicz3Weight_two_eq_t2`,
  `irrational_t2`, `irrational_t3`.
* `Papers.arxiv_2505_18626.not_hasAutomaticBaireProperty_exampleOpenF1` (Example 1, `ex.open`).
* `Papers.arxiv_2505_18626.not_hasAutomaticBaireProperty_exampleClosedF2` (Example 2,
  `ex.closed`).
* `Papers.arxiv_2505_18626.literalLinearEq_counterexample`,
  `Papers.arxiv_2505_18626.literalNowhereDenseWord_counterexample`.
* `Papers.arxiv_2505_18626.main_theorems_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2505_18626

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Equation (3) (`eq.V3`): Weight `σ_X(V_3) = t_{|X|}` and irrationality of `t_2`, `t_3` -/

/-- Levelwise finite approximations `V_3^{(n)}` of `V_3`. -/
def lukasiewicz3Stage : ℕ → Finset (List BinAlpha)
  | 0 => ∅
  | n + 1 =>
    insert [.a]
      (((lukasiewicz3Stage n ×ˢ lukasiewicz3Stage n) ×ˢ lukasiewicz3Stage n).image
        fun ⟨⟨u, v⟩, w⟩ ↦ .b :: (u ++ v ++ w))

private lemma mem_lukasiewicz3Stage_imp :
    ∀ {n : ℕ} {w : List BinAlpha}, w ∈ lukasiewicz3Stage n → Lukasiewicz3 w := by
  intro n
  induction n with
  | zero => intro w hw; simp [lukasiewicz3Stage] at hw
  | succ n ih =>
    intro w hw
    rw [lukasiewicz3Stage, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨⟨⟨u, v⟩, z⟩, hmem, rfl⟩
    · exact Lukasiewicz3.base
    · simp only [Finset.mem_product] at hmem
      exact Lukasiewicz3.step (ih hmem.1.1) (ih hmem.1.2) (ih hmem.2)

private lemma lukasiewicz3Stage_mono : Monotone lukasiewicz3Stage := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    intro x hx
    rw [lukasiewicz3Stage, Finset.mem_insert, Finset.mem_image] at hx ⊢
    rcases hx with rfl | ⟨⟨⟨u, v⟩, z⟩, hmem, rfl⟩
    · exact Or.inl rfl
    · right
      simp only [Finset.mem_product] at hmem ⊢
      exact ⟨⟨⟨u, v⟩, z⟩, ⟨⟨ih hmem.1.1, ih hmem.1.2⟩, ih hmem.2⟩, rfl⟩

private lemma exists_mem_lukasiewicz3Stage {w : List BinAlpha} (hw : Lukasiewicz3 w) :
    ∃ n, w ∈ lukasiewicz3Stage n := by
  induction hw with
  | base => exact ⟨1, by simp [lukasiewicz3Stage]⟩
  | step _ _ _ ihu ihv ihw =>
    obtain ⟨n₁, hn₁⟩ := ihu
    obtain ⟨n₂, hn₂⟩ := ihv
    obtain ⟨n₃, hn₃⟩ := ihw
    let N := max (max n₁ n₂) n₃
    refine ⟨N + 1, ?_⟩
    rw [lukasiewicz3Stage, Finset.mem_insert, Finset.mem_image]
    right
    refine ⟨⟨⟨_, _⟩, _⟩, ?_, rfl⟩
    simp only [Finset.mem_product]
    exact ⟨⟨lukasiewicz3Stage_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hn₁,
      lukasiewicz3Stage_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hn₂⟩,
      lukasiewicz3Stage_mono (le_max_right _ _) hn₃⟩

/-- Partial weight `a_n(k) = ∑_{w ∈ V_3^{(n)}} k^{-|w|}` in `ℝ`. -/
noncomputable def lukasiewicz3StageSum (k n : ℕ) : ℝ :=
  ∑ w ∈ lukasiewicz3Stage n, ((k : ℝ)⁻¹) ^ w.length

/-- Recurrence `a_{n+1}(k) = k^{-1} (1 + a_n(k)^3)`. -/
private lemma lukasiewicz3StageSum_succ (k n : ℕ) :
    lukasiewicz3StageSum k (n + 1) = (k : ℝ)⁻¹ * (1 + (lukasiewicz3StageSum k n) ^ 3) := by
  have hnotmem : ([.a] : List BinAlpha) ∉
      (((lukasiewicz3Stage n ×ˢ lukasiewicz3Stage n) ×ˢ lukasiewicz3Stage n).image
        fun ⟨⟨u, v⟩, w⟩ ↦ .b :: (u ++ v ++ w)) := by
    simp
  have hinj : Set.InjOn (fun p : (List BinAlpha × List BinAlpha) × List BinAlpha ↦
      .b :: (p.1.1 ++ p.1.2 ++ p.2))
      (((lukasiewicz3Stage n ×ˢ lukasiewicz3Stage n) ×ˢ lukasiewicz3Stage n : Finset _) :
        Set _) := by
    rintro ⟨⟨u₁, v₁⟩, w₁⟩ h₁ ⟨⟨u₂, v₂⟩, w₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    simp only [List.cons.injEq, true_and, List.append_assoc] at heq
    obtain ⟨rfl, h1⟩ := Lukasiewicz3.append_eq_append (mem_lukasiewicz3Stage_imp h₁.1.1)
      (mem_lukasiewicz3Stage_imp h₂.1.1) heq
    obtain ⟨rfl, h2⟩ := Lukasiewicz3.append_eq_append (mem_lukasiewicz3Stage_imp h₁.1.2)
      (mem_lukasiewicz3Stage_imp h₂.1.2) h1
    subst h2
    rfl
  rw [lukasiewicz3StageSum, lukasiewicz3Stage, Finset.sum_insert hnotmem,
    Finset.sum_image hinj]
  have hpow_a : ((k : ℝ)⁻¹) ^ ([BinAlpha.a].length) = (k : ℝ)⁻¹ := by simp
  rw [hpow_a]
  have htriple : ∑ x ∈ (lukasiewicz3Stage n ×ˢ lukasiewicz3Stage n) ×ˢ lukasiewicz3Stage n,
      ((k : ℝ)⁻¹) ^ (BinAlpha.b :: (x.1.1 ++ x.1.2 ++ x.2)).length =
      (k : ℝ)⁻¹ * (lukasiewicz3StageSum k n) ^ 3 := by
    have hterm : ∀ x : (List BinAlpha × List BinAlpha) × List BinAlpha,
        ((k : ℝ)⁻¹) ^ (BinAlpha.b :: (x.1.1 ++ x.1.2 ++ x.2)).length =
          (k : ℝ)⁻¹ * (((k : ℝ)⁻¹ ^ x.1.1.length * (k : ℝ)⁻¹ ^ x.1.2.length) *
            (k : ℝ)⁻¹ ^ x.2.length) := by
      intro ⟨⟨u, v⟩, w⟩
      simp only [List.length_cons, List.length_append, pow_succ', pow_add]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    simp only [lukasiewicz3StageSum]
    ring
  rw [htriple]
  ring

private lemma lukasiewicz3StageSum_le_one {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    lukasiewicz3StageSum k n ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  induction n with
  | zero => simp [lukasiewicz3StageSum, lukasiewicz3Stage]
  | succ n ih =>
    rw [lukasiewicz3StageSum_succ]
    have hnonneg : 0 ≤ lukasiewicz3StageSum k n :=
      Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr (le_of_lt hk_pos)) _)
    have hcube : (lukasiewicz3StageSum k n) ^ 3 ≤ 1 := by
      calc
        (lukasiewicz3StageSum k n) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hnonneg ih 3
        _ = 1 := one_pow 3
    have hinv_le : (k : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hk_ge2
    calc
      (k : ℝ)⁻¹ * (1 + (lukasiewicz3StageSum k n) ^ 3)
          ≤ (2 : ℝ)⁻¹ * (1 + 1) :=
            mul_le_mul hinv_le (by linarith) (by positivity) (by norm_num)
      _ = 1 := by norm_num

/-- The Kraft weight `t_k = σ_k(V_3)` of `V_3` over an alphabet of size `k`. -/
noncomputable def lukasiewicz3Weight (k : ℕ) : ℝ :=
  ⨆ n : ℕ, lukasiewicz3StageSum k n

/-- **Equation (3) (`eq.V3`)**: For any alphabet size `k ≥ 2`, `t_k = σ_k(V_3)` is the minimum
positive solution of `t = k^{-1} (1 + t^3)`. -/
theorem lukasiewicz3Weight_isMinPosRoot {k : ℕ} (hk : 2 ≤ k) :
    0 < lukasiewicz3Weight k ∧
    lukasiewicz3Weight k ≤ 1 ∧
    lukasiewicz3Weight k = (k : ℝ)⁻¹ * (1 + (lukasiewicz3Weight k) ^ 3) ∧
    ∀ t : ℝ, 0 < t → t = (k : ℝ)⁻¹ * (1 + t ^ 3) → lukasiewicz3Weight k ≤ t := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmono : Monotone (lukasiewicz3StageSum k) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (lukasiewicz3Stage_mono hab)
      (fun _ _ _ ↦ pow_nonneg (inv_nonneg.mpr (le_of_lt hk_pos)) _)
  have hbdd : BddAbove (Set.range (lukasiewicz3StageSum k)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact lukasiewicz3StageSum_le_one hk n⟩
  have htend : Tendsto (lukasiewicz3StageSum k) atTop (𝓝 (lukasiewicz3Weight k)) :=
    tendsto_atTop_ciSup hmono hbdd
  have hpos : 0 < lukasiewicz3Weight k := by
    have h1 : (k : ℝ)⁻¹ = lukasiewicz3StageSum k 1 := by
      rw [lukasiewicz3StageSum_succ]
      simp [lukasiewicz3StageSum, lukasiewicz3Stage]
    calc
      0 < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
      _ = lukasiewicz3StageSum k 1 := h1
      _ ≤ lukasiewicz3Weight k := le_ciSup hbdd 1
  have hle1_lim : lukasiewicz3Weight k ≤ 1 := ciSup_le (lukasiewicz3StageSum_le_one hk)
  have heq_root : lukasiewicz3Weight k = (k : ℝ)⁻¹ * (1 + (lukasiewicz3Weight k) ^ 3) := by
    have htend1 : Tendsto (fun n ↦ lukasiewicz3StageSum k (n + 1)) atTop
        (𝓝 (lukasiewicz3Weight k)) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend2 : Tendsto (fun n ↦ (k : ℝ)⁻¹ * (1 + (lukasiewicz3StageSum k n) ^ 3)) atTop
        (𝓝 ((k : ℝ)⁻¹ * (1 + (lukasiewicz3Weight k) ^ 3))) :=
      ((htend.pow 3).const_add 1).const_mul (k : ℝ)⁻¹
    have hfun : (fun n ↦ lukasiewicz3StageSum k (n + 1)) =
        fun n ↦ (k : ℝ)⁻¹ * (1 + (lukasiewicz3StageSum k n) ^ 3) :=
      funext (lukasiewicz3StageSum_succ k)
    rw [hfun] at htend1
    exact tendsto_nhds_unique htend1 htend2
  have hmin : ∀ t : ℝ, 0 < t → t = (k : ℝ)⁻¹ * (1 + t ^ 3) → lukasiewicz3Weight k ≤ t := by
    intro t htpos hteq
    refine ciSup_le (fun n ↦ ?_)
    induction n with
    | zero =>
      simp only [lukasiewicz3StageSum, lukasiewicz3Stage, Finset.sum_empty]
      exact le_of_lt htpos
    | succ n ih =>
      rw [lukasiewicz3StageSum_succ, hteq]
      have hnonneg : 0 ≤ lukasiewicz3StageSum k n :=
        Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr (le_of_lt hk_pos)) _)
      have hcube : (lukasiewicz3StageSum k n) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hnonneg ih 3
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hk_pos))
  exact ⟨hpos, hle1_lim, heq_root, hmin⟩

/-- The golden-ratio reciprocal `t_2 = (√5 - 1) / 2` (`main.tex:375`). -/
noncomputable def t2 : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- The minimum positive solution `t_3` of `t = 3^{-1} (1 + t^3)` (`main.tex:375`). -/
noncomputable def t3 : ℝ :=
  lukasiewicz3Weight 3

/-- `0 < t_2` and `t_2 < 1`. -/
theorem t2_pos_and_lt_one : 0 < t2 ∧ t2 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> dsimp only [t2] <;> linarith

/-- `σ_2(V_3) = t_2 = (√5 - 1) / 2` (`main.tex:375`). -/
theorem lukasiewicz3Weight_two_eq_t2 : lukasiewicz3Weight 2 = t2 := by
  obtain ⟨hpos, _, hroot, hmin⟩ := lukasiewicz3Weight_isMinPosRoot (k := 2) le_rfl
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht2_root : t2 = (2 : ℝ)⁻¹ * (1 + t2 ^ 3) := by
    have hcube5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      rw [pow_succ, hsq5]
    have hcube : (Real.sqrt 5 - 1) ^ 3 = 8 * Real.sqrt 5 - 16 := by
      have hexp : (Real.sqrt 5 - 1) ^ 3 =
          Real.sqrt 5 ^ 3 - 3 * Real.sqrt 5 ^ 2 + 3 * Real.sqrt 5 - 1 := by ring
      linarith
    dsimp only [t2]
    have hdiv : ((Real.sqrt 5 - 1) / 2) ^ 3 = (Real.sqrt 5 - 1) ^ 3 / 8 := by ring
    rw [hdiv, hcube]
    ring
  have hle : lukasiewicz3Weight 2 ≤ t2 := hmin t2 t2_pos_and_lt_one.1 ht2_root
  have hfac : (lukasiewicz3Weight 2 - 1) *
      ((lukasiewicz3Weight 2) ^ 2 + lukasiewicz3Weight 2 - 1) = 0 := by
    norm_num at hroot
    linarith
  have hne1 : lukasiewicz3Weight 2 - 1 ≠ 0 := by linarith [t2_pos_and_lt_one.2]
  have hquad : (lukasiewicz3Weight 2) ^ 2 + lukasiewicz3Weight 2 - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hne1
  have hfac2 : (lukasiewicz3Weight 2 - t2) *
      (lukasiewicz3Weight 2 + (Real.sqrt 5 + 1) / 2) = 0 := by
    dsimp only [t2]
    nlinarith [hsq5, hquad]
  have hpos2 : 0 < lukasiewicz3Weight 2 + (Real.sqrt 5 + 1) / 2 := by
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_right (ne_of_gt hpos2))

/-- `0 < t_3` and `t_3 < 1` (`main.tex:375`). -/
theorem t3_pos_and_lt_one : 0 < t3 ∧ t3 < 1 := by
  obtain ⟨hpos, _, _, _⟩ := lukasiewicz3Weight_isMinPosRoot (k := 3) (by decide)
  refine ⟨hpos, ?_⟩
  have hle_half : ∀ n, lukasiewicz3StageSum 3 n ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => simp [lukasiewicz3StageSum, lukasiewicz3Stage]
    | succ n ih =>
      rw [lukasiewicz3StageSum_succ]
      have hnonneg : 0 ≤ lukasiewicz3StageSum 3 n :=
        Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (by norm_num) _)
      have hcube : (lukasiewicz3StageSum 3 n) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hnonneg ih 3
      norm_num at hcube ⊢
      linarith
  have hle : t3 ≤ 1 / 2 := ciSup_le hle_half
  linarith

/-- `t_2 = (√5 - 1) / 2` is irrational (`main.tex:376`). -/
theorem irrational_t2 : Irrational t2 := by
  have h5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
  have hsub : Irrational (Real.sqrt 5 - 1) := by
    simpa [sub_eq_add_neg] using h5.add_intCast (-1)
  have hdiv : Irrational ((Real.sqrt 5 - 1) / 2) := by
    rw [div_eq_mul_inv]
    simpa using hsub.mul_ratCast (show (2⁻¹ : ℚ) ≠ 0 by norm_num)
  exact hdiv

/-- `t_3` is irrational (`main.tex:376-378`, following Staiger's footnote proof). -/
theorem irrational_t3 : Irrational t3 := by
  obtain ⟨ht3_pos, ht3_lt1⟩ := t3_pos_and_lt_one
  obtain ⟨_, _, ht3_root, _⟩ := lukasiewicz3Weight_isMinPosRoot (k := 3) (by decide)
  rintro ⟨q, hq⟩
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (hq.symm ▸ ht3_pos : (0 : ℝ) < (q : ℝ))
  have hq_eq : q = (3 : ℚ)⁻¹ * (1 + q ^ 3) := by
    have hR : ((q : ℚ) : ℝ) = (((3 : ℚ)⁻¹ * (1 + q ^ 3) : ℚ) : ℝ) := by
      push_cast
      rw [hq]
      exact ht3_root
    exact_mod_cast hR
  let p : ℕ := q.num.natAbs
  let d : ℕ := q.den
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hp_pos : 0 < p := Int.natAbs_pos.mpr (ne_of_gt hq_num_pos)
  have hp_cast : (p : ℚ) = (q.num : ℚ) := by
    have : (p : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hq_num_pos)
    exact_mod_cast this
  have hq_div : q = (p : ℚ) / (d : ℚ) := by
    rw [hp_cast]
    exact (Rat.num_div_den q).symm
  have hd_pos : 0 < d := q.den_pos
  have hcop : Nat.Coprime p d := q.reduced
  have hnat_eq : 3 * p * d ^ 2 = p ^ 3 + d ^ 3 := by
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
    have hQ : (3 * p * d ^ 2 : ℚ) = (p ^ 3 + d ^ 3 : ℚ) := by
      rw [hq_div] at hq_eq
      field_simp [hd_ne] at hq_eq
      linarith
    exact_mod_cast hQ
  have hp_dvd_d3 : p ∣ d ^ 3 := by
    refine ⟨3 * d ^ 2 - p ^ 2, ?_⟩
    have hle2 : p ^ 2 ≤ 3 * d ^ 2 := by nlinarith [hnat_eq, hp_pos]
    zify [hle2]
    have hZ : (3 * p * d ^ 2 : ℤ) = (p ^ 3 + d ^ 3 : ℤ) := by exact_mod_cast hnat_eq
    linarith
  have hd_dvd_p3 : d ∣ p ^ 3 := by
    refine ⟨3 * p * d - d ^ 2, ?_⟩
    have hle3 : d ^ 2 * d ≤ (3 * p * d) * d := by
      have : d ^ 3 ≤ 3 * p * d ^ 2 := by omega
      linarith [show d ^ 2 * d = d ^ 3 by ring, show (3 * p * d) * d = 3 * p * d ^ 2 by ring]
    have hle2 : d ^ 2 ≤ 3 * p * d := Nat.le_of_mul_le_mul_right hle3 hd_pos
    zify [hle2]
    have hZ : (3 * p * d ^ 2 : ℤ) = (p ^ 3 + d ^ 3 : ℤ) := by exact_mod_cast hnat_eq
    linarith
  have hp1 : p = 1 := Nat.eq_one_of_dvd_one ((hcop.pow_right 3).dvd_of_dvd_mul_left (by
    simpa using hp_dvd_d3))
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one ((hcop.symm.pow_right 3).dvd_of_dvd_mul_left (by
    simpa using hd_dvd_p3))
  rw [hp1, hd1] at hnat_eq
  norm_num at hnat_eq

/-- Relating the `ℝ≥0∞` Kraft weight of `V_3` (over a `k`-letter alphabet) to
`lukasiewicz3Weight k`. -/
private lemma tsum_lukasiewicz3_eq_ofReal {k : ℕ} (hk : 2 ≤ k) :
    (∑' w : lukasiewicz3.toSet, (k : ℝ≥0∞)⁻¹ ^ w.1.length) =
      ENNReal.ofReal (lukasiewicz3Weight k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsum_stage : ∀ n,
      (∑ w ∈ lukasiewicz3Stage n, (k : ℝ≥0∞)⁻¹ ^ w.length) =
        ENNReal.ofReal (lukasiewicz3StageSum k n) := by
    intro n
    rw [lukasiewicz3StageSum, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr (le_of_lt hk_pos)) _)]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt hk_pos)),
      ENNReal.ofReal_inv_of_pos hk_pos, ENNReal.ofReal_natCast]
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hex : ∀ x ∈ s, ∃ n, x.1 ∈ lukasiewicz3Stage n := fun x _ ↦
      exists_mem_lukasiewicz3Stage (mem_lukasiewicz3_iff.mp x.2)
    classical
    choose stageOf hstageOf using hex
    let N : ℕ := s.attach.sup (fun x ↦ stageOf x.1 x.2)
    have hsub : s.image Subtype.val ⊆ lukasiewicz3Stage N := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      have hle : stageOf x hx ≤ N :=
        Finset.le_sup (f := fun y : { z // z ∈ s } ↦ stageOf y.1 y.2) (Finset.mem_attach s ⟨x, hx⟩)
      exact lukasiewicz3Stage_mono hle (hstageOf x hx)
    have hinj : Set.InjOn Subtype.val (s : Set lukasiewicz3.toSet) := fun _ _ _ _ h ↦ Subtype.ext h
    calc
      ∑ x ∈ s, (k : ℝ≥0∞)⁻¹ ^ x.1.length
          = ∑ w ∈ s.image Subtype.val, (k : ℝ≥0∞)⁻¹ ^ w.length :=
            (Finset.sum_image (f := fun w : List BinAlpha ↦ (k : ℝ≥0∞)⁻¹ ^ w.length) hinj).symm
      _ ≤ ∑ w ∈ lukasiewicz3Stage N, (k : ℝ≥0∞)⁻¹ ^ w.length := Finset.sum_le_sum_of_subset hsub
      _ = ENNReal.ofReal (lukasiewicz3StageSum k N) := hsum_stage N
      _ ≤ ENNReal.ofReal (lukasiewicz3Weight k) :=
            ENNReal.ofReal_le_ofReal
              (le_ciSup ⟨1, by rintro _ ⟨m, rfl⟩; exact lukasiewicz3StageSum_le_one hk m⟩ N)
  · have hbound : ∀ n, ENNReal.ofReal (lukasiewicz3StageSum k n) ≤
        ∑' w : lukasiewicz3.toSet, (k : ℝ≥0∞)⁻¹ ^ w.1.length := by
      intro n
      rw [← hsum_stage n]
      let f : { w // w ∈ lukasiewicz3Stage n } ↪ lukasiewicz3.toSet :=
        { toFun := fun x ↦ ⟨x.1, mem_lukasiewicz3_iff.mpr (mem_lukasiewicz3Stage_imp x.2)⟩
          inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : lukasiewicz3.toSet ↦ z.1) h) }
      let s : Finset lukasiewicz3.toSet := (lukasiewicz3Stage n).attach.map f
      have hsum_eq : ∑ w ∈ lukasiewicz3Stage n, (k : ℝ≥0∞)⁻¹ ^ w.length =
          ∑ x ∈ s, (k : ℝ≥0∞)⁻¹ ^ x.1.length := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach (lukasiewicz3Stage n) (fun w ↦ (k : ℝ≥0∞)⁻¹ ^ w.length)).symm
      rw [hsum_eq]
      exact sum_le_tsum s
    have hmono : Monotone (lukasiewicz3StageSum k) := fun _ _ hab ↦
      Finset.sum_le_sum_of_subset_of_nonneg (lukasiewicz3Stage_mono hab)
        (fun _ _ _ ↦ pow_nonneg (inv_nonneg.mpr (le_of_lt hk_pos)) _)
    have htend : Tendsto (fun n ↦ ENNReal.ofReal (lukasiewicz3StageSum k n)) atTop
        (𝓝 (ENNReal.ofReal (lukasiewicz3Weight k))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_atTop_ciSup hmono
          ⟨1, by rintro _ ⟨m, rfl⟩; exact lukasiewicz3StageSum_le_one hk m⟩)
    exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- `σ_2(V_3) = t_2` in `ℝ≥0∞`. -/
theorem languageWeight_lukasiewicz3 :
    languageWeight lukasiewicz3 = ENNReal.ofReal t2 := by
  rw [languageWeight_eq, card_binAlpha, tsum_lukasiewicz3_eq_ofReal le_rfl,
    lukasiewicz3Weight_two_eq_t2]

/-- `σ_3(V_3) = t_3` in `ℝ≥0∞`. -/
theorem languageWeight_lukasiewicz3_tri :
    languageWeight (lukasiewicz3.map binToTri) = ENNReal.ofReal t3 := by
  rw [languageWeight_eq, card_triAlpha, t3, ← tsum_lukasiewicz3_eq_ofReal (k := 3) (by decide)]
  let e : lukasiewicz3.toSet ≃ (lukasiewicz3.map binToTri).toSet := {
    toFun w := ⟨w.1.map binToTri, ⟨w.1, w.2, rfl⟩⟩
    invFun w := ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
    left_inv w := Subtype.ext (List.map_injective_iff.mpr binToTri_injective
      (Classical.choose_spec (show w.1.map binToTri ∈ (lukasiewicz3.map binToTri).toSet from
        ⟨w.1, w.2, rfl⟩)).2)
    right_inv w := Subtype.ext (Classical.choose_spec w.2).2
  }
  rw [← Equiv.tsum_eq e]
  simp [e]

/-! ### Example 1 (`ex.open`): Open one-counter ω-language without Automatic Baire property -/

/-- `F_1 = V_3 · c · {a, b, c}^ω` is open (`main.tex:384-385`). -/
theorem isOpen_exampleOpenF1 : IsOpen exampleOpenF1.toSet :=
  isOpen_iff_exists_language_hmul_top.mpr ⟨_, exampleOpenF1_eq⟩

/-- `F_1 ∪ {a, b}^ω` is closed in `{a, b, c}^ω` (`main.tex:388`). -/
theorem isClosed_exampleOpenF1_union_abOmega :
    IsClosed (exampleOpenF1 ⊔ abOmega).toSet := by
  rw [← isOpen_compl_iff, ωSequence.isOpen_iff]
  intro ξ hξ
  rw [mem_compl_iff, ωLanguage.sup_def, ωLanguage.toSet_ofSet, mem_union, not_or] at hξ
  obtain ⟨hnotF1, hnotAB⟩ := hξ
  have hex_c : ∃ k : ℕ, ξ k = TriAlpha.c := by
    by_contra hall
    push Not at hall
    exact hnotAB (mem_abOmega_iff.mpr hall)
  classical
  let k := Nat.find hex_c
  have hk_c : ξ k = TriAlpha.c := Nat.find_spec hex_c
  have hk_min : ∀ j < k, ξ j ≠ TriAlpha.c := fun j hj ↦ Nat.find_min hex_c hj
  refine ⟨k + 1, fun η hmem ↦ ?_⟩
  rcases hmem with hF1 | hAB
  · change ξ.take (k + 1) ++ω η ∈ exampleOpenF1 at hF1
    rw [exampleOpenF1_eq, ωLanguage.mem_hmul] at hF1
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, _, rfl, rfl⟩, ζ, -, hEq⟩ := hF1
    have hlen_eq : w.length = k := by
      rcases lt_trichotomy w.length k with hlt | heq | hgt
      · have h1 : ((w.map binToTri ++ [.c]) ++ω ζ) w.length = .c := by
          rw [ωSequence.get_append_left _ _ _ (by simp), List.getElem_append_right (by simp)]
          simp
        rw [hEq, ωSequence.get_append_left _ _ _ (by simp; omega), ωSequence.take_get] at h1
        exact (hk_min w.length hlt h1).elim
      · exact heq
      · have h1 : ((w.map binToTri ++ [.c]) ++ω ζ) k = binToTri (w[k]'hgt) := by
          rw [ωSequence.get_append_left _ _ _ (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_map]
        have h2 : (ξ.take (k + 1) ++ω η) k = .c := by
          rw [ωSequence.get_append_left _ _ _ (by simp), ωSequence.take_get, hk_c]
        rw [hEq, h2] at h1
        exact (binToTri_ne_c (w[k]'hgt) h1.symm).elim
    have hu_eq : w.map binToTri = ξ.take k := by
      apply List.ext_getElem
      · simp [hlen_eq]
      · intro i hi1 hi2
        have hilt : i < k := by simpa using hi2
        have h1 : ((w.map binToTri ++ [.c]) ++ω ζ) i = (w.map binToTri)[i]'hi1 := by
          rw [ωSequence.get_append_left _ _ _ (by simp; omega),
            List.getElem_append_left (by simpa using hi1)]
        have h2 : (ξ.take (k + 1) ++ω η) i = ξ i := by
          rw [ωSequence.get_append_left _ _ _ (by simp; omega), ωSequence.take_get]
        rw [hEq, h2] at h1
        simpa [ωSequence.take_get] using h1.symm
    apply hnotF1
    change ξ ∈ exampleOpenF1
    rw [exampleOpenF1_eq, ωLanguage.mem_hmul]
    refine ⟨w.map binToTri ++ [.c], ⟨w.map binToTri, ⟨w, hw, rfl⟩, [.c], rfl, rfl⟩,
      ξ.drop (k + 1), ωLanguage.mem_top _, ?_⟩
    rw [hu_eq, ← hk_c, ← ωSequence.take_succ', ωSequence.append_take_drop]
  · have hkc : (ξ.take (k + 1) ++ω η) k = TriAlpha.c := by
      rw [ωSequence.get_append_left _ _ _ (by simp), ωSequence.take_get, hk_c]
    exact mem_abOmega_iff.mp hAB k hkc

/-- `μ_=({a, b}^ω) = 0` in `{a, b, c}^ω` (`main.tex:386`). -/
theorem equidistMeasure_abOmega_eq_zero {m : MeasurableSpace (ωSequence TriAlpha)}
    (hB : @BorelSpace (ωSequence TriAlpha) _ m) :
    @equidistMeasure TriAlpha _ _ m abOmega.toSet = 0 := by
  let _ : MeasurableSpace (ωSequence TriAlpha) := m
  have : BorelSpace (ωSequence TriAlpha) := hB
  have : IsFiniteMeasure (equidistMeasure TriAlpha) := isFiniteMeasure_equidistMeasure TriAlpha
  have hsub : abOmega.toSet ⊆ (infixLang [TriAlpha.c])ᶜ.toSet := by
    intro ξ hξ hinf
    change ξ ∈ infixLang [TriAlpha.c] at hinf
    rw [mem_infixLang_iff] at hinf
    obtain ⟨u, η, rfl⟩ := hinf
    have hgetc : ((u ++ [TriAlpha.c]) ++ω η) u.length = TriAlpha.c := by
      rw [ωSequence.get_append_left _ _ _ (by simp), List.getElem_append_right le_rfl]
      simp
    exact mem_abOmega_iff.mp hξ u.length hgetc
  exact measure_mono_null hsub
    (measure_compl_infixLang_eq_zero [TriAlpha.c]
      (isBalancedMeasure_equidistMeasure TriAlpha) (support_equidistMeasure TriAlpha))

/-- `μ_=(F_1) = μ_=(F_1 ∪ {a, b}^ω) = t_3 / 3` (`main.tex:387`). -/
theorem equidistMeasure_exampleOpenF1 {m : MeasurableSpace (ωSequence TriAlpha)}
    (hB : @BorelSpace (ωSequence TriAlpha) _ m) :
    @equidistMeasure TriAlpha _ _ m exampleOpenF1.toSet = ENNReal.ofReal (t3 / 3) ∧
    @equidistMeasure TriAlpha _ _ m (exampleOpenF1 ⊔ abOmega).toSet = ENNReal.ofReal (t3 / 3) := by
  let _ : MeasurableSpace (ωSequence TriAlpha) := m
  have : BorelSpace (ωSequence TriAlpha) := hB
  have hpf : IsPrefixFree ((lukasiewicz3.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)) := by
    rw [isPrefixFree_iff]
    rintro u ⟨_, ⟨w₁, hw₁, rfl⟩, _, rfl, rfl⟩ v ⟨_, ⟨w₂, hw₂, rfl⟩, _, rfl, rfl⟩ ⟨r, hr⟩
    have hpre : w₁.map binToTri <+: w₂.map binToTri ∨ w₂.map binToTri <+: w₁.map binToTri := by
      rcases le_total w₁.length w₂.length with hle | hle
      · left
        refine ⟨(w₂.map binToTri).drop w₁.length, ?_⟩
        apply List.ext_getElem
        · simp [hle]
        · intro i hi1 hi2
          by_cases hi : i < w₁.length
          · rw [List.getElem_append_left (by simpa using hi)]
            have h1 := congrArg (fun l : List TriAlpha ↦ l[i]?) hr
            simp [List.getElem?_append_left, hi, lt_of_lt_of_le hi hle] at h1
            simpa using h1
          · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hi), List.getElem_drop]
            congr 1
            simp only [List.length_map]
            omega
      · right
        refine ⟨(w₁.map binToTri).drop w₂.length, ?_⟩
        apply List.ext_getElem
        · simp [hle]
        · intro i hi1 hi2
          by_cases hi : i < w₂.length
          · rw [List.getElem_append_left (by simpa using hi)]
            have h1 := congrArg (fun l : List TriAlpha ↦ l[i]?) hr
            simp [List.getElem?_append_left, hi, lt_of_lt_of_le hi hle] at h1
            simpa using h1.symm
          · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hi), List.getElem_drop]
            congr 1
            simp only [List.length_map]
            omega
    have heq_w : w₁ = w₂ := by
      rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hpref1 : w₁ <+: w₂ := by
          refine ⟨w₂.drop w₁.length, ?_⟩
          apply List.map_injective_iff.mpr binToTri_injective
          rw [List.map_append, List.map_drop, ← ht, List.drop_left' (by simp)]
        exact (isPrefixFree_iff.mp lukasiewicz3_prefixFree) w₁ hw₁ w₂ hw₂ hpref1
      · have hpref2 : w₂ <+: w₁ := by
          refine ⟨w₁.drop w₂.length, ?_⟩
          apply List.map_injective_iff.mpr binToTri_injective
          rw [List.map_append, List.map_drop, ← ht, List.drop_left' (by simp)]
        exact ((isPrefixFree_iff.mp lukasiewicz3_prefixFree) w₂ hw₂ w₁ hw₁ hpref2).symm
    rw [heq_w]
  have hF1 : equidistMeasure TriAlpha exampleOpenF1.toSet = ENNReal.ofReal (t3 / 3) := by
    rw [exampleOpenF1_eq, equidistMeasure_prefixFree_hmul_top hpf, languageWeight_eq, card_triAlpha,
      Nat.cast_ofNat]
    let e : (lukasiewicz3.map binToTri).toSet ≃
        ((lukasiewicz3.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)).toSet := {
      toFun w := ⟨w.1 ++ [.c], ⟨w.1, w.2, [.c], rfl, rfl⟩⟩
      invFun w := ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
      left_inv w := by
        apply Subtype.ext
        have hspec := Classical.choose_spec
          (show w.1 ++ [.c] ∈
            ((lukasiewicz3.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)).toSet
            from ⟨w.1, w.2, [.c], rfl, rfl⟩)
        obtain ⟨_, b, hb, hEq⟩ := hspec
        have hb' : b = [TriAlpha.c] := hb
        change Classical.choose _ ++ b = w.1 ++ [TriAlpha.c] at hEq
        rw [hb'] at hEq
        exact List.append_inj_left' hEq rfl
      right_inv w := by
        apply Subtype.ext
        obtain ⟨_, b, hb, hEq⟩ := Classical.choose_spec w.2
        have hb' : b = [TriAlpha.c] := hb
        change Classical.choose _ ++ b = w.1 at hEq
        rw [hb'] at hEq
        exact hEq
    }
    rw [← Equiv.tsum_eq e]
    have hterm : ∀ w : (lukasiewicz3.map binToTri).toSet,
        ((3 : ℝ≥0∞)⁻¹) ^ (e w).1.length = (3 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞)⁻¹) ^ w.1.length := by
      intro w
      change ((3 : ℝ≥0∞)⁻¹) ^ (w.1 ++ [TriAlpha.c]).length = _
      rw [List.length_append, List.length_singleton, pow_succ']
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hwt : (∑' w : (lukasiewicz3.map binToTri).toSet, (3 : ℝ≥0∞)⁻¹ ^ w.1.length) =
        ENNReal.ofReal t3 := by
      simpa [languageWeight_eq, card_triAlpha] using languageWeight_lukasiewicz3_tri
    rw [hwt, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨hF1, ?_⟩
  apply le_antisymm
  · rw [ωLanguage.sup_def, ωLanguage.toSet_ofSet]
    calc
      equidistMeasure TriAlpha (exampleOpenF1.toSet ∪ abOmega.toSet)
          ≤ equidistMeasure TriAlpha exampleOpenF1.toSet +
              equidistMeasure TriAlpha abOmega.toSet := measure_union_le _ _
      _ = ENNReal.ofReal (t3 / 3) := by
            rw [hF1, equidistMeasure_abOmega_eq_zero hB, add_zero]
  · rw [← hF1]
    exact measure_mono Set.subset_union_left

/-- `(μ_=(F_1)).toReal = t_3 / 3` is irrational (`main.tex:387-388`). -/
theorem irrational_equidistMeasure_exampleOpenF1 {m : MeasurableSpace (ωSequence TriAlpha)}
    (hB : @BorelSpace (ωSequence TriAlpha) _ m) :
    Irrational (@equidistMeasure TriAlpha _ _ m exampleOpenF1.toSet).toReal := by
  rw [(equidistMeasure_exampleOpenF1 hB).1,
    ENNReal.toReal_ofReal (div_nonneg (le_of_lt t3_pos_and_lt_one.1) (by norm_num)),
    div_eq_mul_inv]
  simpa using irrational_t3.mul_ratCast (show (3⁻¹ : ℚ) ≠ 0 by norm_num)

/-- **Example 1 (`ex.open`)**: `F_1 = V_3 · c · {a, b, c}^ω` is an open ω-language accepted by a
deterministic one-counter automaton (`docaF1`) that does NOT have the Automatic Baire property. -/
theorem not_hasAutomaticBaireProperty_exampleOpenF1 :
    ¬ HasAutomaticBaireProperty exampleOpenF1 := by
  let _ : MeasurableSpace (ωSequence TriAlpha) := borel (ωSequence TriAlpha)
  have hB : BorelSpace (ωSequence TriAlpha) := ⟨rfl⟩
  have : BaireSpace (ωSequence TriAlpha) := baireSpace_omegaSequence
  have hfin : IsFiniteMeasure (equidistMeasure TriAlpha) :=
    isFiniteMeasure_equidistMeasure TriAlpha
  intro hAB
  obtain ⟨E, F', hEreg, hEopen, hF'reg, hF'meagre, hsub⟩ := hasAutomaticBaireProperty_iff.mp hAB
  have hbd_reg : (E.closure ⊓ Eᶜ).IsRegular := isRegular_closure_diff_of_isOpen hEreg
  have hbd_meagre : IsMeagre (E.closure ⊓ Eᶜ).toSet :=
    (isNowhereDense_closure_diff_of_isOpen hEopen).isMeagre
  have hbd_all := ((measure_category_regular_tfae hbd_reg).out 2 3).mp hbd_meagre
  have hbd_zero : equidistMeasure TriAlpha (E.closure.toSet \ E.toSet) = 0 := by
    have h0 := hbd_all (equidistMeasure TriAlpha) hfin (support_equidistMeasure TriAlpha)
      (isBalancedMeasure_equidistMeasure TriAlpha)
    exact h0
  have hE_cl : equidistMeasure TriAlpha E.toSet = equidistMeasure TriAlpha E.closure.toSet := by
    apply le_antisymm (measure_mono subset_closure)
    have hcov : E.closure.toSet ⊆ E.toSet ∪ (E.closure.toSet \ E.toSet) := fun ξ hξ ↦ by
      by_cases hξE : ξ ∈ E.toSet
      · exact Or.inl hξE
      · exact Or.inr ⟨hξ, hξE⟩
    calc
      equidistMeasure TriAlpha E.closure.toSet
          ≤ equidistMeasure TriAlpha E.toSet +
              equidistMeasure TriAlpha (E.closure.toSet \ E.toSet) :=
            le_trans (measure_mono hcov) (measure_union_le _ _)
      _ = equidistMeasure TriAlpha E.toSet := by rw [hbd_zero, add_zero]
  obtain ⟨q, hq⟩ := exists_rat_equidistMeasure_of_isRegular hEreg
  have hne : equidistMeasure TriAlpha exampleOpenF1.toSet ≠ equidistMeasure TriAlpha E.toSet := by
    intro hEq
    exact irrational_equidistMeasure_exampleOpenF1 hB ⟨q, by rw [← hq, hEq]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : equidistMeasure TriAlpha (exampleOpenF1 ⊔ abOmega).toSet <
        equidistMeasure TriAlpha E.toSet := by
      rwa [(equidistMeasure_exampleOpenF1 hB).2, ← (equidistMeasure_exampleOpenF1 hB).1]
    have hnonempty : (E.toSet \ (exampleOpenF1 ⊔ abOmega).toSet).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact not_le_of_gt hlt' (measure_mono hempty)
    have hopen : IsOpen (E.toSet \ (exampleOpenF1 ⊔ abOmega).toSet) :=
      hEopen.sdiff isClosed_exampleOpenF1_union_abOmega
    have hsubF' : E.toSet \ (exampleOpenF1 ⊔ abOmega).toSet ⊆ F'.toSet := fun ξ ⟨hξE, hξnot⟩ ↦
      hsub (Or.inr ⟨hξE, fun hξF1 ↦ hξnot (Or.inl hξF1)⟩)
    exact not_isMeagre_of_isOpen hopen hnonempty (hF'meagre.mono hsubF')
  · have hgt' : equidistMeasure TriAlpha E.closure.toSet <
        equidistMeasure TriAlpha exampleOpenF1.toSet := by
      rwa [← hE_cl]
    have hnonempty : (exampleOpenF1.toSet \ E.closure.toSet).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact not_le_of_gt hgt' (measure_mono hempty)
    have hopen : IsOpen (exampleOpenF1.toSet \ E.closure.toSet) :=
      isOpen_exampleOpenF1.sdiff isClosed_closure
    have hsubF' : exampleOpenF1.toSet \ E.closure.toSet ⊆ F'.toSet := fun ξ ⟨hξF1, hξnotcl⟩ ↦
      hsub (Or.inl ⟨hξF1, fun hξE ↦ hξnotcl (subset_closure hξE)⟩)
    exact not_isMeagre_of_isOpen hopen hnonempty (hF'meagre.mono hsubF')

/-! ### Example 2 (`ex.closed`): Closed one-counter ω-language without Automatic Baire property -/

/-- `F_2 = {a, b}^ω \ V_3 · {a, b}^ω` is closed (`main.tex:407`). -/
theorem isClosed_exampleClosedF2 : IsClosed exampleClosedF2.toSet := by
  rw [exampleClosedF2_eq]
  exact (isOpen_iff_exists_language_hmul_top.mpr ⟨lukasiewicz3, rfl⟩).isClosed_compl

/-- `μ_=(F_2) = 1 - t_2 = (3 - √5) / 2 > 0` (`main.tex:408-409`). -/
theorem equidistMeasure_exampleClosedF2 {m : MeasurableSpace (ωSequence BinAlpha)}
    (hB : @BorelSpace (ωSequence BinAlpha) _ m) :
    @equidistMeasure BinAlpha _ _ m exampleClosedF2.toSet =
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2) ∧
    0 < @equidistMeasure BinAlpha _ _ m exampleClosedF2.toSet := by
  let _ : MeasurableSpace (ωSequence BinAlpha) := m
  have : BorelSpace (ωSequence BinAlpha) := hB
  have hprob : IsProbabilityMeasure (equidistMeasure BinAlpha) :=
    isProbabilityMeasure_equidistMeasure BinAlpha
  have hopen : IsOpen (lukasiewicz3 * (⊤ : ωLanguage BinAlpha)).toSet :=
    isOpen_iff_exists_language_hmul_top.mpr ⟨lukasiewicz3, rfl⟩
  have hV3 : equidistMeasure BinAlpha (lukasiewicz3 * (⊤ : ωLanguage BinAlpha)).toSet =
      ENNReal.ofReal t2 := by
    rw [equidistMeasure_prefixFree_hmul_top lukasiewicz3_prefixFree, languageWeight_lukasiewicz3]
  have hF2 : equidistMeasure BinAlpha exampleClosedF2.toSet = ENNReal.ofReal (1 - t2) := by
    rw [exampleClosedF2_eq, ωLanguage.compl_def, ωLanguage.toSet_ofSet,
      measure_compl hopen.measurableSet (measure_ne_top _ _), measure_univ, hV3,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (le_of_lt t2_pos_and_lt_one.1)]
  have hval : (1 : ℝ) - t2 = (3 - Real.sqrt 5) / 2 := by
    dsimp only [t2]
    ring
  rw [hval] at hF2
  refine ⟨hF2, ?_⟩
  rw [hF2, ENNReal.ofReal_pos]
  linarith [hval, t2_pos_and_lt_one.2]

/-- Repaired density witness for Example 2 (`main.tex:410`): every finite word `w ∈ {a, b}*`
satisfies `w · a^{2|w| + 1} ∈ V_3 · {a, b}*`. -/
theorem append_replicate_a_mem_lukasiewicz3_mul_top (w : List BinAlpha) :
    w ++ List.replicate (2 * w.length + 1) .a ∈ lukasiewicz3 * (⊤ : Language BinAlpha) := by
  have hcounter_bound : ∀ (w : List BinAlpha),
      (∃ u, u <+: w ∧ u ∈ lukasiewicz3) ∨
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * w.length + 1 ∧ v3Counter 1 w = some c := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      right
      exact ⟨1, le_rfl, by simp, v3Counter_nil 1⟩
    | append_singleton u x ih =>
      rcases ih with ⟨p, hpu, hpv3⟩ | ⟨c, hc1, hcle, hvc⟩
      · left
        exact ⟨p, hpu.trans ⟨[x], rfl⟩, hpv3⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
        cases x with
        | a =>
          have hvc' : v3Counter 1 (u ++ [.a]) = some k := v3Counter_append_singleton .a hvc
          cases k with
          | zero =>
            left
            exact ⟨u ++ [.a], List.prefix_rfl, (v3Counter_one_eq_some_zero_iff _).mp hvc'⟩
          | succ k' =>
            right
            refine ⟨k' + 1, by omega, ?_, hvc'⟩
            simp only [List.length_append, List.length_singleton]
            omega
        | b =>
          have hvc' : v3Counter 1 (u ++ [.b]) = some (k + 3) := v3Counter_append_singleton .b hvc
          right
          refine ⟨k + 3, by omega, ?_, hvc'⟩
          simp only [List.length_append, List.length_singleton]
          omega
  rcases hcounter_bound w with ⟨u, ⟨r, rfl⟩, huv3⟩ | ⟨c, hc1, hcle, hvc⟩
  · rw [Language.mem_mul]
    exact ⟨u, huv3, r ++ List.replicate (2 * (u ++ r).length + 1) .a, Set.mem_univ _,
      by simp [List.append_assoc]⟩
  · have hrep_zero : ∀ (m : ℕ) (k₀ : ℕ) (r : List BinAlpha),
        v3Counter k₀ r = some m → v3Counter k₀ (r ++ List.replicate m .a) = some 0 := by
      intro m
      induction m with
      | zero =>
        intro k₀ r hr
        simpa using hr
      | succ m ihm =>
        intro k₀ r hr
        have heq : r ++ List.replicate (m + 1) .a = (r ++ [.a]) ++ List.replicate m .a := by
          rw [List.replicate_succ, List.append_assoc, List.singleton_append]
        rw [heq]
        exact ihm k₀ (r ++ [.a]) (v3Counter_append_singleton .a hr)
    have hprefix_v3 : w ++ List.replicate c .a ∈ lukasiewicz3 :=
      (v3Counter_one_eq_some_zero_iff _).mp (hrep_zero c 1 w hvc)
    rw [Language.mem_mul]
    refine ⟨w ++ List.replicate c .a, hprefix_v3,
      List.replicate (2 * w.length + 1 - c) .a, Set.mem_univ _, ?_⟩
    rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hcle]

/-- `F_2` is nowhere dense in `{a, b}^ω` (`main.tex:410-411`). -/
theorem isNowhereDense_exampleClosedF2 : IsNowhereDense exampleClosedF2.toSet := by
  rw [isNowhereDense_iff_forall_pref]
  intro v _
  refine ⟨List.replicate (2 * v.length + 1) .a, fun hmem ↦ ?_⟩
  obtain ⟨η, hη⟩ := mem_pref_iff.mp hmem
  rw [exampleClosedF2_eq, ωLanguage.mem_compl] at hη
  have hmem' := append_replicate_a_mem_lukasiewicz3_mul_top v
  rw [Language.mem_mul] at hmem'
  obtain ⟨u, huv3, r, -, hur⟩ := hmem'
  apply hη
  rw [ωLanguage.mem_hmul]
  refine ⟨u, huv3, r ++ω η, ωLanguage.mem_top _, ?_⟩
  rw [← ωSequence.append_append_ωSequence, hur]

/-- **Example 2 (`ex.closed`, Example 3 of Staiger 1998)**: `F_2 = {a, b}^ω \ V_3 · {a, b}^ω` is a
closed, nowhere dense ω-language accepted by a deterministic one-counter automaton (`docaF2`) with
`μ_=(F_2) = (3 - √5)/2 > 0` that does NOT have the Automatic Baire property. -/
theorem not_hasAutomaticBaireProperty_exampleClosedF2 :
    ¬ HasAutomaticBaireProperty exampleClosedF2 := by
  let _ : MeasurableSpace (ωSequence BinAlpha) := borel (ωSequence BinAlpha)
  have hB : BorelSpace (ωSequence BinAlpha) := ⟨rfl⟩
  have : IsFiniteMeasure (equidistMeasure BinAlpha) := isFiniteMeasure_equidistMeasure BinAlpha
  intro hAB
  have hiff := hAB.measure_eq_zero_iff_isMeagre
    (support_equidistMeasure BinAlpha) (isBalancedMeasure_equidistMeasure BinAlpha)
  have hzero : equidistMeasure BinAlpha exampleClosedF2.toSet = 0 :=
    hiff.mpr isNowhereDense_exampleClosedF2.isMeagre
  exact (ne_of_gt (equidistMeasure_exampleClosedF2 hB).2) hzero

/-! ### Public counterexamples for the two Case-1 source discrepancies (`main.tex:360`, `:410`) -/

/-- The language `b* · a` solving the literal linear equation `V = {a} ∪ {b} · V`
(`main.tex:360`). -/
def bStarA : Language BinAlpha :=
  KStar.kstar ({[BinAlpha.b]} : Language BinAlpha) * ({[BinAlpha.a]} : Language BinAlpha)

/-- The literal equation `V = {a} ∪ {b} · V` (`main.tex:360`) has unique solution `b* · a`. -/
theorem literalLinearEq_unique_solution {V : Language BinAlpha}
    (hV : V = ({[.a]} : Language BinAlpha) + ({[.b]} : Language BinAlpha) * V) :
    V = bStarA := by
  ext w
  suffices ∀ n (w : List BinAlpha), w.length ≤ n → (w ∈ V ↔ w ∈ bStarA) from
    this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hlen
    have rfl_nil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst rfl_nil
    constructor
    · intro h
      rw [hV] at h
      simp only [Language.mem_add, Language.mem_mul, Language.mem_singleton] at h
      rcases h with h1 | ⟨_, rfl, _, _, hEq⟩
      · simp at h1
      · simp at hEq
    · intro h
      rw [bStarA, Language.mem_mul] at h
      rcases h with ⟨_, _, _, hv, hEq⟩
      rw [Language.mem_singleton] at hv
      subst hv
      simp at hEq
  | succ n ih =>
    intro w hlen
    rw [hV]
    have hbStar :
        bStarA = ({[.a]} : Language BinAlpha) + ({[.b]} : Language BinAlpha) * bStarA := by
      ext u
      simp only [bStarA, Language.mem_add, Language.mem_mul, Language.mem_singleton]
      constructor
      · rintro ⟨x, hx, _, rfl, rfl⟩
        rw [Language.mem_kstar] at hx
        obtain ⟨L, rfl, hL⟩ := hx
        cases L with
        | nil => exact Or.inl rfl
        | cons y ys =>
          have hy : y = [.b] := hL y (List.mem_cons_self ..)
          subst hy
          right
          refine ⟨[.b], rfl, ys.flatten ++ [.a],
            ⟨ys.flatten,
              Language.mem_kstar.mpr ⟨ys, rfl, fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)⟩,
              [.a], rfl, rfl⟩,
            by simp⟩
      · rintro (rfl | ⟨_, rfl, _, ⟨x, hx, _, rfl, rfl⟩, rfl⟩)
        · exact ⟨[], Language.mem_kstar.mpr ⟨[], rfl, by simp⟩, [.a], rfl, rfl⟩
        · obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hx
          refine ⟨[.b] ++ L.flatten, Language.mem_kstar.mpr ⟨[.b] :: L, rfl, ?_⟩, [.a], rfl,
            by simp⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · rfl
          · exact hL z hz'
    rw [hbStar]
    simp only [Language.mem_add, Language.mem_mul, Language.mem_singleton]
    constructor
    · rintro (rfl | ⟨_, rfl, u, hu, rfl⟩)
      · exact Or.inl rfl
      · right
        exact ⟨[.b], rfl, u, (ih u (by simpa using hlen)).mp hu, rfl⟩
    · rintro (rfl | ⟨_, rfl, u, hu, rfl⟩)
      · exact Or.inl rfl
      · right
        exact ⟨[.b], rfl, u, (ih u (by simpa using hlen)).mpr hu, rfl⟩

/-- **Formalization Note 1 (`main.tex:360`)**: The unique solution `b* · a` to the literal
equation `V = a ∪ b · V` is regular, yields regular ω-languages that DO have the Automatic Baire
property, and has `μ_=(b* a · {a, b}^ω) = 1 ≠ t_2`. -/
theorem literalLinearEq_counterexample {m : MeasurableSpace (ωSequence BinAlpha)}
    (hB : @BorelSpace (ωSequence BinAlpha) _ m) :
    bStarA.IsRegular ∧
    HasAutomaticBaireProperty ((bStarA * (⊤ : ωLanguage BinAlpha))ᶜ) ∧
    HasAutomaticBaireProperty
      (((bStarA.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)) * (⊤ : ωLanguage TriAlpha)) ∧
    @equidistMeasure BinAlpha _ _ m (bStarA * (⊤ : ωLanguage BinAlpha)).toSet = 1 ∧
    @equidistMeasure BinAlpha _ _ m (bStarA * (⊤ : ωLanguage BinAlpha)).toSet ≠
      ENNReal.ofReal t2 := by
  let _ : MeasurableSpace (ωSequence BinAlpha) := m
  have : BorelSpace (ωSequence BinAlpha) := hB
  have hbStarReg : bStarA.IsRegular := by
    change (KStar.kstar ({[BinAlpha.b]} : Language BinAlpha) *
      ({[BinAlpha.a]} : Language BinAlpha)).IsRegular
    exact Language.IsRegular.mul (Language.IsRegular.kstar (Language.IsRegular.char BinAlpha.b))
      (Language.IsRegular.char BinAlpha.a)
  have hAB2 : HasAutomaticBaireProperty ((bStarA * (⊤ : ωLanguage BinAlpha))ᶜ) :=
    isRegular_hasAutomaticBaireProperty
      (isRegular_compl (ωLanguage.IsRegular.hmul hbStarReg ωLanguage.IsRegular.top))
  have hbStarTriReg : (bStarA.map binToTri).IsRegular := by
    have heq : bStarA.map binToTri =
        KStar.kstar ({[TriAlpha.b]} : Language TriAlpha) *
          ({[TriAlpha.a]} : Language TriAlpha) := by
      ext u
      change (∃ w ∈ bStarA, List.map binToTri w = u) ↔ _
      simp only [bStarA, Language.mem_mul, Language.mem_kstar, Language.mem_singleton]
      constructor
      · rintro ⟨_, ⟨_, ⟨L, rfl, hL⟩, _, rfl, rfl⟩, rfl⟩
        refine ⟨(L.map (List.map binToTri)).flatten, ⟨L.map (List.map binToTri), rfl, ?_⟩,
          [TriAlpha.a], rfl, by simp [List.map_flatten]⟩
        intro z hz
        rw [List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hyb : y = [.b] := hL y hy
        simp [hyb]
      · rintro ⟨_, ⟨L, rfl, hL⟩, _, rfl, rfl⟩
        refine ⟨(List.replicate L.length [BinAlpha.b]).flatten ++ [.a],
          ⟨(List.replicate L.length [BinAlpha.b]).flatten,
            ⟨List.replicate L.length [BinAlpha.b], rfl, fun y hy ↦ (List.mem_replicate.mp hy).2⟩,
            [.a], rfl, rfl⟩, ?_⟩
        rw [List.map_append, List.map_singleton, List.map_flatten, List.map_replicate]
        have hLeq : L = List.replicate L.length [TriAlpha.b] :=
          List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ hL y hy⟩
        rw [hLeq]
        simp [List.length_replicate]
    rw [heq]
    exact Language.IsRegular.mul (Language.IsRegular.kstar (Language.IsRegular.char TriAlpha.b))
      (Language.IsRegular.char TriAlpha.a)
  have hAB1 : HasAutomaticBaireProperty
      (((bStarA.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)) *
        (⊤ : ωLanguage TriAlpha)) :=
    isRegular_hasAutomaticBaireProperty
      (ωLanguage.IsRegular.hmul
        (Language.IsRegular.mul hbStarTriReg (Language.IsRegular.char TriAlpha.c))
        ωLanguage.IsRegular.top)
  have hcompl_eq : (bStarA * (⊤ : ωLanguage BinAlpha))ᶜ.toSet = {ωSequence.const BinAlpha.b} := by
    ext ξ
    simp only [ωLanguage.compl_def, ωLanguage.toSet_ofSet, mem_compl_iff, ← ωLanguage.mem_def,
      ωLanguage.mem_hmul, ωLanguage.mem_top, true_and, mem_singleton_iff]
    constructor
    · intro hnot
      ext n
      by_contra hne
      have hxa : ξ n = .a := by cases h : ξ n <;> simp_all
      have hex : ∃ m, ξ m = .a := ⟨n, hxa⟩
      classical
      let k := Nat.find hex
      have hka : ξ k = .a := Nat.find_spec hex
      have hkmin : ∀ j < k, ξ j = .b := by
        intro j hj
        cases h : ξ j
        · exact (Nat.find_min hex hj h).elim
        · rfl
      apply hnot
      refine ⟨ξ.take (k + 1), ?_, ξ.drop (k + 1), ωSequence.append_take_drop (k + 1) ξ⟩
      rw [bStarA, Language.mem_mul]
      refine ⟨List.replicate k .b, ?_, [.a], rfl, ?_⟩
      · rw [Language.mem_kstar]
        refine ⟨List.replicate k [.b], by simp, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
      · apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          by_cases hi : i < k
          · rw [List.getElem_append_left (by simpa using hi), List.getElem_replicate,
              ωSequence.take_get, hkmin i hi]
          · have hik : i = k := by simp at hi2; omega
            subst hik
            rw [List.getElem_append_right (by simp), ωSequence.take_get, hka]
            simp
    · rintro rfl ⟨_, ⟨_, ⟨L, rfl, hL⟩, _, rfl, rfl⟩, η, hEq⟩
      have h1 : ((L.flatten ++ [.a]) ++ω η) L.flatten.length = .a := by
        rw [ωSequence.get_append_left _ _ _ (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hEq, ωSequence.get_const] at h1
      cases h1
  have hprob : IsProbabilityMeasure (equidistMeasure BinAlpha) :=
    isProbabilityMeasure_equidistMeasure BinAlpha
  have hopen : IsOpen (bStarA * (⊤ : ωLanguage BinAlpha)).toSet :=
    isOpen_iff_exists_language_hmul_top.mpr ⟨bStarA, rfl⟩
  have hsing0 : equidistMeasure BinAlpha ({ωSequence.const BinAlpha.b} : Set (ωSequence BinAlpha)) =
      0 := by
    have hsub : ({ωSequence.const BinAlpha.b} : Set (ωSequence BinAlpha)) ⊆
        (infixLang [BinAlpha.a])ᶜ.toSet := by
      intro ξ hξ hinf
      rw [mem_singleton_iff] at hξ
      subst hξ
      change ωSequence.const BinAlpha.b ∈ infixLang [BinAlpha.a] at hinf
      rw [mem_infixLang_iff] at hinf
      obtain ⟨u, η, hEq⟩ := hinf
      have h1 : ((u ++ [.a]) ++ω η) u.length = .a := by
        rw [ωSequence.get_append_left _ _ _ (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hEq, ωSequence.get_const] at h1
      cases h1
    exact measure_mono_null hsub
      (measure_compl_infixLang_eq_zero [BinAlpha.a]
        (isBalancedMeasure_equidistMeasure BinAlpha) (support_equidistMeasure BinAlpha))
  have hmu1 : equidistMeasure BinAlpha (bStarA * (⊤ : ωLanguage BinAlpha)).toSet = 1 := by
    have hcompl_zero : equidistMeasure BinAlpha (bStarA * (⊤ : ωLanguage BinAlpha)).toSetᶜ = 0 := by
      change equidistMeasure BinAlpha (bStarA * (⊤ : ωLanguage BinAlpha))ᶜ.toSet = 0
      rw [hcompl_eq]
      exact hsing0
    have hadd := measure_add_measure_compl hopen.measurableSet (μ := equidistMeasure BinAlpha)
    rw [hcompl_zero, add_zero, measure_univ] at hadd
    exact hadd
  have hne_t2 : equidistMeasure BinAlpha (bStarA * (⊤ : ωLanguage BinAlpha)).toSet ≠
      ENNReal.ofReal t2 := by
    rw [hmu1, ← ENNReal.ofReal_one]
    intro hEq
    have hR := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (le_of_lt t2_pos_and_lt_one.1)).mp hEq
    linarith [t2_pos_and_lt_one.2]
  exact ⟨hbStarReg, hAB2, hAB1, hmu1, hne_t2⟩

/-- **Formalization Note 2 (`main.tex:410`)**: For `w = [b]`, the literal witness `w · b^{2|w|}`
fails to belong to `V_3 · {a, b}*`, and even for the empty word `w = []`, `w · b^{2|w|} = []`
fails to belong to `V_3 · {a, b}*`. -/
theorem literalNowhereDenseWord_counterexample :
    ([BinAlpha.b] ++ List.replicate (2 * [BinAlpha.b].length) .b) ∉
      lukasiewicz3 * (⊤ : Language BinAlpha) ∧
    (([] : List BinAlpha) ++ List.replicate (2 * ([] : List BinAlpha).length) .b) ∉
      lukasiewicz3 * (⊤ : Language BinAlpha) := by
  have hhas_a : ∀ {u : List BinAlpha}, Lukasiewicz3 u → BinAlpha.a ∈ u := by
    intro u hu
    induction hu with
    | base => simp
    | step _ _ _ ih _ _ => exact List.mem_cons_of_mem _ (by simp [ih])
  constructor
  · intro h
    rw [Language.mem_mul] at h
    rcases h with ⟨u, huv3, r, -, hEq⟩
    have ha : BinAlpha.a ∈ u ++ r := List.mem_append_left r (hhas_a (mem_lukasiewicz3_iff.mp huv3))
    rw [hEq] at ha
    simp at ha
  · intro h
    rw [Language.mem_mul] at h
    rcases h with ⟨u, huv3, r, -, hEq⟩
    have ha : BinAlpha.a ∈ u ++ r := List.mem_append_left r (hhas_a (mem_lukasiewicz3_iff.mp huv3))
    rw [hEq] at ha
    simp at ha

/-! ### Joint non-vacuity witness on intended-domain Cantor space `BinAlpha^ω` -/

/-- Joint non-vacuity witness instantiating the standing hypotheses of Theorems 1, 3, 5, 12,
Lemma 7, Corollary 9, and Lemma 10 on the concrete Cantor space `{a, b}^ω`. -/
theorem main_theorems_nonvacuity_witness {m : MeasurableSpace (ωSequence BinAlpha)}
    (hB : @BorelSpace (ωSequence BinAlpha) _ m) :
    @IsFiniteMeasure _ m (@equidistMeasure BinAlpha _ _ m) ∧
    (@equidistMeasure BinAlpha _ _ m).support = Set.univ ∧
    @IsBalancedMeasure BinAlpha m (@equidistMeasure BinAlpha _ _ m) ∧
    (infixLang [BinAlpha.a])ᶜ.IsRegular ∧
    IsMeagre (infixLang [BinAlpha.a])ᶜ.toSet ∧
    (ultimatelyPeriodic BinAlpha ≤ regMeagreUnion BinAlpha) ∧
    ∃ ζ : ωSequence BinAlpha, IsDisjunctive ζ := by
  let _ : MeasurableSpace (ωSequence BinAlpha) := m
  have : BorelSpace (ωSequence BinAlpha) := hB
  exact ⟨isFiniteMeasure_equidistMeasure BinAlpha,
    support_equidistMeasure BinAlpha,
    isBalancedMeasure_equidistMeasure BinAlpha,
    isRegular_compl (isRegular_infixLang [BinAlpha.a]),
    (isNowhereDense_compl_infixLang [BinAlpha.a]).isMeagre,
    ultimatelyPeriodic_le_regMeagreUnion,
    exists_isDisjunctive⟩

end Papers.arxiv_2505_18626
