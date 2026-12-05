module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MinEntropy
public import Papers.arxiv_2510_17717.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Min-Entropy Chain Rule under Spoiling (`arxiv-2510.17717`, Section 4.1)

Formalizes the prefix strong chain rule for min-entropy (`thm:strong_chain_rule_min`,
`main.tex:1187-1205`) and its telescoping corollary (`main.tex:1209-1226`) unconditionally under
standard Lean axioms via backward geometric bucketing.

The disproof of the literal arbitrary-subset quantification `I ⊂ [i - 1]` in `main.tex:1197-1203`
lives in `Papers.arxiv_2510_17717.MinEntropyChainRuleCounterexample`.

## Main definitions

* `Papers.arxiv_2510_17717.takePrefix`: prefix projection `Fin k → α` of `x : Fin t → α`.
* `Papers.arxiv_2510_17717.restrictSet`: coordinate restriction of `x : Fin t → α` to `I`.

## Main results

* `Papers.arxiv_2510_17717.minEntropy_chain_rule_of_flat_cond`: flat conditional probabilities
  imply both the min-entropy chain rule and `H̃_∞ ≈ H_∞`.
* `Papers.arxiv_2510_17717.thm_strong_chain_rule_min_prefix`: prefix strong chain rule under
  `O(t · (log log |α| + log log ε⁻¹ + log (t / δ)))` bits of spoiling.
* `Papers.arxiv_2510_17717.cor_strong_chain_rule_min`: telescoping average min-entropy corollary.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Prefix and Subset Restrictions -/

/-- Prefix projection of `x : Fin t → α` onto its first `k` coordinates (`k ≤ t`). -/
@[expose] def takePrefix {α : Type*} {t : ℕ} (k : ℕ) (hk : k ≤ t) (x : Fin t → α) : Fin k → α :=
  fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

theorem takePrefix_apply {α : Type*} {t : ℕ} (k : ℕ) (hk : k ≤ t) (x : Fin t → α) (j : Fin k) :
    takePrefix k hk x j = x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl

/-- Coordinate restriction of `x : Fin t → α` onto an arbitrary subset `I : Finset (Fin t)`. -/
@[expose] def restrictSet {α : Type*} {t : ℕ} (I : Finset (Fin t)) (x : Fin t → α) : I → α :=
  fun i => x i.1

theorem restrictSet_apply {α : Type*} {t : ℕ} (I : Finset (Fin t)) (x : Fin t → α) (i : I) :
    restrictSet I x i = x i.1 := rfl

/-! ### Flat Conditionals Imply Min-Entropy Chain Rule and `H̃_∞ ≈ H_∞` -/

/-- If a joint distribution `ν` on `β × α` has nearly flat conditional probabilities
`2 ^ (-(c + δ)) ≤ Pr[A = a | B = b] ≤ 2 ^ (-(c - δ))` on its support, then both `H_∞(A | B)` and
`H̃_∞(A | B)` lie in `[c - δ, c + δ]`, so they agree within `2 δ` and satisfy the min-entropy
chain rule within `2 δ`. -/
theorem minEntropy_chain_rule_of_flat_cond {α β : Type*} [Fintype β]
    (ν : PMF (β × α)) {c δ : ℝ}
    (hflat : ∀ b a, (b, a) ∈ ν.support →
      (2 : ℝ) ^ (-(c + δ)) ≤ (conditionalSnd ν b a).toReal ∧
        (conditionalSnd ν b a).toReal ≤ (2 : ℝ) ^ (-(c - δ))) :
    (c - δ ≤ worstMinEntropy ν ∧ worstMinEntropy ν ≤ c + δ) ∧
    (c - δ ≤ avgMinEntropy ν ∧ avgMinEntropy ν ≤ c + δ) ∧
    |avgMinEntropy ν - worstMinEntropy ν| ≤ 2 * δ ∧
    |worstMinEntropy ν + minEntropy (ν.map Prod.fst) - minEntropy ν| ≤ 2 * δ ∧
    |avgMinEntropy ν + minEntropy (ν.map Prod.fst) - minEntropy ν| ≤ 2 * δ := by
  have hcond_bd : ∀ b ∈ (ν.map Prod.fst).support,
      c - δ ≤ minEntropy (conditionalSnd ν b) ∧ minEntropy (conditionalSnd ν b) ≤ c + δ := by
    intro b hb
    constructor
    · rw [le_minEntropy_iff]
      intro a
      by_cases ha : (b, a) ∈ ν.support
      · exact (hflat b a ha).2
      · have h0 : conditionalSnd ν b a = 0 := by
          have hm := marginal_mul_conditionalSnd ν b a
          have hna : ν (b, a) = 0 := (ν.apply_eq_zero_iff (b, a)).mpr ha
          rw [hna] at hm
          rcases mul_eq_zero.mp hm with h1 | h2
          · exact absurd h1 hb
          · exact h2
        rw [h0, ENNReal.toReal_zero]
        positivity
    · obtain ⟨a₀, ha₀⟩ := (conditionalSnd ν b).support_nonempty
      have hba : (b, a₀) ∈ ν.support := by
        rw [PMF.mem_support_iff, ← marginal_mul_conditionalSnd ν b a₀]
        exact mul_ne_zero hb ha₀
      have hle : (2 : ℝ) ^ (-(c + δ)) ≤ (2 : ℝ) ^ (-minEntropy (conditionalSnd ν b)) :=
        (hflat b a₀ hba).1.trans (toReal_apply_le_rpow_neg_minEntropy _ a₀)
      have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
      linarith
  have hne : Nonempty (ν.map Prod.fst).support := (ν.map Prod.fst).support_nonempty.to_subtype
  have hbdd : BddBelow (Set.range fun b : (ν.map Prod.fst).support =>
      minEntropy (conditionalSnd ν b)) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact minEntropy_nonneg _⟩
  have hworst : c - δ ≤ worstMinEntropy ν ∧ worstMinEntropy ν ≤ c + δ := by
    constructor
    · exact le_ciInf fun b => (hcond_bd b.1 b.2).1
    · obtain ⟨b₀, hb₀⟩ := (ν.map Prod.fst).support_nonempty
      exact (ciInf_le hbdd ⟨b₀, hb₀⟩).trans (hcond_bd b₀ hb₀).2
  have havg : c - δ ≤ avgMinEntropy ν ∧ avgMinEntropy ν ≤ c + δ := by
    have hlo : (2 : ℝ) ^ (-(c + δ)) ≤ avgGuessProb ν := by
      calc (2 : ℝ) ^ (-(c + δ))
          = ∑ b : β, ((ν.map Prod.fst) b).toReal * (2 : ℝ) ^ (-(c + δ)) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ avgGuessProb ν := by
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hb : b ∈ (ν.map Prod.fst).support
            · exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (neg_le_neg (hcond_bd b hb).2)) ENNReal.toReal_nonneg
            · rw [((ν.map Prod.fst).apply_eq_zero_iff b).mpr hb, ENNReal.toReal_zero,
                zero_mul, zero_mul]
    have hhi : avgGuessProb ν ≤ (2 : ℝ) ^ (-(c - δ)) := by
      calc avgGuessProb ν
          ≤ ∑ b : β, ((ν.map Prod.fst) b).toReal * (2 : ℝ) ^ (-(c - δ)) := by
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hb : b ∈ (ν.map Prod.fst).support
            · exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (neg_le_neg (hcond_bd b hb).1)) ENNReal.toReal_nonneg
            · rw [((ν.map Prod.fst).apply_eq_zero_iff b).mpr hb, ENNReal.toReal_zero,
                zero_mul, zero_mul]
        _ = (2 : ℝ) ^ (-(c - δ)) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    constructor
    · rw [avgMinEntropy_eq_neg_logb, le_neg]
      exact (Real.logb_le_iff_le_rpow (by norm_num) (avgGuessProb_pos ν)).mpr hhi
    · rw [avgMinEntropy_eq_neg_logb, neg_le]
      exact (Real.le_logb_iff_rpow_le (by norm_num) (avgGuessProb_pos ν)).mpr hlo
  have hjoint_lo : minEntropy (ν.map Prod.fst) + (c - δ) ≤ minEntropy ν := by
    rw [le_minEntropy_iff]
    intro ⟨b, a⟩
    by_cases hba : (b, a) ∈ ν.support
    · rw [← marginal_mul_conditionalSnd ν b a, ENNReal.toReal_mul]
      calc ((ν.map Prod.fst) b).toReal * (conditionalSnd ν b a).toReal
          ≤ (2 : ℝ) ^ (-minEntropy (ν.map Prod.fst)) * (2 : ℝ) ^ (-(c - δ)) :=
            mul_le_mul (toReal_apply_le_rpow_neg_minEntropy _ b) (hflat b a hba).2
              ENNReal.toReal_nonneg (by positivity)
        _ = (2 : ℝ) ^ (-(minEntropy (ν.map Prod.fst) + (c - δ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
    · rw [(ν.apply_eq_zero_iff (b, a)).mpr hba, ENNReal.toReal_zero]
      positivity
  have hjoint_hi : minEntropy ν ≤ minEntropy (ν.map Prod.fst) + (c + δ) := by
    obtain ⟨b₀, hb₀, hmax⟩ := two_rpow_neg_minEntropy_eq_sup (ν.map Prod.fst)
    obtain ⟨a₀, ha₀⟩ := (conditionalSnd ν b₀).support_nonempty
    have hba : (b₀, a₀) ∈ ν.support := by
      rw [PMF.mem_support_iff, ← marginal_mul_conditionalSnd ν b₀ a₀]
      exact mul_ne_zero hb₀ ha₀
    have hle : (2 : ℝ) ^ (-(minEntropy (ν.map Prod.fst) + (c + δ))) ≤
        (2 : ℝ) ^ (-minEntropy ν) := by
      calc (2 : ℝ) ^ (-(minEntropy (ν.map Prod.fst) + (c + δ)))
          = (2 : ℝ) ^ (-minEntropy (ν.map Prod.fst)) * (2 : ℝ) ^ (-(c + δ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ ((ν.map Prod.fst) b₀).toReal * (conditionalSnd ν b₀ a₀).toReal := by
            rw [← hmax]
            exact mul_le_mul_of_nonneg_left (hflat b₀ a₀ hba).1 ENNReal.toReal_nonneg
        _ = (ν (b₀, a₀)).toReal := by rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
        _ ≤ (2 : ℝ) ^ (-minEntropy ν) := toReal_apply_le_rpow_neg_minEntropy ν (b₀, a₀)
    have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
    linarith
  refine ⟨hworst, havg, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-! ### Geometric Bucketing and Prefix Mass Helpers -/

private noncomputable def geomBucket (δ p : ℝ) : ℕ :=
  Nat.floor (-Real.logb 2 p / δ)

private theorem geomBucket_bounds {δ p : ℝ} (hδ : 0 < δ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ (-(((geomBucket δ p : ℝ) + 1) * δ)) < p ∧
      p ≤ (2 : ℝ) ^ (-((geomBucket δ p : ℝ) * δ)) := by
  have hlog_nonpos : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) hp0.le hp1
  have harg_nn : 0 ≤ -Real.logb 2 p / δ := div_nonneg (neg_nonneg.mpr hlog_nonpos) hδ.le
  have hmul1 : (geomBucket δ p : ℝ) * δ ≤ -Real.logb 2 p :=
    (le_div_iff₀ hδ).mp (Nat.floor_le harg_nn)
  have hmul2 : -Real.logb 2 p < ((geomBucket δ p : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  exact ⟨(Real.lt_logb_iff_rpow_lt (by norm_num) hp0).mp (by linarith),
    (Real.logb_le_iff_le_rpow (by norm_num) hp0).mp (by linarith)⟩

private theorem geomBucket_lt {δ lb p : ℝ} (hδ : 0 < δ) (hlb : 0 < lb) (hlbp : lb ≤ p) :
    geomBucket δ p < Nat.ceil (Real.logb 2 lb⁻¹ / δ) + 1 := by
  have h1 : -Real.logb 2 p ≤ Real.logb 2 lb⁻¹ := by
    rw [Real.logb_inv]
    exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hlb hlbp)
  have hle : geomBucket δ p ≤ Nat.ceil (Real.logb 2 lb⁻¹ / δ) :=
    Nat.floor_le_of_le ((div_le_div_of_nonneg_right h1 hδ.le).trans (Nat.le_ceil _))
  omega

private theorem logb_two_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
  nlinarith

private noncomputable def prefixMass {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P : (Fin t → α) → Prop)
    (k : ℕ) (hk : k ≤ t) (pref : Fin k → α) : ℝ :=
  ∑ x : Fin t → α, @ite ℝ (P x ∧ takePrefix k hk x = pref) (Classical.propDecidable _)
    (μ x).toReal 0

private def extPrefix {α : Type*} {k : ℕ} (pref : Fin k → α) (a : α) : Fin (k + 1) → α :=
  fun i => if h : i.1 < k then pref ⟨i.1, h⟩ else a

private theorem extPrefix_takePrefix {α : Type*} {t : ℕ} (j : Fin t) (x : Fin t → α) :
    extPrefix (takePrefix j.1 j.2.le x) (x j) = takePrefix (j.1 + 1) j.2 x := by
  funext i
  dsimp only [extPrefix, takePrefix]
  split_ifs with hi
  · rfl
  · congr 1
    apply Fin.ext
    have hlt := i.2
    dsimp only at hi ⊢
    omega

private theorem takePrefix_eq_extPrefix_iff {α : Type*} {t : ℕ} (j : Fin t)
    (pref : Fin j.1 → α) (a : α) (x : Fin t → α) :
    takePrefix (j.1 + 1) j.2 x = extPrefix pref a ↔
      takePrefix j.1 j.2.le x = pref ∧ x j = a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      have hv := congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      dsimp only [takePrefix, extPrefix] at hv ⊢
      simpa [i.2] using hv
    · have hv := congrFun h ⟨j.1, Nat.lt_succ_self j.1⟩
      dsimp only [takePrefix, extPrefix] at hv
      simpa using hv
  · rintro ⟨hp, ha⟩
    rw [← hp, ← ha, extPrefix_takePrefix]

private theorem prefixMass_nonneg {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P : (Fin t → α) → Prop)
    (k : ℕ) (hk : k ≤ t) (pref : Fin k → α) :
    0 ≤ prefixMass μ P k hk pref := by
  classical
  dsimp only [prefixMass]
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private theorem prefixMass_pos_of_mem {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P : (Fin t → α) → Prop)
    {k : ℕ} (hk : k ≤ t) {x : Fin t → α} (hx : P x) (hμ : μ x ≠ 0) :
    0 < prefixMass μ P k hk (takePrefix k hk x) := by
  classical
  have hpos : 0 < (μ x).toReal := ENNReal.toReal_pos hμ (PMF.apply_ne_top _ _)
  refine lt_of_lt_of_le hpos ?_
  dsimp only [prefixMass]
  have hterm : (μ x).toReal =
      @ite ℝ (P x ∧ takePrefix k hk x = takePrefix k hk x) (Classical.propDecidable _)
        (μ x).toReal 0 := by simp [hx]
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun y => @ite ℝ (P y ∧ takePrefix k hk y = takePrefix k hk x)
      (Classical.propDecidable _) (μ y).toReal 0)
    (fun y _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (Finset.mem_univ x)

private theorem sum_prefixMass_succ {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P : (Fin t → α) → Prop)
    (j : Fin t) (pref : Fin j.1 → α) :
    (∑ a : α, prefixMass μ P (j.1 + 1) j.2 (extPrefix pref a)) =
      prefixMass μ P j.1 j.2.le pref := by
  classical
  dsimp only [prefixMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hPx : P x
  · by_cases hpref : takePrefix j.1 j.2.le x = pref
    · rw [ite_eq_left ⟨hPx, hpref⟩, Finset.sum_eq_single (x j)]
      · simp [hPx, takePrefix_eq_extPrefix_iff, hpref]
      · intro a _ ha
        simp [takePrefix_eq_extPrefix_iff, Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (fun h => hpref h.2)]
      exact Finset.sum_eq_zero fun a _ => by simp [takePrefix_eq_extPrefix_iff, hpref]
  · rw [ite_eq_right (fun h => hPx h.1)]
    exact Finset.sum_eq_zero fun _ _ => by simp [hPx]

private theorem sum_prefixMass_all {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P : (Fin t → α) → Prop) [DecidablePred P]
    (k : ℕ) (hk : k ≤ t) :
    (∑ pref : Fin k → α, prefixMass μ P k hk pref) =
      ∑ x : Fin t → α, if P x then (μ x).toReal else 0 := by
  classical
  dsimp only [prefixMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hPx : P x
  · rw [ite_eq_left hPx, Finset.sum_eq_single (takePrefix k hk x)]
    · simp [hPx]
    · intro pref _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hPx]
    exact Finset.sum_eq_zero fun _ _ => by simp [hPx]

private theorem prefixMass_le_prefix {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P : (Fin t → α) → Prop)
    (j : Fin t) (x : Fin t → α) :
    prefixMass μ P (j.1 + 1) j.2 (takePrefix (j.1 + 1) j.2 x) ≤
      prefixMass μ P j.1 j.2.le (takePrefix j.1 j.2.le x) := by
  classical
  dsimp only [prefixMass]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨h1.1, ?_⟩
    funext i
    exact congrFun h1.2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Factoring the tail-drop bound: if `Q x` implies `P x` and
`prefixMass μ P (j+1) (extPrefix pref a) / prefixMass μ P j pref < τ`, then the total `μ`-mass
of `Q` is at most `(∑ x, if P x then μ x else 0) * |α| * τ`. -/
private theorem sum_prefix_drop_le {α : Type*} [Fintype α] {t : ℕ}
    (μ : PMF (Fin t → α)) (P Q : (Fin t → α) → Prop) [DecidablePred P] [DecidablePred Q]
    (j : Fin t) {τ : ℝ} (hτ : 0 ≤ τ)
    (hQP : ∀ x, Q x → P x)
    (hQlt : ∀ x, Q x →
      prefixMass μ P (j.1 + 1) j.2 (takePrefix (j.1 + 1) j.2 x) /
        prefixMass μ P j.1 j.2.le (takePrefix j.1 j.2.le x) < τ) :
    (∑ x : Fin t → α, if Q x then (μ x).toReal else 0) ≤
      (∑ x : Fin t → α, if P x then (μ x).toReal else 0) *
        ((Fintype.card α : ℝ) * τ) := by
  classical
  rw [← sum_prefixMass_all μ Q j.1 j.2.le, ← sum_prefixMass_all μ P j.1 j.2.le, Finset.sum_mul]
  refine Finset.sum_le_sum fun pref _ => ?_
  rw [← sum_prefixMass_succ μ Q j pref]
  calc ∑ a : α, prefixMass μ Q (j.1 + 1) j.2 (extPrefix pref a)
      ≤ ∑ _a : α, prefixMass μ P j.1 j.2.le pref * τ := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hlt :
            prefixMass μ P (j.1 + 1) j.2 (extPrefix pref a) / prefixMass μ P j.1 j.2.le pref < τ
        · have hle : prefixMass μ Q (j.1 + 1) j.2 (extPrefix pref a) ≤
              prefixMass μ P (j.1 + 1) j.2 (extPrefix pref a) := by
            dsimp only [prefixMass]
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨hQP x h1.1, h1.2⟩ h2
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
          refine hle.trans ?_
          by_cases hden : prefixMass μ P j.1 j.2.le pref = 0
          · have hsum := sum_prefixMass_succ μ P j pref
            rw [hden] at hsum
            have hnum0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
              prefixMass_nonneg _ _ _ _ _).mp hsum a (Finset.mem_univ a)
            simp [hden, hnum0]
          · have hden_pos : 0 < prefixMass μ P j.1 j.2.le pref :=
              lt_of_le_of_ne (prefixMass_nonneg _ _ _ _ _) (Ne.symm hden)
            have hmul := mul_le_mul_of_nonneg_left hlt.le hden_pos.le
            rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
        · have hzero : prefixMass μ Q (j.1 + 1) j.2 (extPrefix pref a) = 0 := by
            dsimp only [prefixMass]
            refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with h
            · exfalso
              obtain ⟨hp, ha⟩ := (takePrefix_eq_extPrefix_iff j pref a x).mp h.2
              have hq := hQlt x h.1
              rw [h.2, hp] at hq
              exact hlt hq
            · rfl
          rw [hzero]
          exact mul_nonneg (prefixMass_nonneg _ _ _ _ _) hτ
    _ = prefixMass μ P j.1 j.2.le pref * ((Fintype.card α : ℝ) * τ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Backward Inductive Geometric Bucketing -/

private theorem exists_backward_bucketing {α : Type*} [Fintype α] [Nonempty α]
    {t : ℕ} (ht : 0 < t) (μ : PMF (Fin t → α)) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ : 0 < δ) :
    let ε' : ℝ := ε / (3 * (t : ℝ))
    let K : ℕ := Nat.ceil (Real.logb 2 ((Fintype.card α : ℝ) / ε') / δ) + 1
    let R : ℕ := Nat.ceil (Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ) + 1
    ∀ s ≤ t, ∃ cls : (Fin t → α) → Option (Fin t → Fin K × Fin K × Fin R),
      (∀ x c, cls x = some c → μ x ≠ 0) ∧
      (∀ x c, cls x = some c → ∀ j : Fin t, j.1 < t - s →
        c j = (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)) ∧
      (1 - 3 * (s : ℝ) * ε' ≤
        ∑ x : Fin t → α, if (cls x).isSome then (μ x).toReal else 0) ∧
      (∀ c (j : Fin t), t - s ≤ j.1 → ∀ x, cls x = some c →
        (2 : ℝ) ^ (-((((c j).2.1.1 : ℝ) + 1) * δ)) ≤
            prefixMass μ (fun _ => True) (j.1 + 1) j.2 (takePrefix (j.1 + 1) j.2 x) /
              prefixMass μ (fun _ => True) j.1 j.2.le (takePrefix j.1 j.2.le x) ∧
          prefixMass μ (fun _ => True) (j.1 + 1) j.2 (takePrefix (j.1 + 1) j.2 x) /
              prefixMass μ (fun _ => True) j.1 j.2.le (takePrefix j.1 j.2.le x) ≤
            (2 : ℝ) ^ (-(((c j).2.1.1 : ℝ) * δ)) ∧
        (2 : ℝ) ^ (-((((c j).1.1 : ℝ) - ((c j).2.2.1 : ℝ) + 1) * δ)) ≤
            prefixMass μ (fun y => cls y = some c) (j.1 + 1) j.2 (takePrefix (j.1 + 1) j.2 x) /
              prefixMass μ (fun y => cls y = some c) j.1 j.2.le (takePrefix j.1 j.2.le x) ∧
          prefixMass μ (fun y => cls y = some c) (j.1 + 1) j.2 (takePrefix (j.1 + 1) j.2 x) /
              prefixMass μ (fun y => cls y = some c) j.1 j.2.le (takePrefix j.1 j.2.le x) ≤
            (2 : ℝ) ^ (-((((c j).1.1 : ℝ) - ((c j).2.2.1 : ℝ) - 1) * δ))) := by
  classical
  intro ε' K R s hs
  have hε'_pos : 0 < ε' := div_pos hε0 (by positivity)
  have hN_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : 0 < K := Nat.succ_pos _
  have hR_pos : 0 < R := Nat.succ_pos _
  have hK2_pos : (0 : ℝ) < ((K * K : ℕ) : ℝ) := by positivity
  let zeroLbl : Fin K × Fin K × Fin R := (⟨0, hK_pos⟩, ⟨0, hK_pos⟩, ⟨0, hR_pos⟩)
  induction s with
  | zero =>
    refine ⟨fun x => if μ x ≠ 0 then some (fun _ => zeroLbl) else none, ?_, ?_, ?_, ?_⟩
    · intro x c hc
      by_cases hx : μ x ≠ 0
      · exact hx
      · simp [hx] at hc
    · intro x c hc j _
      by_cases hx : μ x ≠ 0
      · dsimp only at hc
        rw [ite_eq_left hx, Option.some.injEq] at hc
        exact congrFun hc.symm j
      · simp [hx] at hc
    · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      have heq : (∑ x : Fin t → α,
          if (if μ x ≠ 0 then some (fun _ : Fin t => zeroLbl) else none).isSome
          then (μ x).toReal else 0) = ∑ x : Fin t → α, (μ x).toReal := by
        refine Finset.sum_congr rfl fun x _ => by by_cases hx : μ x = 0 <;> simp [hx]
      rw [heq, sum_toReal]
    · intro c j hj; omega
  | succ s ih =>
    obtain ⟨cls, hsupp, hzero, hmass, hflat⟩ := ih (Nat.le_of_succ_le hs)
    let j₀ : Fin t := ⟨t - 1 - s, by omega⟩
    let pOrig : (Fin j₀.1 → α) → α → ℝ := fun pref a =>
      prefixMass μ (fun _ => True) (j₀.1 + 1) j₀.2 (extPrefix pref a) /
        prefixMass μ (fun _ => True) j₀.1 j₀.2.le pref
    let pCur : (Fin t → Fin K × Fin K × Fin R) → (Fin j₀.1 → α) → α → ℝ := fun c pref a =>
      prefixMass μ (fun y => cls y = some c) (j₀.1 + 1) j₀.2 (extPrefix pref a) /
        prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref
    let okA : (Fin t → Fin K × Fin K × Fin R) → (Fin j₀.1 → α) → α → Prop := fun c pref a =>
      ε' / (Fintype.card α : ℝ) ≤ pOrig pref a ∧ ε' / (Fintype.card α : ℝ) ≤ pCur c pref a
    let bOrig : (Fin j₀.1 → α) → α → ℕ := fun pref a => geomBucket δ (pOrig pref a)
    let bCur : (Fin t → Fin K × Fin K × Fin R) → (Fin j₀.1 → α) → α → ℕ :=
      fun c pref a => geomBucket δ (pCur c pref a)
    let mSlice : (Fin t → Fin K × Fin K × Fin R) → (Fin j₀.1 → α) → ℕ → ℕ → ℝ :=
      fun c pref k₁ k₂ =>
        ∑ a : α, if okA c pref a ∧ bCur c pref a = k₁ ∧ bOrig pref a = k₂
          then pCur c pref a else 0
    have hpOrig_le1 (x : Fin t → α) (hμ : μ x ≠ 0) :
        pOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) ≤ 1 := by
      dsimp only [pOrig]
      rw [extPrefix_takePrefix, div_le_one (prefixMass_pos_of_mem μ _ j₀.2.le trivial hμ)]
      exact prefixMass_le_prefix μ _ j₀ x
    have hpCur_le1 (c : Fin t → Fin K × Fin K × Fin R) (x : Fin t → α) (hx : cls x = some c) :
        pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) ≤ 1 := by
      dsimp only [pCur]
      rw [extPrefix_takePrefix, div_le_one (prefixMass_pos_of_mem μ _ j₀.2.le hx (hsupp x c hx))]
      exact prefixMass_le_prefix μ _ j₀ x
    have hmSlice_le1 (c : Fin t → Fin K × Fin K × Fin R) (pref : Fin j₀.1 → α) (k₁ k₂ : ℕ) :
        mSlice c pref k₁ k₂ ≤ 1 := by
      dsimp only [mSlice]
      by_cases hden : prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref = 0
      · have hzero' : ∀ a : α, pCur c pref a = 0 := fun a => by dsimp only [pCur]; simp [hden]
        calc ∑ a : α, (if okA c pref a ∧ bCur c pref a = k₁ ∧ bOrig pref a = k₂
                then pCur c pref a else 0)
            = 0 := Finset.sum_eq_zero fun a _ => by simp [hzero' a]
          _ ≤ 1 := zero_le_one
      · have hden_pos : 0 < prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref :=
          lt_of_le_of_ne (prefixMass_nonneg _ _ _ _ _) (Ne.symm hden)
        calc ∑ a : α, (if okA c pref a ∧ bCur c pref a = k₁ ∧ bOrig pref a = k₂
                then pCur c pref a else 0)
            ≤ ∑ a : α, pCur c pref a := Finset.sum_le_sum fun a _ => by
                split_ifs
                · exact le_rfl
                · exact div_nonneg (prefixMass_nonneg _ _ _ _ _) hden_pos.le
          _ = (∑ a : α, prefixMass μ (fun y => cls y = some c) (j₀.1 + 1) j₀.2
                (extPrefix pref a)) /
                prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref := by
              simp only [pCur, Finset.sum_div]
          _ = 1 := by rw [sum_prefixMass_succ, div_self hden_pos.ne']
    let cls' : (Fin t → α) → Option (Fin t → Fin K × Fin K × Fin R) := fun x =>
      match cls x with
      | none => none
      | some c =>
        let pref := takePrefix j₀.1 j₀.2.le x
        let a := x j₀
        if hA : okA c pref a then
          if hB : ε' / ((K * K : ℕ) : ℝ) ≤ mSlice c pref (bCur c pref a) (bOrig pref a) then
            let k₁ : Fin K := ⟨bCur c pref a,
              by simpa only [inv_div] using geomBucket_lt hδ (div_pos hε'_pos hN_pos) hA.2⟩
            let k₂ : Fin K := ⟨bOrig pref a,
              by simpa only [inv_div] using geomBucket_lt hδ (div_pos hε'_pos hN_pos) hA.1⟩
            let r : Fin R := ⟨geomBucket δ (mSlice c pref (bCur c pref a) (bOrig pref a)),
              by simpa only [inv_div] using geomBucket_lt hδ (div_pos hε'_pos hK2_pos) hB⟩
            some (Function.update c j₀ (k₁, k₂, r))
          else none
        else none
    have hcls'_eq (x : Fin t → α) (c' : Fin t → Fin K × Fin K × Fin R) :
        cls' x = some c' ↔
          ∃ c, cls x = some c ∧
            okA c (takePrefix j₀.1 j₀.2.le x) (x j₀) ∧
            bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) = (c' j₀).1.1 ∧
            bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) = (c' j₀).2.1.1 ∧
            ε' / ((K * K : ℕ) : ℝ) ≤
              mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1 ∧
            geomBucket δ (mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1) =
              (c' j₀).2.2.1 ∧
            Function.update c j₀ (c' j₀) = c' := by
      constructor
      · intro h
        dsimp only [cls'] at h
        cases hcx : cls x with
        | none => simp [hcx] at h
        | some c =>
          simp only [hcx] at h
          split_ifs at h with hA hB
          · simp only [Option.some.injEq] at h
            have hv := congrFun h j₀
            rw [Function.update_self] at hv
            have hk1 : bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) = (c' j₀).1.1 := by
              rw [← hv]
            have hk2 : bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) = (c' j₀).2.1.1 := by
              rw [← hv]
            have hB' : ε' / ((K * K : ℕ) : ℝ) ≤
                mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1 := by
              rwa [← hk1, ← hk2]
            have hr : geomBucket δ
                (mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1) =
                (c' j₀).2.2.1 := by
              rw [← hk1, ← hk2, ← hv]
            refine ⟨c, rfl, hA, hk1, hk2, hB', hr, ?_⟩
            rw [← hv]; exact h
      · rintro ⟨c, hcx, hA, hk1, hk2, hB, hr, hupd⟩
        dsimp only [cls']
        rw [hcx]
        have hB' : ε' / ((K * K : ℕ) : ℝ) ≤ mSlice c (takePrefix j₀.1 j₀.2.le x)
            (bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀))
            (bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀)) := by
          rwa [hk1, hk2]
        simp only [hA, hB', ↓reduceDIte, Option.some.injEq]
        rw [← hupd]
        congr 1
        refine Prod.ext (Fin.ext hk1) (Prod.ext (Fin.ext hk2) (Fin.ext ?_))
        simpa only [hk1, hk2] using hr
    have hc_unique (x : Fin t → α) (c c' : Fin t → Fin K × Fin K × Fin R)
        (hcx : cls x = some c) (hupd : Function.update c j₀ (c' j₀) = c') :
        c = Function.update c' j₀ zeroLbl := by
      funext j
      by_cases hjj : j = j₀
      · subst hjj
        rw [Function.update_self]
        exact hzero x c hcx j₀ (by dsimp only [j₀]; omega)
      · rw [Function.update_of_ne hjj, ← hupd, Function.update_of_ne hjj]
    refine ⟨cls', ?_, ?_, ?_, ?_⟩
    -- (1) Support property
    · intro x c' hc'
      obtain ⟨c, hcx, -⟩ := (hcls'_eq x c').mp hc'
      exact hsupp x c hcx
    -- (2) Zero labels below `t - (s + 1)`
    · intro x c' hc' j hj
      obtain ⟨c, hcx, -, -, -, -, -, hupd⟩ := (hcls'_eq x c').mp hc'
      have hne : j ≠ j₀ := by intro h; subst h; dsimp only [j₀] at hj; omega
      rw [← hupd, Function.update_of_ne hne]
      exact hzero x c hcx j (by omega)
    -- (3) Mass bound: dropped mass in this step is at most `3 * ε'`.
    · have hdrop : (∑ x : Fin t → α, if (cls x).isSome then (μ x).toReal else 0) -
          (∑ x : Fin t → α, if (cls' x).isSome then (μ x).toReal else 0) ≤ 3 * ε' := by
        let drop1 : (Fin t → α) → Prop := fun x =>
          pOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) < ε' / (Fintype.card α : ℝ)
        let drop2 : (Fin t → α) → Prop := fun x =>
          ∃ c, cls x = some c ∧
            pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) < ε' / (Fintype.card α : ℝ)
        let drop3 : (Fin t → α) → Prop := fun x =>
          ∃ c, cls x = some c ∧ okA c (takePrefix j₀.1 j₀.2.le x) (x j₀) ∧
            mSlice c (takePrefix j₀.1 j₀.2.le x)
              (bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀))
              (bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀)) < ε' / ((K * K : ℕ) : ℝ)
        have hpt (x : Fin t → α) :
            (if (cls x).isSome then (μ x).toReal else 0) -
              (if (cls' x).isSome then (μ x).toReal else 0) ≤
            (if drop1 x then (μ x).toReal else 0) +
              (if drop2 x then (μ x).toReal else 0) +
              (if drop3 x then (μ x).toReal else 0) := by
          have hnn1 : 0 ≤ if drop1 x then (μ x).toReal else 0 := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          have hnn2 : 0 ≤ if drop2 x then (μ x).toReal else 0 := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          have hnn3 : 0 ≤ if drop3 x then (μ x).toReal else 0 := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          rcases (show cls x = none ∨ ∃ c, cls x = some c by cases cls x <;> simp) with
            hcx | ⟨c, hcx⟩
          · have hc' : cls' x = none := by dsimp only [cls']; simp [hcx]
            simp only [hcx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sub_self, hc']
            linarith
          · by_cases hA : okA c (takePrefix j₀.1 j₀.2.le x) (x j₀)
            · by_cases hB : ε' / ((K * K : ℕ) : ℝ) ≤ mSlice c (takePrefix j₀.1 j₀.2.le x)
                  (bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀))
                  (bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀))
              · have hc' : (cls' x).isSome = true := by
                  dsimp only [cls']; simp only [hcx, hA, hB, ↓reduceDIte, Option.isSome_some]
                simp only [hcx, Option.isSome_some, ↓reduceIte, hc', sub_self]
                linarith
              · have hd3 : drop3 x := ⟨c, hcx, hA, lt_of_not_ge hB⟩
                rw [ite_eq_left hd3]
                have hsub : (if (cls x).isSome then (μ x).toReal else 0) -
                    (if (cls' x).isSome then (μ x).toReal else 0) ≤ (μ x).toReal := by
                  simp only [hcx, Option.isSome_some, ↓reduceIte]
                  split_ifs <;> linarith [ENNReal.toReal_nonneg (a := μ x)]
                linarith
            · have hsub : (if (cls x).isSome then (μ x).toReal else 0) -
                  (if (cls' x).isSome then (μ x).toReal else 0) ≤ (μ x).toReal := by
                simp only [hcx, Option.isSome_some, ↓reduceIte]
                split_ifs <;> linarith [ENNReal.toReal_nonneg (a := μ x)]
              dsimp only [okA] at hA
              rw [not_and_or] at hA
              rcases hA with h1 | h2
              · rw [ite_eq_left (lt_of_not_ge h1 : drop1 x)]; linarith
              · rw [ite_eq_left (⟨c, hcx, lt_of_not_ge h2⟩ : drop2 x)]; linarith
        have hbd1 : (∑ x : Fin t → α, if drop1 x then (μ x).toReal else 0) ≤ ε' := by
          have h1 := sum_prefix_drop_le μ (fun _ => True) drop1 j₀
            (div_nonneg hε'_pos.le hN_pos.le) (fun _ _ => trivial) (fun x hx => by
              dsimp only [drop1, pOrig] at hx; rwa [extPrefix_takePrefix] at hx)
          have htot : (∑ x : Fin t → α, if True then (μ x).toReal else 0) = 1 := by
            simp [sum_toReal]
          rw [htot, one_mul, mul_div_cancel₀ _ hN_pos.ne'] at h1
          exact h1
        have hsum_cls_le1 :
            (∑ c : Fin t → Fin K × Fin K × Fin R,
              ∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0) ≤ 1 := by
          rw [Finset.sum_comm]
          calc ∑ x : Fin t → α, ∑ c : Fin t → Fin K × Fin K × Fin R,
                  (if cls x = some c then (μ x).toReal else 0)
              ≤ ∑ x : Fin t → α, (μ x).toReal := by
                refine Finset.sum_le_sum fun x _ => ?_
                cases hcx : cls x with
                | none => simp [ENNReal.toReal_nonneg]
                | some c =>
                  rw [Finset.sum_eq_single c]
                  · simp
                  · intro c' _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = 1 := sum_toReal μ
        have hbd2 : (∑ x : Fin t → α, if drop2 x then (μ x).toReal else 0) ≤ ε' := by
          have hle_sum : (∑ x : Fin t → α, if drop2 x then (μ x).toReal else 0) ≤
              ∑ c : Fin t → Fin K × Fin K × Fin R,
                ∑ x : Fin t → α,
                  if cls x = some c ∧ pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) <
                      ε' / (Fintype.card α : ℝ)
                  then (μ x).toReal else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hd : drop2 x
            · obtain ⟨c, hcx, hlt⟩ := hd
              rw [ite_eq_left ⟨c, hcx, hlt⟩]
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (Finset.mem_univ c))
              simp [hcx, hlt]
            · rw [ite_eq_right hd]
              exact Finset.sum_nonneg fun _ _ => by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          refine hle_sum.trans ?_
          calc ∑ c : Fin t → Fin K × Fin K × Fin R, _
              ≤ ∑ c : Fin t → Fin K × Fin K × Fin R,
                  (∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0) * ε' := by
                refine Finset.sum_le_sum fun c _ => ?_
                have h1 := sum_prefix_drop_le μ (fun y => cls y = some c)
                  (fun x => cls x = some c ∧ pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) <
                    ε' / (Fintype.card α : ℝ))
                  j₀ (div_nonneg hε'_pos.le hN_pos.le) (fun _ h => h.1)
                  (fun x hx => by
                    have := hx.2; dsimp only [pCur] at this; rwa [extPrefix_takePrefix] at this)
                rwa [mul_div_cancel₀ _ hN_pos.ne'] at h1
            _ = (∑ c, ∑ x, if cls x = some c then (μ x).toReal else 0) * ε' :=
                (Finset.sum_mul ..).symm
            _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right hsum_cls_le1 hε'_pos.le
            _ = ε' := one_mul _
        have hbd3 : (∑ x : Fin t → α, if drop3 x then (μ x).toReal else 0) ≤ ε' := by
          have hle_sum : (∑ x : Fin t → α, if drop3 x then (μ x).toReal else 0) ≤
              ∑ c : Fin t → Fin K × Fin K × Fin R,
                ∑ k₁ : Fin K, ∑ k₂ : Fin K,
                  ∑ x : Fin t → α,
                    if cls x = some c ∧ okA c (takePrefix j₀.1 j₀.2.le x) (x j₀) ∧
                        bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) = k₁.1 ∧
                        bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) = k₂.1 ∧
                        mSlice c (takePrefix j₀.1 j₀.2.le x) k₁.1 k₂.1 < ε' / ((K * K : ℕ) : ℝ)
                    then (μ x).toReal else 0 := by
            have hswap : ∀ (F : (Fin t → Fin K × Fin K × Fin R) → Fin K → Fin K →
                (Fin t → α) → ℝ),
                (∑ c, ∑ k₁, ∑ k₂, ∑ x, F c k₁ k₂ x) = ∑ x, ∑ c, ∑ k₁, ∑ k₂, F c k₁ k₂ x := by
              intro F
              trans (∑ c, ∑ k₁, ∑ x, ∑ k₂, F c k₁ k₂ x)
              · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_comm
              trans (∑ c, ∑ x, ∑ k₁, ∑ k₂, F c k₁ k₂ x)
              · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hd : drop3 x
            · obtain ⟨c, hcx, hA, hlt⟩ := hd
              rw [ite_eq_left ⟨c, hcx, hA, hlt⟩]
              let k₁ : Fin K := ⟨bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀),
                by simpa only [inv_div] using geomBucket_lt hδ (div_pos hε'_pos hN_pos) hA.2⟩
              let k₂ : Fin K := ⟨bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀),
                by simpa only [inv_div] using geomBucket_lt hδ (div_pos hε'_pos hN_pos) hA.1⟩
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                (Finset.mem_univ c))
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
                Finset.sum_nonneg fun _ _ =>
                  by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                (Finset.mem_univ k₁))
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
                by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                (Finset.mem_univ k₂))
              simp only [hcx, hA, k₁, k₂, hlt, and_self, ↓reduceIte, le_refl]
            · rw [ite_eq_right hd]
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ =>
                  by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          refine hle_sum.trans ?_
          calc ∑ c : Fin t → Fin K × Fin K × Fin R, _
              ≤ ∑ c : Fin t → Fin K × Fin K × Fin R,
                  (∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0) * ε' := by
                refine Finset.sum_le_sum fun c _ => ?_
                have hinner (k₁ k₂ : Fin K) :
                    (∑ x : Fin t → α,
                      if cls x = some c ∧ okA c (takePrefix j₀.1 j₀.2.le x) (x j₀) ∧
                          bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) = k₁.1 ∧
                          bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) = k₂.1 ∧
                          mSlice c (takePrefix j₀.1 j₀.2.le x) k₁.1 k₂.1 < ε' / ((K * K : ℕ) : ℝ)
                      then (μ x).toReal else 0) ≤
                    (∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0) *
                      (ε' / ((K * K : ℕ) : ℝ)) := by
                  let Q : (Fin t → α) → Prop := fun x =>
                    cls x = some c ∧ okA c (takePrefix j₀.1 j₀.2.le x) (x j₀) ∧
                      bCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) = k₁.1 ∧
                      bOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) = k₂.1 ∧
                      mSlice c (takePrefix j₀.1 j₀.2.le x) k₁.1 k₂.1 < ε' / ((K * K : ℕ) : ℝ)
                  rw [← sum_prefixMass_all μ Q j₀.1 j₀.2.le,
                    ← sum_prefixMass_all μ (fun y => cls y = some c) j₀.1 j₀.2.le,
                    Finset.sum_mul]
                  refine Finset.sum_le_sum fun pref _ => ?_
                  rw [← sum_prefixMass_succ μ Q j₀ pref]
                  by_cases hlt : mSlice c pref k₁.1 k₂.1 < ε' / ((K * K : ℕ) : ℝ)
                  · by_cases hden :
                        prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref = 0
                    · have h0 (a : α) : prefixMass μ Q (j₀.1 + 1) j₀.2 (extPrefix pref a) = 0 := by
                        have hle : prefixMass μ Q (j₀.1 + 1) j₀.2 (extPrefix pref a) ≤
                            prefixMass μ (fun y => cls y = some c) (j₀.1 + 1) j₀.2
                              (extPrefix pref a) := by
                          dsimp only [prefixMass]
                          exact Finset.sum_le_sum fun x _ => by
                            split_ifs with h1 h2
                            · exact le_rfl
                            · exact absurd ⟨h1.1.1, h1.2⟩ h2
                            · exact ENNReal.toReal_nonneg
                            · exact le_rfl
                        have hsum := sum_prefixMass_succ μ (fun y => cls y = some c) j₀ pref
                        rw [hden] at hsum
                        have hnum0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
                          prefixMass_nonneg _ _ _ _ _).mp hsum a (Finset.mem_univ a)
                        exact le_antisymm (hle.trans hnum0.le) (prefixMass_nonneg _ _ _ _ _)
                      simp [h0, hden]
                    · have hden_pos :
                          0 < prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref :=
                        lt_of_le_of_ne (prefixMass_nonneg _ _ _ _ _) (Ne.symm hden)
                      have hsum_le :
                          (∑ a : α, prefixMass μ Q (j₀.1 + 1) j₀.2 (extPrefix pref a)) ≤
                          prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le pref *
                            mSlice c pref k₁.1 k₂.1 := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_le_sum fun a _ => ?_
                        by_cases hcond :
                            okA c pref a ∧ bCur c pref a = k₁.1 ∧ bOrig pref a = k₂.1
                        · rw [ite_eq_left hcond]
                          dsimp only [pCur]
                          rw [mul_div_cancel₀ _ hden_pos.ne']
                          dsimp only [prefixMass]
                          exact Finset.sum_le_sum fun x _ => by
                            split_ifs with h1 h2
                            · exact le_rfl
                            · exact absurd ⟨h1.1.1, h1.2⟩ h2
                            · exact ENNReal.toReal_nonneg
                            · exact le_rfl
                        · rw [ite_eq_right hcond, mul_zero]
                          have hzero : prefixMass μ Q (j₀.1 + 1) j₀.2 (extPrefix pref a) = 0 := by
                            dsimp only [prefixMass]
                            refine Finset.sum_eq_zero fun x _ => ?_
                            split_ifs with h
                            · exfalso
                              obtain ⟨hp, ha⟩ := (takePrefix_eq_extPrefix_iff j₀ pref a x).mp h.2
                              have hq := h.1
                              dsimp only [Q] at hq
                              rw [hp, ha] at hq
                              exact hcond ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
                            · rfl
                          rw [hzero]
                      exact hsum_le.trans (mul_le_mul_of_nonneg_left hlt.le hden_pos.le)
                  · have h0 (a : α) : prefixMass μ Q (j₀.1 + 1) j₀.2 (extPrefix pref a) = 0 := by
                      dsimp only [prefixMass]
                      refine Finset.sum_eq_zero fun x _ => ?_
                      split_ifs with h
                      · exfalso
                        obtain ⟨hp, -⟩ := (takePrefix_eq_extPrefix_iff j₀ pref a x).mp h.2
                        have hq := h.1
                        dsimp only [Q] at hq
                        exact hlt (hp ▸ hq.2.2.2.2)
                      · rfl
                    simp only [h0, Finset.sum_const_zero]
                    exact mul_nonneg (prefixMass_nonneg _ _ _ _ _)
                      (div_nonneg hε'_pos.le hK2_pos.le)
                calc ∑ k₁ : Fin K, ∑ k₂ : Fin K, _
                    ≤ ∑ _k₁ : Fin K, ∑ _k₂ : Fin K,
                        (∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0) *
                          (ε' / ((K * K : ℕ) : ℝ)) :=
                      Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hinner k₁ k₂
                  _ = (∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0) * ε' := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                        nsmul_eq_mul, Nat.cast_mul]
                      field_simp
            _ = (∑ c, ∑ x, if cls x = some c then (μ x).toReal else 0) * ε' :=
                (Finset.sum_mul ..).symm
            _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right hsum_cls_le1 hε'_pos.le
            _ = ε' := one_mul _
        have hsum_pt :
            (∑ x : Fin t → α, if (cls x).isSome then (μ x).toReal else 0) -
              (∑ x : Fin t → α, if (cls' x).isSome then (μ x).toReal else 0) ≤
            (∑ x : Fin t → α, if drop1 x then (μ x).toReal else 0) +
              (∑ x : Fin t → α, if drop2 x then (μ x).toReal else 0) +
              (∑ x : Fin t → α, if drop3 x then (μ x).toReal else 0) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun x _ => hpt x
        linarith
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    -- (4) Flatness for all coordinates `j` with `t - (s + 1) ≤ j.1`.
    · intro c' j hj x hx
      obtain ⟨c, hcx, hA, hk1, hk2, hB, hr, hupd⟩ := (hcls'_eq x c').mp hx
      by_cases hjj : j = j₀
      · subst hjj
        have hμx : μ x ≠ 0 := hsupp x c hcx
        have horig_bd := geomBucket_bounds hδ
          (lt_of_lt_of_le (div_pos hε'_pos hN_pos) hA.1) (hpOrig_le1 x hμx)
        have hcur_bd := geomBucket_bounds hδ
          (lt_of_lt_of_le (div_pos hε'_pos hN_pos) hA.2) (hpCur_le1 c x hcx)
        have hms_pos : 0 < mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1 :=
          lt_of_lt_of_le (div_pos hε'_pos hK2_pos) hB
        have hms_bd := geomBucket_bounds hδ hms_pos
          (hmSlice_le1 c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1)
        have hnum_eq :
            prefixMass μ (fun y => cls' y = some c') (j₀.1 + 1) j₀.2
                (takePrefix (j₀.1 + 1) j₀.2 x) =
              prefixMass μ (fun y => cls y = some c) (j₀.1 + 1) j₀.2
                (takePrefix (j₀.1 + 1) j₀.2 x) := by
          dsimp only [prefixMass]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hpref : takePrefix (j₀.1 + 1) j₀.2 y = takePrefix (j₀.1 + 1) j₀.2 x
          · have hp0 : takePrefix j₀.1 j₀.2.le y = takePrefix j₀.1 j₀.2.le x := by
              funext i; exact congrFun hpref ⟨i.1, Nat.lt_succ_of_lt i.2⟩
            have hyj : y j₀ = x j₀ := congrFun hpref ⟨j₀.1, Nat.lt_succ_self j₀.1⟩
            have hiff : cls' y = some c' ↔ cls y = some c := by
              rw [hcls'_eq]
              constructor
              · rintro ⟨c1, hcy, -, -, -, -, -, hupd1⟩
                have hc1 := hc_unique y c1 c' hcy hupd1
                have hc0 := hc_unique x c c' hcx hupd
                rwa [hc1, ← hc0] at hcy
              · intro hcy
                exact ⟨c, hcy, hp0 ▸ hyj ▸ hA, hp0 ▸ hyj ▸ hk1, hp0 ▸ hyj ▸ hk2,
                  hp0 ▸ hB, hp0 ▸ hr, hupd⟩
            simp [hpref, hiff]
          · simp [hpref]
        have hden_eq :
            prefixMass μ (fun y => cls' y = some c') j₀.1 j₀.2.le (takePrefix j₀.1 j₀.2.le x) =
              prefixMass μ (fun y => cls y = some c) j₀.1 j₀.2.le (takePrefix j₀.1 j₀.2.le x) *
                mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1 := by
          have hden_pos := prefixMass_pos_of_mem μ (fun y => cls y = some c) j₀.2.le hcx hμx
          rw [← sum_prefixMass_succ _ _ j₀, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hcond :
              okA c (takePrefix j₀.1 j₀.2.le x) a ∧
              bCur c (takePrefix j₀.1 j₀.2.le x) a = (c' j₀).1.1 ∧
              bOrig (takePrefix j₀.1 j₀.2.le x) a = (c' j₀).2.1.1
          · rw [ite_eq_left hcond]
            dsimp only [pCur]
            rw [mul_div_cancel₀ _ hden_pos.ne']
            dsimp only [prefixMass]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hpref : takePrefix (j₀.1 + 1) j₀.2 y =
                extPrefix (takePrefix j₀.1 j₀.2.le x) a
            · obtain ⟨hp0, hya⟩ := (takePrefix_eq_extPrefix_iff j₀ _ a y).mp hpref
              have hiff : cls' y = some c' ↔ cls y = some c := by
                rw [hcls'_eq]
                constructor
                · rintro ⟨c1, hcy, -, -, -, -, -, hupd1⟩
                  have hc1 := hc_unique y c1 c' hcy hupd1
                  have hc0 := hc_unique x c c' hcx hupd
                  rwa [hc1, ← hc0] at hcy
                · intro hcy
                  exact ⟨c, hcy, hp0 ▸ hya ▸ hcond.1, hp0 ▸ hya ▸ hcond.2.1,
                    hp0 ▸ hya ▸ hcond.2.2, hp0 ▸ hB, hp0 ▸ hr, hupd⟩
              simp [hpref, hiff]
            · simp [hpref]
          · rw [ite_eq_right hcond, mul_zero]
            dsimp only [prefixMass]
            refine Finset.sum_eq_zero fun y _ => ?_
            split_ifs with h
            · exfalso
              obtain ⟨c1, hcy, hA1, hk11, hk21, -, -, hupd1⟩ := (hcls'_eq y c').mp h.1
              have hceq : c1 = c :=
                (hc_unique y c1 c' hcy hupd1).trans (hc_unique x c c' hcx hupd).symm
              obtain ⟨hp0, hya⟩ := (takePrefix_eq_extPrefix_iff j₀ _ a y).mp h.2
              subst hceq
              rw [hp0, hya] at hA1 hk11 hk21
              exact hcond ⟨hA1, hk11, hk21⟩
            · rfl
        have hratio_eq :
            prefixMass μ (fun y => cls' y = some c') (j₀.1 + 1) j₀.2
                (takePrefix (j₀.1 + 1) j₀.2 x) /
              prefixMass μ (fun y => cls' y = some c') j₀.1 j₀.2.le (takePrefix j₀.1 j₀.2.le x) =
            pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) /
              mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1 := by
          rw [hnum_eq, hden_eq]
          dsimp only [pCur]
          rw [extPrefix_takePrefix, div_mul_eq_div_div]
        have horig_eq :
            prefixMass μ (fun _ => True) (j₀.1 + 1) j₀.2 (takePrefix (j₀.1 + 1) j₀.2 x) /
              prefixMass μ (fun _ => True) j₀.1 j₀.2.le (takePrefix j₀.1 j₀.2.le x) =
            pOrig (takePrefix j₀.1 j₀.2.le x) (x j₀) := by
          dsimp only [pOrig]; rw [extPrefix_takePrefix]
        rw [horig_eq, hratio_eq]
        dsimp only [bOrig] at hk2
        dsimp only [bCur] at hk1
        rw [hk2] at horig_bd
        rw [hk1] at hcur_bd
        rw [hr] at hms_bd
        refine ⟨horig_bd.1.le, horig_bd.2, ?_, ?_⟩
        · calc (2 : ℝ) ^ (-((((c' j₀).1.1 : ℝ) - ((c' j₀).2.2.1 : ℝ) + 1) * δ))
              = (2 : ℝ) ^ (-((((c' j₀).1.1 : ℝ) + 1) * δ)) /
                  (2 : ℝ) ^ (-(((c' j₀).2.2.1 : ℝ) * δ)) := by
                rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
            _ ≤ pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) /
                  mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1 :=
                div_le_div₀ (lt_of_lt_of_le (div_pos hε'_pos hN_pos) hA.2).le
                  hcur_bd.1.le hms_pos hms_bd.2
        · calc pCur c (takePrefix j₀.1 j₀.2.le x) (x j₀) /
                  mSlice c (takePrefix j₀.1 j₀.2.le x) (c' j₀).1.1 (c' j₀).2.1.1
              ≤ (2 : ℝ) ^ (-(((c' j₀).1.1 : ℝ) * δ)) /
                  (2 : ℝ) ^ (-((((c' j₀).2.2.1 : ℝ) + 1) * δ)) :=
                div_le_div₀ (by positivity) hcur_bd.2 (by positivity) hms_bd.1.le
            _ = (2 : ℝ) ^ (-((((c' j₀).1.1 : ℝ) - ((c' j₀).2.2.1 : ℝ) - 1) * δ)) := by
                rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      · have hj_gt : t - s ≤ j.1 := by
          have : j.1 ≠ j₀.1 := fun h => hjj (Fin.ext h)
          dsimp only [j₀] at this; omega
        have hc'j : c' j = c j := by rw [← hupd, Function.update_of_ne hjj]
        have hih := hflat c j hj_gt x hcx
        have hiff_pref (k : ℕ) (hk : k ≤ t) (hkj0 : j₀.1 < k) (y : Fin t → α)
            (hpref : takePrefix k hk y = takePrefix k hk x) :
            cls' y = some c' ↔ cls y = some c := by
          have hp0 : takePrefix j₀.1 j₀.2.le y = takePrefix j₀.1 j₀.2.le x := by
            funext i; exact congrFun hpref ⟨i.1, lt_trans i.2 hkj0⟩
          have hyj : y j₀ = x j₀ := congrFun hpref ⟨j₀.1, hkj0⟩
          rw [hcls'_eq]
          constructor
          · rintro ⟨c1, hcy, -, -, -, -, -, hupd1⟩
            have hc1 := hc_unique y c1 c' hcy hupd1
            have hc0 := hc_unique x c c' hcx hupd
            rwa [hc1, ← hc0] at hcy
          · intro hcy
            exact ⟨c, hcy, hp0 ▸ hyj ▸ hA, hp0 ▸ hyj ▸ hk1, hp0 ▸ hyj ▸ hk2,
              hp0 ▸ hB, hp0 ▸ hr, hupd⟩
        have hnum_eq :
            prefixMass μ (fun y => cls' y = some c') (j.1 + 1) j.2
                (takePrefix (j.1 + 1) j.2 x) =
              prefixMass μ (fun y => cls y = some c) (j.1 + 1) j.2
                (takePrefix (j.1 + 1) j.2 x) := by
          dsimp only [prefixMass]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hpref : takePrefix (j.1 + 1) j.2 y = takePrefix (j.1 + 1) j.2 x
          · simp [hpref, hiff_pref (j.1 + 1) j.2 (by dsimp only [j₀]; omega) y hpref]
          · simp [hpref]
        have hden_eq :
            prefixMass μ (fun y => cls' y = some c') j.1 j.2.le (takePrefix j.1 j.2.le x) =
              prefixMass μ (fun y => cls y = some c) j.1 j.2.le (takePrefix j.1 j.2.le x) := by
          dsimp only [prefixMass]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hpref : takePrefix j.1 j.2.le y = takePrefix j.1 j.2.le x
          · simp [hpref, hiff_pref j.1 j.2.le (by dsimp only [j₀]; omega) y hpref]
          · simp [hpref]
        rw [hc'j, hnum_eq, hden_eq]
        exact hih

private theorem logb_two_bucket_card_le {N t cardB : ℕ} (hN : 1 ≤ N) (ht : 0 < t)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hcard_le : (cardB : ℝ) ≤
      (((Nat.ceil (Real.logb 2 ((N : ℝ) / (ε / (3 * (t : ℝ)))) / δ) + 1) *
        (Nat.ceil (Real.logb 2 ((N : ℝ) / (ε / (3 * (t : ℝ)))) / δ) + 1) *
        (Nat.ceil (Real.logb 2
          ((((Nat.ceil (Real.logb 2 ((N : ℝ) / (ε / (3 * (t : ℝ)))) / δ) + 1) *
             (Nat.ceil (Real.logb 2 ((N : ℝ) / (ε / (3 * (t : ℝ)))) / δ) + 1) : ℕ) : ℝ) /
            (ε / (3 * (t : ℝ)))) / δ) + 1) : ℕ) : ℝ) ^ t) :
    Real.logb 2 (cardB : ℝ) ≤
      15 * (t : ℝ) *
        (Real.logb 2 (Real.logb 2 (N : ℝ) + 2) +
          Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
          Real.logb 2 ((t : ℝ) / δ + 2)) := by
  set ε' : ℝ := ε / (3 * (t : ℝ))
  set K : ℕ := Nat.ceil (Real.logb 2 ((N : ℝ) / ε') / δ) + 1
  set R : ℕ := Nat.ceil (Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ) + 1
  set Lα : ℝ := Real.logb 2 (N : ℝ) + 2
  set Lε : ℝ := Real.logb 2 ε⁻¹ + 2
  set Lt : ℝ := (t : ℝ) / δ + 2
  have hLα_ge : 2 ≤ Lα := by
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
  have hLε_ge : 2 ≤ Lε := by
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_inv₀ hε0).mpr hε1.le)]
  have hLt_ge : 2 ≤ Lt := by linarith [div_nonneg (Nat.cast_nonneg t) hδ.le]
  have hlogLα : 1 ≤ Real.logb 2 Lα :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr (by simpa using hLα_ge)
  have hlogLε : 1 ≤ Real.logb 2 Lε :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr (by simpa using hLε_ge)
  have hlogLt : 1 ≤ Real.logb 2 Lt :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr (by simpa using hLt_ge)
  by_cases hc0 : cardB = 0
  · simp only [hc0, Nat.cast_zero, Real.logb_zero]; positivity
  · have hc_pos : (0 : ℝ) < cardB := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
    have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hinvδ_le : 1 / δ ≤ Lt := by linarith [div_le_div_of_nonneg_right ht_ge1 hδ.le]
    have hε'_pos : 0 < ε' := div_pos hε0 (by positivity)
    have hε'_le1 : ε' ≤ 1 := by dsimp only [ε']; rw [div_le_one (by positivity)]; linarith
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlog3t : Real.logb 2 (3 * (t : ℝ)) ≤ 6 * (t : ℝ) := by
      linarith [logb_two_le_two_mul (by positivity : (0 : ℝ) < 3 * (t : ℝ))]
    have hK_le : (K : ℝ) ≤ 8 * Lα * Lε * Lt := by
      have hceil : (K : ℝ) ≤ Real.logb 2 ((N : ℝ) / ε') / δ + 2 := by
        have harg_nn : 0 ≤ Real.logb 2 ((N : ℝ) / ε') / δ := by
          refine div_nonneg (Real.logb_nonneg (by norm_num) ?_) hδ.le
          rw [one_le_div hε'_pos]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
        have hlt := Nat.ceil_lt_add_one harg_nn
        have hKe : (K : ℝ) = (Nat.ceil (Real.logb 2 ((N : ℝ) / ε') / δ) : ℝ) + 1 := by
          dsimp only [K]; rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hlog_split : Real.logb 2 ((N : ℝ) / ε') =
          Real.logb 2 (N : ℝ) + Real.logb 2 ε⁻¹ + Real.logb 2 (3 * (t : ℝ)) := by
        have h1 : (N : ℝ) / ε' = (N : ℝ) * ε⁻¹ * (3 * (t : ℝ)) := by dsimp only [ε']; field_simp
        rw [h1, Real.logb_mul (mul_ne_zero hN_pos.ne' (inv_ne_zero hε0.ne')) (by positivity),
          Real.logb_mul hN_pos.ne' (inv_ne_zero hε0.ne')]
      have h1 : Real.logb 2 ((N : ℝ) / ε') / δ ≤ (Lα + Lε) * (1 / δ) + 6 * ((t : ℝ) / δ) := by
        rw [hlog_split, add_div, add_div]
        have h3 : Real.logb 2 (3 * (t : ℝ)) / δ ≤ 6 * ((t : ℝ) / δ) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog3t hδ.le
        have h12 : Real.logb 2 (N : ℝ) / δ + Real.logb 2 ε⁻¹ / δ ≤ (Lα + Lε) * (1 / δ) := by
          rw [mul_one_div, add_div]
          exact add_le_add (div_le_div_of_nonneg_right (by linarith) hδ.le)
            (div_le_div_of_nonneg_right (by linarith) hδ.le)
        linarith
      have hm1 := mul_le_mul_of_nonneg_left hinvδ_le (by linarith : 0 ≤ Lα + Lε)
      have h2 : (Lα + Lε) * (1 / δ) + 6 * ((t : ℝ) / δ) + 2 ≤ (Lα + Lε + 7) * Lt := by nlinarith
      have h3 : Lα + Lε + 7 ≤ 8 * Lα * Lε := by nlinarith
      nlinarith
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlogK : Real.logb 2 (K : ℝ) ≤ 3 + Real.logb 2 Lα + Real.logb 2 Lε + Real.logb 2 Lt := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hK_pos hK_le
      rw [Real.logb_mul (by positivity) (by linarith),
        Real.logb_mul (by positivity) (by linarith),
        Real.logb_mul (by norm_num) (by linarith),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at h1
      norm_cast at h1
    have hR_le : (R : ℝ) ≤ 64 * Lα * Lε * Lt ^ 2 := by
      have hceil : (R : ℝ) ≤ Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ + 2 := by
        have harg_nn : 0 ≤ Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ := by
          refine div_nonneg (Real.logb_nonneg (by norm_num) ?_) hδ.le
          rw [one_le_div hε'_pos]
          have : (1 : ℝ) ≤ ((K * K : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          linarith
        have hlt := Nat.ceil_lt_add_one harg_nn
        have hRe : (R : ℝ) = (Nat.ceil (Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ) : ℝ) + 1 := by
          dsimp only [R]; rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hlog_split : Real.logb 2 (((K * K : ℕ) : ℝ) / ε') =
          2 * Real.logb 2 (K : ℝ) + Real.logb 2 ε⁻¹ + Real.logb 2 (3 * (t : ℝ)) := by
        have h1 : ((K * K : ℕ) : ℝ) / ε' = ((K : ℝ) ^ 2) * ε⁻¹ * (3 * (t : ℝ)) := by
          dsimp only [ε']; push_cast; field_simp
        rw [h1, Real.logb_mul (mul_ne_zero (by positivity) (inv_ne_zero hε0.ne')) (by positivity),
          Real.logb_mul (by positivity) (inv_ne_zero hε0.ne'), Real.logb_pow]; norm_cast
      have hlogK_lin : Real.logb 2 (K : ℝ) ≤ 3 + 2 * Lα + 2 * Lε + 2 * Lt := by
        linarith [logb_two_le_two_mul (by linarith : 0 < Lα),
          logb_two_le_two_mul (by linarith : 0 < Lε),
          logb_two_le_two_mul (by linarith : 0 < Lt)]
      have hnum_le : 2 * Real.logb 2 (K : ℝ) + Real.logb 2 ε⁻¹ + Real.logb 2 (3 * (t : ℝ)) ≤
          6 + 4 * Lα + 5 * Lε + 4 * Lt + 6 * (t : ℝ) := by linarith
      have hdiv_le : Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ + 2 ≤
          (6 + 4 * Lα + 5 * Lε + 4 * Lt) * Lt + 6 * Lt + 2 := by
        rw [hlog_split]
        have hd := div_le_div_of_nonneg_right hnum_le hδ.le
        have heq : (6 + 4 * Lα + 5 * Lε + 4 * Lt + 6 * (t : ℝ)) / δ =
            (6 + 4 * Lα + 5 * Lε + 4 * Lt) * (1 / δ) + 6 * ((t : ℝ) / δ) := by ring
        have hm1 := mul_le_mul_of_nonneg_left hinvδ_le
          (by linarith : 0 ≤ 6 + 4 * Lα + 5 * Lε + 4 * Lt)
        linarith
      have hLαε : 4 ≤ Lα * Lε := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Lα * Lε := mul_le_mul hLα_ge hLε_ge (by norm_num) (by linarith)
      have hpoly1 : 6 + 4 * Lα + 5 * Lε + 4 * Lt ≤ 16 * Lα * Lε * Lt := by
        have h_a : 4 * Lα ≤ 2 * (Lα * Lε) := by
          linarith [mul_le_mul_of_nonneg_left hLε_ge (by linarith : 0 ≤ Lα)]
        have h_b : 5 * Lε ≤ 3 * (Lα * Lε) := by
          linarith [mul_le_mul_of_nonneg_right hLα_ge (by linarith : 0 ≤ Lε)]
        have h2 : 12 * Lα * Lε ≤ 12 * Lα * Lε * Lt := by
          linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Lt)
            (by linarith : 0 ≤ 12 * Lα * Lε)]
        have h3 : 4 * Lt ≤ 4 * Lα * Lε * Lt := by
          linarith [mul_le_mul_of_nonneg_right hLαε (by linarith : 0 ≤ Lt)]
        linarith
      have hm : (6 + 4 * Lα + 5 * Lε + 4 * Lt) * Lt ≤ 16 * Lα * Lε * Lt ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hpoly1 (by linarith : 0 ≤ Lt)]
      have hrest : 6 * Lt + 2 ≤ 48 * Lα * Lε * Lt ^ 2 := by
        have hsq : 2 * Lt ≤ Lt ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right hLt_ge (by linarith : 0 ≤ Lt)]
        have h2 : 8 * Lt ^ 2 ≤ 48 * Lα * Lε * Lt ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ 48 * (Lα * Lε))
            (sq_nonneg Lt)]
        linarith
      linarith
    have hlogR : Real.logb 2 (R : ℝ) ≤
        6 + Real.logb 2 Lα + Real.logb 2 Lε + 2 * Real.logb 2 Lt := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hR_pos hR_le
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by linarith),
        Real.logb_mul (by norm_num) (by linarith),
        Real.logb_pow,
        show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at h1
      push_cast at h1; linarith
    calc Real.logb 2 (cardB : ℝ)
        ≤ Real.logb 2 ((((K * K * R : ℕ) : ℝ)) ^ t) :=
          Real.logb_le_logb_of_le (by norm_num) hc_pos hcard_le
      _ = (t : ℝ) * (2 * Real.logb 2 (K : ℝ) + Real.logb 2 (R : ℝ)) := by
          rw [Real.logb_pow]
          congr 1
          push_cast
          rw [Real.logb_mul (by positivity) hR_pos.ne', Real.logb_mul hK_pos.ne' hK_pos.ne']
          ring
      _ ≤ (t : ℝ) * (15 * (Real.logb 2 Lα + Real.logb 2 Lε + Real.logb 2 Lt)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t)
      _ = 15 * (t : ℝ) * (Real.logb 2 Lα + Real.logb 2 Lε + Real.logb 2 Lt) := by ring

/-! ### Main Prefix Strong Chain Rule (`thm:strong_chain_rule_min`) and Corollary -/

/-- **Theorem (`thm:strong_chain_rule_min`, prefix form, `main.tex:1187-1205`)**:
For any distribution `μ` on `Fin t → α` (`t ≥ 1`), `ε ∈ (0, 1)`, and `δ > 0`, there exists a
collection `ℬ` of pairwise disjoint subsets of `Fin t → α` with
`log₂ |ℬ| ≤ 15 · t · (log₂(log₂ |α| + 2) + log₂(log₂ ε⁻¹ + 2) + log₂(t / δ + 2))`,
coverage `∑_{B ∈ ℬ} μ(B) ≥ 1 - ε`, `2 ^ (± 2 δ)` conditional flatness on each `B ∈ ℬ`, and
both the prefix chain rule and `|H̃_∞ - H_∞| ≤ 2 δ` on every `B ∈ ℬ` and `i : Fin t`. -/
theorem thm_strong_chain_rule_min_prefix {α : Type*} [Fintype α] [Nonempty α]
    {t : ℕ} (ht : 0 < t) (μ : PMF (Fin t → α)) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ (cB : Finset (Finset (Fin t → α))),
      (cB : Set (Finset (Fin t → α))).PairwiseDisjoint id ∧
      (∀ B ∈ cB, ∃ x ∈ (B : Set (Fin t → α)), x ∈ μ.support) ∧
      Real.logb 2 (cB.card : ℝ) ≤
        15 * (t : ℝ) *
          (Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
            Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
            Real.logb 2 ((t : ℝ) / δ + 2)) ∧
      1 - ε ≤ ∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal ∧
      (∀ B ∈ cB, ∀ (hB : ∃ x ∈ (B : Set (Fin t → α)), x ∈ μ.support), ∀ i : Fin t,
        let ν := μ.filter (B : Set (Fin t → α)) hB
        let Ji := ν.map fun x => (takePrefix i.1 i.2.le x, x i)
        (∀ x ∈ B, ∀ x' ∈ B,
          (2 : ℝ) ^ (-(2 * δ)) *
              (conditionalSnd Ji (takePrefix i.1 i.2.le x') (x' i)).toReal ≤
            (conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i)).toReal ∧
          (conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i)).toReal ≤
            (2 : ℝ) ^ (2 * δ) *
              (conditionalSnd Ji (takePrefix i.1 i.2.le x') (x' i)).toReal) ∧
        |worstMinEntropy Ji + minEntropy (ν.map (takePrefix i.1 i.2.le)) -
            minEntropy (ν.map (takePrefix (i.1 + 1) i.2))| ≤ 2 * δ ∧
        |avgMinEntropy Ji - worstMinEntropy Ji| ≤ 2 * δ ∧
        |avgMinEntropy Ji + minEntropy (ν.map (takePrefix i.1 i.2.le)) -
            minEntropy (ν.map (takePrefix (i.1 + 1) i.2))| ≤ 2 * δ) := by
  classical
  set ε' : ℝ := ε / (3 * (t : ℝ))
  set K : ℕ := Nat.ceil (Real.logb 2 ((Fintype.card α : ℝ) / ε') / δ) + 1
  set R : ℕ := Nat.ceil (Real.logb 2 (((K * K : ℕ) : ℝ) / ε') / δ) + 1
  obtain ⟨cls, hsupp, -, hmass, hflat⟩ := exists_backward_bucketing ht μ hε0 hδ t le_rfl
  let bucket : (Fin t → Fin K × Fin K × Fin R) → Finset (Fin t → α) :=
    fun c => Finset.univ.filter fun x => cls x = some c
  let activeLabels : Finset (Fin t → Fin K × Fin K × Fin R) :=
    Finset.univ.filter fun c => (bucket c).Nonempty
  let cB : Finset (Finset (Fin t → α)) := activeLabels.image bucket
  have hbucket_inj : Set.InjOn bucket (activeLabels : Set _) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hc₁
    obtain ⟨x, hx⟩ := hc₁.2
    have hx1 : cls x = some c₁ := (Finset.mem_filter.mp hx).2
    have hx' : x ∈ bucket c₂ := heq ▸ hx
    have hx2 : cls x = some c₂ := (Finset.mem_filter.mp hx').2
    rw [hx1] at hx2
    exact Option.some.inj hx2
  have hdisj : (cB : Set (Finset (Fin t → α))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    obtain ⟨c₁, -, rfl⟩ := hB₁
    obtain ⟨c₂, -, rfl⟩ := hB₂
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg bucket h)
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rw [h1] at h2
    exact hcne (Option.some.inj h2)
  have hpos : ∀ B ∈ cB, ∃ x ∈ (B : Set (Fin t → α)), x ∈ μ.support := by
    intro B hB
    rw [Finset.mem_image] at hB
    obtain ⟨c, hc, rfl⟩ := hB
    rw [Finset.mem_filter] at hc
    obtain ⟨x, hx⟩ := hc.2
    exact ⟨x, hx, hsupp x c (Finset.mem_filter.mp hx).2⟩
  have hcard_le : (cB.card : ℝ) ≤ (((K * K * R : ℕ) : ℝ)) ^ t := by
    have h1 : cB.card ≤ (K * K * R) ^ t := by
      calc cB.card ≤ activeLabels.card := Finset.card_image_le
        _ ≤ Fintype.card (Fin t → Fin K × Fin K × Fin R) := Finset.card_le_univ _
        _ = (K * K * R) ^ t := by simp [Fintype.card_pi, Fintype.card_prod, mul_assoc]
    exact_mod_cast h1
  have hlog_card : Real.logb 2 (cB.card : ℝ) ≤
      15 * (t : ℝ) *
        (Real.logb 2 (Real.logb 2 (Fintype.card α : ℝ) + 2) +
          Real.logb 2 (Real.logb 2 ε⁻¹ + 2) +
          Real.logb 2 ((t : ℝ) / δ + 2)) :=
    logb_two_bucket_card_le Fintype.card_pos ht hε0 hε1 hδ hcard_le
  have hcov : 1 - ε ≤ ∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal := by
    have hsum_eq : (∑ B ∈ cB, (μ.toOuterMeasure (B : Set (Fin t → α))).toReal) =
        ∑ x : Fin t → α, if (cls x).isSome then (μ x).toReal else 0 := by
      rw [Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h => hbucket_inj hc₁ hc₂ h)]
      have hterm (c : Fin t → Fin K × Fin K × Fin R) :
          (μ.toOuterMeasure (bucket c : Set (Fin t → α))).toReal =
            ∑ x : Fin t → α, if cls x = some c then (μ x).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        dsimp only [bucket]
        rw [Finset.sum_filter]
      simp_rw [hterm]
      rw [Finset.sum_subset (Finset.subset_univ activeLabels)]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases hcx : cls x with
        | none => simp
        | some c =>
          rw [Finset.sum_eq_single c]
          · simp
          · intro c' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        rw [Finset.mem_filter, not_and] at hc
        have hempty : bucket c = ∅ := Finset.not_nonempty_iff_eq_empty.mp (hc (Finset.mem_univ c))
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · exfalso
          have : x ∈ bucket c := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hempty] at this
          exact Finset.notMem_empty x this
        · rfl
    rw [hsum_eq]
    have h3t : 3 * (t : ℝ) * ε' = ε := by
      dsimp only [ε']
      have htne : (t : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  refine ⟨cB, hdisj, hpos, hlog_card, hcov, ?_⟩
  intro B hB hBsupp i
  rw [Finset.mem_image] at hB
  obtain ⟨c, -, rfl⟩ := hB
  set ν := μ.filter (bucket c : Set (Fin t → α)) hBsupp
  set Ji := ν.map fun x => (takePrefix i.1 i.2.le x, x i)
  have hBmass_pos : 0 < (μ.toOuterMeasure (bucket c : Set (Fin t → α))).toReal :=
    (toOuterMeasure_toReal_pos_iff μ (bucket c : Set (Fin t → α))).mpr hBsupp
  have hcond_eq (x : Fin t → α) (hx : x ∈ bucket c) :
      (conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i)).toReal =
        prefixMass μ (fun y => cls y = some c) (i.1 + 1) i.2 (takePrefix (i.1 + 1) i.2 x) /
          prefixMass μ (fun y => cls y = some c) i.1 i.2.le (takePrefix i.1 i.2.le x) := by
    have hcx : cls x = some c := (Finset.mem_filter.mp hx).2
    have hμx : μ x ≠ 0 := hsupp x c hcx
    have hνx : ν x ≠ 0 := (PMF.mem_support_filter_iff hBsupp).mpr ⟨hx, hμx⟩
    have hfst_ne : (Ji.map Prod.fst) (takePrefix i.1 i.2.le x) ≠ 0 := by
      have h1 : Ji.map Prod.fst = ν.map (takePrefix i.1 i.2.le) := by
        dsimp only [Ji]; rw [PMF.map_comp]; rfl
      rw [h1]
      intro h0
      exact hνx (le_antisymm (h0 ▸ le_map_apply ν (takePrefix i.1 i.2.le) x) bot_le)
    have hnum : (Ji (takePrefix i.1 i.2.le x, x i)).toReal =
        prefixMass μ (fun y => cls y = some c) (i.1 + 1) i.2 (takePrefix (i.1 + 1) i.2 x) /
          (μ.toOuterMeasure (bucket c : Set (Fin t → α))).toReal := by
      dsimp only [Ji]
      rw [map_apply_toReal, prefixMass, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpref_iff : (takePrefix i.1 i.2.le x, x i) = (takePrefix i.1 i.2.le y, y i) ↔
          takePrefix (i.1 + 1) i.2 y = takePrefix (i.1 + 1) i.2 x := by
        rw [← extPrefix_takePrefix i x, takePrefix_eq_extPrefix_iff, Prod.mk.injEq, eq_comm,
          eq_comm (a := x i)]
      rw [filter_apply_toReal]
      have hmem_iff : y ∈ (bucket c : Set (Fin t → α)) ↔ cls y = some c := by simp [bucket]
      by_cases hy : cls y = some c <;> by_cases hp :
          takePrefix (i.1 + 1) i.2 y = takePrefix (i.1 + 1) i.2 x
      · simp [hpref_iff.mpr hp, hmem_iff.mpr hy, hy, hp]
      · simp [mt hpref_iff.mp hp, hp]
      · simp [hpref_iff.mpr hp, mt hmem_iff.mp hy, hy]
      · simp [mt hpref_iff.mp hp, hp]
    have hden : ((Ji.map Prod.fst) (takePrefix i.1 i.2.le x)).toReal =
        prefixMass μ (fun y => cls y = some c) i.1 i.2.le (takePrefix i.1 i.2.le x) /
          (μ.toOuterMeasure (bucket c : Set (Fin t → α))).toReal := by
      have h1 : Ji.map Prod.fst = ν.map (takePrefix i.1 i.2.le) := by
        dsimp only [Ji]; rw [PMF.map_comp]; rfl
      rw [h1, map_apply_toReal, prefixMass, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [filter_apply_toReal]
      have hmem_iff : y ∈ (bucket c : Set (Fin t → α)) ↔ cls y = some c := by simp [bucket]
      by_cases hy : cls y = some c <;> by_cases hp :
          takePrefix i.1 i.2.le y = takePrefix i.1 i.2.le x
      · simp [hp, hmem_iff.mpr hy, hy]
      · simp [hp, Ne.symm hp]
      · simp [hp, mt hmem_iff.mp hy, hy]
      · simp [hp, Ne.symm hp]
    have hm := congrArg ENNReal.toReal
      (marginal_mul_conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i))
    rw [ENNReal.toReal_mul] at hm
    have hden_pos : 0 < ((Ji.map Prod.fst) (takePrefix i.1 i.2.le x)).toReal :=
      ENNReal.toReal_pos hfst_ne (PMF.apply_ne_top _ _)
    have hEq : (conditionalSnd Ji (takePrefix i.1 i.2.le x) (x i)).toReal =
        (Ji (takePrefix i.1 i.2.le x, x i)).toReal /
          ((Ji.map Prod.fst) (takePrefix i.1 i.2.le x)).toReal := by
      rw [eq_div_iff hden_pos.ne', mul_comm, hm]
    rw [hEq, hnum, hden, div_div_div_cancel_right₀ hBmass_pos.ne']
  let center : ℝ := (((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ)) * δ
  have hflat_Ji : ∀ p a, (p, a) ∈ Ji.support →
      (2 : ℝ) ^ (-(center + δ)) ≤ (conditionalSnd Ji p a).toReal ∧
        (conditionalSnd Ji p a).toReal ≤ (2 : ℝ) ^ (-(center - δ)) := by
    intro p a hpa
    rw [PMF.support_map] at hpa
    obtain ⟨x, hxν, hxpa⟩ := hpa
    have hxB : x ∈ bucket c := ((PMF.mem_support_filter_iff hBsupp).mp hxν).1
    have hcx : cls x = some c := (Finset.mem_filter.mp hxB).2
    have hp : p = takePrefix i.1 i.2.le x := (Prod.mk.inj hxpa).1.symm
    have ha : a = x i := (Prod.mk.inj hxpa).2.symm
    rw [hp, ha, hcond_eq x hxB]
    have hfl := (hflat c i (by omega) x hcx).2.2
    have h1 : -(center + δ) = -((((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ) + 1) * δ) := by
      dsimp only [center]; ring
    have h2 : -(center - δ) = -((((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ) - 1) * δ) := by
      dsimp only [center]; ring
    rw [h1, h2]
    exact hfl
  have hchain := minEntropy_chain_rule_of_flat_cond Ji hflat_Ji
  have hfst_eq : Ji.map Prod.fst = ν.map (takePrefix i.1 i.2.le) := by
    dsimp only [Ji]; rw [PMF.map_comp]; rfl
  have hmin_eq : minEntropy Ji = minEntropy (ν.map (takePrefix (i.1 + 1) i.2)) := by
    let e : (Fin i.1 → α) × α ≃ (Fin (i.1 + 1) → α) :=
      { toFun := fun pa => extPrefix pa.1 pa.2
        invFun := fun f => (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩, f ⟨i.1, Nat.lt_succ_self _⟩)
        left_inv := fun ⟨p, a⟩ => by
          apply Prod.ext
          · funext k; simp [extPrefix, k.2]
          · simp [extPrefix]
        right_inv := fun f => by
          funext k
          dsimp only [extPrefix]
          split_ifs with hk
          · rfl
          · congr 1; apply Fin.ext; have := k.2; dsimp only at hk ⊢; omega }
    have hmap : Ji.map e = ν.map (takePrefix (i.1 + 1) i.2) := by
      dsimp only [Ji]
      rw [PMF.map_comp]
      congr 1
      funext x
      exact extPrefix_takePrefix i x
    rw [← hmap]
    apply le_antisymm
    · rw [le_minEntropy_iff]
      intro y
      have heq : (Ji.map e) y = Ji (e.symm y) := by
        rw [PMF.map_apply, tsum_eq_single (e.symm y)]
        · simp
        · intro x hx
          have hne : y ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
          simp [hne]
      rw [heq]
      exact toReal_apply_le_rpow_neg_minEntropy Ji (e.symm y)
    · rw [le_minEntropy_iff]
      intro x
      have heq : (Ji.map e) (e x) = Ji x := by
        rw [PMF.map_apply, tsum_eq_single x]
        · simp
        · intro x' hx'
          have hne : e x ≠ e x' := fun h => hx' (e.injective h).symm
          simp [hne]
      rw [← heq]
      exact toReal_apply_le_rpow_neg_minEntropy (Ji.map e) (e x)
  rw [hfst_eq, hmin_eq] at hchain
  refine ⟨?_, hchain.2.2.2.1, hchain.2.2.1, hchain.2.2.2.2⟩
  intro x hx x' hx'
  have h1 := (hflat c i (by omega) x (Finset.mem_filter.mp hx).2).2.2
  have h2 := (hflat c i (by omega) x' (Finset.mem_filter.mp hx').2).2.2
  rw [hcond_eq x hx, hcond_eq x' hx']
  have hmul1 : (2 : ℝ) ^ (-(2 * δ)) *
      (2 : ℝ) ^ (-((((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ) - 1) * δ)) =
      (2 : ℝ) ^ (-((((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ) + 1) * δ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hmul2 : (2 : ℝ) ^ (2 * δ) *
      (2 : ℝ) ^ (-((((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ) + 1) * δ)) =
      (2 : ℝ) ^ (-((((c i).1.1 : ℝ) - ((c i).2.2.1 : ℝ) - 1) * δ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h2.2 (by positivity)).trans (hmul1.le.trans h1.1)
  · exact h1.2.trans (hmul2.symm.le.trans (mul_le_mul_of_nonneg_left h2.1 (by positivity)))

/-- **Corollary (`main.tex:1209-1226`)**: for any fixed bucket `B` whose prefix conditionals satisfy
the chain rule `|H̃_∞(X_i | X_{<i}, B) + H_∞(X_{<i} | B) - H_∞(X_{≤i} | B)| ≤ err`, telescoping
over `i = 0, ..., t - 1` yields `|∑ i, H̃_∞(X_i | X_{<i}, B) - H_∞(X | B)| ≤ t * err`. -/
theorem cor_strong_chain_rule_min {α : Type*} [Fintype α] {t : ℕ}
    (ν : PMF (Fin t → α)) {err : ℝ}
    (hstep : ∀ i : Fin t,
      |avgMinEntropy (ν.map fun x => (takePrefix i.1 i.2.le x, x i)) +
          minEntropy (ν.map (takePrefix i.1 i.2.le)) -
          minEntropy (ν.map (takePrefix (i.1 + 1) i.2))| ≤ err) :
    |(∑ i : Fin t, avgMinEntropy (ν.map fun x => (takePrefix i.1 i.2.le x, x i))) -
        minEntropy ν| ≤ (t : ℝ) * err := by
  have hprefix (k : ℕ) (hk : k ≤ t) :
      |(∑ j : Fin k, avgMinEntropy (ν.map fun x =>
          (takePrefix j.1 (lt_of_lt_of_le j.2 hk).le x, x ⟨j.1, lt_of_lt_of_le j.2 hk⟩))) -
          minEntropy (ν.map (takePrefix k hk))| ≤ (k : ℝ) * err := by
    induction k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, abs_neg, Nat.cast_zero, zero_mul]
      have h0 : minEntropy (ν.map (takePrefix 0 hk)) = 0 := by
        set hp := ν.map (takePrefix 0 hk)
        have h1 : ∀ u : Fin 0 → α, hp u = 1 := fun u => by
          have hsum := hp.tsum_coe
          rw [tsum_fintype, Finset.sum_eq_single u (fun v _ hne =>
            absurd (Subsingleton.elim v u) hne) (fun h => absurd (Finset.mem_univ u) h)] at hsum
          exact hsum
        obtain ⟨u, -, hu⟩ := two_rpow_neg_minEntropy_eq_sup hp
        rw [h1 u, ENNReal.toReal_one] at hu
        have hle1 : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ (-minEntropy hp) := by rw [Real.rpow_zero, hu]
        exact le_antisymm
          (by linarith [(Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle1])
          (minEntropy_nonneg hp)
      rw [h0, abs_zero]
    | succ k ih =>
      have hk_le : k ≤ t := Nat.le_of_succ_le hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last]
      have h1 := ih hk_le
      have h2 := hstep ⟨k, hk⟩
      set S_k := ∑ j : Fin k, avgMinEntropy (ν.map fun x =>
          (takePrefix j.1 (lt_of_lt_of_le j.2 hk_le).le x, x ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩))
      have htri : (S_k + avgMinEntropy (ν.map fun x => (takePrefix k hk_le x, x ⟨k, hk⟩))) -
            minEntropy (ν.map (takePrefix (k + 1) hk)) =
          (S_k - minEntropy (ν.map (takePrefix k hk_le))) +
          (avgMinEntropy (ν.map fun x => (takePrefix k hk_le x, x ⟨k, hk⟩)) +
            minEntropy (ν.map (takePrefix k hk_le)) -
            minEntropy (ν.map (takePrefix (k + 1) hk))) := by ring
      change |(S_k + _) - _| ≤ _; rw [htri]
      calc |(S_k - _) + _| ≤ |S_k - _| + |_| := abs_add_le _ _
        _ ≤ (k : ℝ) * err + err := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * err := by push_cast; ring
  have hfull := hprefix t le_rfl
  rwa [show ν.map (takePrefix t le_rfl) = ν from by
    rw [show takePrefix (α := α) t le_rfl = id from by funext x j; rfl, PMF.map_id]] at hfull

end Papers.arxiv_2510_17717
