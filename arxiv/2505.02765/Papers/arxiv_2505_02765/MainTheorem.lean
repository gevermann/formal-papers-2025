module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine El-Hayek, Robert Elsässer, Stefan
   Schmid, "An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in
   the Population Protocol Model", arXiv:2505.02765, https://arxiv.org/abs/2505.02765. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02765.Defs
public import Papers.arxiv_2505_02765.UndecidedBound
public import Papers.arxiv_2505_02765.OpinionGrowth
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bound Theorem for Plurality Consensus under USD (Theorem 3.5)

Formalization of the main theorem of `arXiv:2505.02765`, Section 3 (Theorem 3.5, L576–577),
together with a concrete biased initial-configuration witness matching the abstract (L120–121):

* `doubling_induction_bound`: finite-horizon doubling induction over `L` phases of length
  `τ ≤ kn / 14` keeping `Δ_{ij}(ℓ τ) ≤ 2^ℓ β` and `x_i(ℓ τ) ≤ 3n / (2k)`.
* `not_stabilizedBy_of_doubling_induction`: non-stabilization probability lower bound at any
  horizon `T ≤ L * τ`.
* `main_theorem_lower_bound_logb2` and `main_theorem_lower_bound`: for any `k = ω(1)` with
  `k = o(√n / log n)` and any initial configurations with maximum pairwise difference
  `O((√n / (k log n))^(1/4) √(n log n))`, USD does not stabilize in
  `(k / 25) * log (√n / (k log n))` parallel time (equivalently `(kn / 25) * log (√n / (k log n))`
  interactions) with probability at least `1 - n⁻³` (proved for both `log₂` and natural `log`).
* `exists_biased_initial_config_lower_bound`: concrete non-vacuity witness with
  `k(n) = ⌊n^(1/4)⌋` and initial majority bias `ω(√(n log n))` satisfying all hypotheses of
  `main_theorem_lower_bound`.
-/

public section

namespace Papers.arxiv_2505_02765

open Filter Asymptotics Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Finite-horizon doubling induction -/

private theorem trajState_take_eq {S : Type*} (s₀ : S) {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hab : a = b) (h : Fin N → S) :
    trajState s₀ a (Fin.take a ha h) = trajState s₀ b (Fin.take b hb h) := by
  subst hab
  rfl

/-- **Doubling induction** (`arXiv:2505.02765`, proof of Theorem 3.5, L582–593):
starting from `u(0) = 0` and initial pairwise differences bounded by `β ≥ 20 √(n log n)`, after
`L` phases of length `τ ≤ kn / 14` with `2^L β ≤ n / (16k)` and `L * τ ≤ n⁴`, with probability at
least `1 - (n⁻⁴ + L k² n⁻⁶)` the undecided count remains below `undecidedUpperBound n k`, all
pairwise differences at step `L * τ` are at most `2^L β`, and all opinion counts are at most
`3n / (2k)`. -/
theorem doubling_induction_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) / (220000 * Real.log (Fintype.card V : ℝ)))
    (c₀ : V → Option (Fin k)) (hc₀ : undecidedCount c₀ = 0)
    {β : ℝ}
    (hβ_lo : 20 * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ β)
    (hinit : ∀ a b : Fin k, (opinionDiff c₀ a b : ℝ) ≤ β)
    (L τ : ℕ)
    (hτ : (τ : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) / 14)
    (hL_cap : (2 : ℝ) ^ L * β ≤ (Fintype.card V : ℝ) / (16 * (k : ℝ)))
    (hLτ_n4 : L * τ ≤ Fintype.card V ^ 4) :
    1 - ((Fintype.card V : ℝ) ^ (-4 : ℤ) +
        (L : ℝ) * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (-6 : ℤ)) ≤
      ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure
        {h | (∀ (t : ℕ) (ht : t ≤ L * τ),
                (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤
                  undecidedUpperBound (Fintype.card V) k) ∧
              (∀ a b : Fin k,
                (opinionDiff (trajState c₀ (L * τ) h) a b : ℝ) ≤ (2 : ℝ) ^ L * β) ∧
              (∀ i : Fin k,
                (opinionCount (trajState c₀ (L * τ) h) i : ℝ) ≤
                  3 * (Fintype.card V : ℝ) / (2 * (k : ℝ)))}).toReal := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_lo
  set Good : Set (Fin (L * τ) → (V → Option (Fin k))) :=
    {h | (∀ (t : ℕ) (ht : t ≤ L * τ),
            (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤ undecidedUpperBound n k) ∧
          (∀ a b : Fin k,
            (opinionDiff (trajState c₀ (L * τ) h) a b : ℝ) ≤ (2 : ℝ) ^ L * β) ∧
          (∀ i : Fin k,
            (opinionCount (trajState c₀ (L * τ) h) i : ℝ) ≤ 3 * (n : ℝ) / (2 * (k : ℝ)))}
  have hcompl := toOuterMeasure_toReal_add_compl (usdProcess V (by omega) k c₀ (L * τ)) Good
  suffices hbad : ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure Goodᶜ).toReal ≤
      (n : ℝ) ^ (-4 : ℤ) + (L : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) by
    linarith
  set BadU : Set (Fin (L * τ) → (V → Option (Fin k))) :=
    {h | ∃ (t : ℕ) (ht : t ≤ L * τ),
      undecidedUpperBound n k ≤ (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ)}
  let PhaseFail (ℓ : ℕ) : Set (Fin (L * τ) → (V → Option (Fin k))) :=
    {h | ∃ hℓ : (ℓ + 1) * τ ≤ L * τ,
      (∀ (t : ℕ) (ht : t ≤ (ℓ + 1) * τ),
        (undecidedCount (trajState c₀ t (Fin.take t (ht.trans hℓ) h)) : ℝ) ≤
          undecidedUpperBound n k) ∧
      (∀ a b : Fin k,
        (opinionDiff (trajState c₀ (ℓ * τ)
          (Fin.take (ℓ * τ) ((Nat.mul_le_mul_right τ (Nat.le_succ ℓ)).trans hℓ) h)) a b : ℝ) ≤
          (2 : ℝ) ^ ℓ * β) ∧
      (∃ a b : Fin k,
        (2 : ℝ) ^ (ℓ + 1) * β ≤
          (opinionDiff (trajState c₀ ((ℓ + 1) * τ) (Fin.take ((ℓ + 1) * τ) hℓ h)) a b : ℝ))}
  have hcover : Goodᶜ ⊆ BadU ∪ ⋃ ℓ ∈ Finset.range L, PhaseFail ℓ := by
    intro h hnotG
    by_cases hbu : h ∈ BadU
    · exact Or.inl hbu
    · right
      have hgoodU : ∀ (t : ℕ) (ht : t ≤ L * τ),
          (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤ undecidedUpperBound n k := by
        intro t ht
        by_contra hlt
        push Not at hlt
        exact hbu ⟨t, ht, hlt.le⟩
      by_contra hnoPhase
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnoPhase
      have hind : ∀ (m : ℕ) (hm : m ≤ L),
          ∀ a b : Fin k,
            (opinionDiff (trajState c₀ (m * τ) (Fin.take (m * τ) (Nat.mul_le_mul_right τ hm) h))
              a b : ℝ) ≤ (2 : ℝ) ^ m * β := by
        intro m
        induction m with
        | zero =>
          intro _ a b
          have hst : trajState c₀ (0 * τ)
              (Fin.take (0 * τ) (Nat.mul_le_mul_right τ (Nat.zero_le L)) h) = c₀ := by
            rw [trajState_take_eq c₀ _ (Nat.zero_le _) (Nat.zero_mul τ) h, trajState_zero]
          rw [hst, pow_zero, one_mul]
          exact hinit a b
        | succ m ih =>
          intro hmL a b
          have hm_lt : m < L := Nat.lt_of_succ_le hmL
          have hprev := ih hm_lt.le
          by_contra hgt
          push Not at hgt
          refine hnoPhase m (Finset.mem_range.mpr hm_lt)
            ⟨Nat.mul_le_mul_right τ hmL, fun t ht => hgoodU t _, ?_, ⟨a, b, hgt.le⟩⟩
          exact hprev
      have hdiffL : ∀ a b : Fin k,
          (opinionDiff (trajState c₀ (L * τ) h) a b : ℝ) ≤ (2 : ℝ) ^ L * β := by
        intro a b
        have h1 := hind L le_rfl a b
        simpa [show Fin.take (L * τ) le_rfl h = h from funext fun _ => rfl] using h1
      have hcntL : ∀ i : Fin k,
          (opinionCount (trajState c₀ (L * τ) h) i : ℝ) ≤ 3 * (n : ℝ) / (2 * (k : ℝ)) := by
        intro i
        have h1 := opinionCount_le_card_div_add_of_diff_le (by omega) (trajState c₀ (L * τ) h)
          hdiffL i
        have h2 : (n : ℝ) / (k : ℝ) + (n : ℝ) / (16 * (k : ℝ)) ≤ 3 * (n : ℝ) / (2 * (k : ℝ)) := by
          have hdiff_pos : 3 * (n : ℝ) / (2 * (k : ℝ)) - ((n : ℝ) / (k : ℝ) +
              (n : ℝ) / (16 * (k : ℝ))) = 7 * (n : ℝ) / (16 * (k : ℝ)) := by
            field_simp [hk_pos.ne']; ring
          have hnn : 0 ≤ 7 * (n : ℝ) / (16 * (k : ℝ)) := by positivity
          linarith
        linarith
      exact hnotG ⟨hgoodU, hdiffL, hcntL⟩
  have hbadU_le : ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure BadU).toReal ≤
      (n : ℝ) ^ (-4 : ℤ) :=
    undecided_count_upper_bound_all_steps (by omega) (by omega)
      (small_sqrt_log_div_of_k_upper hn hk hk_upper) c₀ hc₀ (L * τ) hLτ_n4
  have hphase_le (ℓ : ℕ) (hℓ_mem : ℓ ∈ Finset.range L) :
      ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure (PhaseFail ℓ)).toReal ≤
        (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) := by
    have hℓ_lt : ℓ < L := Finset.mem_range.mp hℓ_mem
    have hℓ1_le : (ℓ + 1) * τ ≤ L * τ := Nat.mul_le_mul_right τ hℓ_lt
    have heq_add : (ℓ + 1) * τ = ℓ * τ + τ := Nat.succ_mul ℓ τ
    set α := (2 : ℝ) ^ (ℓ + 1) * β
    have hα_lo : 20 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ α := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
      have : β ≤ α := by dsimp only [α]; nlinarith
      exact hβ_lo.trans this
    have hα_cap : α ≤ (n : ℝ) / (16 * (k : ℝ)) := by
      have hpow_le : (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ L :=
        pow_le_pow_right₀ (by norm_num) hℓ_lt
      calc α = (2 : ℝ) ^ (ℓ + 1) * β := rfl
        _ ≤ (2 : ℝ) ^ L * β := mul_le_mul_of_nonneg_right hpow_le hβ_pos.le
        _ ≤ (n : ℝ) / (16 * (k : ℝ)) := hL_cap
    have hα_hi : α ≤ (n : ℝ) / (4 * (k : ℝ)) := by
      refine hα_cap.trans ?_
      exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
    have hα_drift : (1000 / 999 : ℝ) * (31 / 10 + 4 * (k : ℝ) * α / (n : ℝ)) ≤ 7 / 2 := by
      have h4 : 4 * (k : ℝ) * α / (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hn_pos]
        have h1 := (le_div_iff₀ (by positivity)).mp hα_cap
        linarith
      linarith
    have hbound := deltas_phase_bound_given_goodU hn hk hk_upper c₀ le_rfl (by norm_num)
      hα_lo hα_hi hα_drift (ℓ * τ) τ (by simpa [show (4 : ℝ) * (7 / 2) = 14 by norm_num] using hτ)
    let ShortFail : Set (Fin (ℓ * τ + τ) → (V → Option (Fin k))) :=
      {h' | (∀ (t : ℕ) (ht : t ≤ ℓ * τ + τ),
              (undecidedCount (trajState c₀ t (Fin.take t ht h')) : ℝ) ≤
                undecidedUpperBound n k) ∧
            (∀ a b : Fin k,
              (opinionDiff (trajState c₀ (ℓ * τ) (Fin.take (ℓ * τ) (Nat.le_add_right _ τ) h'))
                a b : ℝ) ≤ α / 2) ∧
            (∃ (s : ℕ) (hs : s ≤ τ), ∃ a b : Fin k,
              α ≤ (opinionDiff (trajState c₀ (ℓ * τ + s)
                (Fin.take (ℓ * τ + s) (Nat.add_le_add_left hs (ℓ * τ)) h')) a b : ℝ))}
    have hmap := usdProcess_map_take (V := V) (by omega) k c₀ (heq_add ▸ hℓ1_le)
    have hpre : PhaseFail ℓ ⊆ Fin.take (ℓ * τ + τ) (heq_add ▸ hℓ1_le) ⁻¹' ShortFail := by
      rintro h ⟨_, hU, hinitℓ, a, b, hab⟩
      refine ⟨?_, ?_, τ, le_rfl, a, b, ?_⟩
      · intro t ht
        have htk : Fin.take t ht (Fin.take (ℓ * τ + τ) (heq_add ▸ hℓ1_le) h) =
            Fin.take t (ht.trans (heq_add ▸ hℓ1_le)) h := funext fun _ => rfl
        rw [htk]
        exact hU t (heq_add.symm ▸ ht)
      · intro x y
        have htk : Fin.take (ℓ * τ) (Nat.le_add_right (ℓ * τ) τ)
            (Fin.take (ℓ * τ + τ) (heq_add ▸ hℓ1_le) h) =
            Fin.take (ℓ * τ) ((Nat.mul_le_mul_right τ (Nat.le_succ ℓ)).trans hℓ1_le) h :=
          funext fun _ => rfl
        rw [htk]
        have hhalf : α / 2 = (2 : ℝ) ^ ℓ * β := by dsimp only [α]; rw [pow_succ]; ring
        rw [hhalf]
        exact hinitℓ x y
      · have hst : trajState c₀ (ℓ * τ + τ)
            (Fin.take (ℓ * τ + τ) (Nat.add_le_add_left le_rfl (ℓ * τ))
              (Fin.take (ℓ * τ + τ) (heq_add ▸ hℓ1_le) h)) =
            trajState c₀ ((ℓ + 1) * τ) (Fin.take ((ℓ + 1) * τ) hℓ1_le h) := by
          have htk : Fin.take (ℓ * τ + τ) (Nat.add_le_add_left le_rfl (ℓ * τ))
              (Fin.take (ℓ * τ + τ) (heq_add ▸ hℓ1_le) h) =
              Fin.take (ℓ * τ + τ) (heq_add ▸ hℓ1_le) h := funext fun _ => rfl
          rw [htk]
          exact trajState_take_eq c₀ _ _ heq_add.symm h
        rw [hst]
        exact hab
    have hpush : ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure (PhaseFail ℓ)).toReal ≤
        ((usdProcess V (by omega) k c₀ (ℓ * τ + τ)).toOuterMeasure ShortFail).toReal := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      exact toOuterMeasure_toReal_mono _ hpre
    exact hpush.trans hbound
  have hunion1 :
      ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure Goodᶜ).toReal ≤
        ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure BadU).toReal +
          ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure
            (⋃ ℓ ∈ Finset.range L, PhaseFail ℓ)).toReal := by
    have h1 := (MeasureTheory.measure_mono hcover).trans
      (MeasureTheory.measure_union_le
        (μ := (usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure) BadU _)
    exact ENNReal.toReal_le_add h1 (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have hunion2 :
      ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure
        (⋃ ℓ ∈ Finset.range L, PhaseFail ℓ)).toReal ≤
        (L : ℝ) * ((k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ)) := by
    calc ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure _).toReal
        ≤ ∑ ℓ ∈ Finset.range L,
            ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure (PhaseFail ℓ)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le _ _ _
      _ ≤ ∑ _ℓ ∈ Finset.range L, (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) :=
          Finset.sum_le_sum hphase_le
      _ = (L : ℝ) * ((k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ)) := by simp
  linarith

/-- Non-stabilization probability lower bound at any horizon `T ≤ L * τ` derived from
`doubling_induction_bound`. -/
theorem not_stabilizedBy_of_doubling_induction {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) / (220000 * Real.log (Fintype.card V : ℝ)))
    (c₀ : V → Option (Fin k)) (hc₀ : undecidedCount c₀ = 0)
    {β : ℝ}
    (hβ_lo : 20 * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ β)
    (hinit : ∀ a b : Fin k, (opinionDiff c₀ a b : ℝ) ≤ β)
    (L τ T : ℕ)
    (hτ : (τ : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) / 14)
    (hL_cap : (2 : ℝ) ^ L * β ≤ (Fintype.card V : ℝ) / (16 * (k : ℝ)))
    (hLτ_n4 : L * τ ≤ Fintype.card V ^ 4)
    (hT_le : T ≤ L * τ) :
    1 - ((Fintype.card V : ℝ) ^ (-4 : ℤ) +
        (L : ℝ) * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (-6 : ℤ)) ≤
      ((usdProcess V (by omega) k c₀ T).toOuterMeasure
        {h | ¬ StabilizedBy c₀ T h}).toReal := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_ge : (805 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall := small_sqrt_log_div_of_k_upper hn hk hk_upper
  have hu_lt_n : undecidedUpperBound n k < (n : ℝ) :=
    (undecidedUpperBound_le_twothirds (by omega) (by omega) hsmall).trans_lt (by linarith)
  have hx_lt_n : 3 * (n : ℝ) / (2 * (k : ℝ)) < (n : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hbound := doubling_induction_bound hn hk hk_upper c₀ hc₀ hβ_lo hinit L τ hτ hL_cap hLτ_n4
  set GoodL : Set (Fin (L * τ) → (V → Option (Fin k))) :=
    {h | (∀ (t : ℕ) (ht : t ≤ L * τ),
            (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤ undecidedUpperBound n k) ∧
          (∀ a b : Fin k,
            (opinionDiff (trajState c₀ (L * τ) h) a b : ℝ) ≤ (2 : ℝ) ^ L * β) ∧
          (∀ i : Fin k,
            (opinionCount (trajState c₀ (L * τ) h) i : ℝ) ≤ 3 * (n : ℝ) / (2 * (k : ℝ)))}
  have hsub : GoodL ∩ (usdProcess V (by omega) k c₀ (L * τ)).support ⊆
      Fin.take T hT_le ⁻¹' {h' | ¬ StabilizedBy c₀ T h'} := by
    intro h ⟨⟨hU, _, hX⟩, hsupp⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    intro hstabT
    have hstabL : StabilizedBy c₀ (L * τ) h := stabilizedBy_mono hT_le hstabT
    have huL : undecidedCount (trajState c₀ (L * τ) h) < n := by
      have h1 := hU (L * τ) le_rfl
      have hself : Fin.take (L * τ) le_rfl h = h := funext fun _ => rfl
      rw [hself] at h1
      have h2 : (undecidedCount (trajState c₀ (L * τ) h) : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 hu_lt_n
      exact_mod_cast h2
    have hxL : ∀ i : Fin k, opinionCount (trajState c₀ (L * τ) h) i < n := by
      intro i
      have h1 : (opinionCount (trajState c₀ (L * τ) h) i : ℝ) < (n : ℝ) :=
        lt_of_le_of_lt (hX i) hx_lt_n
      exact_mod_cast h1
    exact not_stabilizedBy_of_not_isStableConfig (by omega) hsupp
      (not_isStableConfig_of_counts_lt (by omega) huL hxL) hstabL
  have heq_supp : (usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure GoodL =
      (usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure
        (GoodL ∩ (usdProcess V (by omega) k c₀ (L * τ)).support) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun h => ?_
    by_cases hs : h ∈ (usdProcess V (by omega) k c₀ (L * τ)).support
    · by_cases hg : h ∈ GoodL <;> simp [hg, hs]
    · have h0 := ((usdProcess V (by omega) k c₀ (L * τ)).apply_eq_zero_iff h).mpr hs
      by_cases hg : h ∈ GoodL <;> simp [hg, hs, h0]
  have hmap := usdProcess_map_take (V := V) (by omega) k c₀ hT_le
  have hle : ((usdProcess V (by omega) k c₀ (L * τ)).toOuterMeasure GoodL).toReal ≤
      ((usdProcess V (by omega) k c₀ T).toOuterMeasure {h | ¬ StabilizedBy c₀ T h}).toReal := by
    rw [heq_supp, ← hmap, PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_toReal_mono _ hsub
  exact hbound.trans hle

/-! ### Theorem 3.5: Main Lower Bound Theorem (`main.tex:576-577`) -/

/-- **Theorem 3.5 (base-2 logarithm form)** (`arXiv:2505.02765`, Section 3):
for any `k = ω(1)` with `k = o(√n / log n)` and any initial configurations whose maximum pairwise
difference is `O((√n / (k log n))^(1/4) √(n log n))`, the Undecided State Dynamics does not
stabilize within `(kn / 25) log₂ (√n / (k log n))` interactions (equivalently
`(k / 25) log₂ (√n / (k log n))` parallel time) with probability at least `1 - n⁻³`. -/
theorem main_theorem_lower_bound_logb2
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (k : ℕ → ℕ)
    (hk_omega : Tendsto (fun n => (k n : ℝ)) atTop atTop)
    (hk_littleo : (fun n => (k n : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ) / Real.log (n : ℝ))
    (x₀ : ∀ n, V n → Fin (k n))
    (hbias : (fun n => (maxOpinionDiff (initConfig (x₀ n)) : ℝ)) =O[atTop]
      fun n => (Real.sqrt (n : ℝ) / ((k n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :
    ∀ᶠ n in atTop, ∀ (hn : 2 ≤ Fintype.card (V n)),
      let T : ℕ := Nat.floor (((k n : ℝ) * (n : ℝ) / 25) *
        Real.logb 2 (Real.sqrt (n : ℝ) / ((k n : ℝ) * Real.log (n : ℝ))))
      1 - (n : ℝ) ^ (-3 : ℤ) ≤
        ((usdProcess (V n) hn (k n) (initConfig (x₀ n)) T).toOuterMeasure
          {h | ¬ StabilizedBy (initConfig (x₀ n)) T h}).toReal := by
  obtain ⟨C, hC_ev⟩ := hbias.bound
  set C' := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_log_atTop : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    (Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [Filter.eventually_ge_atTop (max b 0 ^ 2)] with x hx
      have h1 : max b 0 ≤ Real.sqrt x :=
        (Real.le_sqrt (le_max_right b 0) (le_trans (sq_nonneg _) hx)).mpr hx
      exact (le_max_left b 0).trans h1).comp hlog_atTop
  have hev_n : ∀ᶠ n : ℕ in atTop, 1000 ≤ n := eventually_ge_atTop 1000
  have hev_k : ∀ᶠ n : ℕ in atTop, (805 : ℝ) ≤ (k n : ℝ) :=
    hk_omega.eventually (eventually_ge_atTop (805 : ℝ))
  have hev_k_small : ∀ᶠ n : ℕ in atTop,
      ‖(k n : ℝ)‖ ≤ (1 / 220000 : ℝ) * ‖Real.sqrt (n : ℝ) / Real.log (n : ℝ)‖ :=
    hk_littleo.bound (by norm_num : (0 : ℝ) < 1 / 220000)
  have hev_sqrtlog : ∀ᶠ n : ℕ in atTop, 32 * C' ≤ Real.sqrt (Real.log (n : ℝ)) :=
    hsqrt_log_atTop.eventually (eventually_ge_atTop (32 * C'))
  filter_upwards [hev_n, hev_k, hev_k_small, hC_ev, hev_sqrtlog] with
    n hn hkR hko hC_n hsqrtlog
  intro hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hk_ge : 805 ≤ k n := by exact_mod_cast hkR
  have hk_pos : (0 : ℝ) < k n := by linarith
  have hk_upper : (k n : ℝ) ≤ Real.sqrt (n : ℝ) / (220000 * Real.log (n : ℝ)) := by
    rw [Real.norm_of_nonneg hk_pos.le, Real.norm_of_nonneg (by positivity)] at hko
    linarith [show (1 / 220000 : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) =
      Real.sqrt (n : ℝ) / (220000 * Real.log (n : ℝ)) by ring]
  set R := Real.sqrt (n : ℝ) / ((k n : ℝ) * Real.log (n : ℝ))
  have hR_ge : (220000 : ℝ) ≤ R := by
    dsimp only [R]
    rw [le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity)).mp hk_upper
    linarith
  have hR_pos : 0 < R := by linarith
  set β := C' * (R ^ ((1 : ℝ) / 4) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
  have hR_quarter : (20 : ℝ) ≤ R ^ ((1 : ℝ) / 4) := by
    have h20 : (20 : ℝ) ^ (4 : ℕ) ≤ R := by norm_num; linarith
    have h1 : ((20 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ R ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by simpa using h20) (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    simpa using h1
  have hβ_lo : 20 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ β := by
    dsimp only [β]
    have hC1 : (1 : ℝ) ≤ C' := le_max_right C 1
    have h1 : (20 : ℝ) ≤ C' * R ^ ((1 : ℝ) / 4) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)))
    linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_lo
  have hinit : ∀ a b : Fin (k n), (opinionDiff (initConfig (x₀ n)) a b : ℝ) ≤ β := by
    intro a b
    have h1 : (opinionDiff (initConfig (x₀ n)) a b : ℝ) ≤
        (maxOpinionDiff (initConfig (x₀ n)) : ℝ) := by
      exact_mod_cast opinionDiff_le_maxOpinionDiff (initConfig (x₀ n)) a b
    have h2 : (maxOpinionDiff (initConfig (x₀ n)) : ℝ) ≤ β := by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hC_n
      have hC_le : C ≤ C' := le_max_left C 1
      exact hC_n.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
    exact h1.trans h2
  -- Identity: (√(log n) / (16 C')) * R^(3/4) * β = n / (16 k)
  have hratio_id : (Real.sqrt (Real.log (n : ℝ)) / (16 * C')) * R ^ ((3 : ℝ) / 4) * β =
      (n : ℝ) / (16 * (k n : ℝ)) := by
    dsimp only [β]
    have hrpow : R ^ ((3 : ℝ) / 4) * R ^ ((1 : ℝ) / 4) = R := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hsqrt_prod : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
        Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      rw [← Real.sqrt_mul (by linarith), show Real.log (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * (Real.log (n : ℝ)) ^ 2 by ring, Real.sqrt_mul hn_pos.le,
        Real.sqrt_sq (by linarith)]
    calc (Real.sqrt (Real.log (n : ℝ)) / (16 * C')) * R ^ ((3 : ℝ) / 4) *
            (C' * (R ^ ((1 : ℝ) / 4) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
        = (1 / 16 : ℝ) * (R ^ ((3 : ℝ) / 4) * R ^ ((1 : ℝ) / 4)) *
            (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
          field_simp [hC'_pos.ne']
      _ = (1 / 16 : ℝ) * R * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
          rw [hrpow, hsqrt_prod]
      _ = (n : ℝ) / (16 * (k n : ℝ)) := by
          dsimp only [R]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hk_pos.ne', (show Real.log (n : ℝ) ≠ 0 by linarith)]
          linarith
  have h2R34_le : 2 * R ^ ((3 : ℝ) / 4) * β ≤ (n : ℝ) / (16 * (k n : ℝ)) := by
    have h2_le : (2 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) / (16 * C') := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hmul := mul_le_mul_of_nonneg_right h2_le
      (mul_nonneg (Real.rpow_nonneg hR_pos.le ((3 : ℝ) / 4)) hβ_pos.le)
    linarith
  set L : ℕ := Nat.floor (Real.logb 2 (2 * R ^ ((3 : ℝ) / 4)))
  set τ : ℕ := Nat.floor ((k n : ℝ) * (n : ℝ) / 14)
  have hlogb_nn : 0 ≤ Real.logb 2 (2 * R ^ ((3 : ℝ) / 4)) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ R ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have h2L_le : (2 : ℝ) ^ L ≤ 2 * R ^ ((3 : ℝ) / 4) := by
    have hfl : (L : ℝ) ≤ Real.logb 2 (2 * R ^ ((3 : ℝ) / 4)) := Nat.floor_le hlogb_nn
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
    exact hpow
  have hL_cap : (2 : ℝ) ^ L * β ≤ (n : ℝ) / (16 * (k n : ℝ)) :=
    (mul_le_mul_of_nonneg_right h2L_le hβ_pos.le).trans h2R34_le
  have hτ_le : (τ : ℝ) ≤ (k n : ℝ) * (n : ℝ) / 14 := Nat.floor_le (by positivity)
  have hL_le_n : (L : ℝ) ≤ (n : ℝ) := by
    have h2L_le_n : (2 : ℝ) ^ L ≤ (n : ℝ) := by
      have h1 : (2 : ℝ) ^ L ≤ (n : ℝ) / (16 * (k n : ℝ) * β) := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity)).mp hL_cap
        linarith
      have hβ1 : (1 : ℝ) ≤ β := by
        have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          Real.one_le_sqrt.mpr (by nlinarith)
        linarith
      have hden : (1 : ℝ) ≤ 16 * (k n : ℝ) * β := by nlinarith
      exact h1.trans (div_le_self hn_pos.le hden)
    have hL_lt_2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    exact hL_lt_2L.trans h2L_le_n
  have hk_le_sqrt : (k n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 := (le_div_iff₀ (by positivity)).mp hk_upper; nlinarith
  have hk_sq_le_n : (k n : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h1 := pow_le_pow_left₀ hk_pos.le hk_le_sqrt 2
    rwa [Real.sq_sqrt hn_pos.le] at h1
  have hk_le_n : (k n : ℝ) ≤ (n : ℝ) := by
    have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    exact hk_le_sqrt.trans ((Real.sqrt_le_left hn_pos.le).mpr (by nlinarith))
  have hLτ_n4 : L * τ ≤ n ^ 4 := by
    have hR : ((L * τ : ℕ) : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ) := by
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hτ_le_n2 : (τ : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hkn : (k n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          calc (k n : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hk_le_n hn_pos.le
            _ = (n : ℝ) ^ 2 := by ring
        linarith
      have h1 : (L : ℝ) * (τ : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul hL_le_n hτ_le_n2 (Nat.cast_nonneg τ) hn_pos.le
      calc (L : ℝ) * (τ : ℝ)
          ≤ (n : ℝ) * (n : ℝ) ^ 2 := h1
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn1
        _ = (n : ℝ) ^ 4 := by ring
    exact_mod_cast hR
  -- Show T ≤ L * τ
  set T : ℕ := Nat.floor (((k n : ℝ) * (n : ℝ) / 25) * Real.logb 2 R)
  have hL_ge : (3 / 4 : ℝ) * Real.logb 2 R ≤ (L : ℝ) := by
    have hfl : Real.logb 2 (2 * R ^ ((3 : ℝ) / 4)) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    have hlogb_eq : Real.logb 2 (2 * R ^ ((3 : ℝ) / 4)) =
        1 + (3 / 4 : ℝ) * Real.logb 2 R := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos hR_pos]
    linarith
  have hτ_ge : (k n : ℝ) * (n : ℝ) / 15 ≤ (τ : ℝ) := by
    have hfl : (k n : ℝ) * (n : ℝ) / 14 - 1 < (τ : ℝ) := Nat.sub_one_lt_floor _
    have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have hkn_big : (210 : ℝ) ≤ (k n : ℝ) * (n : ℝ) := by
      calc (210 : ℝ) ≤ 805 * 1000 := by norm_num
        _ ≤ (k n : ℝ) * (n : ℝ) := mul_le_mul hkR hn1000 (by norm_num) hk_pos.le
    linarith
  have hT_le_Lτ : T ≤ L * τ := by
    have hlogbR_nn : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) (by linarith)
    have hTR : ((k n : ℝ) * (n : ℝ) / 25) * Real.logb 2 R ≤ ((L * τ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hprod : ((3 / 4 : ℝ) * Real.logb 2 R) * ((k n : ℝ) * (n : ℝ) / 15) ≤
          (L : ℝ) * (τ : ℝ) :=
        mul_le_mul hL_ge hτ_ge (by positivity) (Nat.cast_nonneg L)
      have heq : ((3 / 4 : ℝ) * Real.logb 2 R) * ((k n : ℝ) * (n : ℝ) / 15) =
          ((k n : ℝ) * (n : ℝ) / 20) * Real.logb 2 R := by ring
      rw [heq] at hprod
      have h20 : ((k n : ℝ) * (n : ℝ) / 25) * Real.logb 2 R ≤
          ((k n : ℝ) * (n : ℝ) / 20) * Real.logb 2 R :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)) hlogbR_nn
      exact h20.trans hprod
    exact Nat.floor_le_of_le hTR
  -- Apply not_stabilizedBy_of_doubling_induction and simplify error term ≤ n⁻³
  have hcard_n := hcard n
  have hmain := not_stabilizedBy_of_doubling_induction (V := V n)
    (by omega) hk_ge (by simpa [hcard_n] using hk_upper)
    (initConfig (x₀ n)) (undecidedCount_initConfig (x₀ n))
    (by simpa [hcard_n] using hβ_lo) hinit L τ T
    (by simpa [hcard_n] using hτ_le) (by simpa [hcard_n] using hL_cap)
    (by simpa [hcard_n] using hLτ_n4) hT_le_Lτ
  simp only [hcard_n] at hmain
  have herr : (n : ℝ) ^ (-4 : ℤ) + (L : ℝ) * (k n : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) ≤
      (n : ℝ) ^ (-3 : ℤ) := by
    have hterm2 : (L : ℝ) * (k n : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) ≤ (n : ℝ) ^ (-4 : ℤ) := by
      have hLk : (L : ℝ) * (k n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have h1 := mul_le_mul hL_le_n hk_sq_le_n (sq_nonneg _) hn_pos.le
        linarith
      calc (L : ℝ) * (k n : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ)
          ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) :=
            mul_le_mul_of_nonneg_right hLk (zpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-4 : ℤ) := by
            rw [← zpow_natCast (n : ℝ) 2, ← zpow_add₀ hn_pos.ne']; norm_num
    have h2n4 : 2 * (n : ℝ) ^ (-4 : ℤ) ≤ (n : ℝ) ^ (-3 : ℤ) := by
      have hrel : (n : ℝ) ^ (-3 : ℤ) = (n : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
        conv_lhs => rw [show (-3 : ℤ) = 1 + (-4 : ℤ) by norm_num]
        rw [zpow_add₀ hn_pos.ne', zpow_one]
      rw [hrel]
      have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      exact mul_le_mul_of_nonneg_right hn2R (zpow_nonneg hn_pos.le _)
    linarith
  exact (by linarith : 1 - (n : ℝ) ^ (-3 : ℤ) ≤
    1 - ((n : ℝ) ^ (-4 : ℤ) + (L : ℝ) * (k n : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ))).trans hmain

/-- **Theorem 3.5 (natural logarithm form)** (`arXiv:2505.02765`, Section 3, L576–577):
for any `k = ω(1)` with `k = o(√n / log n)` and any initial configurations whose maximum pairwise
difference is `O((√n / (k log n))^(1/4) √(n log n))`, the Undecided State Dynamics does not
stabilize within `(kn / 25) log (√n / (k log n))` interactions (equivalently
`(k / 25) log (√n / (k log n))` parallel time) with probability at least `1 - n⁻³`. -/
theorem main_theorem_lower_bound
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (k : ℕ → ℕ)
    (hk_omega : Tendsto (fun n => (k n : ℝ)) atTop atTop)
    (hk_littleo : (fun n => (k n : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ) / Real.log (n : ℝ))
    (x₀ : ∀ n, V n → Fin (k n))
    (hbias : (fun n => (maxOpinionDiff (initConfig (x₀ n)) : ℝ)) =O[atTop]
      fun n => (Real.sqrt (n : ℝ) / ((k n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :
    ∀ᶠ n in atTop, ∀ (hn : 2 ≤ Fintype.card (V n)),
      let T : ℕ := Nat.floor (((k n : ℝ) * (n : ℝ) / 25) *
        Real.log (Real.sqrt (n : ℝ) / ((k n : ℝ) * Real.log (n : ℝ))))
      1 - (n : ℝ) ^ (-3 : ℤ) ≤
        ((usdProcess (V n) hn (k n) (initConfig (x₀ n)) T).toOuterMeasure
          {h | ¬ StabilizedBy (initConfig (x₀ n)) T h}).toReal := by
  have hlog2 := main_theorem_lower_bound_logb2 V hcard k hk_omega hk_littleo x₀ hbias
  have hev_n : ∀ᶠ n : ℕ in atTop, 1000 ≤ n := eventually_ge_atTop 1000
  have hev_k : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (k n : ℝ) :=
    hk_omega.eventually (eventually_ge_atTop (1 : ℝ))
  have hev_k_small : ∀ᶠ n : ℕ in atTop,
      ‖(k n : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖Real.sqrt (n : ℝ) / Real.log (n : ℝ)‖ :=
    hk_littleo.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlog2, hev_n, hev_k, hev_k_small] with n h2 hn hk1 hko
  intro hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hk_pos : (0 : ℝ) < k n := by linarith
  set R := Real.sqrt (n : ℝ) / ((k n : ℝ) * Real.log (n : ℝ))
  have hR_ge2 : (2 : ℝ) ≤ R := by
    rw [Real.norm_of_nonneg hk_pos.le, Real.norm_of_nonneg (by positivity)] at hko
    dsimp only [R]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (k n : ℝ) * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hko (by linarith : 0 ≤ Real.log (n : ℝ))
      have hrhs : (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
          (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
        field_simp [show Real.log (n : ℝ) ≠ 0 by linarith]
      linarith
    linarith
  have hlog_le_logb : Real.log R ≤ Real.logb 2 R := by
    rw [Real.logb]
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  set T₁ := Nat.floor (((k n : ℝ) * (n : ℝ) / 25) * Real.log R)
  set T₂ := Nat.floor (((k n : ℝ) * (n : ℝ) / 25) * Real.logb 2 R)
  have hT_le : T₁ ≤ T₂ := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_le_logb (by positivity))
  have hmap := usdProcess_map_take (V := V n) hn2 (k n) (initConfig (x₀ n)) hT_le
  have hsub : {h : Fin T₂ → (V n → Option (Fin (k n))) |
        ¬ StabilizedBy (initConfig (x₀ n)) T₂ h} ⊆
      Fin.take T₁ hT_le ⁻¹' {h' | ¬ StabilizedBy (initConfig (x₀ n)) T₁ h'} := by
    intro h hnot2 hstab1
    exact hnot2 (stabilizedBy_mono hT_le hstab1)
  refine (h2 hn2).trans ?_
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  exact toOuterMeasure_toReal_mono _ hsub

/-! ### Concrete biased initial-configuration witness (Abstract L120–121) -/

/-- Concrete number of opinions `k(n) = max 1 ⌊n^(1/4)⌋`, satisfying `k = ω(1)` and
`k = o(√n / log n)`. -/
noncomputable def witnessK (n : ℕ) : ℕ :=
  max 1 (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)))

/-- `witnessK n` is always at least `1`. -/
theorem witnessK_pos (n : ℕ) : 0 < witnessK n :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Target additive majority bias `d(n) = ⌊(√n / (k(n) log n))^(1/8) √(n log n)⌋` for the
concrete witness, satisfying `d(n) = ω(√(n log n))` and
`d(n) = O((√n / (k log n))^(1/4) √(n log n))`. -/
noncomputable def witnessBias (n : ℕ) : ℕ :=
  Nat.floor ((Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 8) *
    Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))

/-- Concrete initial opinion assignment on `Fin n` with `witnessK n` opinions: the first
`witnessBias n` agents hold opinion `0`, and the remaining agents cycle uniformly across all
`witnessK n` opinions, producing majority advantage `witnessBias n ± 1`. -/
noncomputable def witnessInitConfig (n : ℕ) : Fin n → Fin (witnessK n) :=
  fun v =>
    if v.1 < witnessBias n then ⟨0, witnessK_pos n⟩
    else ⟨(v.1 - witnessBias n) % witnessK n, Nat.mod_lt _ (witnessK_pos n)⟩

private theorem witnessInitConfig_of_lt {n : ℕ} {v : Fin n} (hv : v.1 < witnessBias n) :
    witnessInitConfig n v = ⟨0, witnessK_pos n⟩ := by
  simp [witnessInitConfig, hv]

private theorem witnessInitConfig_of_not_lt {n : ℕ} {v : Fin n} (hv : ¬ v.1 < witnessBias n) :
    witnessInitConfig n v =
      ⟨(v.1 - witnessBias n) % witnessK n, Nat.mod_lt _ (witnessK_pos n)⟩ := by
  simp [witnessInitConfig, hv]

private theorem card_mod_range_bounds (m k : ℕ) (hk : 0 < k) (j : Fin k) :
    m / k ≤ (Finset.univ.filter fun u : Fin m => u.1 % k = j.1).card ∧
      (Finset.univ.filter fun u : Fin m => u.1 % k = j.1).card ≤ m / k + 1 := by
  let S := Finset.univ.filter fun u : Fin m => u.1 % k = j.1
  let f : ℕ → ℕ := fun q => q * k + j.1
  have hf_inj : Function.Injective f := fun q₁ q₂ h => by
    dsimp only [f] at h
    have hmul : q₁ * k = q₂ * k := by omega
    exact Nat.eq_of_mul_eq_mul_right hk hmul
  have hcard_range (r : ℕ) : (Finset.image f (Finset.range r)).card = r := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hlower : Finset.image f (Finset.range (m / k)) ⊆ S.image Fin.val := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hq_lt : q < m / k := Finset.mem_range.mp hq
    have hx_lt : q * k + j.1 < m := by
      have h1 : (q + 1) * k ≤ (m / k) * k := Nat.mul_le_mul_right k hq_lt
      have h2 : (m / k) * k ≤ m := Nat.div_mul_le_self m k
      have h3 : q * k + j.1 < (q + 1) * k := by rw [Nat.succ_mul]; omega
      omega
    refine Finset.mem_image.mpr ⟨⟨q * k + j.1, hx_lt⟩, ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hupper : S.image Fin.val ⊆ Finset.image f (Finset.range (m / k + 1)) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hmod : u.1 % k = j.1 := (Finset.mem_filter.mp hu).2
    refine Finset.mem_image.mpr ⟨u.1 / k, Finset.mem_range.mpr ?_, ?_⟩
    · have hlt : u.1 / k < m / k + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right u.isLt.le)
      exact hlt
    · dsimp only [f]
      have hdiv := Nat.div_add_mod u.1 k
      rw [hmod] at hdiv
      linarith
  have hS_eq : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm
  rw [hS_eq]
  constructor
  · rw [← hcard_range (m / k)]
    exact Finset.card_le_card hlower
  · rw [← hcard_range (m / k + 1)]
    exact Finset.card_le_card hupper

/-- Exact opinion-count bounds for `witnessInitConfig n` when `witnessBias n ≤ n`: opinion `0`
leads every other opinion by at least `witnessBias n - 1` and at most `witnessBias n + 1`, and
`maxOpinionDiff ≤ witnessBias n + 1`. -/
theorem witnessInitConfig_counts {n : ℕ} (hd : witnessBias n ≤ n) :
    maxOpinionDiff (initConfig (witnessInitConfig n)) ≤ witnessBias n + 1 ∧
      ∀ j : Fin (witnessK n), j.1 ≠ 0 →
        (witnessBias n : ℤ) - 1 ≤
          opinionDiff (initConfig (witnessInitConfig n)) ⟨0, witnessK_pos n⟩ j := by
  set k := witnessK n
  set d := witnessBias n
  have hk_pos : 0 < k := witnessK_pos n
  let m := n - d
  have hcount_eq (j : Fin k) :
      opinionCount (initConfig (witnessInitConfig n)) j =
        (if j.1 = 0 then d else 0) +
          (Finset.univ.filter fun u : Fin m => u.1 % k = j.1).card := by
    rw [opinionCount_initConfig]
    let A := Finset.univ.filter fun v : Fin n => witnessInitConfig n v = j
    have hA_eq : A = (Finset.univ.filter fun v : Fin n => v.1 < d ∧ witnessInitConfig n v = j) ∪
        (Finset.univ.filter fun v : Fin n => d ≤ v.1 ∧ witnessInitConfig n v = j) := by
      ext v
      simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; by_cases hlt : v.1 < d <;> [exact Or.inl ⟨hlt, hv⟩; exact Or.inr ⟨by omega, hv⟩]
      · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin n => v.1 < d ∧ witnessInitConfig n v = j)
        (Finset.univ.filter fun v : Fin n => d ≤ v.1 ∧ witnessInitConfig n v = j) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    change A.card = _
    rw [hA_eq, Finset.card_union_of_disjoint hdisj]
    congr 1
    · by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0]
        have hj_eq : j = ⟨0, hk_pos⟩ := Fin.ext hj0
        refine (Finset.card_bij (fun (v : Fin n) _ => v.1) ?_ ?_ ?_).trans (Finset.card_range d)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_range.mpr hv.1
        · intro v₁ _ v₂ _ heq; exact Fin.ext heq
        · intro x hx
          have hxd : x < d := Finset.mem_range.mp hx
          refine ⟨⟨x, lt_of_lt_of_le hxd hd⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hxd, ?_⟩
          rw [witnessInitConfig_of_lt hxd, hj_eq]
      · rw [ite_eq_right hj0]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ ⟨hlt, heq⟩
        rw [witnessInitConfig_of_lt hlt] at heq
        exact hj0 (congrArg Fin.val heq).symm
    · refine Finset.card_bij (fun v hv => ⟨v.1 - d, by
          have hge := (Finset.mem_filter.mp hv).2.1
          omega⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hnot : ¬ v.1 < d := by omega
        have heq := hv.2
        rw [witnessInitConfig_of_not_lt hnot] at heq
        exact congrArg Fin.val heq
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (Finset.mem_filter.mp hv₁).2.1
        have h2 := (Finset.mem_filter.mp hv₂).2.1
        have hval : v₁.1 - d = v₂.1 - d := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨⟨d + u.1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have hnot : ¬ d + u.1 < d := by omega
          rw [witnessInitConfig_of_not_lt hnot]
          exact Fin.ext (by dsimp only [d, k]; simpa [Nat.add_sub_cancel_left] using hu)
        · exact Fin.ext (by simp)
  constructor
  · rw [maxOpinionDiff_le_iff]
    intro a b
    rw [opinionDiff_eq_sub, hcount_eq a, hcount_eq b]
    have ha := card_mod_range_bounds m k hk_pos a
    have hb := card_mod_range_bounds m k hk_pos b
    split_ifs <;> omega
  · intro j hj0
    rw [opinionDiff_eq_sub, hcount_eq ⟨0, hk_pos⟩, hcount_eq j]
    have h0 := card_mod_range_bounds m k hk_pos ⟨0, hk_pos⟩
    have hj := card_mod_range_bounds m k hk_pos j
    dsimp only at h0 ⊢
    split_ifs <;> omega

/-- **Concrete existential lower-bound witness** (`arXiv:2505.02765`, Abstract L120–121):
there exist `k = ω(1)` with `k = o(√n / log n)` (namely `witnessK n = max 1 ⌊n^(1/4)⌋`) and
explicit initial configurations `witnessInitConfig n` whose majority bias exceeds `C √(n log n)`
for every constant `C` (i.e. `Δ = ω(√(n log n))`), such that USD fails to stabilize in
`(kn / 25) log (√n / (k log n))` interactions with probability at least `1 - n⁻³`. -/
theorem exists_biased_initial_config_lower_bound :
    Tendsto (fun n => (witnessK n : ℝ)) atTop atTop ∧
    ((fun n => (witnessK n : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ) / Real.log (n : ℝ)) ∧
    (∀ C : ℝ, ∀ᶠ n in atTop, ∀ j : Fin (witnessK n), j.1 ≠ 0 →
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        (opinionDiff (initConfig (witnessInitConfig n)) ⟨0, witnessK_pos n⟩ j : ℝ)) ∧
    (∀ᶠ n in atTop, ∀ (hn : 2 ≤ Fintype.card (Fin n)),
      let T : ℕ := Nat.floor (((witnessK n : ℝ) * (n : ℝ) / 25) *
        Real.log (Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))))
      1 - (n : ℝ) ^ (-3 : ℤ) ≤
        ((usdProcess (Fin n) hn (witnessK n) (initConfig (witnessInitConfig n)) T).toOuterMeasure
          {h | ¬ StabilizedBy (initConfig (witnessInitConfig n)) T h}).toReal) := by
  have hrpow_quarter : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hk_omega : Tendsto (fun n => (witnessK n : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hrpow_quarter.eventually (eventually_ge_atTop (b + 1))] with n hn
    have hfl : (n : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hmax : (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (witnessK n : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)))
    linarith
  have hlog_littleo : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hk_littleo : (fun n => (witnessK n : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev_log := hlog_littleo.bound hc
    filter_upwards [eventually_ge_atTop 150, hev_log] with n hn hlogb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) (five_lt_log_of_ge_150 hn)
    have h14_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hk_le : (witnessK n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      unfold witnessK
      have hfl : (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Nat.floor_le (by positivity)
      rw [Nat.cast_max]
      exact max_le (by simpa using h14_ge1) hfl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity)] at hlogb
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    have hmul : (witnessK n : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 4) * (c * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
      mul_le_mul hk_le hlogb hlog_pos.le (by positivity)
    rw [hsqrt_eq]
    linarith
  have hR_atTop : Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    set b' := max b 1
    have hb'_pos : 0 < b' := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    have hko := hk_littleo.bound (inv_pos.mpr hb'_pos)
    filter_upwards [eventually_ge_atTop 150, hko] with n hn hkn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) (five_lt_log_of_ge_150 hn)
    have hk_pos : (0 : ℝ) < witnessK n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    rw [Real.norm_of_nonneg hk_pos.le, Real.norm_of_nonneg (by positivity)] at hkn
    have h1 : b' ≤ Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left hkn hb'_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hb'_pos.ne', one_mul] at h2
      have h3 := (le_div_iff₀ hlog_pos).mp h2
      linarith
    exact (le_max_left b 1).trans h1
  have hd_le_n : ∀ᶠ n : ℕ in atTop, witnessBias n ≤ n := by
    filter_upwards [eventually_ge_atTop 150,
      hR_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      hk_littleo.bound (by norm_num : (0 : ℝ) < 1)] with n hn hR1 hko
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 hn
    have hk_pos : (0 : ℝ) < witnessK n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    set R := Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))
    have hR18 : R ^ ((1 : ℝ) / 8) ≤ R ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hR_le_sqrt : R ^ ((1 : ℝ) / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_le_left hn_pos.le]
      dsimp only [R]
      have h1 : Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ)) *
            ((n : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) * (n : ℝ) / (witnessK n : ℝ) := by
        field_simp [hk_pos.ne', (show Real.log (n : ℝ) ≠ 0 by linarith)]
      rw [h1, div_le_iff₀ hk_pos]
      have hn150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := (Real.sqrt_le_left hn_pos.le).mpr (by nlinarith)
      have hk1 : (1 : ℝ) ≤ witnessK n := by exact_mod_cast le_max_left 1 _
      nlinarith
    have hfl : R ^ ((1 : ℝ) / 8) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hR18 (Real.sqrt_nonneg _)).trans hR_le_sqrt
    exact Nat.floor_le_of_le hfl
  have hbias_bigO : (fun n => (maxOpinionDiff (initConfig (witnessInitConfig n)) : ℝ)) =O[atTop]
      fun n => (Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 150, hd_le_n,
      hR_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hd hR1
    have hn150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 hn
    set R := Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))
    have hmax := (witnessInitConfig_counts hd).1
    have hmaxR : (maxOpinionDiff (initConfig (witnessInitConfig n)) : ℝ) ≤
        (witnessBias n : ℝ) + 1 := by exact_mod_cast hmax
    have hfl : (witnessBias n : ℝ) ≤ R ^ ((1 : ℝ) / 8) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Nat.floor_le (by positivity)
    have hR_mono : R ^ ((1 : ℝ) / 8) ≤ R ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hge1 : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 4) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 4) := Real.one_le_rpow hR1 (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        Real.one_le_sqrt.mpr (by nlinarith)
      nlinarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hstep := mul_le_mul_of_nonneg_right hR_mono
      (Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)))
    linarith
  have hbias_omega : ∀ C : ℝ, ∀ᶠ n in atTop, ∀ j : Fin (witnessK n), j.1 ≠ 0 →
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        (opinionDiff (initConfig (witnessInitConfig n)) ⟨0, witnessK_pos n⟩ j : ℝ) := by
    intro C
    have hR18_atTop : Tendsto
        (fun n : ℕ =>
          (Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 8))
        atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hR_atTop
    filter_upwards [eventually_ge_atTop 150, hd_le_n,
      hR18_atTop.eventually (eventually_ge_atTop (max C 0 + 2))] with n hn hd hRbig
    intro j hj0
    have hn150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 hn
    have hdiff := (witnessInitConfig_counts hd).2 j hj0
    have hdiffR : (witnessBias n : ℝ) - 1 ≤
        (opinionDiff (initConfig (witnessInitConfig n)) ⟨0, witnessK_pos n⟩ j : ℝ) := by
      exact_mod_cast hdiff
    have hfl : (Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 8) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 < (witnessBias n : ℝ) :=
      Nat.sub_one_lt_floor _
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.one_le_sqrt.mpr (by nlinarith)
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hmul : (max C 0 + 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        (Real.sqrt (n : ℝ) / ((witnessK n : ℝ) * Real.log (n : ℝ))) ^ ((1 : ℝ) / 8) *
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hRbig (Real.sqrt_nonneg _)
    nlinarith
  exact ⟨hk_omega, hk_littleo, hbias_omega,
    main_theorem_lower_bound (fun n => Fin n) (fun n => Fintype.card_fin n)
      witnessK hk_omega hk_littleo witnessInitConfig hbias_bigO⟩

end Papers.arxiv_2505_02765
