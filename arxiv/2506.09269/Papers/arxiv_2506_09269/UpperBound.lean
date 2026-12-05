module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09269.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2506_09269.Sym12Reduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound Framework and Log-Convex Polygon Certificates

This module formalizes Section 3 (`main.tex:332-395`) and Section 5 (`main.tex:593-671`) of
Hong Duc Bui, *Straight-line Orthogonal Drawing of Complete Ternary Tree Requires $O(n^{1.032})$
Area* (`arXiv:2506.09269`), together with a decidable fixed-point certificate verifier for
log-space convex half-space polygons proving `N^∞(T) ≤ Δ(T, δ)`.

## Main definitions

- `Papers.arxiv_2506_09269.LogPolyCert`: fixed-point rational/integer specification of a
  log-space convex half-space polygon and per-segment Construction 1/2 certificates.
- `Papers.arxiv_2506_09269.LogPolyCert.logRegion`, `LogPolyCert.toUpperSet`: the induced
  upper-closed set `T ⊆ (0, ∞)²`.
- `Papers.arxiv_2506_09269.checkLogPolyCert`: computable Boolean verifier using fixed-point
  integer Taylor lower bounds for `Real.exp`.

## Main results

- `Papers.arxiv_2506_09269.lemma_advance_upper_bound`: `d ≥ 0 → N(T) ≤ U → N(Δ(T, d)) ≤ Δ(U, d)`
  (`main.tex:354-357`).
- `Papers.arxiv_2506_09269.upperGridSet_le_shift_of_invariant`: inductive propagation
  `S_l ≤ Δ(T, δ * (l - l₀))` (`main.tex:337-341, 375-380`).
- `Papers.arxiv_2506_09269.upper_bound_subtreeSepArea_of_shift`,
  `Papers.arxiv_2506_09269.upper_bound_area_of_shift`: asymptotic area bound
  `O(n^{2δ / log 3})` (`main.tex:383-388`).
- `Papers.arxiv_2506_09269.demo_delta_lt`: `2 * log(63761 / 35808) / log 3 < 1.051`
  (`main.tex:347-351`).
- `Papers.arxiv_2506_09269.section5_shift_advanceInf_to_advance`: passing from `N^∞(T) ≤ Δ(T, δ)`
  to `N(T') ≤ Δ(T', δ + ε)` (`main.tex:604-609`).
- `Papers.arxiv_2506_09269.checkLogPolyCert_sound`: soundness of the log-convex polygon checker.
-/

namespace Papers.arxiv_2506_09269

public section

/-! ## Section 3: Shift Sub-Equivariance and Asymptotic Area Bound (`main.tex:332-395`) -/

/-- Scaling inequality for `c1Map`: for `d ≥ 0`, scaling inputs by `exp d` produces a pair
no larger than scaling the output by `exp d` (`main.tex:359-373`). -/
private theorem c1Map_scale_le (p q : ℝ × ℝ) {d : ℝ} (hd : 0 ≤ d) :
    c1Map (p.1 * Real.exp d, p.2 * Real.exp d) (q.1 * Real.exp d, q.2 * Real.exp d) ≤
      ((c1Map p q).1 * Real.exp d, (c1Map p q).2 * Real.exp d) := by
  have hexp : 1 ≤ Real.exp d := Real.one_le_exp hd
  have hpos : 0 ≤ Real.exp d := (Real.exp_pos d).le
  constructor
  · simp only [c1Map_fst]; ring_nf; exact le_rfl
  · simp only [c1Map_snd]
    rw [add_mul, max_mul_of_nonneg _ _ hpos, add_mul]
    have hdiv : p.1 * Real.exp d / 2 = p.1 / 2 * Real.exp d := by ring
    rw [hdiv]
    have hmax : max (p.1 / 2 * Real.exp d) (q.2 * Real.exp d + 1 / 2) ≤
        max (p.1 / 2 * Real.exp d) (q.2 * Real.exp d + 1 / 2 * Real.exp d) :=
      max_le_max_left _ (by linarith)
    linarith

/-- Scaling inequality for `c2Map`: for `d ≥ 0`, scaling inputs by `exp d` produces a pair
no larger than scaling the output by `exp d` (`main.tex:359-373`). -/
private theorem c2Map_scale_le (p q : ℝ × ℝ) {d : ℝ} (hd : 0 ≤ d) :
    c2Map (p.1 * Real.exp d, p.2 * Real.exp d) (q.1 * Real.exp d, q.2 * Real.exp d) ≤
      ((c2Map p q).1 * Real.exp d, (c2Map p q).2 * Real.exp d) := by
  have hexp : 1 ≤ Real.exp d := Real.one_le_exp hd
  have hpos : 0 ≤ Real.exp d := (Real.exp_pos d).le
  constructor
  · simp only [c2Map_fst]
    rw [max_mul_of_nonneg _ _ hpos, add_mul, one_mul, mul_assoc]
    exact max_le_max_right _ (by linarith)
  · simp only [c2Map_snd]; ring_nf; exact le_rfl

/-- Lemma `lemma_advance_upper_bound` (`main.tex:354-357`): for `d ≥ 0`, if `N(T) ≤ U` then
`N(Δ(T, d)) ≤ Δ(U, d)`. -/
theorem lemma_advance_upper_bound {T U : UpperSet (ℝ × ℝ)} {d : ℝ} (hd : 0 ≤ d)
    (hTU : advance T ≤ U) :
    advance (shift T d) ≤ shift U d := by
  have hpos : 0 ≤ Real.exp d := (Real.exp_pos d).le
  intro r hr
  have hr' : (r.1 * Real.exp (-d), r.2 * Real.exp (-d)) ∈ advance T := hTU (mem_shift_iff.1 hr)
  have hcancel : ∀ x : ℝ, x * Real.exp (-d) * Real.exp d = x := fun x => by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rcases mem_advance_iff.1 hr' with ⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩
  · refine mem_advance_iff.2 (Or.inl ⟨(p.1 * Real.exp d, p.2 * Real.exp d), mul_exp_mem_shift hp,
      (q.1 * Real.exp d, q.2 * Real.exp d), mul_exp_mem_shift hq, ?_⟩)
    refine le_trans (c1Map_scale_le p q hd) ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hle.1 hpos; rwa [hcancel] at this
    · have := mul_le_mul_of_nonneg_right hle.2 hpos; rwa [hcancel] at this
  · refine mem_advance_iff.2 (Or.inr ⟨(p.1 * Real.exp d, p.2 * Real.exp d), mul_exp_mem_shift hp,
      (q.1 * Real.exp d, q.2 * Real.exp d), mul_exp_mem_shift hq, ?_⟩)
    refine le_trans (c2Map_scale_le p q hd) ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hle.1 hpos; rwa [hcancel] at this
    · have := mul_le_mul_of_nonneg_right hle.2 hpos; rwa [hcancel] at this

/-- Inductive propagation (`main.tex:337-341, 375-380`): if `S_{l₀} ≤ T` and `N(T) ≤ Δ(T, δ)`
with `l₀ ≥ 1` and `δ ≥ 0`, then `S_l ≤ Δ(T, δ * (l - l₀))` for all `l ≥ l₀`. -/
theorem upperGridSet_le_shift_of_invariant {T : UpperSet (ℝ × ℝ)} {l₀ : ℕ} {δ : ℝ}
    (hl₀ : 1 ≤ l₀) (hδ : 0 ≤ δ) (hbase : upperGridSet l₀ ≤ T)
    (hstep : advance T ≤ shift T δ) :
    ∀ l : ℕ, l₀ ≤ l → upperGridSet l ≤ shift T (δ * ((l : ℝ) - (l₀ : ℝ))) := by
  intro l hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction k with
  | zero =>
    simp only [Nat.add_zero, sub_self, mul_zero, shift_zero]
    exact hbase
  | succ k ih =>
    have hd : 0 ≤ δ * (((l₀ + k : ℕ) : ℝ) - (l₀ : ℝ)) := by
      push_cast; apply mul_nonneg hδ; linarith
    have h1 : upperGridSet (l₀ + k + 1) = advance (upperGridSet (l₀ + k)) :=
      (lemma_N_advance_S (by omega)).symm
    have h2 : advance (upperGridSet (l₀ + k)) ≤
        advance (shift T (δ * (((l₀ + k : ℕ) : ℝ) - (l₀ : ℝ)))) :=
      advance_mono ih
    have h3 : advance (shift T (δ * (((l₀ + k : ℕ) : ℝ) - (l₀ : ℝ)))) ≤
        shift (shift T δ) (δ * (((l₀ + k : ℕ) : ℝ) - (l₀ : ℝ))) :=
      lemma_advance_upper_bound hd hstep
    have heq : δ + δ * (((l₀ + k : ℕ) : ℝ) - (l₀ : ℝ)) =
        δ * (((l₀ + (k + 1) : ℕ) : ℝ) - (l₀ : ℝ)) := by
      push_cast; ring
    have heqL : l₀ + (k + 1) = l₀ + k + 1 := by omega
    rw [heqL, h1]
    refine le_trans h2 (le_trans h3 ?_)
    rw [shift_shift, heq]
    exact le_rfl

/-- Exponential-to-power conversion for `numNodes l`: for `l ≥ 1`,
`exp (2 * δ * l) ≤ max 1 (exp (2 * δ)) * (numNodes l) ^ (2 * δ / log 3)`. -/
private theorem exp_two_mul_le_rpow_numNodes (δ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    Real.exp (2 * δ * (l : ℝ)) ≤
      max 1 (Real.exp (2 * δ)) * (numNodes l : ℝ) ^ (2 * δ / Real.log 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  have hn_pos : (0 : ℝ) < (numNodes l : ℝ) := by
    have h2 := two_mul_numNodes_add_one l
    have h3 : 3 ≤ 3 ^ l := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    have : 1 ≤ numNodes l := by omega
    exact_mod_cast this
  have h3_rpow : ((3 : ℝ) ^ l) ^ (2 * δ / Real.log 3) = Real.exp (2 * δ * (l : ℝ)) := by
    rw [Real.rpow_def_of_pos hpow_pos, Real.log_pow]
    congr 1; field_simp [hlog3.ne']
  by_cases hδ : 0 ≤ δ
  · have h3_lo : (3 : ℝ) ^ (l - 1) ≤ (numNodes l : ℝ) := by
      have h2 := two_mul_numNodes_add_one l
      have h3 : 3 ^ l = 3 * 3 ^ (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
      have hpos' : 1 ≤ 3 ^ (l - 1) := Nat.one_le_pow _ _ (by norm_num)
      have : 3 ^ (l - 1) ≤ numNodes l := by omega
      exact_mod_cast this
    have hrpow_le : ((3 : ℝ) ^ (l - 1)) ^ (2 * δ / Real.log 3) ≤
        (numNodes l : ℝ) ^ (2 * δ / Real.log 3) :=
      Real.rpow_le_rpow (by positivity) h3_lo (div_nonneg (by linarith) hlog3.le)
    have h3m_rpow : ((3 : ℝ) ^ (l - 1)) ^ (2 * δ / Real.log 3) =
        Real.exp (2 * δ * ((l : ℝ) - 1)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Nat.cast_sub hl, Nat.cast_one]
      congr 1; field_simp [hlog3.ne']
    rw [h3m_rpow] at hrpow_le
    have hsplit : Real.exp (2 * δ * (l : ℝ)) =
        Real.exp (2 * δ) * Real.exp (2 * δ * ((l : ℝ) - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * δ * (l : ℝ))
        = Real.exp (2 * δ) * Real.exp (2 * δ * ((l : ℝ) - 1)) := hsplit
      _ ≤ Real.exp (2 * δ) * (numNodes l : ℝ) ^ (2 * δ / Real.log 3) :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
      _ ≤ max 1 (Real.exp (2 * δ)) * (numNodes l : ℝ) ^ (2 * δ / Real.log 3) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
  · push Not at hδ
    have h3_hi : (numNodes l : ℝ) ≤ (3 : ℝ) ^ l := by
      have h2 := two_mul_numNodes_add_one l
      have : numNodes l ≤ 3 ^ l := by omega
      exact_mod_cast this
    have hrpow_le : ((3 : ℝ) ^ l) ^ (2 * δ / Real.log 3) ≤
        (numNodes l : ℝ) ^ (2 * δ / Real.log 3) :=
      Real.rpow_le_rpow_of_nonpos hn_pos h3_hi
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hlog3.le)
    rw [h3_rpow] at hrpow_le
    calc Real.exp (2 * δ * (l : ℝ))
        ≤ 1 * (numNodes l : ℝ) ^ (2 * δ / Real.log 3) := by simpa using hrpow_le
      _ ≤ max 1 (Real.exp (2 * δ)) * (numNodes l : ℝ) ^ (2 * δ / Real.log 3) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)

/-- Section 3 area lemma (`main.tex:383-388`) for subtree-separated drawings: if `T` is a
nonempty upper-closed set and `S_l ≤ Δ(T, δ * (l - l₀))` for all `l ≥ max 1 l₀`, then
`minSubtreeSepArea l = O(n^{2δ / log 3})`. -/
theorem upper_bound_subtreeSepArea_of_shift {T : UpperSet (ℝ × ℝ)} {l₀ : ℕ} {δ : ℝ}
    (hne : (T : Set (ℝ × ℝ)).Nonempty)
    (hS : ∀ l : ℕ, 1 ≤ l → l₀ ≤ l → upperGridSet l ≤ shift T (δ * ((l : ℝ) - (l₀ : ℝ)))) :
    (fun l => (minSubtreeSepArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (2 * δ / Real.log 3)) := by
  rcases hne with ⟨⟨w₀, h₀⟩, hwh⟩
  let C : ℝ := |w₀ * h₀| * Real.exp (-2 * δ * (l₀ : ℝ)) * max 1 (Real.exp (2 * δ))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.2 ⟨max 1 l₀, fun l hl => ?_⟩⟩
  have hl1 : 1 ≤ l := le_trans (le_max_left 1 l₀) hl
  have hl0 : l₀ ≤ l := le_trans (le_max_right 1 l₀) hl
  set s : ℝ := δ * ((l : ℝ) - (l₀ : ℝ))
  have hmem : (w₀ * Real.exp s, h₀ * Real.exp s) ∈ upperGridSet l :=
    hS l hl1 hl0 (mul_exp_mem_shift hwh)
  rcases mem_upperGridSet_iff.1 hmem with ⟨w, h, hfit, hw, hh⟩
  have hmin : minSubtreeSepArea l ≤ w * h :=
    minSubtreeSepArea_le hfit
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hminR : (minSubtreeSepArea l : ℝ) ≤ (w : ℝ) * (h : ℝ) := by exact_mod_cast hmin
  have hprod : (w : ℝ) * (h : ℝ) ≤ (w₀ * Real.exp s) * (h₀ * Real.exp s) :=
    mul_le_mul hw hh hh0 (le_trans hw0 hw)
  have hprod_eq : (w₀ * Real.exp s) * (h₀ * Real.exp s) =
      (w₀ * h₀) * Real.exp (-2 * δ * (l₀ : ℝ)) * Real.exp (2 * δ * (l : ℝ)) := by
    have hexp : Real.exp s * Real.exp s =
        Real.exp (-2 * δ * (l₀ : ℝ)) * Real.exp (2 * δ * (l : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [s]; ring
    calc (w₀ * Real.exp s) * (h₀ * Real.exp s)
        = (w₀ * h₀) * (Real.exp s * Real.exp s) := by ring
      _ = (w₀ * h₀) * (Real.exp (-2 * δ * (l₀ : ℝ)) * Real.exp (2 * δ * (l : ℝ))) := by rw [hexp]
      _ = (w₀ * h₀) * Real.exp (-2 * δ * (l₀ : ℝ)) * Real.exp (2 * δ * (l : ℝ)) := by ring
  have hle_abs : w₀ * h₀ ≤ |w₀ * h₀| := le_abs_self _
  have hC_step : (w₀ * Real.exp s) * (h₀ * Real.exp s) ≤
      |w₀ * h₀| * Real.exp (-2 * δ * (l₀ : ℝ)) * Real.exp (2 * δ * (l : ℝ)) := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle_abs (Real.exp_pos _).le) (Real.exp_pos _).le
  have hpow := exp_two_mul_le_rpow_numNodes δ hl1
  have hrpow_nonneg : 0 ≤ (numNodes l : ℝ) ^ (2 * δ / Real.log 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nonneg]
  calc (minSubtreeSepArea l : ℝ)
      ≤ (w : ℝ) * (h : ℝ) := hminR
    _ ≤ (w₀ * Real.exp s) * (h₀ * Real.exp s) := hprod
    _ ≤ |w₀ * h₀| * Real.exp (-2 * δ * (l₀ : ℝ)) * Real.exp (2 * δ * (l : ℝ)) := hC_step
    _ ≤ |w₀ * h₀| * Real.exp (-2 * δ * (l₀ : ℝ)) *
          (max 1 (Real.exp (2 * δ)) * (numNodes l : ℝ) ^ (2 * δ / Real.log 3)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = C * (numNodes l : ℝ) ^ (2 * δ / Real.log 3) := by dsimp [C]; ring

/-- Section 3 area lemma (`main.tex:383-388`) for unrestricted straight-line orthogonal
drawings: `minArea l = O(n^{2δ / log 3})`. -/
theorem upper_bound_area_of_shift {T : UpperSet (ℝ × ℝ)} {l₀ : ℕ} {δ : ℝ}
    (hne : (T : Set (ℝ × ℝ)).Nonempty)
    (hS : ∀ l : ℕ, 1 ≤ l → l₀ ≤ l → upperGridSet l ≤ shift T (δ * ((l : ℝ) - (l₀ : ℝ)))) :
    (fun l => (minArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (2 * δ / Real.log 3)) := by
  have hsub := upper_bound_subtreeSepArea_of_shift hne hS
  refine Asymptotics.IsBigO.trans ?_ hsub
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.2 ⟨max 1 l₀, fun l hl => ?_⟩⟩
  have hl1 : 1 ≤ l := le_trans (le_max_left 1 l₀) hl
  have hl0 : l₀ ≤ l := le_trans (le_max_right 1 l₀) hl
  rcases hne with ⟨⟨w₀, h₀⟩, hwh⟩
  have hmem : (w₀ * Real.exp (δ * ((l : ℝ) - (l₀ : ℝ))),
      h₀ * Real.exp (δ * ((l : ℝ) - (l₀ : ℝ)))) ∈ upperGridSet l :=
    hS l hl1 hl0 (mul_exp_mem_shift hwh)
  rcases mem_upperGridSet_iff.1 hmem with ⟨w, h, hfit, _, _⟩
  have hgen : minGeneralSubtreeSepArea l ≤ minSubtreeSepArea l :=
    minGeneralSubtreeSepArea_le_minSubtreeSepArea ⟨w, h, hfit⟩
  rcases (treeFits_iff l w h).1 hfit with ⟨l', rfl, hw, hh, D, hsep, _, _⟩
  have harea : minArea l'.succ ≤ minGeneralSubtreeSepArea l'.succ :=
    minArea_le_minGeneralSubtreeSepArea ⟨w, h, hw, hh, D, hsep⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact_mod_cast le_trans harea hgen

/-- Numerical verification from Section 3 (`main.tex:347-351`): with `δ = log(63761 / 35808)`,
we have `2 * δ / log 3 < 1.051`. -/
theorem demo_delta_lt :
    2 * Real.log (63761 / 35808 : ℝ) / Real.log 3 < 1051 / 1000 := by
  have hlog3 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hexp_lb : (63761 / 35808 : ℝ) < Real.exp (57732 / 100000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (57732 / 100000 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hlog_lt : Real.log (63761 / 35808 : ℝ) < (57732 / 100000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp_lb
  rw [div_lt_iff₀ hlog3_pos]
  linarith

/-! ## Section 5: Passing from `N^∞` to `N` (`main.tex:604-671`) -/

/-- Section 5 Lemma (`main.tex:604-609`): if `C({(1, 1)}) ≤ T` and `N^∞(T) ≤ Δ(T, δ)`, then
for every `ε > 0`, there exists `d ≥ 0` such that `N(Δ(T, d)) ≤ Δ(Δ(T, d), δ + ε)`. -/
theorem section5_shift_advanceInf_to_advance {T : UpperSet (ℝ × ℝ)} {δ : ℝ}
    (hT : upperClosure ({(1, 1)} : Set (ℝ × ℝ)) ≤ T)
    (hinf : advanceInf T ≤ shift T δ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ d : ℝ, 0 ≤ d ∧ advance (shift T d) ≤ shift (shift T d) (δ + ε) := by
  intro ε hε
  have hexpε_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  have hdenom_pos : 0 < 2 * (Real.exp ε - 1) := by linarith
  let d : ℝ := max 0 (Real.log (1 / (2 * (Real.exp ε - 1))))
  refine ⟨d, le_max_left _ _, ?_⟩
  have hd_ge : 1 / (2 * (Real.exp ε - 1)) ≤ Real.exp d := by
    calc 1 / (2 * (Real.exp ε - 1))
        = Real.exp (Real.log (1 / (2 * (Real.exp ε - 1)))) :=
          (Real.exp_log (div_pos one_pos hdenom_pos)).symm
      _ ≤ Real.exp d := Real.exp_le_exp.2 (le_max_right _ _)
  have hmargin : (1 / 2 : ℝ) ≤ Real.exp d * (Real.exp ε - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hd_ge hdenom_pos.le
    rw [div_mul_cancel₀ _ hdenom_pos.ne'] at hmul
    linarith
  have hT_ge1 : ∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro p hp
    rcases mem_upperClosure.1 (hT hp) with ⟨_, rfl, h1, h2⟩
    exact ⟨h1, h2⟩
  have hshift_ge : ∀ p ∈ shift T (d + ε),
      Real.exp (d + ε) ≤ p.1 ∧ Real.exp (d + ε) ≤ p.2 := by
    intro p hp
    rcases mem_shift_iff_exists.1 hp with ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hT_ge1 q hq
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le,
      by simpa using mul_le_mul_of_nonneg_right hq2 (Real.exp_pos _).le⟩
  have hscale_half : ∀ z : ℝ, Real.exp (d + ε) ≤ z → z * Real.exp (-ε) + 1 / 2 ≤ z := by
    intro z hz
    have hfac : 0 ≤ 1 - Real.exp (-ε) := by
      have : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hz hfac
    have hprod : Real.exp (d + ε) * (1 - Real.exp (-ε)) = Real.exp d * (Real.exp ε - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel_right, Real.exp_add]
      ring
    linarith
  have hinf_shifted : advanceInf (shift T (d + ε)) ≤ shift (shift T d) (δ + ε) := by
    rw [advanceInf_shift, shift_shift]
    have h1 := shift_mono hinf (d + ε)
    rw [shift_shift] at h1
    have heq : δ + (d + ε) = d + (δ + ε) := by ring
    rwa [heq] at h1
  have hdiv_mem : ∀ p ∈ shift T (d + ε),
      (p.1 * Real.exp (-ε), p.2 * Real.exp (-ε)) ∈ shift T d := by
    intro p hp
    rw [mem_shift_iff] at hp ⊢
    have h1 : p.1 * Real.exp (-ε) * Real.exp (-d) = p.1 * Real.exp (-(d + ε)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : p.2 * Real.exp (-ε) * Real.exp (-d) = p.2 * Real.exp (-(d + ε)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [h1, h2]
  have hexp_neg_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  intro r hr
  have hr_inf : r ∈ advanceInf (shift T (d + ε)) := hinf_shifted hr
  rcases mem_advanceInf_iff.1 hr_inf with ⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩
  · refine mem_advance_iff.2 (Or.inl ⟨(p.1 * Real.exp (-ε), p.2 * Real.exp (-ε)), hdiv_mem p hp,
      (q.1 * Real.exp (-ε), q.2 * Real.exp (-ε)), hdiv_mem q hq, ?_⟩)
    obtain ⟨hp1, hp2⟩ := hshift_ge p hp
    obtain ⟨hq1, hq2⟩ := hshift_ge q hq
    have hp1_pos : 0 ≤ p.1 := le_trans (Real.exp_pos _).le hp1
    have hp2_pos : 0 ≤ p.2 := le_trans (Real.exp_pos _).le hp2
    have hq1_pos : 0 ≤ q.1 := le_trans (Real.exp_pos _).le hq1
    have h1 : 2 * (p.2 * Real.exp (-ε)) + q.1 * Real.exp (-ε) ≤ 2 * p.2 + q.1 := by
      nlinarith
    have h2a : p.1 * Real.exp (-ε) / 2 ≤ p.1 / 2 := by nlinarith
    have h2b : q.2 * Real.exp (-ε) + 1 / 2 ≤ q.2 := hscale_half q.2 hq2
    have h2 : p.1 * Real.exp (-ε) / 2 +
        max (p.1 * Real.exp (-ε) / 2) (q.2 * Real.exp (-ε) + 1 / 2) ≤
        p.1 / 2 + max (p.1 / 2) q.2 := by
      linarith [max_le_max h2a h2b]
    exact ⟨le_trans h1 hle.1, le_trans h2 hle.2⟩
  · refine mem_advance_iff.2 (Or.inr ⟨(p.1 * Real.exp (-ε), p.2 * Real.exp (-ε)), hdiv_mem p hp,
      (q.1 * Real.exp (-ε), q.2 * Real.exp (-ε)), hdiv_mem q hq, ?_⟩)
    obtain ⟨hp1, hp2⟩ := hshift_ge p hp
    obtain ⟨hq1, hq2⟩ := hshift_ge q hq
    have hp1_pos : 0 ≤ p.1 := le_trans (Real.exp_pos _).le hp1
    have hq1_pos : 0 ≤ q.1 := le_trans (Real.exp_pos _).le hq1
    have hq2_pos : 0 ≤ q.2 := le_trans (Real.exp_pos _).le hq2
    have h1a : 2 * (p.2 * Real.exp (-ε)) + 1 ≤ 2 * p.2 := by
      linarith [hscale_half p.2 hp2]
    have h1b : q.1 * Real.exp (-ε) ≤ q.1 := by nlinarith
    have h1 : max (2 * (p.2 * Real.exp (-ε)) + 1) (q.1 * Real.exp (-ε)) ≤
        max (2 * p.2) q.1 := max_le_max h1a h1b
    have h2 : p.1 * Real.exp (-ε) + q.2 * Real.exp (-ε) ≤ p.1 + q.2 := by nlinarith
    exact ⟨le_trans h1 hle.1, le_trans h2 hle.2⟩

/-- Combined Section 3 + Section 5 upper-bound theorem: any nonempty upper-closed set `T` with
`C({(1, 1)}) ≤ T` and `N^∞(T) ≤ Δ(T, δ)` (`δ ≥ 0`) yields `O(n^{2(δ + ε) / log 3})` area for
both `minSubtreeSepArea` and `minArea`, for every `ε > 0`. -/
theorem upper_bound_area_of_advanceInf {T : UpperSet (ℝ × ℝ)} {δ ε : ℝ}
    (hne : (T : Set (ℝ × ℝ)).Nonempty)
    (hT : upperClosure ({(1, 1)} : Set (ℝ × ℝ)) ≤ T)
    (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hinf : advanceInf T ≤ shift T δ) :
    (fun l => (minSubtreeSepArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (2 * (δ + ε) / Real.log 3)) ∧
    (fun l => (minArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (2 * (δ + ε) / Real.log 3)) := by
  obtain ⟨d, hd, hstep⟩ := section5_shift_advanceInf_to_advance hT hinf ε hε
  have hbase : upperGridSet 1 ≤ shift T d := by
    rw [upperGridSet_one]
    intro p hp
    rcases mem_shift_iff_exists.1 hp with ⟨q, hq, rfl⟩
    rcases mem_upperClosure.1 (hT hq) with ⟨_, rfl, hq1, hq2⟩
    have hexp : 1 ≤ Real.exp d := Real.one_le_exp hd
    exact mem_upperClosure.2 ⟨(1, 1), rfl, by nlinarith, by nlinarith⟩
  have hne' : (shift T d : Set (ℝ × ℝ)).Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨(p.1 * Real.exp d, p.2 * Real.exp d), mul_exp_mem_shift hp⟩
  have hS : ∀ l : ℕ, 1 ≤ l → 1 ≤ l →
      upperGridSet l ≤ shift (shift T d) ((δ + ε) * ((l : ℝ) - ((1 : ℕ) : ℝ))) := fun l hl _ =>
    upperGridSet_le_shift_of_invariant le_rfl (by linarith) hbase hstep l hl
  exact ⟨upper_bound_subtreeSepArea_of_shift hne' hS, upper_bound_area_of_shift hne' hS⟩

/-! ## Log-Space Convex Half-Space Polygon Certificate Verifier -/

/-- Witness selecting `(1 - num / interpScale) * P_idx + (num / interpScale) * P_{idx + 1}` on
edge `idx` of a log-space polygon certificate. -/
@[ext]
structure PolyPtWitness where
  /-- Starting knot index `idx`. -/
  idx : ℕ
  /-- Interpolation numerator `num ≤ interpScale`. -/
  num : ℕ
deriving DecidableEq

/-- Pair of witness points for the left/right subtrees and the bottom subtree at one endpoint. -/
@[ext]
structure EndpointWitness where
  /-- Witness point `(x_l, y_l)` for the left and right rotated subtrees. -/
  left : PolyPtWitness
  /-- Witness point `(x_b, y_b)` for the bottom upright subtree. -/
  bot : PolyPtWitness
deriving DecidableEq

/-- Per-segment certificate covering `[P_i, P_{i+1}] + (δ, δ)` by a single construction
(`isC2 = false` for Construction 1, `isC2 = true` for Construction 2). -/
@[ext]
structure SegCert where
  /-- `false` for Construction 1 (`c1InfMap`), `true` for Construction 2 (`c2InfMap`). -/
  isC2 : Bool
  /-- Witness at the left endpoint `P_i + (δ, δ)`. -/
  startW : EndpointWitness
  /-- Witness at the right endpoint `P_{i+1} + (δ, δ)`. -/
  endW : EndpointWitness
deriving DecidableEq

/-- Fixed-point certificate defining a log-space convex upper-closed polygon `L ⊆ ℝ²` and
certifying `N^∞(T) ≤ Δ(T, δ)` for `T = {(exp x, exp y) | (x, y) ∈ L}`. -/
@[ext]
structure LogPolyCert where
  /-- Positive integer scale `S` for knot coordinates and `deltaNum`. -/
  coordScale : ℕ
  /-- Positive integer scale `U` for edge interpolation parameters. -/
  interpScale : ℕ
  /-- Positive integer scale `B` for fixed-point exponential lower bounds. -/
  expScale : ℕ
  /-- Numerator `D` of the log-shift `δ = D / coordScale`. -/
  deltaNum : ℕ
  /-- Knots `P_0, ..., P_{m-1}` in scaled coordinates `(X_k, Y_k)`. -/
  pts : Array (ℤ × ℤ)
  /-- Segment certificates for edges `i = 0, ..., m - 2`. -/
  segs : Array SegCert

/-- Bounded universal Boolean check over `0, ..., n - 1`. -/
@[expose] def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k p && p k

/-- Characterization of `allBelow n p = true`. -/
private theorem allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- Pure-`Nat` fixed-point lower bound `E` such that `E / B ≤ Real.exp (a / M)`, computed by
4-term Taylor series at `a / (16 * M)` followed by 4 fixed-point squarings. -/
@[expose] def natExpLb (B a M : ℕ) : ℕ :=
  let t := (a * B) / (16 * M)
  let t2 := (t * t) / (2 * B)
  let t3 := (t2 * t) / (3 * B)
  let t4 := (t3 * t) / (4 * B)
  let e1 := B + t + t2 + t3 + t4
  let e2 := (e1 * e1) / B
  let e4 := (e2 * e2) / B
  let e8 := (e4 * e4) / B
  (e8 * e8) / B

/-- Soundness of `natExpLb`: for `0 < B` and `0 < M`,
`(natExpLb B a M : ℝ) / B ≤ Real.exp (a / M)`. -/
private theorem natExpLb_le_exp {B a M : ℕ} (hB : 0 < B) (hM : 0 < M) :
    (natExpLb B a M : ℝ) / (B : ℝ) ≤ Real.exp ((a : ℝ) / (M : ℝ)) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  dsimp only [natExpLb]
  set t : ℕ := (a * B) / (16 * M)
  set t2 : ℕ := (t * t) / (2 * B)
  set t3 : ℕ := (t2 * t) / (3 * B)
  set t4 : ℕ := (t3 * t) / (4 * B)
  set e1 : ℕ := B + t + t2 + t3 + t4
  set e2 : ℕ := (e1 * e1) / B
  set e4 : ℕ := (e2 * e2) / B
  set e8 : ℕ := (e4 * e4) / B
  set u : ℝ := (a : ℝ) / (16 * (M : ℝ))
  have hu : 0 ≤ u := by positivity
  have ht_le : (t : ℝ) / (B : ℝ) ≤ u := by
    have h1 : (t : ℝ) ≤ ((a * B : ℕ) : ℝ) / ((16 * M : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h1
    rw [div_le_iff₀ hBR]
    calc (t : ℝ) ≤ (a : ℝ) * (B : ℝ) / (16 * (M : ℝ)) := h1
      _ = u * (B : ℝ) := by dsimp [u]; ring
  have ht_nonneg : 0 ≤ (t : ℝ) / (B : ℝ) := by positivity
  have ht2_le : (t2 : ℝ) / (B : ℝ) ≤ u ^ 2 / 2 := by
    have h1 : (t2 : ℝ) ≤ ((t * t : ℕ) : ℝ) / ((2 * B : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h1
    have h2 : (t2 : ℝ) / (B : ℝ) ≤ ((t : ℝ) / (B : ℝ)) ^ 2 / 2 := by
      rw [div_le_iff₀ hBR]
      calc (t2 : ℝ) ≤ (t : ℝ) * (t : ℝ) / (2 * (B : ℝ)) := h1
        _ = ((t : ℝ) / (B : ℝ)) ^ 2 / 2 * (B : ℝ) := by field_simp [hBR.ne']
    have hsq : ((t : ℝ) / (B : ℝ)) ^ 2 ≤ u ^ 2 := by nlinarith
    linarith
  have ht3_le : (t3 : ℝ) / (B : ℝ) ≤ u ^ 3 / 6 := by
    have h1 : (t3 : ℝ) ≤ ((t2 * t : ℕ) : ℝ) / ((3 * B : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h1
    have h2 : (t3 : ℝ) / (B : ℝ) ≤ ((t2 : ℝ) / (B : ℝ)) * ((t : ℝ) / (B : ℝ)) / 3 := by
      rw [div_le_iff₀ hBR]
      calc (t3 : ℝ) ≤ (t2 : ℝ) * (t : ℝ) / (3 * (B : ℝ)) := h1
        _ = ((t2 : ℝ) / (B : ℝ)) * ((t : ℝ) / (B : ℝ)) / 3 * (B : ℝ) := by field_simp [hBR.ne']
    have hmul : ((t2 : ℝ) / (B : ℝ)) * ((t : ℝ) / (B : ℝ)) ≤ (u ^ 2 / 2) * u :=
      mul_le_mul ht2_le ht_le ht_nonneg (by positivity)
    linarith
  have ht4_le : (t4 : ℝ) / (B : ℝ) ≤ u ^ 4 / 24 := by
    have h1 : (t4 : ℝ) ≤ ((t3 * t : ℕ) : ℝ) / ((4 * B : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h1
    have h2 : (t4 : ℝ) / (B : ℝ) ≤ ((t3 : ℝ) / (B : ℝ)) * ((t : ℝ) / (B : ℝ)) / 4 := by
      rw [div_le_iff₀ hBR]
      calc (t4 : ℝ) ≤ (t3 : ℝ) * (t : ℝ) / (4 * (B : ℝ)) := h1
        _ = ((t3 : ℝ) / (B : ℝ)) * ((t : ℝ) / (B : ℝ)) / 4 * (B : ℝ) := by field_simp [hBR.ne']
    have hmul : ((t3 : ℝ) / (B : ℝ)) * ((t : ℝ) / (B : ℝ)) ≤ (u ^ 3 / 6) * u :=
      mul_le_mul ht3_le ht_le ht_nonneg (by positivity)
    linarith
  have he1_le : (e1 : ℝ) / (B : ℝ) ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hsplit : (e1 : ℝ) / (B : ℝ) =
        1 + (t : ℝ) / (B : ℝ) + (t2 : ℝ) / (B : ℝ) + (t3 : ℝ) / (B : ℝ) + (t4 : ℝ) / (B : ℝ) := by
      dsimp [e1]; push_cast; field_simp [hBR.ne']
    linarith
  have hsq_step : ∀ (x : ℕ) (r : ℝ), (x : ℝ) / (B : ℝ) ≤ Real.exp r →
      (((x * x) / B : ℕ) : ℝ) / (B : ℝ) ≤ Real.exp (2 * r) := by
    intro x r hx
    have h1 : (((x * x) / B : ℕ) : ℝ) ≤ ((x * x : ℕ) : ℝ) / (B : ℝ) := Nat.cast_div_le
    push_cast at h1
    have h2 : (((x * x) / B : ℕ) : ℝ) / (B : ℝ) ≤ ((x : ℝ) / (B : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hBR]
      calc (((x * x) / B : ℕ) : ℝ) ≤ (x : ℝ) * (x : ℝ) / (B : ℝ) := h1
        _ = ((x : ℝ) / (B : ℝ)) ^ 2 * (B : ℝ) := by field_simp [hBR.ne']
    have h3 : ((x : ℝ) / (B : ℝ)) ^ 2 ≤ Real.exp (2 * r) := by
      calc ((x : ℝ) / (B : ℝ)) ^ 2
          ≤ (Real.exp r) ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
        _ = Real.exp r * Real.exp r := sq _
        _ = Real.exp (2 * r) := by rw [← Real.exp_add, ← two_mul]
    exact le_trans h2 h3
  have he2_le : (e2 : ℝ) / (B : ℝ) ≤ Real.exp (2 * u) := hsq_step e1 u he1_le
  have he4_le : (e4 : ℝ) / (B : ℝ) ≤ Real.exp (2 * (2 * u)) := hsq_step e2 (2 * u) he2_le
  have he8_le : (e8 : ℝ) / (B : ℝ) ≤ Real.exp (2 * (2 * (2 * u))) :=
    hsq_step e4 (2 * (2 * u)) he4_le
  have he16_le : (((e8 * e8) / B : ℕ) : ℝ) / (B : ℝ) ≤ Real.exp (2 * (2 * (2 * (2 * u)))) :=
    hsq_step e8 (2 * (2 * (2 * u))) he8_le
  have h16u : 2 * (2 * (2 * (2 * u))) = (a : ℝ) / (M : ℝ) := by
    dsimp [u]; ring
  rwa [h16u] at he16_le

/-- Integer check certifying `(k₁ / 2) * exp (-a_p / M) + (k₂ / 2) * exp (-a_q / M) ≤ 1`. -/
@[expose] def checkExpSum (B M k₁ k₂ : ℕ) (a_p a_q : ℤ) : Bool :=
  if decide (0 ≤ a_p) && decide (0 ≤ a_q) then
    let ep := natExpLb B a_p.toNat M
    let eq := natExpLb B a_q.toNat M
    decide (0 < ep) && decide (0 < eq) &&
      decide (k₁ * B * eq + k₂ * B * ep ≤ 2 * ep * eq)
  else
    false

/-- Soundness of `checkExpSum`. -/
private theorem checkExpSum_sound {B M k₁ k₂ : ℕ} {a_p a_q : ℤ}
    (hB : 0 < B) (hM : 0 < M) (hchk : checkExpSum B M k₁ k₂ a_p a_q = true) :
    ((k₁ : ℝ) / 2) * Real.exp (-((a_p : ℝ) / (M : ℝ))) +
      ((k₂ : ℝ) / 2) * Real.exp (-((a_q : ℝ) / (M : ℝ))) ≤ 1 := by
  unfold checkExpSum at hchk
  split at hchk
  · rename_i hnn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn hchk
    obtain ⟨hp_nn, hq_nn⟩ := hnn
    obtain ⟨⟨hep_pos, heq_pos⟩, hineq⟩ := hchk
    set ep := natExpLb B a_p.toNat M
    set eq := natExpLb B a_q.toNat M
    have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hepR : (0 : ℝ) < (ep : ℝ) := by exact_mod_cast hep_pos
    have heqR : (0 : ℝ) < (eq : ℝ) := by exact_mod_cast heq_pos
    have hap : (a_p.toNat : ℝ) = (a_p : ℝ) := by
      have : (a_p.toNat : ℤ) = a_p := Int.toNat_of_nonneg hp_nn
      exact_mod_cast this
    have haq : (a_q.toNat : ℝ) = (a_q : ℝ) := by
      have : (a_q.toNat : ℤ) = a_q := Int.toNat_of_nonneg hq_nn
      exact_mod_cast this
    have hlb_p : (ep : ℝ) / (B : ℝ) ≤ Real.exp ((a_p : ℝ) / (M : ℝ)) := by
      rw [← hap]; exact natExpLb_le_exp hB hM
    have hlb_q : (eq : ℝ) / (B : ℝ) ≤ Real.exp ((a_q : ℝ) / (M : ℝ)) := by
      rw [← haq]; exact natExpLb_le_exp hB hM
    have hinv_p : Real.exp (-((a_p : ℝ) / (M : ℝ))) ≤ (B : ℝ) / (ep : ℝ) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hepR]
      have := mul_le_mul_of_nonneg_left hlb_p hBR.le
      rw [mul_div_cancel₀ _ hBR.ne'] at this
      linarith
    have hinv_q : Real.exp (-((a_q : ℝ) / (M : ℝ))) ≤ (B : ℝ) / (eq : ℝ) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) heqR]
      have := mul_le_mul_of_nonneg_left hlb_q hBR.le
      rw [mul_div_cancel₀ _ hBR.ne'] at this
      linarith
    have hineqR : (k₁ : ℝ) * (B : ℝ) * (eq : ℝ) + (k₂ : ℝ) * (B : ℝ) * (ep : ℝ) ≤
        2 * (ep : ℝ) * (eq : ℝ) := by exact_mod_cast hineq
    have hfrac : ((k₁ : ℝ) / 2) * ((B : ℝ) / (ep : ℝ)) +
        ((k₂ : ℝ) / 2) * ((B : ℝ) / (eq : ℝ)) ≤ 1 := by
      have hden : (0 : ℝ) < 2 * (ep : ℝ) * (eq : ℝ) := by positivity
      rw [← mul_le_mul_iff_left₀ hden]
      have hLHS :
          (((k₁ : ℝ) / 2) * ((B : ℝ) / (ep : ℝ)) + ((k₂ : ℝ) / 2) * ((B : ℝ) / (eq : ℝ))) *
            (2 * (ep : ℝ) * (eq : ℝ)) =
          (k₁ : ℝ) * (B : ℝ) * (eq : ℝ) + (k₂ : ℝ) * (B : ℝ) * (ep : ℝ) := by
        field_simp [hepR.ne', heqR.ne']
      rw [hLHS, one_mul]
      exact hineqR
    have hstep1 : ((k₁ : ℝ) / 2) * Real.exp (-((a_p : ℝ) / (M : ℝ))) ≤
        ((k₁ : ℝ) / 2) * ((B : ℝ) / (ep : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_p (by positivity)
    have hstep2 : ((k₂ : ℝ) / 2) * Real.exp (-((a_q : ℝ) / (M : ℝ))) ≤
        ((k₂ : ℝ) / 2) * ((B : ℝ) / (eq : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_q (by positivity)
    linarith
  · simp at hchk

/-- Integer check certifying `2 * exp (-a_p / M) ≤ 1`, i.e., `Real.log 2 ≤ a_p / M`. -/
@[expose] def checkExpTwo (B M : ℕ) (a_p : ℤ) : Bool :=
  if decide (0 ≤ a_p) then
    decide (2 * B ≤ natExpLb B a_p.toNat M)
  else
    false

/-- Soundness of `checkExpTwo`. -/
private theorem checkExpTwo_sound {B M : ℕ} {a_p : ℤ}
    (hB : 0 < B) (hM : 0 < M) (hchk : checkExpTwo B M a_p = true) :
    Real.log 2 ≤ (a_p : ℝ) / (M : ℝ) := by
  unfold checkExpTwo at hchk
  split at hchk
  · rename_i hnn
    simp only [decide_eq_true_eq] at hnn hchk
    have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hap : (a_p.toNat : ℝ) = (a_p : ℝ) := by
      have : (a_p.toNat : ℤ) = a_p := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    have hlb : (natExpLb B a_p.toNat M : ℝ) / (B : ℝ) ≤ Real.exp ((a_p : ℝ) / (M : ℝ)) := by
      rw [← hap]; exact natExpLb_le_exp hB hM
    have h2le : (2 : ℝ) ≤ (natExpLb B a_p.toNat M : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hBR]
      exact_mod_cast hchk
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith
  · simp at hchk

/-- Scaled `x`-coordinate (`* (coordScale * interpScale)`) of a `PolyPtWitness`. -/
@[expose] def evalX (cert : LogPolyCert) (w : PolyPtWitness) : ℤ :=
  ((cert.interpScale : ℤ) - (w.num : ℤ)) * (cert.pts.getD w.idx (0, 0)).1 +
    (w.num : ℤ) * (cert.pts.getD (w.idx + 1) (0, 0)).1

/-- Scaled `y`-coordinate (`* (coordScale * interpScale)`) of a `PolyPtWitness`. -/
@[expose] def evalY (cert : LogPolyCert) (w : PolyPtWitness) : ℤ :=
  ((cert.interpScale : ℤ) - (w.num : ℤ)) * (cert.pts.getD w.idx (0, 0)).2 +
    (w.num : ℤ) * (cert.pts.getD (w.idx + 1) (0, 0)).2

/-- Scaled target `x`-coordinate (`* (coordScale * interpScale)`) of knot `r` shifted by `δ`. -/
@[expose] def targetX (cert : LogPolyCert) (r : ℕ) : ℤ :=
  (cert.interpScale : ℤ) * ((cert.pts.getD r (0, 0)).1 + (cert.deltaNum : ℤ))

/-- Scaled target `y`-coordinate (`* (coordScale * interpScale)`) of knot `r` shifted by `δ`. -/
@[expose] def targetY (cert : LogPolyCert) (r : ℕ) : ℤ :=
  (cert.interpScale : ℤ) * ((cert.pts.getD r (0, 0)).2 + (cert.deltaNum : ℤ))

/-- Endpoint check for Construction 1 (`isC2 = false`) or Construction 2 (`isC2 = true`). -/
@[expose] def checkEndpoint (cert : LogPolyCert) (isC2 : Bool) (r : ℕ)
    (w : EndpointWitness) : Bool :=
  let m := cert.pts.size
  let M := cert.coordScale * cert.interpScale
  let B := cert.expScale
  let inBounds :=
    decide (w.left.idx + 1 < m) && decide (w.left.num ≤ cert.interpScale) &&
    decide (w.bot.idx + 1 < m) && decide (w.bot.num ≤ cert.interpScale)
  if inBounds then
    let xl := evalX cert w.left
    let yl := evalY cert w.left
    let xb := evalX cert w.bot
    let yb := evalY cert w.bot
    let X := targetX cert r
    let Y := targetY cert r
    if isC2 then
      checkExpTwo B M (X - yl) &&
      decide (xb ≤ X) &&
      checkExpSum B M 2 2 (Y - xl) (Y - yb)
    else
      checkExpSum B M 4 2 (X - yl) (X - xb) &&
      decide (xl ≤ Y) &&
      checkExpSum B M 1 2 (Y - xl) (Y - yb)
  else
    false

/-- Complete computable certificate verifier for a `LogPolyCert`. -/
@[expose] def checkLogPolyCert (cert : LogPolyCert) : Bool :=
  let m := cert.pts.size
  decide (0 < cert.coordScale) &&
  decide (0 < cert.interpScale) &&
  decide (0 < cert.expScale) &&
  decide (2 ≤ m) &&
  decide (cert.segs.size = m - 1) &&
  decide (0 ≤ (cert.pts.getD 0 (0, 0)).1) &&
  decide (0 ≤ (cert.pts.getD (m - 1) (0, 0)).2) &&
  allBelow (m - 1) (fun i =>
    let p0 := cert.pts.getD i (0, 0)
    let p1 := cert.pts.getD (i + 1) (0, 0)
    decide (p0.1 < p1.1) && decide (p1.2 ≤ p0.2)) &&
  allBelow (m - 2) (fun i =>
    let p0 := cert.pts.getD i (0, 0)
    let p1 := cert.pts.getD (i + 1) (0, 0)
    let p2 := cert.pts.getD (i + 2) (0, 0)
    decide ((p1.2 - p0.2) * (p2.1 - p1.1) ≤ (p2.2 - p1.2) * (p1.1 - p0.1))) &&
  allBelow (m - 1) (fun i =>
    let s := cert.segs.getD i ⟨false, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
    checkEndpoint cert s.isC2 i s.startW &&
    checkEndpoint cert s.isC2 (i + 1) s.endW)

/-- Real `x`-coordinate of knot `i` of `cert`. -/
noncomputable def LogPolyCert.knotX (cert : LogPolyCert) (i : ℕ) : ℝ :=
  ((cert.pts.getD i (0, 0)).1 : ℝ) / (cert.coordScale : ℝ)

/-- Real `y`-coordinate of knot `i` of `cert`. -/
noncomputable def LogPolyCert.knotY (cert : LogPolyCert) (i : ℕ) : ℝ :=
  ((cert.pts.getD i (0, 0)).2 : ℝ) / (cert.coordScale : ℝ)

/-- Real shift `δ = deltaNum / coordScale` of `cert`. -/
@[expose] noncomputable def LogPolyCert.delta (cert : LogPolyCert) : ℝ :=
  (cert.deltaNum : ℝ) / (cert.coordScale : ℝ)

/-- Fractional formula for `LogPolyCert.delta`. -/
theorem LogPolyCert.delta_eq_div (cert : LogPolyCert) :
    cert.delta = (cert.deltaNum : ℝ) / (cert.coordScale : ℝ) := rfl

/-- Nonnegativity of `LogPolyCert.delta`. -/
theorem LogPolyCert.delta_nonneg (cert : LogPolyCert) : 0 ≤ cert.delta := by
  dsimp [LogPolyCert.delta]; positivity

/-- The log-space convex upper-closed half-space polygon `L ⊆ ℝ²` associated to `cert`. -/
def LogPolyCert.logRegion (cert : LogPolyCert) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ |
    cert.knotX 0 ≤ p.1 ∧
    cert.knotY (cert.pts.size - 1) ≤ p.2 ∧
    ∀ i < cert.pts.size - 1,
      (cert.knotY (i + 1) - cert.knotY i) * (p.1 - cert.knotX i) ≤
        (cert.knotX (i + 1) - cert.knotX i) * (p.2 - cert.knotY i) }

/-- The log-region is upper-closed whenever knots have increasing `x` and non-increasing `y`. -/
private theorem logRegion_upper (cert : LogPolyCert)
    (hmono : ∀ i < cert.pts.size - 1,
      cert.knotX i < cert.knotX (i + 1) ∧ cert.knotY (i + 1) ≤ cert.knotY i)
    {p q : ℝ × ℝ} (hp : p ∈ cert.logRegion) (hpq : p ≤ q) :
    q ∈ cert.logRegion := by
  rcases hp with ⟨hx0, hym, hedge⟩
  rcases hpq with ⟨hx, hy⟩
  refine ⟨le_trans hx0 hx, le_trans hym hy, fun i hi => ?_⟩
  obtain ⟨hdx, hdy⟩ := hmono i hi
  have h1 := hedge i hi
  have h2 : (cert.knotY (i + 1) - cert.knotY i) * (q.1 - cert.knotX i) ≤
      (cert.knotY (i + 1) - cert.knotY i) * (p.1 - cert.knotX i) := by
    nlinarith
  have h3 : (cert.knotX (i + 1) - cert.knotX i) * (p.2 - cert.knotY i) ≤
      (cert.knotX (i + 1) - cert.knotX i) * (q.2 - cert.knotY i) := by
    nlinarith
  linarith

/-- The log-region is convex. -/
private theorem logRegion_convex (cert : LogPolyCert)
    {p q : ℝ × ℝ} (hp : p ∈ cert.logRegion) (hq : q ∈ cert.logRegion)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * p.1 + b * q.1, a * p.2 + b * q.2) ∈ cert.logRegion := by
  rcases hp with ⟨hpx0, hpym, hpedge⟩
  rcases hq with ⟨hqx0, hqym, hqedge⟩
  have hx0_comb : cert.knotX 0 ≤ a * p.1 + b * q.1 := by
    have : a * cert.knotX 0 + b * cert.knotX 0 = cert.knotX 0 := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hym_comb : cert.knotY (cert.pts.size - 1) ≤ a * p.2 + b * q.2 := by
    have : a * cert.knotY (cert.pts.size - 1) + b * cert.knotY (cert.pts.size - 1) =
        cert.knotY (cert.pts.size - 1) := by rw [← add_mul, hab, one_mul]
    nlinarith
  refine ⟨hx0_comb, hym_comb, fun i hi => ?_⟩
  have h1 := hpedge i hi
  have h2 := hqedge i hi
  have hL : (cert.knotY (i + 1) - cert.knotY i) * (a * p.1 + b * q.1 - cert.knotX i) =
      a * ((cert.knotY (i + 1) - cert.knotY i) * (p.1 - cert.knotX i)) +
      b * ((cert.knotY (i + 1) - cert.knotY i) * (q.1 - cert.knotX i)) := by
    have : a * p.1 + b * q.1 - cert.knotX i =
        a * (p.1 - cert.knotX i) + b * (q.1 - cert.knotX i) := by
      calc a * p.1 + b * q.1 - cert.knotX i
          = a * p.1 + b * q.1 - (a + b) * cert.knotX i := by rw [hab, one_mul]
        _ = a * (p.1 - cert.knotX i) + b * (q.1 - cert.knotX i) := by ring
    rw [this]; ring
  have hR : (cert.knotX (i + 1) - cert.knotX i) * (a * p.2 + b * q.2 - cert.knotY i) =
      a * ((cert.knotX (i + 1) - cert.knotX i) * (p.2 - cert.knotY i)) +
      b * ((cert.knotX (i + 1) - cert.knotX i) * (q.2 - cert.knotY i)) := by
    have : a * p.2 + b * q.2 - cert.knotY i =
        a * (p.2 - cert.knotY i) + b * (q.2 - cert.knotY i) := by
      calc a * p.2 + b * q.2 - cert.knotY i
          = a * p.2 + b * q.2 - (a + b) * cert.knotY i := by rw [hab, one_mul]
        _ = a * (p.2 - cert.knotY i) + b * (q.2 - cert.knotY i) := by ring
    rw [this]; ring
  rw [hL, hR]
  nlinarith

/-- The upper-closed set `T ⊆ (0, ∞)²` obtained by exponentiating `cert.logRegion`
(or its upper closure so the `UpperSet` structure holds unconditionally). -/
noncomputable def LogPolyCert.toUpperSet (cert : LogPolyCert) : UpperSet (ℝ × ℝ) :=
  upperClosure { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (Real.log p.1, Real.log p.2) ∈ cert.logRegion }

/-- Monotone-slope consequence: non-decreasing adjacent slopes imply slope monotonicity
between any `j ≤ i` (`j < m - 1`, `i < m - 1`). -/
private theorem slope_mono_of_adj {m : ℕ} {x y : ℕ → ℝ}
    (hx : ∀ k < m - 1, x k < x (k + 1))
    (hconv : ∀ k < m - 2,
      (y (k + 1) - y k) * (x (k + 2) - x (k + 1)) ≤
        (y (k + 2) - y (k + 1)) * (x (k + 1) - x k)) :
    ∀ j i, j ≤ i → i < m - 1 →
      (y (j + 1) - y j) * (x (i + 1) - x i) ≤
        (y (i + 1) - y i) * (x (j + 1) - x j) := by
  intro j i hji hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  clear hji
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    have hstep := hconv (j + d) (by omega)
    have hdx_mid : 0 < x (j + d + 1) - x (j + d) := sub_pos.2 (hx (j + d) (by omega))
    have hdx_j : 0 < x (j + 1) - x j := sub_pos.2 (hx j (by omega))
    have heq : j + (d + 1) = j + d + 1 := by omega
    rw [heq]
    have hdx_last : 0 < x (j + d + 1 + 1) - x (j + d + 1) :=
      sub_pos.2 (hx (j + d + 1) (by omega))
    have hmul1 := mul_le_mul_of_nonneg_right hprev hdx_last.le
    have hmul2 := mul_le_mul_of_nonneg_right hstep hdx_j.le
    have : ((y (j + 1) - y j) * (x (j + d + 1 + 1) - x (j + d + 1))) *
          (x (j + d + 1) - x (j + d)) ≤
        ((y (j + d + 1 + 1) - y (j + d + 1)) * (x (j + 1) - x j)) *
          (x (j + d + 1) - x (j + d)) := by
      have hA : ((y (j + 1) - y j) * (x (j + d + 1) - x (j + d))) *
          (x (j + d + 1 + 1) - x (j + d + 1)) =
        ((y (j + 1) - y j) * (x (j + d + 1 + 1) - x (j + d + 1))) *
          (x (j + d + 1) - x (j + d)) := by ring
      have hB : ((y (j + d + 1) - y (j + d)) * (x (j + 1) - x j)) *
          (x (j + d + 1 + 1) - x (j + d + 1)) =
        ((y (j + d + 1) - y (j + d)) * (x (j + d + 1 + 1) - x (j + d + 1))) *
          (x (j + 1) - x j) := by ring
      have hC : ((y (j + d + 2) - y (j + d + 1)) * (x (j + d + 1) - x (j + d))) *
          (x (j + 1) - x j) =
        ((y (j + d + 1 + 1) - y (j + d + 1)) * (x (j + 1) - x j)) *
          (x (j + d + 1) - x (j + d)) := by ring
      linarith
    exact le_of_mul_le_mul_right this hdx_mid

/-- Every knot `P_k` (`k < m`) belongs to `cert.logRegion` when `cert` is convex and monotone. -/
private theorem knot_mem_logRegion (cert : LogPolyCert)
    (hm : 2 ≤ cert.pts.size)
    (hmono : ∀ i < cert.pts.size - 1,
      cert.knotX i < cert.knotX (i + 1) ∧ cert.knotY (i + 1) ≤ cert.knotY i)
    (hconv : ∀ i < cert.pts.size - 2,
      (cert.knotY (i + 1) - cert.knotY i) * (cert.knotX (i + 2) - cert.knotX (i + 1)) ≤
        (cert.knotY (i + 2) - cert.knotY (i + 1)) * (cert.knotX (i + 1) - cert.knotX i))
    {k : ℕ} (hk : k < cert.pts.size) :
    (cert.knotX k, cert.knotY k) ∈ cert.logRegion := by
  have hx_mono : ∀ a b, a ≤ b → b < cert.pts.size → cert.knotX a ≤ cert.knotX b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (ih (by omega)) (hmono (a + d) (by omega)).1.le
  have hy_anti : ∀ a b, a ≤ b → b < cert.pts.size → cert.knotY b ≤ cert.knotY a := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hmono (a + d) (by omega)).2 (ih (by omega))
  have hslope := slope_mono_of_adj (fun j hj => (hmono j hj).1) hconv
  refine ⟨hx_mono 0 k (Nat.zero_le k) hk, hy_anti k (cert.pts.size - 1) (by omega) (by omega),
    fun i hi => ?_⟩
  by_cases hki : i ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
    clear hki
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hst := hslope i (i + d) (by omega) (by omega)
      dsimp only at hprev ⊢
      have heq : i + (d + 1) = i + d + 1 := by omega
      rw [heq]; linarith
  · push Not at hki
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki.le
    -- `i = k + d`
    have : ∀ r ≤ i,
        (cert.knotY (i + 1) - cert.knotY i) * (cert.knotX (i - r) - cert.knotX i) ≤
          (cert.knotX (i + 1) - cert.knotX i) * (cert.knotY (i - r) - cert.knotY i) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hprev := ih (by omega)
        have hst := hslope (i - (r + 1)) i (by omega) hi
        have hsub : i - (r + 1) + 1 = i - r := by omega
        rw [hsub] at hst
        linarith
    have hres := this (i - k) (by omega)
    have hsub : i - (i - k) = k := by omega
    rwa [hsub] at hres

/-- Every point `(x, y) ∈ cert.logRegion` dominates either the last knot `P_{m-1}` or a convex
combination `(1 - θ) * P_i + θ * P_{i+1}` (`0 ≤ θ ≤ 1`) for some `i < m - 1`. -/
private theorem logRegion_ge_segment (cert : LogPolyCert)
    (hm : 2 ≤ cert.pts.size)
    (hmono : ∀ i < cert.pts.size - 1,
      cert.knotX i < cert.knotX (i + 1) ∧ cert.knotY (i + 1) ≤ cert.knotY i)
    {p : ℝ × ℝ} (hp : p ∈ cert.logRegion) :
    ∃ i < cert.pts.size - 1, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 - θ) * cert.knotX i + θ * cert.knotX (i + 1) ≤ p.1 ∧
      (1 - θ) * cert.knotY i + θ * cert.knotY (i + 1) ≤ p.2 := by
  rcases hp with ⟨hx0, hym, hedge⟩
  by_cases hlast : cert.knotX (cert.pts.size - 1) ≤ p.1
  · refine ⟨cert.pts.size - 2, by omega, 1, by norm_num, le_rfl, ?_, ?_⟩
    · have heq : cert.pts.size - 2 + 1 = cert.pts.size - 1 := by omega
      rw [heq]; linarith
    · have heq : cert.pts.size - 2 + 1 = cert.pts.size - 1 := by omega
      rw [heq]; linarith
  · push Not at hlast
    have hex_i : ∀ n, n < cert.pts.size → p.1 < cert.knotX n →
        ∃ i < n, cert.knotX i ≤ p.1 ∧ p.1 < cert.knotX (i + 1) := by
      intro n
      induction n with
      | zero => intro _ hlt; linarith
      | succ n ih =>
        intro hn hlt
        by_cases hle : cert.knotX n ≤ p.1
        · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
        · push Not at hle
          obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hle
          exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    obtain ⟨i, hi, hxi, hxi1⟩ := hex_i (cert.pts.size - 1) (by omega) hlast
    have hdx : 0 < cert.knotX (i + 1) - cert.knotX i := sub_pos.2 (hmono i hi).1
    let θ : ℝ := (p.1 - cert.knotX i) / (cert.knotX (i + 1) - cert.knotX i)
    refine ⟨i, hi, θ, div_nonneg (by linarith) hdx.le, (div_le_one hdx).2 (by linarith), ?_, ?_⟩
    · have hcalc : (1 - θ) * cert.knotX i + θ * cert.knotX (i + 1) = p.1 := by
        dsimp [θ]; field_simp [hdx.ne']; ring
      linarith
    · have hed := hedge i hi
      have hdiv := (div_le_iff₀ hdx).2 (by linarith : (cert.knotY (i + 1) - cert.knotY i) *
          (p.1 - cert.knotX i) ≤ (p.2 - cert.knotY i) * (cert.knotX (i + 1) - cert.knotX i))
      have hcalc : (1 - θ) * cert.knotY i + θ * cert.knotY (i + 1) =
          cert.knotY i + (cert.knotY (i + 1) - cert.knotY i) * (p.1 - cert.knotX i) /
            (cert.knotX (i + 1) - cert.knotX i) := by
        dsimp [θ]; field_simp [hdx.ne']; ring
      linarith

/-- Endpoint soundness helper for Construction 1 (`isC2 = false`). -/
private theorem checkEndpoint_c1_sound {cert : LogPolyCert} {r : ℕ} {w : EndpointWitness}
    (hS_pos : 0 < cert.coordScale) (hU_pos : 0 < cert.interpScale) (hB_pos : 0 < cert.expScale)
    (hwit_mem : ∀ w' : PolyPtWitness, w'.idx + 1 < cert.pts.size → w'.num ≤ cert.interpScale →
      (((evalX cert w' : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ)),
       ((evalY cert w' : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ))) ∈
        cert.logRegion)
    (hcw : checkEndpoint cert false r w = true) :
    ∃ pl pb : ℝ × ℝ, pl ∈ cert.logRegion ∧ pb ∈ cert.logRegion ∧
      softmax (pl.2 + Real.log 2) pb.1 ≤ cert.knotX r + cert.delta ∧
      pl.1 ≤ cert.knotY r + cert.delta ∧
      softmax (pl.1 - Real.log 2) pb.2 ≤ cert.knotY r + cert.delta := by
  have hSR : (0 : ℝ) < (cert.coordScale : ℝ) := by exact_mod_cast hS_pos
  have hUR : (0 : ℝ) < (cert.interpScale : ℝ) := by exact_mod_cast hU_pos
  have hM_pos : 0 < cert.coordScale * cert.interpScale := Nat.mul_pos hS_pos hU_pos
  have hMR : (0 : ℝ) < ((cert.coordScale * cert.interpScale : ℕ) : ℝ) := by exact_mod_cast hM_pos
  have htargetX_eq : (targetX cert r : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ) =
      cert.knotX r + cert.delta := by
    simp only [targetX, LogPolyCert.knotX, LogPolyCert.delta]
    push_cast; field_simp [hSR.ne', hUR.ne']
  have htargetY_eq : (targetY cert r : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ) =
      cert.knotY r + cert.delta := by
    simp only [targetY, LogPolyCert.knotY, LogPolyCert.delta]
    push_cast; field_simp [hSR.ne', hUR.ne']
  unfold checkEndpoint at hcw
  dsimp only at hcw
  split at hcw
  · rename_i hinb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinb
    obtain ⟨⟨⟨hl_idx, hl_num⟩, hb_idx⟩, hb_num⟩ := hinb
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcw
    obtain ⟨⟨hsum1, hxl_le⟩, hsum2⟩ := hcw
    let M : ℕ := cert.coordScale * cert.interpScale
    let pl : ℝ × ℝ := ((evalX cert w.left : ℝ) / (M : ℝ), (evalY cert w.left : ℝ) / (M : ℝ))
    let pb : ℝ × ℝ := ((evalX cert w.bot : ℝ) / (M : ℝ), (evalY cert w.bot : ℝ) / (M : ℝ))
    refine ⟨pl, pb, hwit_mem w.left hl_idx hl_num, hwit_mem w.bot hb_idx hb_num, ?_, ?_, ?_⟩
    · have hs := checkExpSum_sound hB_pos hM_pos hsum1
      have harg1 : -(((targetX cert r - evalY cert w.left : ℤ) : ℝ) / (M : ℝ)) =
          pl.2 - (cert.knotX r + cert.delta) := by
        rw [← htargetX_eq]; dsimp [pl, M]; push_cast; ring
      have harg2 : -(((targetX cert r - evalX cert w.bot : ℤ) : ℝ) / (M : ℝ)) =
          pb.1 - (cert.knotX r + cert.delta) := by
        rw [← htargetX_eq]; dsimp [pb, M]; push_cast; ring
      rw [harg1, harg2] at hs
      have hsm : Real.exp (pl.2 + Real.log 2) + Real.exp pb.1 ≤
          Real.exp (cert.knotX r + cert.delta) := by
        have h2 : Real.exp (pl.2 + Real.log 2) = 2 * Real.exp pl.2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
        rw [h2]
        have hmul := mul_le_mul_of_nonneg_right hs (Real.exp_pos (cert.knotX r + cert.delta)).le
        rw [add_mul, one_mul, mul_assoc, ← Real.exp_add, sub_add_cancel,
          mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul
        norm_num at hmul
        linarith
      exact (Real.log_le_iff_le_exp (by positivity)).2 hsm
    · rw [← htargetY_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hxl_le) hMR.le
    · have hs := checkExpSum_sound hB_pos hM_pos hsum2
      have harg1 : -(((targetY cert r - evalX cert w.left : ℤ) : ℝ) / (M : ℝ)) =
          pl.1 - (cert.knotY r + cert.delta) := by
        rw [← htargetY_eq]; dsimp [pl, M]; push_cast; ring
      have harg2 : -(((targetY cert r - evalY cert w.bot : ℤ) : ℝ) / (M : ℝ)) =
          pb.2 - (cert.knotY r + cert.delta) := by
        rw [← htargetY_eq]; dsimp [pb, M]; push_cast; ring
      rw [harg1, harg2] at hs
      have hsm : Real.exp (pl.1 - Real.log 2) + Real.exp pb.2 ≤
          Real.exp (cert.knotY r + cert.delta) := by
        have h2 : Real.exp (pl.1 - Real.log 2) = (1 / 2) * Real.exp pl.1 := by
          rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
        rw [h2]
        have hmul := mul_le_mul_of_nonneg_right hs (Real.exp_pos (cert.knotY r + cert.delta)).le
        rw [add_mul, one_mul, mul_assoc, ← Real.exp_add, sub_add_cancel,
          mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul
        norm_num at hmul
        linarith
      exact (Real.log_le_iff_le_exp (by positivity)).2 hsm
  · simp at hcw

/-- Endpoint soundness helper for Construction 2 (`isC2 = true`). -/
private theorem checkEndpoint_c2_sound {cert : LogPolyCert} {r : ℕ} {w : EndpointWitness}
    (hS_pos : 0 < cert.coordScale) (hU_pos : 0 < cert.interpScale) (hB_pos : 0 < cert.expScale)
    (hwit_mem : ∀ w' : PolyPtWitness, w'.idx + 1 < cert.pts.size → w'.num ≤ cert.interpScale →
      (((evalX cert w' : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ)),
       ((evalY cert w' : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ))) ∈
        cert.logRegion)
    (hcw : checkEndpoint cert true r w = true) :
    ∃ pl pb : ℝ × ℝ, pl ∈ cert.logRegion ∧ pb ∈ cert.logRegion ∧
      pl.2 + Real.log 2 ≤ cert.knotX r + cert.delta ∧
      pb.1 ≤ cert.knotX r + cert.delta ∧
      softmax pl.1 pb.2 ≤ cert.knotY r + cert.delta := by
  have hSR : (0 : ℝ) < (cert.coordScale : ℝ) := by exact_mod_cast hS_pos
  have hUR : (0 : ℝ) < (cert.interpScale : ℝ) := by exact_mod_cast hU_pos
  have hM_pos : 0 < cert.coordScale * cert.interpScale := Nat.mul_pos hS_pos hU_pos
  have hMR : (0 : ℝ) < ((cert.coordScale * cert.interpScale : ℕ) : ℝ) := by exact_mod_cast hM_pos
  have htargetX_eq : (targetX cert r : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ) =
      cert.knotX r + cert.delta := by
    simp only [targetX, LogPolyCert.knotX, LogPolyCert.delta]
    push_cast; field_simp [hSR.ne', hUR.ne']
  have htargetY_eq : (targetY cert r : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ) =
      cert.knotY r + cert.delta := by
    simp only [targetY, LogPolyCert.knotY, LogPolyCert.delta]
    push_cast; field_simp [hSR.ne', hUR.ne']
  unfold checkEndpoint at hcw
  dsimp only at hcw
  split at hcw
  · rename_i hinb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinb
    obtain ⟨⟨⟨hl_idx, hl_num⟩, hb_idx⟩, hb_num⟩ := hinb
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcw
    obtain ⟨⟨htwo, hxb_le⟩, hsum2⟩ := hcw
    let M : ℕ := cert.coordScale * cert.interpScale
    let pl : ℝ × ℝ := ((evalX cert w.left : ℝ) / (M : ℝ), (evalY cert w.left : ℝ) / (M : ℝ))
    let pb : ℝ × ℝ := ((evalX cert w.bot : ℝ) / (M : ℝ), (evalY cert w.bot : ℝ) / (M : ℝ))
    refine ⟨pl, pb, hwit_mem w.left hl_idx hl_num, hwit_mem w.bot hb_idx hb_num, ?_, ?_, ?_⟩
    · have ht := checkExpTwo_sound hB_pos hM_pos htwo
      have hsub : (((targetX cert r - evalY cert w.left : ℤ) : ℝ) / (M : ℝ)) =
          (cert.knotX r + cert.delta) - pl.2 := by
        rw [← htargetX_eq]; dsimp [pl, M]; push_cast; ring
      rw [hsub] at ht; linarith
    · rw [← htargetX_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hxb_le) hMR.le
    · have hs := checkExpSum_sound hB_pos hM_pos hsum2
      have harg1 : -(((targetY cert r - evalX cert w.left : ℤ) : ℝ) / (M : ℝ)) =
          pl.1 - (cert.knotY r + cert.delta) := by
        rw [← htargetY_eq]; dsimp [pl, M]; push_cast; ring
      have harg2 : -(((targetY cert r - evalY cert w.bot : ℤ) : ℝ) / (M : ℝ)) =
          pb.2 - (cert.knotY r + cert.delta) := by
        rw [← htargetY_eq]; dsimp [pb, M]; push_cast; ring
      rw [harg1, harg2] at hs
      have hsm : Real.exp pl.1 + Real.exp pb.2 ≤ Real.exp (cert.knotY r + cert.delta) := by
        have hmul := mul_le_mul_of_nonneg_right hs (Real.exp_pos (cert.knotY r + cert.delta)).le
        rw [add_mul, one_mul, mul_assoc, ← Real.exp_add, sub_add_cancel,
          mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul
        norm_num at hmul
        linarith
      exact (Real.log_le_iff_le_exp (by positivity)).2 hsm
  · simp at hcw

/-- Soundness of `checkLogPolyCert`: if `checkLogPolyCert cert = true`, then `cert.toUpperSet`
is nonempty, satisfies `C({(1, 1)}) ≤ cert.toUpperSet`, and satisfies
`N^∞(cert.toUpperSet) ≤ Δ(cert.toUpperSet, cert.delta)`. -/
theorem checkLogPolyCert_sound {cert : LogPolyCert} (hchk : checkLogPolyCert cert = true) :
    (cert.toUpperSet : Set (ℝ × ℝ)).Nonempty ∧
    upperClosure ({(1, 1)} : Set (ℝ × ℝ)) ≤ cert.toUpperSet ∧
    advanceInf cert.toUpperSet ≤ shift cert.toUpperSet cert.delta := by
  unfold checkLogPolyCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS_pos, hU_pos⟩, hB_pos⟩, hm2⟩, hsegs_sz⟩, hx0_nn⟩, hym_nn⟩,
    hmono_int⟩, hconv_int⟩, hsegs_ok⟩ := hchk
  have hSR : (0 : ℝ) < (cert.coordScale : ℝ) := by exact_mod_cast hS_pos
  have hUR : (0 : ℝ) < (cert.interpScale : ℝ) := by exact_mod_cast hU_pos
  have hmono : ∀ i < cert.pts.size - 1,
      cert.knotX i < cert.knotX (i + 1) ∧ cert.knotY (i + 1) ≤ cert.knotY i := by
    intro i hi
    have h := hmono_int i hi
    exact ⟨div_lt_div_of_pos_right (by exact_mod_cast h.1) hSR,
      div_le_div_of_nonneg_right (by exact_mod_cast h.2) hSR.le⟩
  have hconv : ∀ i < cert.pts.size - 2,
      (cert.knotY (i + 1) - cert.knotY i) * (cert.knotX (i + 2) - cert.knotX (i + 1)) ≤
        (cert.knotY (i + 2) - cert.knotY (i + 1)) * (cert.knotX (i + 1) - cert.knotX i) := by
    intro i hi
    have h := hconv_int i hi
    have hR : (((cert.pts.getD (i + 1) (0, 0)).2 : ℝ) - ((cert.pts.getD i (0, 0)).2 : ℝ)) *
        (((cert.pts.getD (i + 2) (0, 0)).1 : ℝ) - ((cert.pts.getD (i + 1) (0, 0)).1 : ℝ)) ≤
      (((cert.pts.getD (i + 2) (0, 0)).2 : ℝ) - ((cert.pts.getD (i + 1) (0, 0)).2 : ℝ)) *
        (((cert.pts.getD (i + 1) (0, 0)).1 : ℝ) - ((cert.pts.getD i (0, 0)).1 : ℝ)) := by
      exact_mod_cast h
    have hdiv := div_le_div_of_nonneg_right hR (sq_nonneg (cert.coordScale : ℝ))
    simp only [LogPolyCert.knotX, LogPolyCert.knotY]
    have hL : ((((cert.pts.getD (i + 1) (0, 0)).2 : ℝ) / (cert.coordScale : ℝ) -
          ((cert.pts.getD i (0, 0)).2 : ℝ) / (cert.coordScale : ℝ)) *
        (((cert.pts.getD (i + 2) (0, 0)).1 : ℝ) / (cert.coordScale : ℝ) -
          ((cert.pts.getD (i + 1) (0, 0)).1 : ℝ) / (cert.coordScale : ℝ))) =
        ((((cert.pts.getD (i + 1) (0, 0)).2 : ℝ) - ((cert.pts.getD i (0, 0)).2 : ℝ)) *
          (((cert.pts.getD (i + 2) (0, 0)).1 : ℝ) - ((cert.pts.getD (i + 1) (0, 0)).1 : ℝ))) /
        (cert.coordScale : ℝ) ^ 2 := by field_simp [hSR.ne']
    have hRr : ((((cert.pts.getD (i + 2) (0, 0)).2 : ℝ) / (cert.coordScale : ℝ) -
          ((cert.pts.getD (i + 1) (0, 0)).2 : ℝ) / (cert.coordScale : ℝ)) *
        (((cert.pts.getD (i + 1) (0, 0)).1 : ℝ) / (cert.coordScale : ℝ) -
          ((cert.pts.getD i (0, 0)).1 : ℝ) / (cert.coordScale : ℝ))) =
        ((((cert.pts.getD (i + 2) (0, 0)).2 : ℝ) - ((cert.pts.getD (i + 1) (0, 0)).2 : ℝ)) *
          (((cert.pts.getD (i + 1) (0, 0)).1 : ℝ) - ((cert.pts.getD i (0, 0)).1 : ℝ))) /
        (cert.coordScale : ℝ) ^ 2 := by field_simp [hSR.ne']
    rw [hL, hRr]
    exact hdiv
  have hknot_mem : ∀ k < cert.pts.size, (cert.knotX k, cert.knotY k) ∈ cert.logRegion :=
    fun k hk => knot_mem_logRegion cert hm2 hmono hconv hk
  have hexp_mem_T : ∀ p ∈ cert.logRegion, (Real.exp p.1, Real.exp p.2) ∈ cert.toUpperSet := by
    intro p hp
    exact mem_upperClosure.2 ⟨(Real.exp p.1, Real.exp p.2),
      ⟨Real.exp_pos _, Real.exp_pos _, by simpa using hp⟩, le_rfl⟩
  have hmem_T_iff : ∀ p : ℝ × ℝ, p ∈ cert.toUpperSet →
      0 < p.1 ∧ 0 < p.2 ∧ (Real.log p.1, Real.log p.2) ∈ cert.logRegion := by
    intro p hp
    rcases mem_upperClosure.1 hp with ⟨q, ⟨hq1, hq2, hqL⟩, hpq1, hpq2⟩
    have hp1 : 0 < p.1 := lt_of_lt_of_le hq1 hpq1
    have hp2 : 0 < p.2 := lt_of_lt_of_le hq2 hpq2
    refine ⟨hp1, hp2, logRegion_upper cert hmono hqL
      ⟨Real.log_le_log hq1 hpq1, Real.log_le_log hq2 hpq2⟩⟩
  have hne : (cert.toUpperSet : Set (ℝ × ℝ)).Nonempty :=
    ⟨(Real.exp (cert.knotX 0), Real.exp (cert.knotY 0)),
      hexp_mem_T _ (hknot_mem 0 (by omega))⟩
  have hge1 : upperClosure ({(1, 1)} : Set (ℝ × ℝ)) ≤ cert.toUpperSet := by
    intro p hp
    obtain ⟨hp1, hp2, hx, hy, _⟩ := hmem_T_iff p hp
    have hx0' : 0 ≤ cert.knotX 0 :=
      div_nonneg (by exact_mod_cast hx0_nn) hSR.le
    have hym' : 0 ≤ cert.knotY (cert.pts.size - 1) :=
      div_nonneg (by exact_mod_cast hym_nn) hSR.le
    have h1 : 1 ≤ p.1 := by
      have := Real.exp_le_exp.2 (le_trans hx0' hx)
      rwa [Real.exp_zero, Real.exp_log hp1] at this
    have h2 : 1 ≤ p.2 := by
      have := Real.exp_le_exp.2 (le_trans hym' hy)
      rwa [Real.exp_zero, Real.exp_log hp2] at this
    exact mem_upperClosure.2 ⟨(1, 1), rfl, h1, h2⟩
  have hwit_mem : ∀ w : PolyPtWitness, w.idx + 1 < cert.pts.size → w.num ≤ cert.interpScale →
      (((evalX cert w : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ)),
       ((evalY cert w : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ))) ∈
        cert.logRegion := by
    intro w hidx hnum
    let t : ℝ := (w.num : ℝ) / (cert.interpScale : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hUR).2 (by exact_mod_cast hnum)
    have hconv_pt := logRegion_convex cert (hknot_mem w.idx (by omega))
      (hknot_mem (w.idx + 1) hidx) (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
    have hX : (1 - t) * cert.knotX w.idx + t * cert.knotX (w.idx + 1) =
        (evalX cert w : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ) := by
      simp only [t, LogPolyCert.knotX, evalX]
      push_cast; field_simp [hSR.ne', hUR.ne']
    have hY : (1 - t) * cert.knotY w.idx + t * cert.knotY (w.idx + 1) =
        (evalY cert w : ℝ) / ((cert.coordScale * cert.interpScale : ℕ) : ℝ) := by
      simp only [t, LogPolyCert.knotY, evalY]
      push_cast; field_simp [hSR.ne', hUR.ne']
    rwa [hX, hY] at hconv_pt
  have hc1_ep := fun (r : ℕ) (w : EndpointWitness) hcw =>
    checkEndpoint_c1_sound (r := r) (w := w) hS_pos hU_pos hB_pos hwit_mem hcw
  have hc2_ep := fun (r : ℕ) (w : EndpointWitness) hcw =>
    checkEndpoint_c2_sound (r := r) (w := w) hS_pos hU_pos hB_pos hwit_mem hcw
  -- Prove `advanceInf cert.toUpperSet ≤ shift cert.toUpperSet cert.delta`
  refine ⟨hne, hge1, ?_⟩
  intro r hr
  have hr' : (r.1 * Real.exp (-cert.delta), r.2 * Real.exp (-cert.delta)) ∈ cert.toUpperSet :=
    mem_shift_iff.1 hr
  obtain ⟨hr1', hr2', hlog_mem⟩ := hmem_T_iff _ hr'
  have hr1 : 0 < r.1 := by
    have := mul_pos hr1' (Real.exp_pos cert.delta)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have hr2 : 0 < r.2 := by
    have := mul_pos hr2' (Real.exp_pos cert.delta)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have hlog1 : Real.log (r.1 * Real.exp (-cert.delta)) = Real.log r.1 - cert.delta := by
    rw [Real.log_mul hr1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlog2 : Real.log (r.2 * Real.exp (-cert.delta)) = Real.log r.2 - cert.delta := by
    rw [Real.log_mul hr2.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [hlog1, hlog2] at hlog_mem
  obtain ⟨i, hi, θ, hθ0, hθ1, hsegX, hsegY⟩ := logRegion_ge_segment cert hm2 hmono hlog_mem
  let Xθ : ℝ := (1 - θ) * (cert.knotX i + cert.delta) + θ * (cert.knotX (i + 1) + cert.delta)
  let Yθ : ℝ := (1 - θ) * (cert.knotY i + cert.delta) + θ * (cert.knotY (i + 1) + cert.delta)
  have hXθ_le : Real.exp Xθ ≤ r.1 := by
    rw [← Real.exp_log hr1]; apply Real.exp_le_exp.2; dsimp [Xθ]; linarith
  have hYθ_le : Real.exp Yθ ≤ r.2 := by
    rw [← Real.exp_log hr2]; apply Real.exp_le_exp.2; dsimp [Yθ]; linarith
  have hs_ok := hsegs_ok i hi
  set s := cert.segs.getD i ⟨false, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  cases hC : s.isC2
  · rw [hC] at hs_ok
    obtain ⟨pl0, pb0, hpl0, hpb0, hw0, hxl0, hh0⟩ := hc1_ep i s.startW hs_ok.1
    obtain ⟨pl1, pb1, hpl1, hpb1, hw1, hxl1, hh1⟩ := hc1_ep (i + 1) s.endW hs_ok.2
    let pl : ℝ × ℝ := ((1 - θ) * pl0.1 + θ * pl1.1, (1 - θ) * pl0.2 + θ * pl1.2)
    let pb : ℝ × ℝ := ((1 - θ) * pb0.1 + θ * pb1.1, (1 - θ) * pb0.2 + θ * pb1.2)
    have hpl : pl ∈ cert.logRegion :=
      logRegion_convex cert hpl0 hpl1 (by linarith) hθ0 (by ring)
    have hpb : pb ∈ cert.logRegion :=
      logRegion_convex cert hpb0 hpb1 (by linarith) hθ0 (by ring)
    refine mem_advanceInf_iff.2 (Or.inl ⟨(Real.exp pl.1, Real.exp pl.2), hexp_mem_T pl hpl,
      (Real.exp pb.1, Real.exp pb.2), hexp_mem_T pb hpb, ?_⟩)
    have hconv_w : softmax (pl.2 + Real.log 2) pb.1 ≤ Xθ := by
      have heq : pl.2 + Real.log 2 = (1 - θ) * (pl0.2 + Real.log 2) + θ * (pl1.2 + Real.log 2) := by
        dsimp [pl]; ring
      rw [heq]
      exact le_trans (softmax_convex (by linarith) hθ0 (by ring))
        (by dsimp [Xθ]; nlinarith)
    have hconv_h1 : pl.1 ≤ Yθ := by dsimp [pl, Yθ]; nlinarith
    have hconv_h2 : softmax (pl.1 - Real.log 2) pb.2 ≤ Yθ := by
      have heq : pl.1 - Real.log 2 = (1 - θ) * (pl0.1 - Real.log 2) + θ * (pl1.1 - Real.log 2) := by
        dsimp [pl]; ring
      rw [heq]
      exact le_trans (softmax_convex (by linarith) hθ0 (by ring))
        (by dsimp [Yθ]; nlinarith)
    constructor
    · simp only [c1InfMap_fst]
      have h1 : 2 * Real.exp pl.2 + Real.exp pb.1 ≤ Real.exp Xθ := by
        have h2 : 2 * Real.exp pl.2 = Real.exp (pl.2 + Real.log 2) := by
          symm; rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
        rw [h2]
        exact (Real.log_le_iff_le_exp (by positivity)).1 hconv_w
      exact le_trans h1 hXθ_le
    · simp only [c1InfMap_snd]
      have h1 : Real.exp pl.1 / 2 + max (Real.exp pl.1 / 2) (Real.exp pb.2) ≤ Real.exp Yθ := by
        rw [add_max, max_le_iff]
        constructor
        · have : Real.exp pl.1 / 2 + Real.exp pl.1 / 2 = Real.exp pl.1 := by ring
          rw [this]; exact Real.exp_le_exp.2 hconv_h1
        · have h2 : Real.exp pl.1 / 2 = Real.exp (pl.1 - Real.log 2) := by
            symm; rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [h2]
          exact (Real.log_le_iff_le_exp (by positivity)).1 hconv_h2
      exact le_trans h1 hYθ_le
  · rw [hC] at hs_ok
    obtain ⟨pl0, pb0, hpl0, hpb0, hyl0, hxb0, hh0⟩ := hc2_ep i s.startW hs_ok.1
    obtain ⟨pl1, pb1, hpl1, hpb1, hyl1, hxb1, hh1⟩ := hc2_ep (i + 1) s.endW hs_ok.2
    let pl : ℝ × ℝ := ((1 - θ) * pl0.1 + θ * pl1.1, (1 - θ) * pl0.2 + θ * pl1.2)
    let pb : ℝ × ℝ := ((1 - θ) * pb0.1 + θ * pb1.1, (1 - θ) * pb0.2 + θ * pb1.2)
    have hpl : pl ∈ cert.logRegion :=
      logRegion_convex cert hpl0 hpl1 (by linarith) hθ0 (by ring)
    have hpb : pb ∈ cert.logRegion :=
      logRegion_convex cert hpb0 hpb1 (by linarith) hθ0 (by ring)
    refine mem_advanceInf_iff.2 (Or.inr ⟨(Real.exp pl.1, Real.exp pl.2), hexp_mem_T pl hpl,
      (Real.exp pb.1, Real.exp pb.2), hexp_mem_T pb hpb, ?_⟩)
    have hconv_yl : pl.2 + Real.log 2 ≤ Xθ := by dsimp [pl, Xθ]; nlinarith
    have hconv_xb : pb.1 ≤ Xθ := by dsimp [pb, Xθ]; nlinarith
    have hconv_h : softmax pl.1 pb.2 ≤ Yθ := by
      have hsc := softmax_convex (p := 1 - θ) (q := θ) (a₁ := pl0.1) (a₂ := pl1.1)
        (b₁ := pb0.2) (b₂ := pb1.2) (by linarith) hθ0 (by ring)
      exact le_trans hsc (by dsimp [Yθ]; nlinarith)
    constructor
    · simp only [c2InfMap_fst]
      have h1 : max (2 * Real.exp pl.2) (Real.exp pb.1) ≤ Real.exp Xθ := by
        rw [max_le_iff]
        refine ⟨?_, Real.exp_le_exp.2 hconv_xb⟩
        have h2 : 2 * Real.exp pl.2 = Real.exp (pl.2 + Real.log 2) := by
          symm; rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
        rw [h2]; exact Real.exp_le_exp.2 hconv_yl
      exact le_trans h1 hXθ_le
    · simp only [c2InfMap_snd]
      exact le_trans ((Real.log_le_iff_le_exp (by positivity)).1 hconv_h) hYθ_le

end

end Papers.arxiv_2506_09269
