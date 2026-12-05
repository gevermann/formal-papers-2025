module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2502_10353.Defs

import Papers.arxiv_2502_10353.AssignmentLP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Limits of Menu Design (`arXiv:2502.10353v3`, Section 4.1)

Formalizes the information-theoretic lower bound of Section 4.1
(`\label{subsec:fundamental_limits}`, `\label{thm:info_theory_lower_bound}`) and Appendix E.2
(`\label{app:info_theoretic_proof}`) of `arXiv:2502.10353v3`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimum capacity and normalized error bound**: `cMin` ($\min_j \bar{c}_j$), `cMin_le`,
   `one_le_cMin`, `errInfo` ($\mathrm{errInfo}(\alpha, \varepsilon, m)$), and `errInfo_tendsto_zero`
   ($\mathrm{errInfo}(\alpha, \varepsilon, m) \to 0$ as $m \to \infty$).
2. **Information-theoretic lower bound (`thm_info_theory_lower_bound`)**: group-partition
   construction for $N = \alpha C$ ($\alpha > 1$), mean-zero Rademacher distribution in
   `uncertBall θHat ε`, and expected regret at least
   $(\min\{1, \alpha - 1\}\varepsilon -
   \mathrm{errInfo}(\alpha, \varepsilon, \min_j \bar{c}_j)) C$.
3. **Non-vacuity witness (`thm_info_theory_lower_bound_nonvacuous`)**: concrete parameter instance
   ($M = 2$, $\bar{c} = [100, 100]$, $\alpha = 3/2$, $N = 300$, $\varepsilon = 1/4$, $k = 1$)
   satisfying every hypothesis of `thm_info_theory_lower_bound` with strictly positive rate.

## Source correspondence

* `sections/complexity.tex`, lines 23–43 (`\label{thm:info_theory_lower_bound}`).
* `appendix/menu_limit_proofs.tex`, lines 35–130 (`\label{app:info_theoretic_proof}`).
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

/-! ## Information-Theoretic Lower Bound (`thm_info_theory_lower_bound`) -/

/-- Minimum provider capacity $\min_j \bar{c}_j$. -/
def cMin {M : ℕ} (cBar : Fin M → ℕ) : ℕ :=
  if h : 0 < M then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ cBar else 0

theorem cMin_le {M : ℕ} (cBar : Fin M → ℕ) (j : Fin M) : cMin cBar ≤ cBar j := by
  simp only [cMin, j.pos, ↓reduceDIte]; exact Finset.inf'_le cBar (Finset.mem_univ j)

theorem one_le_cMin {M : ℕ} {cBar : Fin M → ℕ} (hM : 1 ≤ M) (hc : ∀ j, 0 < cBar j) :
    1 ≤ cMin cBar := by
  have hM0 : 0 < M := hM; simp only [cMin, hM0, ↓reduceDIte]
  exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ hc j

/-- Explicit $o(1)$ normalized error bound vanishing as $m = \min_j \bar{c}_j \to \infty$. -/
def errInfo (α ε : ℝ) (m : ℕ) : ℝ :=
  ε * (1 / (m : ℝ) + Real.sqrt (α / (m : ℝ) + 1 / ((m : ℝ) ^ 2)))

theorem errInfo_tendsto_zero (α ε : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ errInfo α ε m) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun m : ℕ ↦ α / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    simpa [one_div, inv_pow] using h1.pow 2
  have hsq : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (α / (m : ℝ) + 1 / ((m : ℝ) ^ 2)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (by simpa using h2.add h3)
  simpa [errInfo] using (tendsto_const_nhds (x := ε)).mul (h1.add hsq)

private lemma errInfo_mul_le {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) {m c : ℕ}
    (hm : 1 ≤ m) (hmc : m ≤ c) :
    ε * (1 + Real.sqrt (α * (c : ℝ) + 1)) ≤ errInfo α ε m * (c : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le hm hmc
  have hmcR : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hmc
  have hsq : Real.sqrt (α / (c : ℝ) + 1 / ((c : ℝ) ^ 2)) * (c : ℝ) =
      Real.sqrt (α * (c : ℝ) + 1) := by
    calc Real.sqrt (α / (c : ℝ) + 1 / ((c : ℝ) ^ 2)) * (c : ℝ)
        = Real.sqrt (α / (c : ℝ) + 1 / ((c : ℝ) ^ 2)) * Real.sqrt ((c : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hcR.le]
      _ = Real.sqrt ((α / (c : ℝ) + 1 / ((c : ℝ) ^ 2)) * (c : ℝ) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (α * (c : ℝ) + 1) := by congr 1; field_simp
  have hmono : 1 / (c : ℝ) + Real.sqrt (α / (c : ℝ) + 1 / ((c : ℝ) ^ 2)) ≤
      1 / (m : ℝ) + Real.sqrt (α / (m : ℝ) + 1 / ((m : ℝ) ^ 2)) := by gcongr
  calc ε * (1 + Real.sqrt (α * (c : ℝ) + 1))
      = ε * (1 / (c : ℝ) + Real.sqrt (α / (c : ℝ) + 1 / ((c : ℝ) ^ 2))) * (c : ℝ) := by
        rw [mul_assoc, add_mul, one_div_mul_cancel hcR.ne', hsq]
    _ ≤ errInfo α ε m * (c : ℝ) := by unfold errInfo; gcongr

private lemma exists_groupSizes {M N : ℕ} (hM : 1 ≤ M) (cBar : Fin M → ℕ)
    (hc : ∀ j, 0 < cBar j) {α : ℝ} (hα : 1 < α) (hN : (N : ℝ) = α * (totalCap cBar : ℝ)) :
    ∃ n : Fin M → ℕ, (∀ j, cBar j ≤ n j) ∧ (∑ j, n j = N) ∧
      (∀ j, |(n j : ℝ) - α * (cBar j : ℝ)| ≤ 1) := by
  let b : Fin M → ℕ := fun j ↦ Nat.floor (α * (cBar j : ℝ))
  have hb_le : ∀ j, (b j : ℝ) ≤ α * (cBar j : ℝ) := fun j ↦
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hb_lt : ∀ j, α * (cBar j : ℝ) < (b j : ℝ) + 1 := fun j ↦ Nat.lt_floor_add_one _
  have hcb_le : ∀ j, cBar j ≤ b j := fun j ↦ by
    have hcR : (0 : ℝ) < (cBar j : ℝ) := by exact_mod_cast hc j
    have hlt : (cBar j : ℝ) < α * (cBar j : ℝ) := by nlinarith
    have hnat : cBar j < b j + 1 := by exact_mod_cast lt_trans hlt (hb_lt j)
    omega
  have hsum_le : ∑ j : Fin M, b j ≤ N := by
    exact_mod_cast (show ((∑ j : Fin M, b j : ℕ) : ℝ) ≤ (N : ℝ) by
      rw [Nat.cast_sum, hN, totalCap_def, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hb_le j)
  have hsum_lt : N < (∑ j : Fin M, b j) + M := by
    exact_mod_cast (show (N : ℝ) < ((∑ j : Fin M, b j + M : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sum, hN, totalCap_def, Nat.cast_sum, Finset.mul_sum]
      calc ∑ j : Fin M, α * (cBar j : ℝ)
          < ∑ j : Fin M, ((b j : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j _ ↦ hb_lt j
        _ = ∑ j : Fin M, (b j : ℝ) + (M : ℝ) := by simp [Finset.sum_add_distrib])
  let rem := N - ∑ j : Fin M, b j
  have hrem : rem < M := by omega
  let n : Fin M → ℕ := fun j ↦ b j + if j.1 < rem then 1 else 0
  have hsum_ind : ∑ j : Fin M, (if j.1 < rem then 1 else 0) = rem := by
    rw [← Finset.card_filter]
    refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, hk.trans hrem⟩) ?_ ?_ ?_
    · intro j hj; exact ⟨j.1, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
    · intro k hk; simp [hk]
    · intro _ _ _ _ h; exact congrArg Fin.val h
  refine ⟨n, fun j ↦ (hcb_le j).trans (Nat.le_add_right _ _), ?_, fun j ↦ ?_⟩
  · simp only [n, Finset.sum_add_distrib, hsum_ind]; omega
  · have h1 := hb_le j; have h2 := hb_lt j
    dsimp [n]; split_ifs <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

private lemma exists_disjoint_groups {M N : ℕ} (n : Fin M → ℕ) (hsum : ∑ j, n j = N) :
    ∃ G : Fin M → Finset (Fin N), (∀ j, (G j).card = n j) ∧
      (∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → Disjoint (G j₁) (G j₂)) ∧ (∀ i : Fin N, ∃ j : Fin M, i ∈ G j) := by
  let pref : ℕ → ℕ := fun k ↦ ∑ j : Fin M, if j.1 < k then n j else 0
  have hpref_succ : ∀ k (hk : k < M), pref (k + 1) = pref k + n ⟨k, hk⟩ := fun k hk ↦ by
    simp only [pref]; rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j : Fin M ↦ j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin M ↦ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hf, Finset.sum_insert (by simp), add_comm]
  have hpref_mono : ∀ {a b}, a ≤ b → pref a ≤ pref b := fun hab ↦
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
  have hprefM : pref M = N := by
    rw [← hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [j.2]
  let G : Fin M → Finset (Fin N) := fun j ↦
    Finset.univ.filter fun i : Fin N ↦ pref j.1 ≤ i.1 ∧ i.1 < pref (j.1 + 1)
  refine ⟨G, fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun i ↦ ?_⟩
  · have hs : pref (j.1 + 1) = pref j.1 + n j := by
      have h := hpref_succ j.1 j.2; rwa [Fin.eta] at h
    have hm : pref (j.1 + 1) ≤ pref M := hpref_mono j.2
    refine Finset.card_eq_of_bijective (n := n j) (fun r hr ↦ ⟨pref j.1 + r, by omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G] at hi
      exact ⟨i.1 - pref j.1, by omega, Fin.ext (by dsimp; omega)⟩
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]; omega
    · intro _ _ _ _ h; have h' := congrArg Fin.val h; dsimp at h'; omega
  · rw [Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G] at hi₁ hi₂
    rcases ne_iff_lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hm := hpref_mono (show j₁.1 + 1 ≤ j₂.1 by omega); omega
    · have hm := hpref_mono (show j₂.1 + 1 ≤ j₁.1 by omega); omega
  · have hrec : ∀ k ≤ M, ∀ x : ℕ, x < pref k →
        ∃ j : Fin M, j.1 < k ∧ pref j.1 ≤ x ∧ x < pref (j.1 + 1) := fun k hk ↦ by
      induction k with
      | zero => intro x hx; simp [pref] at hx
      | succ k ih =>
          intro x hx
          by_cases hxk : x < pref k
          · rcases ih (Nat.le_of_succ_le hk) x hxk with ⟨j, hj1, hj2, hj3⟩
            exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hj3⟩
          · refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, ?_, ?_⟩
            · change pref k ≤ x; omega
            · change x < pref (k + 1); exact hx
    rcases hrec M le_rfl i.1 (hprefM ▸ i.2) with ⟨j, _, hj1, hj2⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩

private def infoLB_thetaHat {N M : ℕ} (G : Fin M → Finset (Fin N)) (ε : ℝ) :
    Matrix (Fin N) (Fin (M + 1)) ℝ :=
  Matrix.of fun i o ↦
    match optToOption o with | none => (1 / 2 - ε) / 2 | some j => if i ∈ G j then 1 / 2 else 0

private def infoLB_theta {N M : ℕ} (G : Fin M → Finset (Fin N)) (ε : ℝ) (f : Fin N → Bool) :
    Matrix (Fin N) (Fin (M + 1)) ℝ :=
  Matrix.of fun i o ↦
    match optToOption o with
    | none => (1 / 2 - ε) / 2
    | some j => if i ∈ G j then 1 / 2 + (if f i then ε else -ε) else 0

private def flipBitEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun f := Function.update f i (!f i)
  invFun f := Function.update f i (!f i)
  left_inv f := by ext k; by_cases hk : k = i <;> simp [Function.update, hk]
  right_inv f := by ext k; by_cases hk : k = i <;> simp [Function.update, hk]

private lemma rademacher_abs_mean_le {N : ℕ} (S : Finset (Fin N)) :
    ((2 : ℝ) ^ N)⁻¹ *
        ∑ f : Fin N → Bool, |((S.filter fun i ↦ f i = true).card : ℝ) - (S.card : ℝ) / 2| ≤
      Real.sqrt (S.card : ℝ) / 2 := by
  let r : Fin N → (Fin N → Bool) → ℝ := fun i f ↦ if f i then 1 / 2 else -1 / 2
  have hdiff : ∀ f : Fin N → Bool,
      ((S.filter fun i ↦ f i = true).card : ℝ) - (S.card : ℝ) / 2 = ∑ i ∈ S, r i f := fun f ↦ by
    have hr : ∀ i, r i f = (if f i = true then (1 : ℝ) else 0) - 1 / 2 := fun i ↦ by
      cases hb : f i <;> simp [r, hb] <;> norm_num
    simp_rw [hr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_filter,
      Nat.cast_sum]; simp; ring
  have hflip : ∀ (i : Fin N) (f : Fin N → Bool), r i (flipBitEquiv i f) = -r i f := fun i f ↦ by
    cases hb : f i <;> simp [r, flipBitEquiv, hb] <;> norm_num
  have hvar : ∑ f : Fin N → Bool, (∑ i ∈ S, r i f) ^ 2 = (2 ^ N : ℝ) * (S.card : ℝ) / 4 := by
    have hexp : ∀ f : Fin N → Bool, (∑ i ∈ S, r i f) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, r i f * r j f :=
      fun f ↦ by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    have h1 : (∑ i ∈ S, ∑ f : Fin N → Bool, ∑ j ∈ S, r i f * r j f) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ f : Fin N → Bool, r i f * r j f :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1]
    have hinner : ∀ i ∈ S, ∀ j ∈ S,
        (∑ f : Fin N → Bool, r i f * r j f) = if i = j then (2 ^ N : ℝ) / 4 else 0 :=
        fun i _ j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hsq : ∀ f, r i f * r i f = (1 / 4 : ℝ) :=
          fun f ↦ by cases hb : f i <;> simp [r, hb] <;> norm_num
        simp [hsq, Finset.card_univ, Fintype.card_bool]; ring
      · simp only [hij, ↓reduceIte]
        have hsym : ∑ f : Fin N → Bool, r i f * r j f = ∑ f : Fin N → Bool, -(r i f * r j f) := by
          conv_lhs => rw [← Equiv.sum_comp (flipBitEquiv i)]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hrj : r j (flipBitEquiv i f) = r j f := by
            simp [r, flipBitEquiv, Function.update_of_ne (Ne.symm hij)]
          rw [hflip i f, hrj]; ring
        rw [Finset.sum_neg_distrib] at hsym; linarith
    calc ∑ i ∈ S, ∑ j ∈ S, ∑ f : Fin N → Bool, r i f * r j f
        = ∑ i ∈ S, ∑ j ∈ S, if i = j then (2 ^ N : ℝ) / 4 else 0 :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hinner i hi j hj
      _ = (2 ^ N : ℝ) * (S.card : ℝ) / 4 := by simp; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
    (fun _ ↦ (1 : ℝ)) (fun f ↦ |∑ i ∈ S, r i f|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    sq_abs, hvar] at hcs
  have hbound : (∑ f : Fin N → Bool, |∑ i ∈ S, r i f|) ^ 2 ≤
      ((2 : ℝ) ^ N * (Real.sqrt (S.card : ℝ) / 2)) ^ 2 :=
    hcs.trans_eq (by rw [show ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * (S.card : ℝ) / 4)) =
      ((2 : ℝ) ^ N) ^ 2 * ((Real.sqrt (S.card : ℝ)) ^ 2 / 4) by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring]; ring)
  have hle := (abs_le_of_sq_le_sq' hbound (by positivity)).2
  calc ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, |((S.filter fun i ↦ f i = true).card : ℝ) -
        (S.card : ℝ) / 2|
      = ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, |∑ i ∈ S, r i f| := by simp_rw [hdiff]
    _ ≤ ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (Real.sqrt (S.card : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.sqrt (S.card : ℝ) / 2 := by field_simp

private lemma tsum_pmf_map_fintype {α β : Type*} [Fintype α] (p : PMF α) (u : α → β) (g : β → ℝ) :
    ∑' b : β, (p.map u b).toReal * g b = ∑ a : α, (p a).toReal * g (u a) := by
  classical
  let s : Finset β := Finset.univ.image u
  have hsupp : Function.support (fun b ↦ (p.map u b).toReal * g b) ⊆ (s : Set β) := fun b hb ↦ by
    by_contra hns
    have h0 : p.map u b = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun a ↦ by
        split_ifs with heq <;>
          [exact absurd (heq ▸ Finset.mem_image_of_mem u (Finset.mem_univ a)) hns; rfl]
    rw [Function.mem_support, h0, ENNReal.toReal_zero, zero_mul] at hb; exact hb rfl
  rw [tsum_eq_sum (s := s) fun b hb ↦ by by_contra h; exact hb (hsupp h)]
  have hmap : ∀ b : β, (p.map u b).toReal = ∑ a : α, if b = u a then (p a).toReal else 0 :=
    fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    · intro a _; split_ifs; exacts [p.apply_ne_top a, ENNReal.zero_ne_top]
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (u a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hm; exact absurd (Finset.mem_image_of_mem u (Finset.mem_univ a)) hm

private lemma infoLB_mean0 {M N : ℕ} (G : Fin M → Finset (Fin N)) (ε : ℝ)
    (i : Fin N) (o : Fin (M + 1)) :
    (∑ f : Fin N → Bool, (infoLB_theta G ε f i o - infoLB_thetaHat G ε i o)) = 0 := by
  rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
  · simp [infoLB_theta, infoLB_thetaHat]
  · by_cases hij : i ∈ G j
    · have hterm : ∀ f, infoLB_theta G ε f i (providerOpt j) -
          infoLB_thetaHat G ε i (providerOpt j) = if f i then ε else -ε := fun f ↦ by
        simp [infoLB_theta, infoLB_thetaHat, hij]
      simp_rw [hterm]
      have hsym : ∑ f : Fin N → Bool, (if f i then ε else -ε) =
          ∑ f : Fin N → Bool, -(if f i then ε else -ε) := by
        conv_lhs => rw [← Equiv.sum_comp (flipBitEquiv i)]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        cases hb : f i <;> simp [flipBitEquiv, hb]
      rw [Finset.sum_neg_distrib] at hsym; linarith
    · simp [infoLB_theta, infoLB_thetaHat, hij]

private lemma infoLB_ball {M N : ℕ} (G : Fin M → Finset (Fin N)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    IsUtilityMatrix (infoLB_thetaHat G ε) ∧
      (∀ f, infoLB_theta G ε f ∈ uncertBall (infoLB_thetaHat G ε) ε) := by
  refine ⟨isUtilityMatrix_iff.mpr fun i o ↦ ?_, fun f ↦ mem_uncertBall_iff.mpr
    ⟨isUtilityMatrix_iff.mpr fun i o ↦ ?_, fun i o ↦ ?_⟩⟩
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp only [infoLB_thetaHat, Matrix.of_apply, optToOption_exitOpt]; constructor <;> linarith
    · simp only [infoLB_thetaHat, Matrix.of_apply, optToOption_providerOpt]
      split_ifs <;> constructor <;> norm_num
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp only [infoLB_theta, Matrix.of_apply, optToOption_exitOpt]; constructor <;> linarith
    · simp only [infoLB_theta, Matrix.of_apply, optToOption_providerOpt]
      split_ifs <;> constructor <;> linarith
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp [infoLB_theta, infoLB_thetaHat, hε0]
    · simp only [infoLB_theta, infoLB_thetaHat, Matrix.of_apply, optToOption_providerOpt]
      split_ifs <;> simp [abs_of_nonneg hε0, hε0]

private lemma infoLB_alg_ub {M N : ℕ} (G : Fin M → Finset (Fin N))
    (hGdisj : ∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → Disjoint (G j₁) (G j₂))
    (hGpart : ∀ i : Fin N, ∃ j : Fin M, i ∈ G j) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (cBar : Fin M → ℕ) (X : Matrix (Fin N) (Fin M) ℝ) (tie : TieRule N M)
    (D : PMF (Equiv.Perm (Fin N))) :
    ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, expectedWelfareOrder tie (infoLB_theta G ε f) X cBar D ≤
      ((N : ℝ) - (totalCap cBar : ℝ)) * ((1 / 2 - ε) / 2) + (1 / 2) * (totalCap cBar : ℝ) := by
  let θHat := infoLB_thetaHat G ε; let thetaOf := infoLB_theta G ε
  let γ : ℝ := (1 / 2 - ε) / 2; let C := totalCap cBar
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 / 2 - ε := by dsimp [γ]; linarith
  have hγ_half : γ ≤ 1 / 2 := by dsimp [γ]; linarith
  let groupOf : Fin N → Fin M := fun i ↦ Classical.choose (hGpart i)
  have hgroupOf : ∀ i, i ∈ G (groupOf i) := fun i ↦ Classical.choose_spec (hGpart i)
  have hgroup_uniq : ∀ i j, i ∈ G j → j = groupOf i := fun i j hij ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hGdisj hne) hij (hgroupOf i)
  have hstep_indep : ∀ (f : Fin N → Bool) (cap : Fin M → ℕ) (i : Fin N),
      selectOption tie (thetaOf f) X cap i =
        if X i (groupOf i) = 1 ∧ 0 < cap (groupOf i) then providerOpt (groupOf i) else exitOpt M :=
    fun f cap i ↦ by
    by_cases hcond : X i (groupOf i) = 1 ∧ 0 < cap (groupOf i)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
      refine selectOption_eq_of_strict_max tie (thetaOf f) X cap i
        ((providerOpt_mem_availOptions X cap i (groupOf i)).mpr hcond) ?_
      intro o' _ hne; rcases eq_exitOpt_or_exists_providerOpt o' with rfl | ⟨j', rfl⟩
      · simp only [thetaOf, infoLB_theta, Matrix.of_apply, optToOption_exitOpt,
          optToOption_providerOpt, hgroupOf i]
        cases f i <;> simp <;> linarith
      · have hj' : j' ≠ groupOf i := fun h ↦ hne (by rw [h])
        have hnot : i ∉ G j' := fun h ↦ hj' (hgroup_uniq i j' h)
        simp only [thetaOf, infoLB_theta, Matrix.of_apply, optToOption_providerOpt, hnot,
          ↓reduceIte, hgroupOf i]
        cases f i <;> simp <;> linarith
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond]
      refine selectOption_eq_of_strict_max tie (thetaOf f) X cap i
        (exitOpt_mem_availOptions X cap i) ?_
      intro o' ho' hne; rcases eq_exitOpt_or_exists_providerOpt o' with rfl | ⟨j', rfl⟩
      · exact absurd rfl hne
      · rw [providerOpt_mem_availOptions] at ho'
        have hnot : i ∉ G j' := fun h ↦ hcond (hgroup_uniq i j' h ▸ ho')
        simp only [thetaOf, infoLB_theta, Matrix.of_apply, optToOption_providerOpt,
          optToOption_exitOpt, hnot, ↓reduceIte]; exact hγ0
  have hfold_indep : ∀ (f : Fin N → Bool) (L : List (Fin N)) (st : SimState N M),
      L.foldl (stepSeq tie (thetaOf f) X) st =
        L.foldl (stepSeq tie (thetaOf (fun _ ↦ true)) X) st := fun f L st ↦ by
    induction L generalizing st with | nil => rfl | cons a rest ih =>
      simp only [List.foldl_cons, stepSeq_def, hstep_indep f st.cap a,
        hstep_indep (fun _ ↦ true) st.cap a]; exact ih _
  let f0 : Fin N → Bool := fun _ ↦ true
  let c0 : Equiv.Perm (Fin N) → Fin N → Fin (M + 1) := finalChoice tie (thetaOf f0) X cBar
  have hc0_eq : ∀ f σ i, finalChoice tie (thetaOf f) X cBar σ i = c0 σ i := fun f σ i ↦ by
    simp [c0, finalChoice_def, runList_def, hfold_indep]
  have hc0_opt : ∀ σ i, c0 σ i = exitOpt M ∨ c0 σ i = providerOpt (groupOf i) := fun σ i ↦ by
    rcases eq_exitOpt_or_exists_providerOpt (c0 σ i) with h | ⟨j, hj⟩
    · exact Or.inl h
    · have hge := exit_utility_le_finalChoice tie (thetaOf f0) X cBar σ i
      have hnot : ¬ i ∉ G j := fun hn ↦ by
        have hcj : finalChoice tie (thetaOf f0) X cBar σ i = providerOpt j := hj
        rw [hcj] at hge
        dsimp only [thetaOf, infoLB_theta] at hge
        simp only [Matrix.of_apply, optToOption_exitOpt, optToOption_providerOpt,
          hn, ↓reduceIte] at hge
        dsimp only [γ] at hγ0
        linarith
      rw [not_not] at hnot; exact Or.inr (hj.trans (congrArg providerOpt (hgroup_uniq i j hnot)))
  have hsum_swap : ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool,
      expectedWelfareOrder tie (thetaOf f) X cBar D =
      ∑ σ : Equiv.Perm (Fin N), (D σ).toReal *
        (((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, realizedWelfare tie (thetaOf f) X cBar σ) := by
    simp_rw [expectedWelfareOrder_def]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]; simp_rw [← Finset.mul_sum, mul_left_comm ((2 : ℝ) ^ N)⁻¹]
  rw [hsum_swap]
  have hperm_ub : ∀ σ : Equiv.Perm (Fin N),
      ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, realizedWelfare tie (thetaOf f) X cBar σ ≤
        ((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ) := fun σ ↦ by
    simp_rw [realizedWelfare_def, hc0_eq]; rw [Finset.sum_comm]
    have hpat : ∀ i : Fin N, ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, thetaOf f i (c0 σ i) =
        if c0 σ i = exitOpt M then γ else 1 / 2 := fun i ↦ by
      rcases hc0_opt σ i with he | hp
      · simp [he, thetaOf, infoLB_theta, γ, Fintype.card_bool]
      · simp only [hp, providerOpt_ne_exitOpt, ↓reduceIte]
        have heq : ∑ f : Fin N → Bool, thetaOf f i (providerOpt (groupOf i)) =
            ∑ f : Fin N → Bool, (1 / 2 + (thetaOf f i (providerOpt (groupOf i)) -
              θHat i (providerOpt (groupOf i)))) :=
          Finset.sum_congr rfl fun f _ ↦ by
            simp [thetaOf, θHat, infoLB_theta, infoLB_thetaHat, hgroupOf i]
        rw [heq, Finset.sum_add_distrib]
        dsimp only [thetaOf, θHat]
        rw [infoLB_mean0 G ε i (providerOpt (groupOf i)), add_zero]
        simp [Finset.card_univ, Fintype.card_bool]
    rw [Finset.mul_sum]; simp_rw [hpat]
    let S_match := Finset.univ.filter fun i : Fin N ↦ c0 σ i ≠ exitOpt M
    have hcard : S_match.card ≤ C := by
      have hpart : S_match = Finset.univ.biUnion fun j : Fin M ↦
          Finset.univ.filter fun i : Fin N ↦ c0 σ i = providerOpt j := by
        ext i; simp only [S_match, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hne ↦ (hc0_opt σ i).elim (absurd · hne) fun h ↦ ⟨groupOf i, h⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ providerOpt_ne_exitOpt j⟩
      rw [hpart, Finset.card_biUnion]
      · dsimp [C]; rw [totalCap_def]
        exact Finset.sum_le_sum fun j _ ↦ fill_le_cap tie (thetaOf f0) X cBar σ j
      · intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact hne (providerOpt_inj.mp (hi₁.symm.trans hi₂))
    have hsum_val : (∑ i : Fin N, if c0 σ i = exitOpt M then γ else 1 / 2) =
        ((N : ℝ) - (S_match.card : ℝ)) * γ + (S_match.card : ℝ) * (1 / 2) := by
      have hsplit : ∀ i : Fin N, (if c0 σ i = exitOpt M then γ else 1 / 2) =
          γ + (1 / 2 - γ) * if c0 σ i ≠ exitOpt M then 1 else 0 := fun i ↦ by
        by_cases h : c0 σ i = exitOpt M <;> simp [h]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [S_match, Finset.card_filter]; ring
    rw [hsum_val]
    have hcardR : (S_match.card : ℝ) ≤ (C : ℝ) := by exact_mod_cast hcard
    nlinarith
  calc ∑ σ : Equiv.Perm (Fin N), (D σ).toReal *
        (((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, realizedWelfare tie (thetaOf f) X cBar σ)
      ≤ ∑ σ, (D σ).toReal * (((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ)) :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hperm_ub σ) ENNReal.toReal_nonneg
    _ = ((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ) := by
        rw [← Finset.sum_mul, sum_pmf_toReal_eq_one D, one_mul]

private lemma infoLB_opt_lb_f {M N k : ℕ} (cBar n : Fin M → ℕ) (hk : 1 ≤ k)
    (G : Fin M → Finset (Fin N)) (hGcard : ∀ j, (G j).card = n j) (hcn : ∀ j, cBar j ≤ n j)
    (hGdisj : ∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → Disjoint (G j₁) (G j₂)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (tie : TieRule N M) (D : PMF (Equiv.Perm (Fin N))) (f : Fin N → Bool) :
    ((N : ℝ) - (totalCap cBar : ℝ)) * ((1 / 2 - ε) / 2) + (1 / 2) * (totalCap cBar : ℝ) +
        ε * ∑ j : Fin M, (2 * (min ((G j).filter fun i ↦ f i = true).card (cBar j) : ℝ) -
          (cBar j : ℝ)) ≤
      omniscientOpt tie (infoLB_theta G ε f) cBar k D := by
  let thetaOf := infoLB_theta G ε; let γ : ℝ := (1 / 2 - ε) / 2; let C := totalCap cBar
  let Gpos : Fin M → Finset (Fin N) := fun j ↦ (G j).filter fun i ↦ f i = true
  let Gneg : Fin M → Finset (Fin N) := fun j ↦ (G j).filter fun i ↦ f i = false
  have hsplit : ∀ j, (Gpos j).card + (Gneg j).card = n j := fun j ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
      simp [h1] at h2), ← hGcard j]
    congr 1; ext i; cases hb : f i <;> simp [hb]
  let A : Fin M → Finset (Fin N) := fun j ↦
    Classical.choose (Finset.exists_subset_card_eq (min_le_left (Gpos j).card (cBar j)))
  have hB_le : ∀ j, cBar j - min (Gpos j).card (cBar j) ≤ (Gneg j).card := fun j ↦ by
    have := hcn j; have := hsplit j; omega
  let B : Fin M → Finset (Fin N) := fun j ↦
    Classical.choose (Finset.exists_subset_card_eq (hB_le j))
  have hA_sub : ∀ j, A j ⊆ Gpos j := fun j ↦
    (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_left (Gpos j).card (cBar j)))).1
  have hA_card : ∀ j, (A j).card = min (Gpos j).card (cBar j) := fun j ↦
    (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_left (Gpos j).card (cBar j)))).2
  have hB_sub : ∀ j, B j ⊆ Gneg j :=
    fun j ↦ (Classical.choose_spec (Finset.exists_subset_card_eq (hB_le j))).1
  have hB_card : ∀ j, (B j).card = cBar j - min (Gpos j).card (cBar j) := fun j ↦
    (Classical.choose_spec (Finset.exists_subset_card_eq (hB_le j))).2
  let T : Fin M → Finset (Fin N) := fun j ↦ A j ∪ B j
  have hAB_disj : ∀ j, Disjoint (A j) (B j) := fun j ↦ Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    have h1 := (Finset.mem_filter.mp (hA_sub j hiA)).2
    have h2 := (Finset.mem_filter.mp (hB_sub j hiB)).2; simp [h1] at h2
  have hT_sub : ∀ j, T j ⊆ G j := fun j ↦
    Finset.union_subset ((hA_sub j).trans (Finset.filter_subset _ _))
      ((hB_sub j).trans (Finset.filter_subset _ _))
  have hT_card : ∀ j, (T j).card = cBar j := fun j ↦ by
    rw [Finset.card_union_of_disjoint (hAB_disj j), hA_card, hB_card]; omega
  let Y : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ if i ∈ T j then 1 else 0
  have hY_int : IsIntegralCapMatching cBar (allMenu N M) Y := by
    refine isIntegralCapMatching_iff.mpr ⟨isCapLPFeasible_iff.mpr ⟨fun i j ↦ by
      dsimp [Y]; split_ifs <;> norm_num, fun i j h ↦ by simp at h, fun i ↦ ?_, fun j ↦ ?_⟩,
      isBinaryMenu_iff.mpr fun i j ↦ by dsimp [Y]; split_ifs <;> simp⟩
    · by_cases hex : ∃ j₀ : Fin M, i ∈ T j₀
      · obtain ⟨j₀, hj₀⟩ := hex; rw [Finset.sum_eq_single j₀]
        · simp [Y, hj₀]
        · intro j _ hne
          have hni : i ∉ T j :=
            fun h ↦ Finset.disjoint_left.mp (hGdisj hne) (hT_sub j h) (hT_sub j₀ hj₀)
          simp [Y, hni]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · push Not at hex; simp [Y, hex]
    · have hY_sum : ∑ i : Fin N, Y i j = ((T j).card : ℝ) := by simp [Y]
      rw [hY_sum, hT_card]
  have hY_feas : IsFeasibleMenu k Y := isFeasibleMenu_iff.mpr ⟨hY_int.isBinaryMenu, fun i ↦ by
    rw [menuSize_def]; exact (hY_int.isCapLPFeasible.row_sum_le i).trans (by exact_mod_cast hk)⟩
  have hY_adv : ∀ i j, Y i j = 1 → 0 ≤ utilityAdv (thetaOf f) i j := fun i j hij ↦ by
    dsimp [Y] at hij; split_ifs at hij with hi
    · rw [utilityAdv_def]; have hiG := hT_sub j hi
      simp only [thetaOf, infoLB_theta, Matrix.of_apply, optToOption_providerOpt,
        optToOption_exitOpt, hiG, ↓reduceIte]
      cases f i <;> simp <;> linarith
    · norm_num at hij
  have hrel_Y : ∀ σ : Equiv.Perm (Fin N), realizedWelfare tie (thetaOf f) Y cBar σ =
      ((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ) +
        ε * ∑ j : Fin M, (2 * (min (Gpos j).card (cBar j) : ℝ) - (cBar j : ℝ)) := fun σ ↦ by
    have h1 := relRealizedWelfare_eq_lpPrimalObj_of_matching_nonneg tie (thetaOf f) hY_int hY_adv σ
    rw [relRealizedWelfare_def, lpPrimalObj_def] at h1
    have hexit : ∑ i : Fin N, thetaOf f i (exitOpt M) = (N : ℝ) * γ := by
      simp [thetaOf, infoLB_theta, γ]
    have hsum_Y : (∑ i : Fin N, ∑ j : Fin M, utilityAdvMat (thetaOf f) i j * Y i j) =
        ∑ j : Fin M, ∑ i ∈ T j, (thetaOf f i (providerOpt j) - γ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∈ T j) = T j := by ext i; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ T j
      · have hY1 : Y i j = 1 := by simp [Y, hi]
        rw [hY1, mul_one, utilityAdvMat_apply, utilityAdv_def]
        dsimp only [thetaOf, infoLB_theta, γ]
        simp [hi]
      · have hY0 : Y i j = 0 := by simp [Y, hi]
        rw [hY0, mul_zero]; simp [hi]
    have hinner : ∀ j : Fin M, (∑ i ∈ T j, (thetaOf f i (providerOpt j) - γ)) =
        (cBar j : ℝ) * (1 / 2 - γ) +
          ε * (2 * (min (Gpos j).card (cBar j) : ℝ) - (cBar j : ℝ)) := fun j ↦ by
      rw [Finset.sum_union (hAB_disj j)]
      have hA_sum : ∑ i ∈ A j, (thetaOf f i (providerOpt j) - γ) =
          ((A j).card : ℝ) * (1 / 2 + ε - γ) := by
        calc ∑ i ∈ A j, (thetaOf f i (providerOpt j) - γ)
            = ∑ _i ∈ A j, (1 / 2 + ε - γ) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hiG : i ∈ G j := hT_sub j (Finset.mem_union_left _ hi)
              have hfi : f i = true := (Finset.mem_filter.mp (hA_sub j hi)).2
              dsimp only [thetaOf, infoLB_theta]
              simp [hiG, hfi]
          _ = ((A j).card : ℝ) * (1 / 2 + ε - γ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hB_sum : ∑ i ∈ B j, (thetaOf f i (providerOpt j) - γ) =
          ((B j).card : ℝ) * (1 / 2 - ε - γ) := by
        calc ∑ i ∈ B j, (thetaOf f i (providerOpt j) - γ)
            = ∑ _i ∈ B j, (1 / 2 - ε - γ) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hiG : i ∈ G j := hT_sub j (Finset.mem_union_right _ hi)
              have hfi : f i = false := (Finset.mem_filter.mp (hB_sub j hi)).2
              dsimp only [thetaOf, infoLB_theta]
              simp [hiG, hfi]; ring
          _ = ((B j).card : ℝ) * (1 / 2 - ε - γ) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hA_sum, hB_sum, hA_card, hB_card,
        Nat.cast_sub (min_le_right (Gpos j).card (cBar j)), Nat.cast_min]
      ring
    rw [hsum_Y] at h1; simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum] at h1
    have hC_sum : ∑ j : Fin M, (cBar j : ℝ) = (C : ℝ) := by
      dsimp [C]; rw [totalCap_def, Nat.cast_sum]
    rw [hC_sum] at h1; linarith
  have hexp_Y : expectedWelfareOrder tie (thetaOf f) Y cBar D = ((N : ℝ) - (C : ℝ)) * γ +
      (1 / 2) * (C : ℝ) +
        ε * ∑ j : Fin M, (2 * (min (Gpos j).card (cBar j) : ℝ) - (cBar j : ℝ)) := by
    rw [expectedWelfareOrder_def]; simp_rw [hrel_Y, ← Finset.sum_mul, sum_pmf_toReal_eq_one D,
      one_mul]
  exact hexp_Y.symm.trans_le (expectedWelfareOrder_le_omniscientOpt tie (thetaOf f) hY_feas D)

private lemma min_sub_abs_le_min (a b x : ℝ) : min a b - |x - a| ≤ min x b := by
  by_cases h : x ≤ b
  · rw [min_eq_left h]
    exact (sub_le_sub_right (min_le_left a b) _).trans
      (by rw [abs_sub_comm]; linarith [le_abs_self (a - x)])
  · rw [min_eq_right (le_of_not_ge h)]
    exact (sub_le_sub_right (min_le_right a b) _).trans (by linarith [abs_nonneg (x - a)])

/-- **Theorem 2** (`\label{thm:info_theory_lower_bound}`): For any $M \ge 1$, positive capacities
$\bar{c}_j$, oversubscription ratio $\alpha > 1$ with $N = \alpha C$, $0 \le \varepsilon < 1/2$,
and $k \ge 1$, there exists an estimate $\hat{\boldsymbol{\theta}}$ and mean-zero distribution
$P_{\boldsymbol{\theta}}$ supported in $\mathcal{B}(\hat{\boldsymbol{\theta}}, \varepsilon)$
such that every deterministic algorithm faces expected regret at least
$(\min\{1, \alpha - 1\}\varepsilon - \mathrm{errInfo}(\alpha, \varepsilon, \min_j \bar{c}_j)) C$. -/
theorem thm_info_theory_lower_bound {M N k : ℕ} (hM : 1 ≤ M) (cBar : Fin M → ℕ)
    (hc : ∀ j, 0 < cBar j) {α ε : ℝ} (hα : 1 < α)
    (hN : (N : ℝ) = α * (totalCap cBar : ℝ)) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hk : 1 ≤ k) (tie : TieRule N M) :
    ∃ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ,
      ∃ P_θ : PMF (Matrix (Fin N) (Fin (M + 1)) ℝ),
        IsUtilityMatrix θHat ∧ (∀ θ ∈ P_θ.support, θ ∈ uncertBall θHat ε) ∧
          (∀ i o, (∑' θ, (P_θ θ).toReal * (θ i o - θHat i o)) = 0) ∧
          ∀ (alg : Matrix (Fin N) (Fin (M + 1)) ℝ → Matrix (Fin N) (Fin M) ℝ),
            IsFeasibleMenu k (alg θHat) →
              let D := uniformPMF (Equiv.Perm (Fin N))
              (min 1 (α - 1) * ε - errInfo α ε (cMin cBar)) * (totalCap cBar : ℝ) ≤
                ∑' θ, (P_θ θ).toReal *
                  (omniscientOpt tie θ cBar k D -
                    expectedWelfareOrder tie θ (alg θHat) cBar D) := by
  obtain ⟨n, hcn, hnSum, hnApprox⟩ := exists_groupSizes hM cBar hc hα hN
  obtain ⟨G, hGcard, hGdisj, hGpart⟩ := exists_disjoint_groups n hnSum
  let θHat := infoLB_thetaHat G ε; let thetaOf := infoLB_theta G ε
  let U := uniformPMF (Fin N → Bool); let P_θ := U.map thetaOf; let γ : ℝ := (1 / 2 - ε) / 2
  obtain ⟨hθHat, hball⟩ := infoLB_ball G hε0 hε
  have hU_toReal : ∀ f : Fin N → Bool, (U f).toReal = ((2 : ℝ) ^ N)⁻¹ := fun f ↦ by
    rw [uniformPMF_toReal]; simp [Fintype.card_bool]
  refine ⟨θHat, P_θ, hθHat, ?_, ?_, ?_⟩
  · intro θ hθ; rw [PMF.mem_support_map_iff] at hθ; rcases hθ with ⟨f, _, rfl⟩; exact hball f
  · intro i o; rw [tsum_pmf_map_fintype]; simp_rw [hU_toReal, ← Finset.mul_sum]
    dsimp only [thetaOf, θHat]; rw [infoLB_mean0, mul_zero]
  · intro alg _ D
    let C := totalCap cBar
    have halg_ub := infoLB_alg_ub G hGdisj hGpart hε0 hε cBar (alg θHat) tie D
    have hopt_avg : ((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ) +
        (min 1 (α - 1) * ε - errInfo α ε (cMin cBar)) * (C : ℝ) ≤
        ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, omniscientOpt tie (thetaOf f) cBar k D := by
      have havg_step : ((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ) +
          ε * ∑ j : Fin M, (((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool,
            (2 * (min (((G j).filter fun i ↦ f i = true).card : ℝ) (cBar j : ℝ)) -
              (cBar j : ℝ))) ≤
          ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool, omniscientOpt tie (thetaOf f) cBar k D := by
        have hs := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦
          infoLB_opt_lb_f cBar n hk G hGcard hcn hGdisj hε0 hε tie D f
        have havg_eq : ∑ f : Fin N → Bool, (((N : ℝ) - (totalCap cBar : ℝ)) * ((1 / 2 - ε) / 2) +
            (1 / 2) * (totalCap cBar : ℝ) +
            ε * ∑ j : Fin M, (2 * (min ((G j).filter fun i ↦ f i = true).card (cBar j) : ℝ) -
              (cBar j : ℝ))) =
            (2 : ℝ) ^ N * (((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ)) +
              ε * ∑ j : Fin M, ∑ f : Fin N → Bool,
                (2 * (min ((G j).filter fun i ↦ f i = true).card (cBar j) : ℝ) -
                  (cBar j : ℝ)) := by
          dsimp only [C, γ]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← Finset.mul_sum, Finset.sum_comm]
        have hsm := mul_le_mul_of_nonneg_left (havg_eq.symm.trans_le hs)
          (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
        have hpow_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
        have hclean : ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (((N : ℝ) - (C : ℝ)) * γ +
            (1 / 2) * (C : ℝ)) + ε * ∑ j : Fin M, ∑ f : Fin N → Bool,
            (2 * (min ((G j).filter fun i ↦ f i = true).card (cBar j) : ℝ) -
              (cBar j : ℝ))) =
            ((N : ℝ) - (C : ℝ)) * γ + (1 / 2) * (C : ℝ) +
              ε * ∑ j : Fin M, ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool,
                (2 * (min ((G j).filter fun i ↦ f i = true).card (cBar j) : ℝ) -
                  (cBar j : ℝ)) := by
          simp_rw [← Finset.mul_sum]; field_simp
        nlinarith
      have hj_lb : ∀ j : Fin M, min 1 (α - 1) * ε * (cBar j : ℝ) -
          errInfo α ε (cMin cBar) * (cBar j : ℝ) ≤
            ε * (((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool,
              (2 * (min (((G j).filter fun i ↦ f i = true).card : ℝ) (cBar j : ℝ)) -
                (cBar j : ℝ))) := fun j ↦ by
        have hlip : ∀ f : Fin N → Bool, min ((n j : ℝ) / 2) (cBar j : ℝ) -
                |(((G j).filter fun i ↦ f i = true).card : ℝ) - (n j : ℝ) / 2| ≤
              min (((G j).filter fun i ↦ f i = true).card : ℝ) (cBar j : ℝ) :=
          fun f ↦ min_sub_abs_le_min ((n j : ℝ) / 2) (cBar j : ℝ) _
        have hdet : min 1 (α - 1) * (cBar j : ℝ) - 1 ≤
            2 * min ((n j : ℝ) / 2) (cBar j : ℝ) - (cBar j : ℝ) := by
          have hn_lb : α * (cBar j : ℝ) - 1 ≤ (n j : ℝ) := by linarith [(abs_le.mp (hnApprox j)).1]
          have h1 : (α - 1) * (cBar j : ℝ) - 1 ≤ (n j : ℝ) - (cBar j : ℝ) := by linarith
          have h2 : min 1 (α - 1) * (cBar j : ℝ) - 1 ≤
              min ((n j : ℝ) - (cBar j : ℝ)) (cBar j : ℝ) := by
            rw [le_min_iff]; constructor
            · exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
                (Nat.cast_nonneg _)) 1).trans h1
            · exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
                (Nat.cast_nonneg _)) 1).trans (by linarith)
          have heq_min : min ((n j : ℝ) - (cBar j : ℝ)) (cBar j : ℝ) =
              2 * min ((n j : ℝ) / 2) (cBar j : ℝ) - (cBar j : ℝ) := by
            by_cases hle2 : (n j : ℝ) ≤ 2 * (cBar j : ℝ)
            · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
            · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
          exact h2.trans_eq heq_min
        have hrad := hGcard j ▸ rademacher_abs_mean_le (G j)
        have hsqrt_le : Real.sqrt (n j : ℝ) ≤ Real.sqrt (α * (cBar j : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [(abs_le.mp (hnApprox j)).2])
        have herr := errInfo_mul_le (by linarith : 0 < α) hε0 (one_le_cMin hM hc) (cMin_le cBar j)
        have havg_j : min 1 (α - 1) * (cBar j : ℝ) - (1 + Real.sqrt (α * (cBar j : ℝ) + 1)) ≤
            ((2 : ℝ) ^ N)⁻¹ * ∑ f : Fin N → Bool,
              (2 * (min (((G j).filter fun i ↦ f i = true).card : ℝ) (cBar j : ℝ)) -
                (cBar j : ℝ)) := by
          have hs : ∑ f : Fin N → Bool, (2 * min ((n j : ℝ) / 2) (cBar j : ℝ) - (cBar j : ℝ) -
                2 * |(((G j).filter fun i ↦ f i = true).card : ℝ) - (n j : ℝ) / 2|) ≤
              ∑ f : Fin N → Bool,
                (2 * min (((G j).filter fun i ↦ f i = true).card : ℝ) (cBar j : ℝ) -
                  (cBar j : ℝ)) :=
            Finset.sum_le_sum fun f _ ↦ by linarith [hlip f]
          have hsm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← Finset.mul_sum, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
            mul_left_comm ((2 : ℝ) ^ N)⁻¹ 2 _] at hsm
          linarith
        have hm1 := mul_le_mul_of_nonneg_left havg_j hε0
        calc min 1 (α - 1) * ε * (cBar j : ℝ) - errInfo α ε (cMin cBar) * (cBar j : ℝ)
            ≤ min 1 (α - 1) * ε * (cBar j : ℝ) - ε * (1 + Real.sqrt (α * (cBar j : ℝ) + 1)) :=
              sub_le_sub_left herr _
          _ = ε * (min 1 (α - 1) * (cBar j : ℝ) - (1 + Real.sqrt (α * (cBar j : ℝ) + 1))) := by ring
          _ ≤ _ := hm1
      have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_lb j
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_j
      have hC_sum : ∑ j : Fin M, (cBar j : ℝ) = (C : ℝ) := by
        dsimp [C]; rw [totalCap_def, Nat.cast_sum]
      rw [hC_sum] at hsum_j; linarith
    rw [tsum_pmf_map_fintype, Finset.sum_congr rfl fun f _ ↦ by rw [hU_toReal f, mul_sub],
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [C, γ, thetaOf] at hopt_avg ⊢
    linarith [hopt_avg, halg_ub]

/-- Non-vacuity witness: concrete parameters ($M = 2$, $\bar{c} = [100, 100]$, $\alpha = 3/2$,
$N = 300$, $\varepsilon = 1/4$, $k = 1$) satisfy every hypothesis of `thm_info_theory_lower_bound`
with strictly positive regret rate $\min\{1, \alpha - 1\}\varepsilon - \mathrm{errInfo} > 0$. -/
theorem thm_info_theory_lower_bound_nonvacuous :
    let M : ℕ := 2
    let N : ℕ := 300
    let k : ℕ := 1
    let cBar : Fin 2 → ℕ := ![100, 100]
    let α : ℝ := 3 / 2
    let ε : ℝ := 1 / 4
    1 ≤ M ∧ (∀ j, 0 < cBar j) ∧ 1 < α ∧ (N : ℝ) = α * (totalCap cBar : ℝ) ∧
      0 ≤ ε ∧ ε < 1 / 2 ∧ 1 ≤ k ∧ 0 < min 1 (α - 1) * ε - errInfo α ε (cMin cBar) ∧
      ∀ tie : TieRule N M,
        ∃ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ,
          ∃ P_θ : PMF (Matrix (Fin N) (Fin (M + 1)) ℝ),
            IsUtilityMatrix θHat ∧ (∀ θ ∈ P_θ.support, θ ∈ uncertBall θHat ε) ∧
              (∀ i o, (∑' θ, (P_θ θ).toReal * (θ i o - θHat i o)) = 0) ∧
              ∀ (alg : Matrix (Fin N) (Fin (M + 1)) ℝ → Matrix (Fin N) (Fin M) ℝ),
                IsFeasibleMenu k (alg θHat) →
                  let D := uniformPMF (Equiv.Perm (Fin N))
                  (min 1 (α - 1) * ε - errInfo α ε (cMin cBar)) * (totalCap cBar : ℝ) ≤
                    ∑' θ, (P_θ θ).toReal *
                      (omniscientOpt tie θ cBar k D -
                        expectedWelfareOrder tie θ (alg θHat) cBar D) := by
  intro M N k cBar α ε
  have hM : 1 ≤ M := by dsimp only [M]; norm_num
  have hc : ∀ j, 0 < cBar j := fun j ↦ by fin_cases j <;> simp [cBar]
  have hα : 1 < α := by dsimp only [α]; norm_num
  have hcap : totalCap cBar = 200 := by
    rw [totalCap_def, Fin.sum_univ_two]; simp [cBar]
  have hN : (N : ℝ) = α * (totalCap cBar : ℝ) := by
    rw [hcap]; dsimp only [N, α]; norm_num
  have hε0 : 0 ≤ ε := by dsimp only [ε]; norm_num
  have hε : ε < 1 / 2 := by dsimp only [ε]; norm_num
  have hk : 1 ≤ k := by dsimp only [k]; norm_num
  have hcMin : cMin cBar = 100 := by
    refine le_antisymm ?_ ?_
    · exact (cMin_le cBar 0).trans_eq (by simp [cBar])
    · unfold cMin; rw [dite_eq_left (by norm_num : 0 < 2)]
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [cBar]
  have hsq : Real.sqrt (α / ((100 : ℕ) : ℝ) + 1 / ((100 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [α]; norm_num
  have herr : errInfo α ε (cMin cBar) ≤ 26 / 400 := by
    rw [hcMin]; unfold errInfo; dsimp only [ε]
    have hinv : (1 : ℝ) / ((100 : ℕ) : ℝ) ≤ 1 / 100 := by norm_num
    calc (1 / 4 : ℝ) * (1 / ((100 : ℕ) : ℝ) +
          Real.sqrt (α / ((100 : ℕ) : ℝ) + 1 / ((100 : ℕ) : ℝ) ^ 2))
        ≤ (1 / 4 : ℝ) * (1 / 100 + 1 / 4) :=
          mul_le_mul_of_nonneg_left (add_le_add hinv hsq) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      _ = 26 / 400 := by norm_num
  have hmin : min 1 (α - 1) * ε = 1 / 8 := by
    dsimp only [α, ε]; rw [min_eq_right (by norm_num)]; norm_num
  have hrate : 0 < min 1 (α - 1) * ε - errInfo α ε (cMin cBar) := by rw [hmin]; linarith
  exact ⟨hM, hc, hα, hN, hε0, hε, hk, hrate,
    fun tie ↦ thm_info_theory_lower_bound hM cBar hc hα hN hε0 hε hk tie⟩

end
end Papers.arxiv_2502_10353
