module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.EquivalenceClasses
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completeness of Algorithm 1, Quotient Collapsing, and Remark 1

This module completes the formalization of Section 5 (`main.tex:568–648`) of Engelen, Pérez, and
Rao, *Analyzing Value Functions of States in Parametric Markov Chains* (`arXiv:2504.17020`),
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Completeness for Trivially Parametric MCs (`main.tex:571`)**:
  `triv_exists_isGraphPreserving`, `triv_perturbation_neighbors_equiv`, `triv_unique_exit`, and
  `algoEq_complete_triviallyParametric` (Algorithm 1 computes the exact NWR equivalence classes of
  any contracted trivially parametric MC).
* **Quotient / Collapse pMC (`main.tex:570, 646`)**:
  `orderedExits`, `exitIdx`, `collapsePMC`, `collapsePMC_isGraphPreserving_of`,
  `collapsePMC_isWellFormed`, and `collapsePMC_valueFunction`.
* **Remark 1 (`main.tex:646–648`)**:
  `remark1_monotone_imp`, `remark1_monotone_of_gp_eq`, and `remark1_gp_widening_counterexample`
  (a 6-state contracted well-formed pMC `remark1CexPMC` whose Algorithm-1 collapse drops the
  transition constraint `0 < 2x < 1`, widening `GP` from `(0, 1/2)` to `(0, 1)` and breaking
  monotonicity).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix

/-! ### Completeness for Trivially Parametric Markov Chains (`main.tex:571`) -/

/-- Every well-formed trivially parametric MC admits at least one graph-preserving valuation
(assigning uniform probability `1 / outdeg(i)` to each outgoing edge of every non-extremal state
`i`). -/
theorem triv_exists_isGraphPreserving {m n : ℕ} {M : ParametricMC m n}
    (hwf : M.IsWellFormed) (htriv : IsTriviallyParametric M) :
    ∃ v : Fin m → ℝ, M.IsGraphPreserving v := by
  classical
  obtain ⟨var, hPvar, hinj⟩ := htriv
  let outSet : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => M.HasEdge i j
  have hout_pos : ∀ i : Fin n, i ≠ M.sink → i ≠ M.target → 0 < (outSet i).card := by
    intro i his hit
    have hreach := hwf.2.2 i his
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hit
    | head hedge _ =>
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge⟩⟩
  let v : Fin m → ℝ := fun k =>
    if h : ∃ i j : Fin n, i ≠ M.sink ∧ i ≠ M.target ∧ M.HasEdge i j ∧ var i j = k then
      1 / ((outSet h.choose).card : ℝ)
    else
      1 / 2
  have hv_edge : ∀ i j : Fin n, i ≠ M.sink → i ≠ M.target → M.HasEdge i j →
      v (var i j) = 1 / ((outSet i).card : ℝ) := fun i j his hit hedge => by
    have hex : ∃ i' j' : Fin n, i' ≠ M.sink ∧ i' ≠ M.target ∧ M.HasEdge i' j' ∧
        var i' j' = var i j := ⟨i, j, his, hit, hedge, rfl⟩
    simp only [v, hex, dite_true]
    obtain ⟨j', hi's, hi't, hi'e, hveq⟩ := hex.choose_spec
    have hi_eq : hex.choose = i := (hinj hex.choose j' i j hi's hi't hi'e his hit hedge hveq).1
    rw [hi_eq]
  refine ⟨v, fun i j hij => ?_, fun i => ?_⟩
  · by_cases hit : i = M.target
    · subst hit; rw [hwf.1 j] at hij ⊢
      have hjt : j = M.target := by by_contra h; exact hij (by simp [h])
      simp [hjt]
    · by_cases his : i = M.sink
      · subst his; rw [hwf.2.1 j] at hij ⊢
        have hjs : j = M.sink := by by_contra h; exact hij (by simp [h])
        simp [hjs]
      · rw [hPvar i j his hit hij, evalReal_X, hv_edge i j his hit hij]
        have hc : (1 : ℝ) ≤ ((outSet i).card : ℝ) := by exact_mod_cast hout_pos i his hit
        exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hc⟩
  · by_cases hit : i = M.target
    · subst hit
      rw [Finset.sum_eq_single M.target]
      · simp [hwf.1 M.target]
      · intro j _ hj; simp [hwf.1 j, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases his : i = M.sink
      · subst his
        rw [Finset.sum_eq_single M.sink]
        · simp [hwf.2.1 M.sink]
        · intro j _ hj; simp [hwf.2.1 j, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsub : ∑ j : Fin n, evalReal (M.P i j) v =
            ∑ j ∈ outSet i, (1 / ((outSet i).card : ℝ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ (outSet i))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have he : M.HasEdge i j := (Finset.mem_filter.mp hj).2
            rw [hPvar i j his hit he, evalReal_X, hv_edge i j his hit he]
          · intro j _ hj
            have hne : ¬ M.HasEdge i j := fun he =>
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
            have h0 : M.P i j = 0 := Classical.not_not.mp hne
            simp [h0]
        rw [hsub, Finset.sum_const, nsmul_eq_mul]
        have hc_ne : ((outSet i).card : ℝ) ≠ 0 := by exact_mod_cast (hout_pos i his hit).ne'
        field_simp [hc_ne]

/-- **Perturbation Lemma for Trivially Parametric MCs**: In a contracted trivially parametric MC
`M`, if a non-extremal state `u₁` is NWR-equivalent to a distinct state `u₂ ∈ avoidsSet u₁`, then
every outgoing neighbor `j` of `u₁` is NWR-equivalent to `u₁`. -/
theorem triv_perturbation_neighbors_equiv {m n : ℕ} {M : ParametricMC m n}
    (hc : IsContracted M) (htriv : IsTriviallyParametric M)
    {u₁ u₂ : Fin n} (hne : u₁ ≠ u₂) (hu1s : u₁ ≠ M.sink) (hu1t : u₁ ≠ M.target)
    (heq : M.NWREquiv u₁ u₂) (hav : u₂ ∈ avoidsSet M.adjBool M.sink M.target u₁) :
    ∀ j : Fin n, M.HasEdge u₁ j → M.NWREquiv j u₁ := by
  classical
  obtain ⟨var, hPvar, hinj⟩ := htriv
  have hpair : ∀ (v₀ : Fin m → ℝ), M.IsGraphPreserving v₀ →
      ∀ j₁ j₂ : Fin n, M.HasEdge u₁ j₁ → M.HasEdge u₁ j₂ →
        M.valueFunction j₁ v₀ = M.valueFunction j₂ v₀ := by
    intro v₀ hv₀ j₁ j₂ hj₁ hj₂
    by_cases hjeq : j₁ = j₂
    · rw [hjeq]
    · let k₁ := var u₁ j₁
      let k₂ := var u₁ j₂
      have hk_ne : k₁ ≠ k₂ := fun h =>
        hjeq (hinj u₁ j₁ u₁ j₂ hu1s hu1t hj₁ hu1s hu1t hj₂ h).2
      have hv1_pos : 0 < v₀ k₁ := by
        have h := (hv₀.eval_pos_iff u₁ j₁).mpr hj₁
        rwa [hPvar u₁ j₁ hu1s hu1t hj₁, evalReal_X] at h
      have hv2_pos : 0 < v₀ k₂ := by
        have h := (hv₀.eval_pos_iff u₁ j₂).mpr hj₂
        rwa [hPvar u₁ j₂ hu1s hu1t hj₂, evalReal_X] at h
      have hv12_le : v₀ k₁ + v₀ k₂ ≤ 1 := by
        have hsum := hv₀.2 u₁
        have hle : evalReal (M.P u₁ j₁) v₀ + evalReal (M.P u₁ j₂) v₀ ≤
            ∑ r : Fin n, evalReal (M.P u₁ r) v₀ := by
          rw [← Finset.sum_pair (f := fun r => evalReal (M.P u₁ r) v₀) hjeq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun r _ _ => hv₀.eval_nonneg u₁ r)
        rw [hPvar u₁ j₁ hu1s hu1t hj₁, hPvar u₁ j₂ hu1s hu1t hj₂, evalReal_X, evalReal_X] at hle
        linarith
      let ε : ℝ := min (v₀ k₁) (v₀ k₂) / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; positivity
      have hε_lt1 : ε < v₀ k₁ := by
        have : min (v₀ k₁) (v₀ k₂) ≤ v₀ k₁ := min_le_left _ _
        dsimp only [ε]; linarith
      have hε_lt2 : ε < v₀ k₂ := by
        have : min (v₀ k₁) (v₀ k₂) ≤ v₀ k₂ := min_le_right _ _
        dsimp only [ε]; linarith
      let v₁ : Fin m → ℝ := Function.update (Function.update v₀ k₁ (v₀ k₁ + ε)) k₂ (v₀ k₂ - ε)
      have hv₁_k1 : v₁ k₁ = v₀ k₁ + ε := by
        simp only [v₁, Function.update_of_ne hk_ne, Function.update_self]
      have hv₁_k2 : v₁ k₂ = v₀ k₂ - ε := by
        simp only [v₁, Function.update_self]
      have hv₁_other : ∀ k : Fin m, k ≠ k₁ → k ≠ k₂ → v₁ k = v₀ k := fun k h1 h2 => by
        simp only [v₁, Function.update_of_ne h2, Function.update_of_ne h1]
      have heval_row_ne : ∀ i r : Fin n, i ≠ u₁ →
          evalReal (M.P i r) v₁ = evalReal (M.P i r) v₀ := fun i r hiu => by
        by_cases hit : i = M.target
        · subst hit; rw [hc.1.1 r]; split_ifs <;> simp
        · by_cases his : i = M.sink
          · subst his; rw [hc.1.2.1 r]; split_ifs <;> simp
          · by_cases he : M.HasEdge i r
            · rw [hPvar i r his hit he, evalReal_X, evalReal_X]
              have hne1 : var i r ≠ k₁ := fun h =>
                hiu (hinj i r u₁ j₁ his hit he hu1s hu1t hj₁ h).1
              have hne2 : var i r ≠ k₂ := fun h =>
                hiu (hinj i r u₁ j₂ his hit he hu1s hu1t hj₂ h).1
              exact hv₁_other _ hne1 hne2
            · have h0 : M.P i r = 0 := Classical.not_not.mp he; simp [h0]
      have heval_u1_other : ∀ r : Fin n, r ≠ j₁ → r ≠ j₂ →
          evalReal (M.P u₁ r) v₁ = evalReal (M.P u₁ r) v₀ := fun r hr1 hr2 => by
        by_cases he : M.HasEdge u₁ r
        · rw [hPvar u₁ r hu1s hu1t he, evalReal_X, evalReal_X]
          have hne1 : var u₁ r ≠ k₁ := fun h =>
            hr1 (hinj u₁ r u₁ j₁ hu1s hu1t he hu1s hu1t hj₁ h).2
          have hne2 : var u₁ r ≠ k₂ := fun h =>
            hr2 (hinj u₁ r u₁ j₂ hu1s hu1t he hu1s hu1t hj₂ h).2
          exact hv₁_other _ hne1 hne2
        · have h0 : M.P u₁ r = 0 := Classical.not_not.mp he; simp [h0]
      have heval_u1_j1 : evalReal (M.P u₁ j₁) v₁ = evalReal (M.P u₁ j₁) v₀ + ε := by
        rw [hPvar u₁ j₁ hu1s hu1t hj₁, evalReal_X, evalReal_X, hv₁_k1]
      have heval_u1_j2 : evalReal (M.P u₁ j₂) v₁ = evalReal (M.P u₁ j₂) v₀ - ε := by
        rw [hPvar u₁ j₂ hu1s hu1t hj₂, evalReal_X, evalReal_X, hv₁_k2]
      have hv₁_gp : M.IsGraphPreserving v₁ := by
        refine ⟨fun i r hir => ?_, fun i => ?_⟩
        · by_cases hiu : i = u₁
          · rw [hiu] at hir ⊢
            by_cases hr1 : r = j₁
            · rw [hr1, hPvar u₁ j₁ hu1s hu1t hj₁, evalReal_X, hv₁_k1]
              exact ⟨by linarith, by linarith⟩
            · by_cases hr2 : r = j₂
              · rw [hr2, hPvar u₁ j₂ hu1s hu1t hj₂, evalReal_X, hv₁_k2]
                exact ⟨by linarith, by linarith⟩
              · rw [heval_u1_other r hr1 hr2]; exact hv₀.1 u₁ r hir
          · rw [heval_row_ne i r hiu]; exact hv₀.1 i r hir
        · by_cases hiu : i = u₁
          · rw [hiu]
            have hdiff : ∑ r : Fin n, (evalReal (M.P u₁ r) v₁ - evalReal (M.P u₁ r) v₀) = 0 := by
              rw [← Finset.sum_subset (s₁ := {j₁, j₂}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hjeq, heval_u1_j1, heval_u1_j2]; ring
              · intro r _ hr
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                rw [heval_u1_other r hr.1 hr.2, sub_self]
            rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
            rw [hdiff, hv₀.2 u₁]
          · simp_rw [heval_row_ne i _ hiu]; exact hv₀.2 i
      have hdet₀ := hc.1.det_evalReachMatrix_ne_zero hv₀
      have hdet₁ := hc.1.det_evalReachMatrix_ne_zero hv₁_gp
      let d : Fin n → ℝ := fun x => M.valueFunction x v₁ - M.valueFunction x v₀
      have hd_sink : d M.sink = 0 := by
        simp [d, M.valueFunction_sink hdet₀, M.valueFunction_sink hdet₁]
      have hd_target : d M.target = 0 := by
        simp [d, M.valueFunction_target hdet₀, M.valueFunction_target hdet₁]
      have hd_harm : ∀ s : Fin n, s ≠ u₁ → s ≠ M.sink → s ≠ M.target →
          d s = ∑ r : Fin n, evalReal (M.P s r) v₀ * d r := fun s hsu hss hst => by
        dsimp only [d]
        rw [M.valueFunction_eq_sum hdet₁ hss hst, M.valueFunction_eq_sum hdet₀ hss hst,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [heval_row_ne s r hsu]; ring
      have hle_u1 : ∀ x : Fin n, |d x| ≤ |d u₁| := by
        obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
          (fun x => |d x|) ⟨u₁, Finset.mem_univ _⟩
        have hmax_le : |d imax| ≤ |d u₁| := by
          by_contra hgt; push Not at hgt
          have hmax_pos : 0 < |d imax| := lt_of_le_of_lt (abs_nonneg _) hgt
          have hstep : ∀ a b : Fin n, |d a| = |d imax| → M.HasEdge a b → |d b| = |d imax| := by
            intro a b hamax hedge
            have hau : a ≠ u₁ := fun h => by subst h; linarith
            have has : a ≠ M.sink := fun h => by subst h; simp [hd_sink] at hamax; linarith
            have hat : a ≠ M.target := fun h => by subst h; simp [hd_target] at hamax; linarith
            have hle_sum : |d a| ≤ ∑ r : Fin n, evalReal (M.P a r) v₀ * |d r| := by
              rw [hd_harm a hau has hat]
              calc |∑ r : Fin n, evalReal (M.P a r) v₀ * d r|
                  ≤ ∑ r : Fin n, |evalReal (M.P a r) v₀ * d r| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ r : Fin n, evalReal (M.P a r) v₀ * |d r| := Finset.sum_congr rfl fun r _ => by
                    rw [abs_mul, abs_of_nonneg (hv₀.eval_nonneg a r)]
            have hsum_le : ∑ r : Fin n, evalReal (M.P a r) v₀ * |d r| ≤ |d imax| := by
              calc ∑ r : Fin n, evalReal (M.P a r) v₀ * |d r|
                  ≤ ∑ r : Fin n, evalReal (M.P a r) v₀ * |d imax| :=
                    Finset.sum_le_sum fun r _ =>
                      mul_le_mul_of_nonneg_left (himax r (Finset.mem_univ r)) (hv₀.eval_nonneg a r)
                _ = |d imax| := by rw [← Finset.sum_mul, hv₀.2 a, one_mul]
            have hsum_eq : ∑ r : Fin n, evalReal (M.P a r) v₀ * (|d imax| - |d r|) = 0 := by
              have h1 : ∑ r : Fin n, evalReal (M.P a r) v₀ * |d r| = |d imax| :=
                le_antisymm hsum_le (hamax ▸ hle_sum)
              calc ∑ r : Fin n, evalReal (M.P a r) v₀ * (|d imax| - |d r|)
                  = (∑ r : Fin n, evalReal (M.P a r) v₀) * |d imax| -
                      ∑ r : Fin n, evalReal (M.P a r) v₀ * |d r| := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun r _ => by ring
                _ = 0 := by rw [hv₀.2 a, one_mul, h1, sub_self]
            have hnn : ∀ r ∈ (Finset.univ : Finset (Fin n)),
                0 ≤ evalReal (M.P a r) v₀ * (|d imax| - |d r|) := fun r _ =>
              mul_nonneg (hv₀.eval_nonneg a r) (sub_nonneg.mpr (himax r (Finset.mem_univ r)))
            have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq b (Finset.mem_univ b)
            have hppos := (hv₀.eval_pos_iff a b).mpr hedge
            rcases mul_eq_zero.mp hb0 with h1 | h2 <;> linarith
          have himax_ns : imax ≠ M.sink := fun h => by
            rw [h, hd_sink, abs_zero] at hmax_pos; linarith
          have hprop : ∀ t : Fin n, M.CanReach imax t → |d t| = |d imax| := by
            intro t hr
            induction hr with
            | refl => rfl
            | tail _ hedge ih => exact hstep _ _ ih hedge
          have ht := hprop M.target (hc.1.2.2 imax himax_ns)
          rw [hd_target, abs_zero] at ht; linarith
        exact fun x => (himax x (Finset.mem_univ x)).trans hmax_le
      have hdu1_zero : d u₁ = 0 := by
        by_contra hne0
        have hpos : 0 < |d u₁| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm (abs_ne_zero.mpr hne0))
        obtain ⟨k, t, ht, hp⟩ := (canReachSet_iff _ _ _ _).mp (Finset.mem_filter.mp hav).2
        have hlt_u2 : |d u₂| < |d u₁| := by
          have hrec : ∀ {l : ℕ} {a t' : Fin n},
              AvoidsPathLe M.adjBool (fun z => decide (z = u₁)) l a t' → t' = t →
              |d a| < |d u₁| := by
            intro l a t' h
            induction h with
            | refl _ =>
              intro h_eq
              rw [h_eq]
              have hts : t = M.target ∨ t = M.sink := by simpa using ht
              rcases hts with hts | hts
              · rw [hts, hd_target, abs_zero]; exact hpos
              · rw [hts, hd_sink, abs_zero]; exact hpos
            | @step l' a' b' c' ha hab _ ih =>
              rintro rfl
              have hau : a' ≠ u₁ := by simpa using ha
              by_cases has : a' = M.sink
              · subst has; simpa [hd_sink] using hpos
              · by_cases hat : a' = M.target
                · subst hat; simpa [hd_target] using hpos
                · have hedge := (M.adjBool_eq_true a' b').mp hab
                  have hle_sum : |d a'| ≤ ∑ r : Fin n, evalReal (M.P a' r) v₀ * |d r| := by
                    rw [hd_harm a' hau has hat]
                    calc |∑ r : Fin n, evalReal (M.P a' r) v₀ * d r|
                        ≤ ∑ r : Fin n, |evalReal (M.P a' r) v₀ * d r| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ = ∑ r : Fin n, evalReal (M.P a' r) v₀ * |d r| :=
                          Finset.sum_congr rfl fun r _ => by
                            rw [abs_mul, abs_of_nonneg (hv₀.eval_nonneg a' r)]
                  have hlt_sum : ∑ r : Fin n, evalReal (M.P a' r) v₀ * |d r| < |d u₁| := by
                    have hstrict : ∑ r : Fin n, evalReal (M.P a' r) v₀ * |d r| <
                        ∑ r : Fin n, evalReal (M.P a' r) v₀ * |d u₁| :=
                      Finset.sum_lt_sum
                        (fun r _ => mul_le_mul_of_nonneg_left (hle_u1 r) (hv₀.eval_nonneg a' r))
                        ⟨b', Finset.mem_univ b',
                          mul_lt_mul_of_pos_left (ih rfl) ((hv₀.eval_pos_iff a' b').mpr hedge)⟩
                    rwa [← Finset.sum_mul, hv₀.2 a', one_mul] at hstrict
                  exact lt_of_le_of_lt hle_sum hlt_sum
          exact hrec hp rfl
        have hdu_eq : d u₁ = d u₂ := by
          dsimp only [d]
          rw [(M.nwrEquiv_iff u₁ u₂).mp heq v₁ hv₁_gp, (M.nwrEquiv_iff u₁ u₂).mp heq v₀ hv₀]
        rw [hdu_eq] at hlt_u2
        exact lt_irrefl _ hlt_u2
      have hall0 : ∀ x : Fin n, M.valueFunction x v₁ = M.valueFunction x v₀ := fun x => by
        have hle := hle_u1 x
        rw [hdu1_zero, abs_zero] at hle
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      have hrow1 := M.valueFunction_eq_sum hdet₁ hu1s hu1t
      have hrow0 := M.valueFunction_eq_sum hdet₀ hu1s hu1t
      have hsub : ∑ r : Fin n,
          (evalReal (M.P u₁ r) v₁ - evalReal (M.P u₁ r) v₀) * M.valueFunction r v₀ = 0 := by
        calc ∑ r : Fin n,
              (evalReal (M.P u₁ r) v₁ - evalReal (M.P u₁ r) v₀) * M.valueFunction r v₀
            = ∑ r : Fin n, evalReal (M.P u₁ r) v₁ * M.valueFunction r v₁ -
                ∑ r : Fin n, evalReal (M.P u₁ r) v₀ * M.valueFunction r v₀ := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by rw [hall0 r]; ring
          _ = M.valueFunction u₁ v₁ - M.valueFunction u₁ v₀ := by rw [← hrow1, ← hrow0]
          _ = 0 := by rw [hall0 u₁, sub_self]
      have hpair_eq : ∑ r : Fin n,
          (evalReal (M.P u₁ r) v₁ - evalReal (M.P u₁ r) v₀) * M.valueFunction r v₀ =
          ε * (M.valueFunction j₁ v₀ - M.valueFunction j₂ v₀) := by
        rw [← Finset.sum_subset (s₁ := {j₁, j₂}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hjeq, heval_u1_j1, heval_u1_j2]; ring
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [heval_u1_other r hr.1 hr.2, sub_self, zero_mul]
      rw [hpair_eq] at hsub
      rcases mul_eq_zero.mp hsub with h1 | h2 <;> linarith
  intro j hj
  rw [M.nwrEquiv_iff]
  intro v₀ hv₀
  have hdet₀ := hc.1.det_evalReachMatrix_ne_zero hv₀
  rw [M.valueFunction_eq_sum hdet₀ hu1s hu1t]
  calc M.valueFunction j v₀
      = (∑ r : Fin n, evalReal (M.P u₁ r) v₀) * M.valueFunction j v₀ := by rw [hv₀.2 u₁, one_mul]
    _ = ∑ r : Fin n, evalReal (M.P u₁ r) v₀ * M.valueFunction j v₀ := Finset.sum_mul ..
    _ = ∑ r : Fin n, evalReal (M.P u₁ r) v₀ * M.valueFunction r v₀ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : M.HasEdge u₁ r
        · rw [hpair v₀ hv₀ j r hj hr]
        · have h0 : M.P u₁ r = 0 := Classical.not_not.mp hr; simp [h0]

/-- In any contracted pMC, every non-exit state `s ∈ domClass u \ {u}` has strictly greater
shortest-path distance to `target` than `u` (since every path from `s` to `target` must pass
through `u`). -/
theorem shortestDist_lt_of_mem_domClass {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    {u s : Fin n} (hs : s ∈ domClass M.adjBool M.sink M.target u) (hne : s ≠ u) :
    shortestDist M.adjBool M.target u < shortestDist M.adjBool M.target s := by
  have hs_not_av : s ∉ avoidsSet M.adjBool M.sink M.target u := by
    simpa [mem_domClass_iff, hne] using hs
  have hss : s ≠ M.sink := fun h => by
    subst h
    exact hs_not_av (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canReachSet_iff _ _ _ _).mpr
      ⟨0, M.sink, by simp, .refl (by simp [hne])⟩⟩)
  obtain ⟨_, hsp⟩ := exists_shortestPath M.adjBool M.target s
    ((canReach_iff_avoidsPath_false M s M.target).mp (hc.1.2.2 s hss))
  have hhit : ∀ {k : ℕ} {a t : Fin n},
      AvoidsPathLe M.adjBool (fun _ => false) k a t → t = M.target →
      a ∉ avoidsSet M.adjBool M.sink M.target u → a ≠ u →
      shortestDist M.adjBool M.target u < k := by
    intro k a t hp
    induction hp with
    | refl _ =>
      intro ht hnav hna; subst ht
      exfalso; apply hnav
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canReachSet_iff _ _ _ _).mpr
        ⟨0, M.target, by simp, .refl (by simp [hna])⟩⟩
    | @step k' a' b' c' _ hab hrest ih =>
      intro ht hnav hna; subst ht
      by_cases hbu : b' = u
      · rw [hbu] at hrest; have := shortestDist_le_of_path M.adjBool M.target u hrest; omega
      · have hb_nav : b' ∉ avoidsSet M.adjBool M.sink M.target u := fun hbav => by
          apply hnav
          obtain ⟨d1, t1, ht1, hp1⟩ := (canReachSet_iff _ _ _ _).mp (Finset.mem_filter.mp hbav).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a', (canReachSet_iff _ _ _ _).mpr
            ⟨d1 + 1, t1, ht1, .step (by simp [hna]) hab hp1⟩⟩
        have := ih rfl hb_nav hbu; omega
  exact hhit hsp rfl hs_not_av hne

/-- **Unique-Exit Theorem for Trivially Parametric MCs (`main.tex:571`)**: In any contracted
trivially parametric MC `M`, every NWR equivalence class `{s | M.NWREquiv s w}` equals `domClass u`
for a unique exit state `u` satisfying `shortestDist u < shortestDist s` for all `s ≠ u` in the
class. -/
theorem triv_unique_exit {m n : ℕ} {M : ParametricMC m n}
    (hc : IsContracted M) (htriv : IsTriviallyParametric M) (w : Fin n) :
    ∃ u : Fin n, M.NWREquiv u w ∧
      (∀ s : Fin n, M.NWREquiv s w ↔ s ∈ domClass M.adjBool M.sink M.target u) ∧
      (∀ s : Fin n, M.NWREquiv s w → s ≠ u →
        shortestDist M.adjBool M.target u < shortestDist M.adjBool M.target s) := by
  classical
  obtain ⟨v₀, hv₀⟩ := triv_exists_isGraphPreserving hc.1 htriv
  have hdet₀ := hc.1.det_evalReachMatrix_ne_zero hv₀
  have hsink_only : ∀ s : Fin n, M.NWREquiv s M.sink → s = M.sink := fun s heq => by
    by_contra hne
    have hpos := valueFunction_pos_of_canReach_target hc.1 hv₀ (hc.1.2.2 s hne)
    have hval := (M.nwrEquiv_iff s M.sink).mp heq v₀ hv₀
    rw [M.valueFunction_sink hdet₀] at hval; linarith
  have htarget_only : ∀ s : Fin n, M.NWREquiv s M.target → s = M.target := fun s heq => by
    by_contra hne
    have hlt := valueFunction_lt_one_of_canReach_sink hc.1 hv₀ (hc.2 s hne)
    have hval := (M.nwrEquiv_iff s M.target).mp heq v₀ hv₀
    rw [M.valueFunction_target hdet₀] at hval; linarith
  have hsymm : ∀ a b : Fin n, M.NWREquiv a b → M.NWREquiv b a := fun a b h => ⟨h.2, h.1⟩
  have htrans : ∀ a b c : Fin n, M.NWREquiv a b → M.NWREquiv b c → M.NWREquiv a c :=
    fun a b c h1 h2 => ⟨fun v hv => (h1.1 v hv).trans (h2.1 v hv),
      fun v hv => (h2.2 v hv).trans (h1.2 v hv)⟩
  obtain ⟨_, _, _, hdom_sink, hdom_target, _, _⟩ := algoEqExits_partition hc
  by_cases hws : w = M.sink
  · subst hws
    refine ⟨M.sink, ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, fun s => ?_, fun s hs hne =>
      absurd (hsink_only s hs) hne⟩
    rw [hdom_sink, Finset.mem_singleton]
    exact ⟨hsink_only s, fun h => h ▸ ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩⟩
  · by_cases hwt : w = M.target
    · subst hwt
      refine ⟨M.target, ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, fun s => ?_, fun s hs hne =>
        absurd (htarget_only s hs) hne⟩
      rw [hdom_target, Finset.mem_singleton]
      exact ⟨htarget_only s, fun h => h ▸ ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩⟩
    · let C : Finset (Fin n) := Finset.univ.filter fun s => M.NWREquiv s w
      have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩⟩
      obtain ⟨u, huC, humin⟩ := Finset.exists_min_image C (shortestDist M.adjBool M.target) ⟨w, hwC⟩
      have huw : M.NWREquiv u w := (Finset.mem_filter.mp huC).2
      have hus : u ≠ M.sink := fun h => hws (hsink_only w (by rw [← h]; exact hsymm u w huw))
      have hut : u ≠ M.target := fun h => hwt (htarget_only w (by rw [← h]; exact hsymm u w huw))
      have hiff : ∀ s : Fin n, M.NWREquiv s w ↔ s ∈ domClass M.adjBool M.sink M.target u := by
        intro s
        constructor
        · intro hsw
          by_cases hsu : s = u
          · exact hsu ▸ Finset.mem_insert_self _ _
          · by_contra hnot
            have hsav : s ∈ avoidsSet M.adjBool M.sink M.target u := by
              by_contra h
              exact hnot (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, h⟩))
            have hnbr := triv_perturbation_neighbors_equiv hc htriv (Ne.symm hsu) hus hut
              (htrans u w s huw (hsymm s w hsw)) hsav
            obtain ⟨_, hsp⟩ := exists_shortestPath M.adjBool M.target u
              ((canReach_iff_avoidsPath_false M u M.target).mp (hc.1.2.2 u hus))
            generalize hd_eq : shortestDist M.adjBool M.target u = du at hsp
            cases hsp with
            | refl _ => exact hut rfl
            | @step d' _ b _ _ hab hrest =>
              have hbu : M.NWREquiv b u := hnbr b ((M.adjBool_eq_true u b).mp hab)
              have hbC : b ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ b, htrans b u w hbu huw⟩
              have hle1 := humin b hbC
              have hle2 := shortestDist_le_of_path M.adjBool M.target b hrest
              omega
        · intro hsu
          exact htrans s u w (domClass_nwrEquiv hc.1 u s hsu) huw
      exact ⟨u, huw, hiff,
        fun s hsw hsu => shortestDist_lt_of_mem_domClass hc ((hiff s).mp hsw) hsu⟩

/-- **Completeness of Algorithm 1 (`algo:eq`, `main.tex:571–595`) for Trivially Parametric MCs**:
On any contracted trivially parametric MC `M`, the dominance classes `{domClass u | u ∈ exits}`
are *exactly* the NWR equivalence classes of `M`. -/
theorem algoEq_complete_triviallyParametric {m n : ℕ} {M : ParametricMC m n}
    (hc : IsContracted M) (htriv : IsTriviallyParametric M) :
    let exits := algoEqExits M.adjBool M.sink M.target
    (∀ u ∈ exits, ∀ s : Fin n, s ∈ domClass M.adjBool M.sink M.target u ↔ M.NWREquiv s u) ∧
    (∀ a b : Fin n, M.NWREquiv a b ↔
      ∃ u ∈ exits, a ∈ domClass M.adjBool M.sink M.target u ∧
        b ∈ domClass M.adjBool M.sink M.target u) := by
  intro exits
  obtain ⟨_, _, _, _, _, hdisj, hcov⟩ := algoEqExits_partition hc
  have hsymm : ∀ a b : Fin n, M.NWREquiv a b → M.NWREquiv b a := fun a b h => ⟨h.2, h.1⟩
  have htrans : ∀ a b c : Fin n, M.NWREquiv a b → M.NWREquiv b c → M.NWREquiv a c :=
    fun a b c h1 h2 => ⟨fun v hv => (h1.1 v hv).trans (h2.1 v hv),
      fun v hv => (h2.2 v hv).trans (h1.2 v hv)⟩
  have hclass : ∀ u ∈ exits, ∀ s : Fin n,
      s ∈ domClass M.adjBool M.sink M.target u ↔ M.NWREquiv s u := by
    intro u hu s
    constructor
    · exact domClass_nwrEquiv hc.1 u s
    · intro hsu
      obtain ⟨e, heu, hiff_e, hstrict_e⟩ := triv_unique_exit hc htriv u
      have hue : u = e := by
        by_contra hne
        obtain ⟨u', hu', he_in_u'⟩ := hcov e
        have hu'e : M.NWREquiv u' e := hsymm e u' (domClass_nwrEquiv hc.1 u' e he_in_u')
        have hu'u : M.NWREquiv u' u := htrans u' e u hu'e heu
        have hu'_eq_e : u' = e := by
          by_contra hne'
          have hlt1 := hstrict_e u' hu'u hne'
          have hlt2 := shortestDist_lt_of_mem_domClass hc he_in_u' (Ne.symm hne')
          omega
        rw [hu'_eq_e] at hu'
        have hu_in_e : u ∈ domClass M.adjBool M.sink M.target e :=
          (hiff_e u).mp ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
        exact Finset.disjoint_left.mp (hdisj u hu e hu' hne) (Finset.mem_insert_self _ _) hu_in_e
      rw [hue]
      exact (hiff_e s).mp hsu
  refine ⟨hclass, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · obtain ⟨u, hu, hau⟩ := hcov a
    have hbu : M.NWREquiv b u := htrans b a u (hsymm a b hab) ((hclass u hu a).mp hau)
    exact ⟨u, hu, hau, (hclass u hu b).mpr hbu⟩
  · rintro ⟨u, hu, hau, hbu⟩
    exact htrans a u b ((hclass u hu a).mp hau) (hsymm b u ((hclass u hu b).mp hbu))

/-! ### Quotient / Collapse Construction (`main.tex:570, 646`) -/

/-- Exits of Algorithm 1 reordered so that `M.sink` and `M.target` occupy the last two indices
(`k - 2` and `k - 1`), matching the `ParametricMC` convention. -/
noncomputable def orderedExits {m n : ℕ} (M : ParametricMC m n) : List (Fin n) :=
  ((algoEqExits M.adjBool M.sink M.target).filter fun u =>
      decide (u ≠ M.sink ∧ u ≠ M.target)) ++ [M.sink, M.target]

theorem orderedExits_props {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) :
    2 ≤ (orderedExits M).length ∧
    (orderedExits M).Nodup ∧
    (∀ u : Fin n, u ∈ orderedExits M ↔ u ∈ algoEqExits M.adjBool M.sink M.target) ∧
    (orderedExits M)[(orderedExits M).length - 2]'(by
      unfold orderedExits; simp) = M.sink ∧
    (orderedExits M)[(orderedExits M).length - 1]'(by
      unfold orderedExits; simp) = M.target := by
  obtain ⟨hnd, hs_mem, ht_mem, _, _, _, _⟩ := algoEqExits_partition hc
  let pref := (algoEqExits M.adjBool M.sink M.target).filter fun u =>
    decide (u ≠ M.sink ∧ u ≠ M.target)
  have hlen : (orderedExits M).length = pref.length + 2 := by
    unfold orderedExits; simp [pref]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold orderedExits
    rw [List.nodup_append]
    refine ⟨hnd.filter _, by simp [M.sink_ne_target], fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ha.2.1
    · exact ha.2.2
  · intro u
    unfold orderedExits
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (⟨hu, _⟩ | rfl | rfl)
      · exact hu
      · exact hs_mem
      · exact ht_mem
    · intro hu
      by_cases hus : u = M.sink
      · exact Or.inr (Or.inl hus)
      · by_cases hut : u = M.target
        · exact Or.inr (Or.inr hut)
        · exact Or.inl ⟨hu, hus, hut⟩
  · have hget : ∀ (L : List (Fin n)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i = j → L[i] = L[j] := fun _ _ _ _ _ h => by subst h; rfl
    change (pref ++ [M.sink, M.target])[(pref ++ [M.sink, M.target]).length - 2]'(by simp) = M.sink
    rw [hget (pref ++ [M.sink, M.target]) _ pref.length (by simp) (by simp) (by simp),
      List.getElem_append_right (le_refl pref.length)]
    simp
  · have hget : ∀ (L : List (Fin n)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i = j → L[i] = L[j] := fun _ _ _ _ _ h => by subst h; rfl
    change (pref ++ [M.sink, M.target])[(pref ++ [M.sink, M.target]).length - 1]'(by simp) =
      M.target
    rw [hget (pref ++ [M.sink, M.target]) _ (pref.length + 1) (by simp) (by simp) (by simp),
      List.getElem_append_right (by omega : pref.length ≤ pref.length + 1)]
    simp

/-- Quotient map sending every state `w : Fin n` to the unique index in `orderedExits M` whose exit
`u_a` satisfies `w ∈ domClass u_a`. -/
noncomputable def exitIdx {m n : ℕ} (M : ParametricMC m n) (hc : IsContracted M) (w : Fin n) :
    Fin (orderedExits M).length :=
  have hex : ∃ a : Fin (orderedExits M).length,
      w ∈ domClass M.adjBool M.sink M.target (orderedExits M)[a.val] := by
    obtain ⟨_, _, _, _, _, _, hcov⟩ := algoEqExits_partition hc
    obtain ⟨_, _, hmem_iff, _, _⟩ := orderedExits_props hc
    obtain ⟨u, hu, hwu⟩ := hcov w
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hmem_iff u).mpr hu)
    exact ⟨⟨idx, hidx_lt⟩, hidx_eq.symm ▸ hwu⟩
  Classical.choose hex

theorem mem_domClass_exitIdx {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) (w : Fin n) :
    w ∈ domClass M.adjBool M.sink M.target (orderedExits M)[(exitIdx M hc w).val] :=
  Classical.choose_spec (show ∃ a : Fin (orderedExits M).length,
    w ∈ domClass M.adjBool M.sink M.target (orderedExits M)[a.val] from by
      obtain ⟨_, _, _, _, _, _, hcov⟩ := algoEqExits_partition hc
      obtain ⟨_, _, hmem_iff, _, _⟩ := orderedExits_props hc
      obtain ⟨u, hu, hwu⟩ := hcov w
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hmem_iff u).mpr hu)
      exact ⟨⟨idx, hidx_lt⟩, hidx_eq.symm ▸ hwu⟩)

theorem exitIdx_eq_of_mem_domClass {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    {w : Fin n} {a : Fin (orderedExits M).length}
    (h : w ∈ domClass M.adjBool M.sink M.target (orderedExits M)[a.val]) :
    exitIdx M hc w = a := by
  obtain ⟨_, _, _, _, _, hdisj, _⟩ := algoEqExits_partition hc
  obtain ⟨_, hnd, hmem_iff, _, _⟩ := orderedExits_props hc
  by_contra hne
  have hval_ne : (exitIdx M hc w).val ≠ a.val := fun hv => hne (Fin.ext hv)
  have hu_ne : (orderedExits M)[(exitIdx M hc w).val] ≠ (orderedExits M)[a.val] := fun heq =>
    hval_ne ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have h1 := mem_domClass_exitIdx hc w
  have hm1 := (hmem_iff _).mp
    (List.getElem_mem (l := orderedExits M) (n := (exitIdx M hc w).val) (exitIdx M hc w).isLt)
  have hm2 := (hmem_iff _).mp (List.getElem_mem (l := orderedExits M) (n := a.val) a.isLt)
  exact Finset.disjoint_left.mp (hdisj _ hm1 _ hm2 hu_ne) h1 h

/-- Quotient (collapsed) pMC obtained by merging each Algorithm-1 equivalence class `domClass u_a`
into its exit state `u_a` and summing transitions into each class (`main.tex:570, 646`). -/
noncomputable def collapsePMC {m n : ℕ} (M : ParametricMC m n) (hc : IsContracted M) :
    ParametricMC m (orderedExits M).length where
  P a b := ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
    M.P (orderedExits M)[a.val] w
  hn := (orderedExits_props hc).1

private theorem collapsePMC_eval_P {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    (a b : Fin (orderedExits M).length) (v : Fin m → ℝ) :
    evalReal ((collapsePMC M hc).P a b) v =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
        evalReal (M.P (orderedExits M)[a.val] w) v := by
  unfold collapsePMC; dsimp only
  generalize Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalReal_add, ih]

theorem collapsePMC_sink_exit {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) :
    (orderedExits M)[(collapsePMC M hc).sink.val] = M.sink :=
  (orderedExits_props hc).2.2.2.1

theorem collapsePMC_target_exit {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) :
    (orderedExits M)[(collapsePMC M hc).target.val] = M.target :=
  (orderedExits_props hc).2.2.2.2

theorem exitIdx_sink {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) :
    exitIdx M hc M.sink = (collapsePMC M hc).sink := by
  apply exitIdx_eq_of_mem_domClass hc
  rw [collapsePMC_sink_exit hc]
  exact Finset.mem_insert_self _ _

theorem exitIdx_target {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M) :
    exitIdx M hc M.target = (collapsePMC M hc).target := by
  apply exitIdx_eq_of_mem_domClass hc
  rw [collapsePMC_target_exit hc]
  exact Finset.mem_insert_self _ _

/-- **Graph-preserving inclusion**: Every graph-preserving valuation of `M` remains graph-preserving
for the collapsed pMC `collapsePMC M hc` (the converse can fail; see
`remark1_gp_widening_counterexample`). -/
theorem collapsePMC_isGraphPreserving_of {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    {v : Fin m → ℝ} (hv : M.IsGraphPreserving v) :
    (collapsePMC M hc).IsGraphPreserving v := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hex : ∃ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
        M.P (orderedExits M)[a.val] w ≠ 0 := by
      by_contra hall; push Not at hall
      apply hab
      change ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
          M.P (orderedExits M)[a.val] w = 0
      exact Finset.sum_eq_zero hall
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hex
    rw [collapsePMC_eval_P hc a b v]
    constructor
    · have hpos : 0 < evalReal (M.P (orderedExits M)[a.val] w₀) v :=
        (hv.eval_pos_iff _ _).mpr hw₀_ne
      have hle : evalReal (M.P (orderedExits M)[a.val] w₀) v ≤
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
            evalReal (M.P (orderedExits M)[a.val] w) v :=
        Finset.single_le_sum (fun w _ => hv.eval_nonneg _ w) hw₀_mem
      linarith
    · calc ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
              evalReal (M.P (orderedExits M)[a.val] w) v
          ≤ ∑ w : Fin n, evalReal (M.P (orderedExits M)[a.val] w) v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => hv.eval_nonneg _ w)
        _ = 1 := hv.2 (orderedExits M)[a.val]
  · simp_rw [collapsePMC_eval_P hc a _ v]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact hv.2 (orderedExits M)[a.val]

/-- **Well-formedness of `collapsePMC`**: Whenever `M` is contracted and admits at least one
graph-preserving valuation, its Algorithm-1 collapse `collapsePMC M hc` is well-formed. -/
theorem collapsePMC_isWellFormed {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    (hgp_ne : ∃ v : Fin m → ℝ, M.IsGraphPreserving v) :
    (collapsePMC M hc).IsWellFormed := by
  obtain ⟨v₀, hv₀⟩ := hgp_ne
  obtain ⟨_, _, _, hdom_sink, hdom_target, _, _⟩ := algoEqExits_partition hc
  have hfilt_target : ∀ b : Fin (orderedExits M).length,
      (Finset.univ.filter fun w : Fin n => exitIdx M hc w = b) =
        Finset.univ.filter fun w : Fin n => w ∈ domClass M.adjBool M.sink M.target
          (orderedExits M)[b.val] := fun b => by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h ▸ mem_domClass_exitIdx hc w, exitIdx_eq_of_mem_domClass hc⟩
  refine ⟨fun b => ?_, fun b => ?_, fun a ha => ?_⟩
  · change ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
        M.P (orderedExits M)[(collapsePMC M hc).target.val] w = _
    rw [collapsePMC_target_exit hc]
    by_cases hb : b = (collapsePMC M hc).target
    · subst hb
      rw [hfilt_target, collapsePMC_target_exit hc, hdom_target]
      have hflt : (Finset.univ.filter fun w : Fin n => w ∈ ({M.target} : Finset (Fin n))) =
          {M.target} := by ext w; simp
      rw [hflt, Finset.sum_singleton, hc.1.1 M.target]; simp
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw_ne : w ≠ M.target := by
        intro h; subst h
        have h1 := (Finset.mem_filter.mp hw).2
        rw [exitIdx_target hc] at h1
        exact hb h1.symm
      rw [hc.1.1 w]; simp [hw_ne]
  · change ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
        M.P (orderedExits M)[(collapsePMC M hc).sink.val] w = _
    rw [collapsePMC_sink_exit hc]
    by_cases hb : b = (collapsePMC M hc).sink
    · subst hb
      rw [hfilt_target, collapsePMC_sink_exit hc, hdom_sink]
      have hflt : (Finset.univ.filter fun w : Fin n => w ∈ ({M.sink} : Finset (Fin n))) =
          {M.sink} := by ext w; simp
      rw [hflt, Finset.sum_singleton, hc.1.2.1 M.sink]; simp
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw_ne : w ≠ M.sink := by
        intro h; subst h
        have h1 := (Finset.mem_filter.mp hw).2
        rw [exitIdx_sink hc] at h1
        exact hb h1.symm
      rw [hc.1.2.1 w]; simp [hw_ne]
  · -- Strong induction on `shortestDist M.adjBool M.target (orderedExits M)[a.val]`.
    have hrec : ∀ d : ℕ, ∀ a : Fin (orderedExits M).length,
        a ≠ (collapsePMC M hc).sink →
        shortestDist M.adjBool M.target (orderedExits M)[a.val] ≤ d →
        (collapsePMC M hc).CanReach a (collapsePMC M hc).target := by
      intro d
      induction d with
      | zero =>
        intro a ha hd0
        have hu_ns : (orderedExits M)[a.val] ≠ M.sink := by
          intro h
          have heq : a = (collapsePMC M hc).sink := by
            have := (List.Nodup.getElem_inj_iff (orderedExits_props hc).2.1).mp
              (h.trans (collapsePMC_sink_exit hc).symm)
            exact Fin.ext this
          exact ha heq
        obtain ⟨_, hsp⟩ := exists_shortestPath M.adjBool M.target (orderedExits M)[a.val]
          ((canReach_iff_avoidsPath_false M _ M.target).mp (hc.1.2.2 _ hu_ns))
        have h0 : shortestDist M.adjBool M.target (orderedExits M)[a.val] = 0 := by omega
        rw [h0] at hsp
        generalize ht_eq : M.target = tgt at hsp
        generalize hu_eq : (orderedExits M)[a.val] = ua at hsp
        cases hsp with
        | refl _ =>
          have hua_t : (orderedExits M)[a.val] = M.target := hu_eq.trans ht_eq.symm
          have heq : a = (collapsePMC M hc).target := by
            have := (List.Nodup.getElem_inj_iff (orderedExits_props hc).2.1).mp
              (hua_t.trans (collapsePMC_target_exit hc).symm)
            exact Fin.ext this
          rw [heq]; exact .refl
      | succ d ih =>
        intro a ha hd
        by_cases hle : shortestDist M.adjBool M.target (orderedExits M)[a.val] ≤ d
        · exact ih a ha hle
        · have hu_ns : (orderedExits M)[a.val] ≠ M.sink := by
            intro h
            have heq : a = (collapsePMC M hc).sink := Fin.ext
              ((List.Nodup.getElem_inj_iff (orderedExits_props hc).2.1).mp
                (h.trans (collapsePMC_sink_exit hc).symm))
            exact ha heq
          obtain ⟨_, hsp⟩ := exists_shortestPath M.adjBool M.target (orderedExits M)[a.val]
            ((canReach_iff_avoidsPath_false M _ M.target).mp (hc.1.2.2 _ hu_ns))
          generalize hd_eq : shortestDist M.adjBool M.target (orderedExits M)[a.val] = du at hsp
          generalize ht_eq : M.target = tgt at hsp
          generalize hu_eq : (orderedExits M)[a.val] = ua at hsp
          cases hsp with
          | refl _ =>
            have hua_t : (orderedExits M)[a.val] = M.target := hu_eq.trans ht_eq.symm
            have h0 : shortestDist M.adjBool M.target M.target = 0 := by
              have := shortestDist_le_of_path M.adjBool M.target M.target
                (AvoidsPathLe.refl (d := 0) rfl)
              omega
            rw [hua_t, h0] at hle; omega
          | @step k' _ s₁ _ _ hab hrest =>
            rw [← hu_eq] at hab
            rw [← ht_eq] at hrest
            have hedge_M : M.HasEdge (orderedExits M)[a.val] s₁ := (M.adjBool_eq_true _ _).mp hab
            let b := exitIdx M hc s₁
            have hedge_col : (collapsePMC M hc).HasEdge a b := by
              intro h0
              have heval0 : evalReal ((collapsePMC M hc).P a b) v₀ = 0 := by rw [h0]; simp
              have heval_sum := collapsePMC_eval_P hc a b v₀
              have hpos : 0 < evalReal (M.P (orderedExits M)[a.val] s₁) v₀ :=
                (hv₀.eval_pos_iff _ _).mpr hedge_M
              have hle_sum : evalReal (M.P (orderedExits M)[a.val] s₁) v₀ ≤
                  evalReal ((collapsePMC M hc).P a b) v₀ := by
                rw [heval_sum]
                exact Finset.single_le_sum (fun w _ => hv₀.eval_nonneg _ w)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              linarith
            have hb_dist : shortestDist M.adjBool M.target (orderedExits M)[b.val] ≤ d := by
              have hs1_le : shortestDist M.adjBool M.target s₁ ≤ k' :=
                shortestDist_le_of_path M.adjBool M.target s₁ hrest
              have hub_le : shortestDist M.adjBool M.target (orderedExits M)[b.val] ≤
                  shortestDist M.adjBool M.target s₁ := by
                by_cases hsb : s₁ = (orderedExits M)[b.val]
                · rw [← hsb]
                · exact (shortestDist_lt_of_mem_domClass hc (mem_domClass_exitIdx hc s₁) hsb).le
              omega
            have hb_ns : b ≠ (collapsePMC M hc).sink := by
              intro hb_eq
              have hs1_dom := mem_domClass_exitIdx hc s₁
              have h_el : (orderedExits M)[(exitIdx M hc s₁).val] = M.sink := by
                rw [← collapsePMC_sink_exit hc]
                exact congrArg (fun x : Fin (orderedExits M).length => (orderedExits M)[x.val])
                  hb_eq
              rw [h_el, hdom_sink, Finset.mem_singleton] at hs1_dom
              subst hs1_dom
              have hstay : ∀ {l : ℕ} {x : Fin n},
                  AvoidsPathLe M.adjBool (fun _ => false) l M.sink x → x = M.sink := by
                intro l x hp
                have haux : ∀ {l' : ℕ} {p q : Fin n},
                    AvoidsPathLe M.adjBool (fun _ => false) l' p q → p = M.sink → q = M.sink := by
                  intro l' p q hp'
                  induction hp' with
                  | refl _ => intro h; exact h
                  | @step l'' p' q' r' _ he _ ihp =>
                    intro h; subst h
                    have hm := (M.adjBool_eq_true _ _).mp he
                    have hq : q' = M.sink := by
                      by_contra hne; exact hm (by simpa [hne] using hc.1.2.1 q')
                    exact ihp hq
                exact haux hp rfl
              exact M.sink_ne_target (hstay hrest).symm
            exact Relation.ReflTransGen.head hedge_col (ih b hb_ns hb_dist)
    exact hrec (shortestDist M.adjBool M.target (orderedExits M)[a.val]) a ha le_rfl

/-- **Value Function Preservation under Collapse**: At every graph-preserving valuation `v` of a
contracted pMC `M`, every state `w` has the exact same reachability value in `collapsePMC M hc`
(at its class exit `exitIdx M hc w`) as in `M`. -/
theorem collapsePMC_valueFunction {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    {v : Fin m → ℝ} (hv : M.IsGraphPreserving v) (w : Fin n) :
    (collapsePMC M hc).valueFunction (exitIdx M hc w) v = M.valueFunction w v := by
  have hwf' := collapsePMC_isWellFormed hc ⟨v, hv⟩
  have hv' := collapsePMC_isGraphPreserving_of hc hv
  have hdet := hc.1.det_evalReachMatrix_ne_zero hv
  have hdet' := hwf'.det_evalReachMatrix_ne_zero hv'
  let y : Fin (orderedExits M).length → ℝ := fun a => M.valueFunction (orderedExits M)[a.val] v
  have hy : (collapsePMC M hc).evalReachMatrix v *ᵥ y = (collapsePMC M hc).reachRhs := by
    rw [(collapsePMC M hc).evalReachMatrix_mulVec_iff]
    refine ⟨?_, ?_, fun a has hat => ?_⟩
    · dsimp only [y]; rw [collapsePMC_target_exit hc, M.valueFunction_target hdet]
    · dsimp only [y]; rw [collapsePMC_sink_exit hc, M.valueFunction_sink hdet]
    · have hu_ns : (orderedExits M)[a.val] ≠ M.sink := fun h =>
        has (Fin.ext ((List.Nodup.getElem_inj_iff (orderedExits_props hc).2.1).mp
          (h.trans (collapsePMC_sink_exit hc).symm)))
      have hu_nt : (orderedExits M)[a.val] ≠ M.target := fun h =>
        hat (Fin.ext ((List.Nodup.getElem_inj_iff (orderedExits_props hc).2.1).mp
          (h.trans (collapsePMC_target_exit hc).symm)))
      dsimp only [y]
      rw [M.valueFunction_eq_sum hdet hu_ns hu_nt]
      have hterm : ∀ b : Fin (orderedExits M).length,
          evalReal ((collapsePMC M hc).P a b) v * M.valueFunction (orderedExits M)[b.val] v =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => exitIdx M hc w = b),
            evalReal (M.P (orderedExits M)[a.val] w) v * M.valueFunction w v := fun b => by
        rw [collapsePMC_eval_P hc a b v, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsb : exitIdx M hc s = b := (Finset.mem_filter.mp hs).2
        have heq_val := (M.nwrEquiv_iff s (orderedExits M)[(exitIdx M hc s).val]).mp
          (domClass_nwrEquiv hc.1 _ s (mem_domClass_exitIdx hc s)) v hv
        rw [← hsb, heq_val]
      simp_rw [hterm]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  have hsol := (collapsePMC M hc).eq_valueFunction_of_mulVec v hdet' hy
  have heq_exit := (congrFun hsol (exitIdx M hc w)).symm
  have heq_w := (M.nwrEquiv_iff w (orderedExits M)[(exitIdx M hc w).val]).mp
    (domClass_nwrEquiv hc.1 _ w (mem_domClass_exitIdx hc w)) v hv
  exact heq_exit.trans heq_w.symm

/-! ### Remark 1 (`main.tex:646–648`): Monotonicity Under Collapse and `GP` Widening -/

/-- **Remark 1 (sound direction, `main.tex:646–648`)**: Because `GP(M) ⊆ GP(collapsePMC M hc)` and
value functions agree on `GP(M)`, monotonicity in the collapsed pMC always implies monotonicity
in the original pMC `M`. -/
theorem remark1_monotone_imp {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    (w : Fin n) (k : Fin m)
    (hmon' : (collapsePMC M hc).IsMonotoneInc (exitIdx M hc w) k) :
    M.IsMonotoneInc w k := by
  intro u v hu hv hinc
  rw [← collapsePMC_valueFunction hc hu w, ← collapsePMC_valueFunction hc hv w]
  exact hmon' u v (collapsePMC_isGraphPreserving_of hc hu)
    (collapsePMC_isGraphPreserving_of hc hv) hinc

/-- **Remark 1 (exact equivalence when `GP` is preserved, `main.tex:646–648`)**: When collapsing
does not widen the graph-preserving parameter set (`GP(collapsePMC M hc) = GP(M)`, as is automatic
for simple pMCs whose `GP` is `(0, 1)^m`), monotonicity of every state is preserved in both
directions. -/
theorem remark1_monotone_of_gp_eq {m n : ℕ} {M : ParametricMC m n} (hc : IsContracted M)
    (hgp_eq : ∀ v : Fin m → ℝ, (collapsePMC M hc).IsGraphPreserving v ↔ M.IsGraphPreserving v)
    (w : Fin n) (k : Fin m) :
    M.IsMonotoneInc w k ↔ (collapsePMC M hc).IsMonotoneInc (exitIdx M hc w) k := by
  constructor
  · intro hmon u v hu' hv' hinc
    have hu := (hgp_eq u).mp hu'
    have hv := (hgp_eq v).mp hv'
    rw [collapsePMC_valueFunction hc hu w, collapsePMC_valueFunction hc hv w]
    exact hmon u v hu hv hinc
  · exact remark1_monotone_imp hc w k

/-- 6-state contracted well-formed pMC over 1 variable `x = X 0` (`sink = 4`, `target = 5`):
* `0 --x--> 1`, `0 --(1-x)--> 4`
* `1 --(1-x)--> 5`, `1 --x--> 4`
* `2 --2x--> 1`, `2 --(1-2x)--> 3`
* `3 --1--> 1`, `4 --1--> 4`, `5 --1--> 5`.
States `{1, 2, 3}` form the NWR equivalence class `domClass 1` with common value `1 - x`, while
state `2` enforces `0 < x < 1/2`. Collapsing drops state `2`, widening `GP` from `(0, 1/2)` to
`(0, 1)` where `g_0(x) = x(1 - x)` is no longer monotonically increasing. -/
noncomputable def remark1CexPMC : ParametricMC 1 6 where
  P i j :=
    match i.val, j.val with
    | 0, 1 => X 0
    | 0, 4 => 1 - X 0
    | 1, 5 => 1 - X 0
    | 1, 4 => X 0
    | 2, 1 => C 2 * X 0
    | 2, 3 => 1 - C 2 * X 0
    | 3, 1 => 1
    | 4, 4 => 1
    | 5, 5 => 1
    | _, _ => 0
  hn := by decide

private def remark1Adj : Fin 6 → Fin 6 → Bool := fun i j =>
  match i.val, j.val with
  | 0, 1 | 0, 4 | 1, 5 | 1, 4 | 2, 1 | 2, 3 | 3, 1 | 4, 4 | 5, 5 => true
  | _, _ => false

private theorem remark1CexPMC_adjBool : remark1CexPMC.adjBool = remark1Adj := by
  have hXne : (X (R := ℚ) (0 : Fin 1)) ≠ 0 := MvPolynomial.X_ne_zero 0
  have h1Xne : (1 : MvPolynomial (Fin 1) ℚ) - X 0 ≠ 0 := fun h => by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) h; simp at h0
  have h2Xne : (C (2 : ℚ) : MvPolynomial (Fin 1) ℚ) * X 0 ≠ 0 := fun h => by
    have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h; norm_num at h1
  have h12Xne : (1 : MvPolynomial (Fin 1) ℚ) - C 2 * X 0 ≠ 0 := fun h => by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) h; simp at h0
  funext i j
  rw [Bool.eq_iff_iff, ParametricMC.adjBool_eq_true]
  fin_cases i <;> fin_cases j <;>
    simp [remark1CexPMC, remark1Adj, ParametricMC.hasEdge_iff, hXne, h1Xne, h2Xne, h12Xne]

theorem remark1CexPMC_isContracted : IsContracted remark1CexPMC := by
  have hadj : ∀ a b : Fin 6, remark1Adj a b = true → remark1CexPMC.HasEdge a b := fun a b h => by
    rw [← remark1CexPMC.adjBool_eq_true, remark1CexPMC_adjBool]; exact h
  refine ⟨⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · fin_cases j <;> simp [remark1CexPMC, ParametricMC.target_eq]
  · fin_cases j <;> simp [remark1CexPMC, ParametricMC.sink_eq]
  · fin_cases i
    · exact Relation.ReflTransGen.head (hadj 0 1 rfl) (Relation.ReflTransGen.single (hadj 1 5 rfl))
    · exact Relation.ReflTransGen.single (hadj 1 5 rfl)
    · exact Relation.ReflTransGen.head (hadj 2 1 rfl) (Relation.ReflTransGen.single (hadj 1 5 rfl))
    · exact Relation.ReflTransGen.head (hadj 3 1 rfl) (Relation.ReflTransGen.single (hadj 1 5 rfl))
    · exact absurd rfl hi
    · exact .refl
  · fin_cases i
    · exact Relation.ReflTransGen.single (hadj 0 4 rfl)
    · exact Relation.ReflTransGen.single (hadj 1 4 rfl)
    · exact Relation.ReflTransGen.head (hadj 2 1 rfl) (Relation.ReflTransGen.single (hadj 1 4 rfl))
    · exact Relation.ReflTransGen.head (hadj 3 1 rfl) (Relation.ReflTransGen.single (hadj 1 4 rfl))
    · exact .refl
    · exact absurd rfl hi

private theorem remark1CexPMC_gp_iff (v : Fin 1 → ℝ) :
    remark1CexPMC.IsGraphPreserving v ↔ 0 < v 0 ∧ v 0 < 1 / 2 := by
  have hadj : ∀ a b : Fin 6, remark1Adj a b = true → remark1CexPMC.P a b ≠ 0 := fun a b h => by
    rw [← ParametricMC.hasEdge_iff, ← remark1CexPMC.adjBool_eq_true, remark1CexPMC_adjBool]; exact h
  constructor
  · intro ⟨hpos, _⟩
    have h21 := hpos 2 1 (hadj 2 1 rfl)
    have h23 := hpos 2 3 (hadj 2 3 rfl)
    rw [show remark1CexPMC.P 2 1 = C 2 * X 0 from rfl] at h21
    rw [show remark1CexPMC.P 2 3 = 1 - C 2 * X 0 from rfl] at h23
    simp only [evalReal_mul, evalReal_C, evalReal_X, evalReal_sub, evalReal_one] at h21 h23
    norm_num at h21 h23
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv0, hv_half⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp only [remark1CexPMC, evalReal_X, evalReal_sub, evalReal_one, evalReal_mul,
          evalReal_C, evalReal_zero] at hij ⊢
      all_goals try exact absurd rfl hij
      all_goals first | (norm_num; done) | (norm_num; constructor <;> linarith)
    · fin_cases i <;>
        simp [Fin.sum_univ_six, remark1CexPMC, evalReal_X, evalReal_sub, evalReal_one,
          evalReal_mul, evalReal_C]

private theorem remark1CexPMC_value_zero {v : Fin 1 → ℝ} (hv : remark1CexPMC.IsGraphPreserving v) :
    remark1CexPMC.valueFunction 0 v = v 0 * (1 - v 0) := by
  have hdet := remark1CexPMC_isContracted.1.det_evalReachMatrix_ne_zero hv
  let x := v 0
  let y : Fin 6 → ℝ := ![x * (1 - x), 1 - x, 1 - x, 1 - x, 0, 1]
  have hy : remark1CexPMC.evalReachMatrix v *ᵥ y = remark1CexPMC.reachRhs := by
    rw [remark1CexPMC.evalReachMatrix_mulVec_iff]
    refine ⟨rfl, rfl, fun i his hit => ?_⟩
    fin_cases i
    · simp [y, x, Fin.sum_univ_six, remark1CexPMC]
    · simp [y, x, Fin.sum_univ_six, remark1CexPMC]
    · simp [y, x, Fin.sum_univ_six, remark1CexPMC]; ring
    · simp [y, x, Fin.sum_univ_six, remark1CexPMC]
    · exact absurd rfl his
    · exact absurd rfl hit
  exact (congrFun (remark1CexPMC.eq_valueFunction_of_mulVec v hdet hy) 0).symm

private theorem remark1CexPMC_orderedExits : orderedExits remark1CexPMC = [1, 0, 4, 5] := by
  unfold orderedExits
  rw [remark1CexPMC_adjBool]
  decide

/-- **Remark 1 (`main.tex:646–648`) — Counterexample to Unconditional Equivalence**:
On the 6-state contracted well-formed pMC `remark1CexPMC`, state `0` IS monotonically increasing in
`x₀` (`GP = (0, 1/2)`), yet its Algorithm-1 collapsed pMC `collapsePMC remark1CexPMC hc` widens
`GP` to `(0, 1)` and is NOT monotonically increasing at `exitIdx 0` (`g'_0(1/2) = 1/4 > 3/16 =
g'_0(3/4)`). -/
theorem remark1_gp_widening_counterexample :
    let hc := remark1CexPMC_isContracted
    let M' := collapsePMC remark1CexPMC hc
    remark1CexPMC.IsMonotoneInc 0 0 ∧
    ¬ M'.IsMonotoneInc (exitIdx remark1CexPMC hc 0) 0 := by
  intro hc M'
  have hmon : remark1CexPMC.IsMonotoneInc 0 0 := by
    intro u v hu hv ⟨ε, hε, hupd⟩
    rw [remark1CexPMC_value_zero hu, remark1CexPMC_value_zero hv]
    have hu_b := (remark1CexPMC_gp_iff u).mp hu
    have hv_b := (remark1CexPMC_gp_iff v).mp hv
    have hv0 : v 0 = u 0 + ε := by simp [hupd]
    nlinarith
  refine ⟨hmon, fun hmon' => ?_⟩
  have hexits_eq : orderedExits remark1CexPMC = [1, 0, 4, 5] := remark1CexPMC_orderedExits
  have hlen : (orderedExits remark1CexPMC).length = 4 := by rw [hexits_eq]; rfl
  have hidx0 : (exitIdx remark1CexPMC hc 0).val = 1 := by
    have hmem : (0 : Fin 6) ∈ domClass remark1CexPMC.adjBool remark1CexPMC.sink
        remark1CexPMC.target ((orderedExits remark1CexPMC)[1]'(by omega)) := by
      have h1 : (orderedExits remark1CexPMC)[1]'(by omega) = (0 : Fin 6) := by
        simp [hexits_eq]
      rw [h1]; exact Finset.mem_insert_self _ _
    exact congrArg Fin.val (exitIdx_eq_of_mem_domClass hc (a := ⟨1, by omega⟩) hmem)
  have hidx_vals : ∀ w : Fin 6, (exitIdx remark1CexPMC hc w).val =
      match w.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | _ => 3 := by
    intro w
    have hcheck : ∀ (idx : ℕ) (hlt : idx < (orderedExits remark1CexPMC).length) (u : Fin 6),
        ([1, 0, 4, 5] : List (Fin 6))[idx]'(by simp; omega) = u →
        (w = u ∨ canReachSet remark1Adj (fun z => decide (z = u))
          (fun z => decide (z = 5 ∨ z = 4)) w = false) →
        (exitIdx remark1CexPMC hc w).val = idx := fun idx hlt u hu hmem => by
      have heq_elem : (orderedExits remark1CexPMC)[idx]'hlt = u := by
        simpa [hexits_eq] using hu
      have hdom : w ∈ domClass remark1CexPMC.adjBool remark1CexPMC.sink remark1CexPMC.target
          ((orderedExits remark1CexPMC)[idx]'hlt) := by
        rw [remark1CexPMC_adjBool, heq_elem]
        simp only [mem_domClass_iff, mem_avoidsSet_iff, ParametricMC.sink_eq,
          ParametricMC.target_eq]
        rcases hmem with rfl | hfalse
        · exact Or.inl rfl
        · exact Or.inr fun h => Bool.false_ne_true (hfalse.symm.trans h)
      exact congrArg Fin.val (exitIdx_eq_of_mem_domClass hc (a := ⟨idx, hlt⟩) hdom)
    fin_cases w
    · exact hcheck 1 (by omega) 0 rfl (Or.inl rfl)
    · exact hcheck 0 (by omega) 1 rfl (Or.inl rfl)
    · exact hcheck 0 (by omega) 1 rfl (Or.inr (by decide))
    · exact hcheck 0 (by omega) 1 rfl (Or.inr (by decide))
    · exact hcheck 2 (by omega) 4 rfl (Or.inl rfl)
    · exact hcheck 3 (by omega) 5 rfl (Or.inl rfl)
  -- Explicit transition polynomials of `M'`: state `2` (carrying `2x`) has been dropped!
  have hM'P : ∀ (a b : Fin (orderedExits remark1CexPMC).length),
      M'.P a b = match a.val, b.val with
        | 0, 3 => 1 - X 0
        | 0, 2 => X 0
        | 1, 0 => X 0
        | 1, 2 => 1 - X 0
        | 2, 2 => 1
        | 3, 3 => 1
        | _, _ => 0 := by
    intro a b
    have hsum : M'.P a b = ∑ w ∈ Finset.univ.filter (fun w : Fin 6 =>
        (exitIdx remark1CexPMC hc w).val = b.val),
        remark1CexPMC.P (orderedExits remark1CexPMC)[a.val] w := by
      change ∑ w ∈ Finset.univ.filter (fun w : Fin 6 => exitIdx remark1CexPMC hc w = b), _ = _
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w; simp [Fin.ext_iff]
    rw [hsum]
    have ha_lt : a.val < 4 := by omega
    have hb_lt : b.val < 4 := by omega
    have ha_elem : (orderedExits remark1CexPMC)[a.val] =
        ([1, 0, 4, 5] : List (Fin 6))[a.val]'ha_lt := by
      simp [hexits_eq]
    rw [ha_elem]
    have hflt_eq : ∀ bval : ℕ, (Finset.univ.filter fun w : Fin 6 =>
        (exitIdx remark1CexPMC hc w).val = bval) =
        match bval with
        | 0 => {1, 2, 3}
        | 1 => {0}
        | 2 => {4}
        | 3 => {5}
        | _ => ∅ := fun bval => by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx_vals w]
      rcases bval with _ | _ | _ | _ | b' <;> fin_cases w <;> simp
    rw [hflt_eq b.val]
    rcases a with ⟨av, _⟩; rcases b with ⟨bv, _⟩
    dsimp only at ha_lt hb_lt ⊢
    interval_cases av <;> interval_cases bv <;> simp [remark1CexPMC]
  -- Now verify `v₁ = 1/2` and `v₂ = 3/4` are BOTH graph-preserving for `M'`, with `g'_0(1/2) = 1/4`
  -- and `g'_0(3/4) = 3/16`!
  have hM'gp : ∀ v : Fin 1 → ℝ, 0 < v 0 → v 0 < 1 → M'.IsGraphPreserving v := by
    intro v hv0 hv1
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · rw [hM'P a b] at hab ⊢
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have ha4 : av < 4 := by omega
      have hb4 : bv < 4 := by omega
      interval_cases av <;> interval_cases bv <;>
        simp only [evalReal_X, evalReal_sub, evalReal_one, evalReal_zero] at hab ⊢
      all_goals try exact absurd rfl hab
      all_goals exact ⟨by linarith, by linarith⟩
    · have hfin4 : ∑ b : Fin (orderedExits remark1CexPMC).length, evalReal (M'.P a b) v =
          evalReal (M'.P a ⟨0, by omega⟩) v + evalReal (M'.P a ⟨1, by omega⟩) v +
          evalReal (M'.P a ⟨2, by omega⟩) v + evalReal (M'.P a ⟨3, by omega⟩) v := by
        let e : Fin 4 ≃ Fin (orderedExits remark1CexPMC).length := finCongr hlen.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_four]
        have h0 : e 0 = ⟨0, by omega⟩ := rfl
        have h1 : e 1 = ⟨1, by omega⟩ := rfl
        have h2 : e 2 = ⟨2, by omega⟩ := rfl
        have h3 : e 3 = ⟨3, by omega⟩ := rfl
        rw [h0, h1, h2, h3]
      rw [hfin4]
      rcases a with ⟨av, ha⟩
      have ha4 : av < 4 := by omega
      interval_cases av <;> simp [hM'P]
  have hM'val1 : ∀ v : Fin 1 → ℝ, 0 < v 0 → v 0 < 1 →
      M'.valueFunction (exitIdx remark1CexPMC hc 0) v = v 0 * (1 - v 0) := by
    intro v hv0 hv1
    have hv' := hM'gp v hv0 hv1
    have hwf' := collapsePMC_isWellFormed hc
      ⟨fun _ => (1 / 4 : ℝ), (remark1CexPMC_gp_iff _).mpr ⟨by norm_num, by norm_num⟩⟩
    have hdet' := hwf'.det_evalReachMatrix_ne_zero hv'
    let y : Fin (orderedExits remark1CexPMC).length → ℝ := fun a =>
      match a.val with | 0 => 1 - v 0 | 1 => v 0 * (1 - v 0) | 2 => 0 | _ => 1
    have hy : M'.evalReachMatrix v *ᵥ y = M'.reachRhs := by
      rw [M'.evalReachMatrix_mulVec_iff]
      refine ⟨?_, ?_, fun a has hat => ?_⟩
      · change y ⟨(orderedExits remark1CexPMC).length - 1, _⟩ = 1
        simp [y, hlen]
      · change y ⟨(orderedExits remark1CexPMC).length - 2, _⟩ = 0
        simp [y, hlen]
      · have hfin4 : ∑ b : Fin (orderedExits remark1CexPMC).length, evalReal (M'.P a b) v * y b =
            evalReal (M'.P a ⟨0, by omega⟩) v * y ⟨0, by omega⟩ +
            evalReal (M'.P a ⟨1, by omega⟩) v * y ⟨1, by omega⟩ +
            evalReal (M'.P a ⟨2, by omega⟩) v * y ⟨2, by omega⟩ +
            evalReal (M'.P a ⟨3, by omega⟩) v * y ⟨3, by omega⟩ := by
          let e : Fin 4 ≃ Fin (orderedExits remark1CexPMC).length := finCongr hlen.symm
          rw [← Equiv.sum_comp e, Fin.sum_univ_four]
          have h0 : e 0 = ⟨0, by omega⟩ := rfl
          have h1 : e 1 = ⟨1, by omega⟩ := rfl
          have h2 : e 2 = ⟨2, by omega⟩ := rfl
          have h3 : e 3 = ⟨3, by omega⟩ := rfl
          rw [h0, h1, h2, h3]
        rw [hfin4]
        rcases a with ⟨av, ha⟩
        have ha4 : av < 4 := by omega
        have hav_ns : av ≠ 2 := fun h => has (Fin.ext (by simp [ParametricMC.val_sink, hlen, h]))
        have hav_nt : av ≠ 3 := fun h => hat (Fin.ext (by simp [ParametricMC.val_target, hlen, h]))
        interval_cases av
        · simp [y, hM'P]
        · simp [y, hM'P]
        · exact absurd rfl hav_ns
        · exact absurd rfl hav_nt
    have hsol :=
      (congrFun (M'.eq_valueFunction_of_mulVec v hdet' hy) (exitIdx remark1CexPMC hc 0)).symm
    rw [hsol]
    simp [y, hidx0]
  let v₁ : Fin 1 → ℝ := fun _ => 1 / 2
  let v₂ : Fin 1 → ℝ := fun _ => 3 / 4
  have hv₁ : M'.IsGraphPreserving v₁ := hM'gp v₁ (by norm_num [v₁]) (by norm_num [v₁])
  have hv₂ : M'.IsGraphPreserving v₂ := hM'gp v₂ (by norm_num [v₂]) (by norm_num [v₂])
  have hinc : ∃ ε : ℝ, 0 ≤ ε ∧ v₂ = Function.update v₁ 0 (v₁ 0 + ε) := by
    refine ⟨1 / 4, by norm_num, funext fun k => ?_⟩
    fin_cases k; simp [v₁, v₂]; norm_num
  have hle := hmon' v₁ v₂ hv₁ hv₂ hinc
  rw [hM'val1 v₁ (by norm_num [v₁]) (by norm_num [v₁]),
    hM'val1 v₂ (by norm_num [v₂]) (by norm_num [v₂])] at hle
  simp only [v₁, v₂] at hle
  norm_num at hle

end Papers.arxiv_2504_17020
