module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.PureDegradation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Pure Degradation Process Verification and Output Variance

Verification that the infinite-product exponential lifetime realization of the pure degradation
network `S → ∅` satisfies `IsReactionProcess`—including the Kolmogorov backward ODE for
`expectedOutput` and the Brémaud–Watanabe compensated Poisson zero-mean identity—together with the
closed-form output variance `𝒲(x, f, t) = x_0 e^{-θ t} (1 - e^{-θ t})` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.hasDerivWithinAt_expectedOutput_pureDegradation`: Kolmogorov backward
  differentiation identity for `expectedOutput (pureDegradationMeasure θ) pureDegradationState`.
* `Papers.arxiv_2512_06294.isReactionProcess_pureDegradation`: verification that the pure
  degradation realization satisfies `IsReactionProcess`.
* `Papers.arxiv_2512_06294.pureDegradation_variance`: closed-form output variance
  `x_0 e^{-θ t} (1 - e^{-θ t})` for the linear output `f(y) = y_0`.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Lines 711–735, Equations (`eq:pure_death_first_moment`) and (`eq:pure_death_second_moment`),
  together with the `IsReactionProcess` structure axioms (`eq:kb_intro`, `eq:compensated_poisson`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

section PureDegradationProcess

/-- Kolmogorov backward differentiation identity for the pure degradation expected output
`U(x, f, τ)` on `τ ∈ [0, ∞)` for any observable `f`. -/
theorem hasDerivWithinAt_expectedOutput_pureDegradation {θ : ℝ} (hθ : 0 < θ)
    (f : (Fin 1 → ℕ) → ℝ) (x : Fin 1 → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ expectedOutput (pureDegradationMeasure θ) pureDegradationState x f τ)
      ((pureDegradationNetwork θ hθ.le).generator
        (fun y ↦ expectedOutput (pureDegradationMeasure θ) pureDegradationState y f t) x)
      (Set.Ici 0) t := by
  let p : ℝ → ℝ := fun τ ↦ Real.exp (-(θ * τ))
  let Φ (n : ℕ) : ℝ → ℝ := fun τ ↦
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p τ ^ k * (1 - p τ) ^ (n - k) * f (fun _ ↦ k)
  have hcongr : ∀ τ ∈ Set.Ici (0 : ℝ),
      expectedOutput (pureDegradationMeasure θ) pureDegradationState x f τ = Φ (x 0) τ :=
    fun τ hτ ↦ expectedOutput_pureDegradation hθ x f hτ
  have hp_deriv : HasDerivAt p (-θ * p t) t := by
    have hlin : HasDerivAt (fun τ ↦ -(θ * τ)) (-θ) t := by
      simpa using ((hasDerivAt_id t).const_mul θ).fun_neg
    simpa [p, mul_comm] using hlin.exp
  have h1p_deriv : HasDerivAt (fun τ ↦ 1 - p τ) (θ * p t) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hp_deriv
  suffices hderiv : HasDerivAt (Φ (x 0))
      ((pureDegradationNetwork θ hθ.le).generator
        (fun y ↦ expectedOutput (pureDegradationMeasure θ) pureDegradationState y f t) x) t by
    exact hderiv.hasDerivWithinAt.congr hcongr (hcongr t ht)
  rw [StochasticReactionNetwork.generator_apply, Fin.sum_univ_one,
    pureDegradationNetwork_propensity, shiftDiff_apply,
    ← StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_jumpTarget_apply,
    expectedOutput_pureDegradation hθ _ f ht, expectedOutput_pureDegradation hθ x f ht]
  change HasDerivAt (Φ (x 0)) (θ * (x 0 : ℝ) * (Φ (x 0 - 1) t - Φ (x 0) t)) t
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · have hΦ0 : Φ 0 = fun _ ↦ f (fun _ ↦ 0) := by
      ext τ
      simp [Φ]
    rw [hx0, hΦ0]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact hasDerivAt_const t _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    rw [hm]
    dsimp only [Nat.succ_eq_add_one]
    rw [Nat.add_sub_cancel]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 2)) :
        HasDerivAt
          (fun τ ↦ ((m + 1).choose k : ℝ) * p τ ^ k * (1 - p τ) ^ (m + 1 - k) * f (fun _ ↦ k))
          ((((m + 1).choose k : ℝ) *
              ((k : ℝ) * p t ^ (k - 1) * (-θ * p t) * (1 - p t) ^ (m + 1 - k) +
                p t ^ k * (((m + 1 - k : ℕ) : ℝ) * (1 - p t) ^ (m + 1 - k - 1) * (θ * p t)))) *
            f (fun _ ↦ k)) t := by
      have _ := hk
      have hd1 : HasDerivAt (fun τ ↦ p τ ^ k) ((k : ℝ) * p t ^ (k - 1) * (-θ * p t)) t :=
        hp_deriv.pow k
      have hd2 : HasDerivAt (fun τ ↦ (1 - p τ) ^ (m + 1 - k))
          (((m + 1 - k : ℕ) : ℝ) * (1 - p t) ^ (m + 1 - k - 1) * (θ * p t)) t :=
        h1p_deriv.pow (m + 1 - k)
      have hmul := ((hd1.mul hd2).const_mul ((m + 1).choose k : ℝ)).mul_const (f (fun _ ↦ k))
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
      dsimp only [Pi.mul_apply]
      ring
    have hsum := HasDerivAt.sum hterm
    have hsum_eq : (∑ k ∈ Finset.range (m + 2),
        fun τ ↦ ((m + 1).choose k : ℝ) * p τ ^ k * (1 - p τ) ^ (m + 1 - k) * f (fun _ ↦ k)) =
        Φ (m + 1) := by
      ext τ
      simp [Φ]
    rw [hsum_eq] at hsum
    refine hsum.congr_deriv ?_
    simp only [Φ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
    have hpk (k : ℕ) : (k : ℝ) * p t ^ (k - 1) * (-θ * p t) = -θ * (k : ℝ) * p t ^ k := by
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        ring
    have htop : (((m + 1).choose (m + 1) : ℝ) *
        ((m + 1 : ℕ) * p t ^ (m + 1 - 1) * (-θ * p t) * (1 - p t) ^ (m + 1 - (m + 1)) +
          p t ^ (m + 1) * (((m + 1 - (m + 1) : ℕ) : ℝ) *
            (1 - p t) ^ (m + 1 - (m + 1) - 1) * (θ * p t)))) * f (fun _ ↦ m + 1) =
        -θ * ((m + 1 : ℕ) : ℝ) *
          (((m + 1).choose (m + 1) : ℝ) * p t ^ (m + 1) *
            (1 - p t) ^ (m + 1 - (m + 1)) * f (fun _ ↦ m + 1)) := by
      rw [hpk (m + 1)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, one_mul]
      ring
    have hlow : ∀ k ∈ Finset.range (m + 1),
        (((m + 1).choose k : ℝ) *
          ((k : ℝ) * p t ^ (k - 1) * (-θ * p t) * (1 - p t) ^ (m + 1 - k) +
            p t ^ k * (((m + 1 - k : ℕ) : ℝ) *
              (1 - p t) ^ (m + 1 - k - 1) * (θ * p t)))) * f (fun _ ↦ k) =
        θ * ((m + 1 : ℕ) : ℝ) *
          ((m.choose k : ℝ) * p t ^ k * (1 - p t) ^ (m - k) * f (fun _ ↦ k) -
            ((m + 1).choose k : ℝ) * p t ^ k * (1 - p t) ^ (m + 1 - k) * f (fun _ ↦ k)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hpk k]
      have hsub1 : m + 1 - k = (m - k) + 1 := by omega
      have hsub2 : m + 1 - k - 1 = m - k := by omega
      have hch_nat : (m + 1) * m.choose k = (m + 1).choose k * ((m - k) + 1) := by
        have h1 := Nat.add_one_mul_choose_eq m (m - k)
        rw [Nat.choose_symm hkm, ← hsub1, Nat.choose_symm (by omega)] at h1
        rwa [hsub1] at h1
      have hch : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
          ((m + 1).choose k : ℝ) * (((m - k : ℕ) : ℝ) + 1) := by
        exact_mod_cast hch_nat
      have hkcast : ((m - k : ℕ) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkm]
        push_cast
        ring
      rw [hsub2, hsub1, Nat.cast_add, Nat.cast_one, pow_succ (1 - p t) (m - k)]
      calc
        (((m + 1).choose k : ℝ) *
            (-θ * (k : ℝ) * p t ^ k * ((1 - p t) ^ (m - k) * (1 - p t)) +
              p t ^ k * ((((m - k : ℕ) : ℝ) + 1) * (1 - p t) ^ (m - k) * (θ * p t)))) *
            f (fun _ ↦ k)
          = θ * (((m + 1).choose k : ℝ) * (((m - k : ℕ) : ℝ) + 1) * p t ^ k *
                (1 - p t) ^ (m - k) * (p t + (1 - p t)) -
              ((m + 1).choose k : ℝ) * ((m + 1 : ℕ) : ℝ) * p t ^ k *
                (1 - p t) ^ (m - k) * (1 - p t)) * f (fun _ ↦ k) := by
          rw [hkcast]
          ring
        _ = θ * ((((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) * p t ^ k *
                (1 - p t) ^ (m - k) * 1 -
              ((m + 1).choose k : ℝ) * ((m + 1 : ℕ) : ℝ) * p t ^ k *
                (1 - p t) ^ (m - k) * (1 - p t)) * f (fun _ ↦ k) := by
          rw [← hch]
          have hp1 : p t + (1 - p t) = 1 := by ring
          rw [hp1]
        _ = θ * ((m + 1 : ℕ) : ℝ) *
            ((m.choose k : ℝ) * p t ^ k * (1 - p t) ^ (m - k) * f (fun _ ↦ k) -
              ((m + 1).choose k : ℝ) * p t ^ k *
                ((1 - p t) ^ (m - k) * (1 - p t)) * f (fun _ ↦ k)) := by
          ring
    rw [Finset.sum_congr rfl hlow, htop, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring

private lemma measurable_update_coord (j : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1 := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa [Function.update_self] using measurable_fst
  · have hfn : (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1 i) =
        (fun τ : ℕ → ℝ ↦ τ i) ∘ Prod.snd := by
      ext p
      exact Function.update_of_ne hij p.1 p.2
    rw [hfn]
    exact (measurable_pi_apply i).comp measurable_snd

private lemma map_update_expSeqMeasure {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    ((expMeasure θ).prod (expSeqMeasure θ)).map
        (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1) = expSeqMeasure θ := by
  classical
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  rw [expSeqMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_update_coord j)
    (MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i)]
  by_cases hjs : j ∈ s
  · have hpre : (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1) ⁻¹' Set.pi s t =
        t j ×ˢ Set.pi (s.erase j) t := by
      ext ⟨u, τ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      refine ⟨fun h ↦ ⟨by simpa using h j hjs, fun i hi ↦ ?_⟩, fun ⟨hu, hτ⟩ i hi ↦ ?_⟩
      · simpa [Function.update_of_ne hi.1] using h i hi.2
      · by_cases hij : i = j
        · subst hij; simpa using hu
        · simpa [Function.update_of_ne hij] using hτ i ⟨hij, hi⟩
    rw [hpre, Measure.prod_prod,
      Measure.infinitePi_pi _ fun i _ ↦ ht i, ← Finset.mul_prod_erase s _ hjs]
  · have hpre : (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1) ⁻¹' Set.pi s t =
        Set.univ ×ˢ Set.pi s t := by
      ext ⟨u, τ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        true_and]
      refine forall₂_congr fun i hi ↦ ?_
      rw [Function.update_of_ne (fun hij ↦ hjs (by subst hij; exact hi))]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi _ fun i _ ↦ ht i]

private lemma past_eq_of_update_gt {x : Fin 1 → ℕ} {j : ℕ} {s u : ℝ} {τ : ℕ → ℝ}
    (hs : s ≤ τ j) (hu : s ≤ u) {r : ℝ} (hr : r < s) :
    pureDegradationState r (x, τ) = pureDegradationState r (x, Function.update τ j u) ∧
      ∀ k : Fin 1,
        pureDegradationCount k r (x, τ) = pureDegradationCount k r (x, Function.update τ j u) := by
  have hcnt : ∀ k : Fin 1,
      pureDegradationCount k r (x, τ) = pureDegradationCount k r (x, Function.update τ j u) := by
    intro k
    simp only [pureDegradationCount_def]
    split_ifs with hr0
    · rfl
    · congr 1
      refine Finset.filter_congr fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        exact ⟨fun h ↦ absurd (hr.trans_le hs) (not_lt.mpr h.2),
          fun h ↦ absurd (hr.trans_le hu) (not_lt.mpr h.2)⟩
      · simp [Function.update_of_ne hij]
  refine ⟨?_, hcnt⟩
  ext i
  simp [pureDegradationState_apply, hcnt 0]

private def optEquiv : (ℝ × (ℕ → ℝ)) ≃ᵐ (Option ℕ → ℝ) where
  toFun p o := o.casesOn p.1 p.2
  invFun g := (g none, fun i ↦ g (some i))
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv g := by ext (_ | _) <;> rfl
  measurable_toFun := Measurable.of_eval fun o ↦ by
    cases o with
    | none => exact measurable_fst
    | some i => exact (measurable_pi_apply i).comp measurable_snd
  measurable_invFun := (measurable_pi_apply none).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (some i))

private lemma measurePreserving_optEquiv {θ : ℝ} (hθ : 0 < θ) :
    MeasurePreserving optEquiv ((expMeasure θ).prod (expSeqMeasure θ))
      (Measure.infinitePi fun _ : Option ℕ ↦ expMeasure θ) := by
  classical
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  refine ⟨optEquiv.measurable, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply optEquiv.measurable
    (MeasurableSet.pi (Finset.countable_toSet s) fun o _ ↦ ht o)]
  let s' : Finset ℕ := s.preimage some (Option.some_injective ℕ).injOn
  have hpre : optEquiv ⁻¹' Set.pi s t =
      (if none ∈ s then t none else Set.univ) ×ˢ Set.pi s' (fun i ↦ t (some i)) := by
    ext ⟨u, τ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      Finset.mem_preimage, s']
    constructor
    · intro h
      refine ⟨?_, fun i hi ↦ h (some i) hi⟩
      split_ifs with hn
      · exact h none hn
      · exact Set.mem_univ u
    · rintro ⟨hu, hτ⟩ (_ | i) ho
      · rwa [ite_eq_left_iff.mpr fun h ↦ (h ho).elim] at hu
      · exact hτ i ho
  rw [hpre, Measure.prod_prod, expSeqMeasure_def,
    Measure.infinitePi_pi _ fun i _ ↦ ht (some i)]
  have hs_eq :
      (if none ∈ s then s.erase none else s) = s'.map ⟨some, Option.some_injective ℕ⟩ := by
    ext (_ | i)
    · split_ifs with hn <;> simp [hn]
    · split_ifs <;> simp [s']
  by_cases hn : none ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, ← Finset.mul_prod_erase s _ hn]
    congr 1
    have hs' : s.erase none = s'.map ⟨some, Option.some_injective ℕ⟩ := by
      simpa [hn] using hs_eq
    rw [hs', Finset.prod_map]
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, measure_univ, one_mul]
    have hs' : s = s'.map ⟨some, Option.some_injective ℕ⟩ := by
      simpa [hn] using hs_eq
    rw [hs', Finset.prod_map]
    rfl

private def splitEquiv (j : ℕ) : ((ℕ → ℝ) × ℝ) ≃ᵐ (ℝ × (ℕ → ℝ)) where
  toFun q := (q.1 j, Function.update q.1 j q.2)
  invFun p := (Function.update p.2 j p.1, p.2 j)
  left_inv := fun ⟨τ, _⟩ ↦ by
    ext1
    · dsimp
      rw [Function.update_idem, Function.update_eq_self]
    · simp
  right_inv := fun ⟨_, τ⟩ ↦ by
    ext1
    · simp
    · dsimp
      rw [Function.update_idem, Function.update_eq_self]
  measurable_toFun :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_update_coord j).comp measurable_swap)
  measurable_invFun :=
    (measurable_update_coord j).prodMk ((measurable_pi_apply j).comp measurable_snd)

private lemma measurePreserving_splitEquiv {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    MeasurePreserving (splitEquiv j)
      ((expSeqMeasure θ).prod (expMeasure θ))
      ((expMeasure θ).prod (expSeqMeasure θ)) := by
  classical
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  let π : Equiv.Perm (Option ℕ) := Equiv.swap none (some j)
  have hm_perm : Measurable (fun g : Option ℕ → ℝ ↦ g ∘ π) :=
    Measurable.of_eval fun o ↦ measurable_pi_apply (π o)
  have hmp_perm : MeasurePreserving (fun g : Option ℕ → ℝ ↦ g ∘ π)
      (Measure.infinitePi fun _ : Option ℕ ↦ expMeasure θ)
      (Measure.infinitePi fun _ : Option ℕ ↦ expMeasure θ) := by
    refine ⟨hm_perm, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
    rw [Measure.map_apply hm_perm (MeasurableSet.pi (Finset.countable_toSet s) fun o _ ↦ ht o)]
    have hpre : (fun g : Option ℕ → ℝ ↦ g ∘ π) ⁻¹' Set.pi s t =
        Set.pi (s.map π.toEmbedding) (fun o ↦ t (π.symm o)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
        Equiv.toEmbedding_apply, Function.comp_apply]
      constructor
      · intro h o ⟨a, ha, hao⟩
        subst hao
        simpa using h a ha
      · intro h a ha
        have hpa := h (π a) ⟨a, ha, rfl⟩
        simpa [Equiv.symm_apply_apply] using hpa
    rw [hpre, Measure.infinitePi_pi _ fun o _ ↦ ht (π.symm o), Finset.prod_map]
    exact Finset.prod_congr rfl fun o _ ↦ by simp
  have hcomp : (splitEquiv j : (ℕ → ℝ) × ℝ → ℝ × (ℕ → ℝ)) =
      optEquiv.symm ∘ (fun g : Option ℕ → ℝ ↦ g ∘ π) ∘ optEquiv ∘ Prod.swap := by
    ext ⟨τ, v⟩ : 1
    have hopt : optEquiv (splitEquiv j (τ, v)) =
        (fun g : Option ℕ → ℝ ↦ g ∘ π) (optEquiv (v, τ)) := by
      ext (_ | i)
      · simp [optEquiv, splitEquiv, π]
      · by_cases hij : i = j
        · subst hij
          simp [optEquiv, splitEquiv, π]
        · have hne : some i ≠ some j := (Option.some_injective ℕ).ne hij
          simp [optEquiv, splitEquiv, π, Function.update_of_ne hij,
            Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none i) hne]
    exact (optEquiv.symm_apply_eq.mpr hopt.symm).symm
  rw [hcomp]
  exact ((measurePreserving_optEquiv hθ).symm optEquiv).comp
    (hmp_perm.comp ((measurePreserving_optEquiv hθ).comp Measure.measurePreserving_swap))

private lemma integral_coord_compensated_eq {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {T : ℝ} (hT : 0 < T) (j : ℕ)
    {H : ℝ → PureDeathSample → ℝ}
    (hH : IsStrictlyPastDependent pureDegradationState pureDegradationCount H)
    (hm : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Set.Ioc 0 T)).prod (pureDegradationMeasure θ x)))
    (hFinA : HasFiniteIntegral
      (fun ω : PureDeathSample ↦ if ω.2 j ∈ Set.Ioc 0 T then |H (ω.2 j) ω| else 0)
      (pureDegradationMeasure θ x)) :
    Integrable (fun ω : PureDeathSample ↦ if ω.2 j ∈ Set.Ioc 0 T then H (ω.2 j) ω else 0)
        (pureDegradationMeasure θ x) ∧
      (∀ᵐ τ ∂(expSeqMeasure θ),
        IntegrableOn (fun s ↦ θ * (if s < τ j then (1 : ℝ) else 0) * H s (x, τ))
          (Set.Ioc 0 T) volume) ∧
      Integrable (fun ω : PureDeathSample ↦
        ∫ s in Set.Ioc 0 T, θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω)
        (pureDegradationMeasure θ x) ∧
      (∫ ω, (if ω.2 j ∈ Set.Ioc 0 T then H (ω.2 j) ω else 0) ∂(pureDegradationMeasure θ x)) =
        ∫ ω, (∫ s in Set.Ioc 0 T, θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω)
          ∂(pureDegradationMeasure θ x) := by
  rw [isStrictlyPastDependent_def] at hH
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let ρ := expSeqMeasure θ
  have hemb_x : MeasurableEmbedding (fun τ : ℕ → ℝ ↦ (x, τ)) :=
    MeasurableEmbedding.prodMk_left x MeasurableEmbedding.id
  have hmp_x : MeasurePreserving (fun τ : ℕ → ℝ ↦ (x, τ)) ρ (pureDegradationMeasure θ x) :=
    ⟨measurable_const.prodMk measurable_id, (pureDegradationMeasure_eq_map hθ x).symm⟩
  have hmp_upd : MeasurePreserving (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1)
      ((expMeasure θ).prod ρ) ρ :=
    ⟨measurable_update_coord j, map_update_expSeqMeasure hθ j⟩
  have h1_assoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc ∘
        Prod.map Prod.swap (id : (ℕ → ℝ) → ℕ → ℝ) ∘
        MeasurableEquiv.prodAssoc.symm)
      ((expMeasure θ).prod (ν.prod ρ)) (ν.prod ((expMeasure θ).prod ρ)) := by
    have ha1 : MeasurePreserving (MeasurableEquiv.prodAssoc).symm
        ((expMeasure θ).prod (ν.prod ρ)) (((expMeasure θ).prod ν).prod ρ) :=
      ⟨MeasurableEquiv.prodAssoc.symm.measurable, by
        rw [← Measure.prodAssoc_prod (μ := expMeasure θ) (ν := ν) (τ := ρ),
          Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            MeasurableEquiv.prodAssoc.measurable]
        simp⟩
    have ha2 : MeasurePreserving (Prod.map Prod.swap (id : (ℕ → ℝ) → ℕ → ℝ))
        (((expMeasure θ).prod ν).prod ρ) ((ν.prod (expMeasure θ)).prod ρ) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)
    have ha3 : MeasurePreserving MeasurableEquiv.prodAssoc
        ((ν.prod (expMeasure θ)).prod ρ) (ν.prod ((expMeasure θ).prod ρ)) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    exact ha3.comp (ha2.comp ha1)
  have hmp_s_upd : MeasurePreserving
      (fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦ (p.2.1, Function.update p.2.2 j p.1))
      ((expMeasure θ).prod (ν.prod ρ)) (ν.prod ρ) :=
    ((MeasurePreserving.id ν).prod hmp_upd).comp h1_assoc
  have hmp_big : MeasurePreserving
      (fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦ (p.2.1, (x, Function.update p.2.2 j p.1)))
      ((expMeasure θ).prod (ν.prod ρ)) (ν.prod (pureDegradationMeasure θ x)) :=
    ((MeasurePreserving.id ν).prod (hmp_x.comp hmp_upd)).comp h1_assoc
  have hm_big : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦ H p.2.1 (x, Function.update p.2.2 j p.1))
      ((expMeasure θ).prod (ν.prod ρ)) :=
    hm.comp_measurePreserving hmp_big
  have hae_u := hm_big.prodMk_left
  have hIoi_pos : expMeasure θ (Set.Ioi T) ≠ 0 := by
    intro hzero
    have hreal : (expMeasure θ).real (Set.Ioi T) = 0 := by simp [measureReal_def, hzero]
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hθ T,
      ite_eq_left_iff.mpr fun h ↦ (h hT.le).elim] at hreal
    linarith [Real.exp_pos (-(θ * T))]
  obtain ⟨u₀, hu₀T, hm_Htilde⟩ : ∃ u₀ > T,
      AEStronglyMeasurable (fun q : ℝ × (ℕ → ℝ) ↦ H q.1 (x, Function.update q.2 j u₀))
        (ν.prod ρ) := by
    by_contra! hnone
    apply hIoi_pos
    refine measure_mono_null (fun u (hu : u ∈ Set.Ioi T) ↦ ?_) (ae_iff.mp hae_u)
    exact hnone u hu
  let Htilde : ℝ × (ℕ → ℝ) → ℝ := fun q ↦ H q.1 (x, Function.update q.2 j u₀)
  let K : ℝ × (ℕ → ℝ) → ℝ := hm_Htilde.mk Htilde
  have hK_sm : StronglyMeasurable K := hm_Htilde.stronglyMeasurable_mk
  have hH_eq_Htilde : ∀ {s : ℝ} {τ : ℕ → ℝ}, s ∈ Set.Ioc 0 T → s ≤ τ j →
      H s (x, τ) = Htilde (s, τ) := fun {s τ} hs hle ↦
    hH hs.1 fun r hr ↦ past_eq_of_update_gt hle (hs.2.trans hu₀T.le) hr
  have hae_exp_K : (fun p : ℝ × (ℕ → ℝ) ↦ if p.1 ∈ Set.Ioc 0 T then Htilde p else 0)
      =ᵐ[(expMeasure θ).prod ρ]
      fun p : ℝ × (ℕ → ℝ) ↦ if p.1 ∈ Set.Ioc 0 T then K p else 0 := by
    obtain ⟨M, hM_sub, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hm_Htilde.ae_eq_mk
    let M' : Set (ℝ × (ℕ → ℝ)) := M ∩ (Set.Ioc 0 T ×ˢ Set.univ)
    have hM'_meas : MeasurableSet M' :=
      hM_meas.inter (measurableSet_Ioc.prod MeasurableSet.univ)
    have hM'_ν : (ν.prod ρ) M' = 0 := measure_mono_null Set.inter_subset_left hM_null
    rw [Measure.prod_apply hM'_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hM'_meas)] at hM'_ν
    have hae_vol : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 T → ρ (Prod.mk s ⁻¹' M') = 0 :=
      (ae_restrict_iff' measurableSet_Ioc).mp hM'_ν
    have hae_exp : ∀ᵐ u ∂(expMeasure θ), ρ (Prod.mk u ⁻¹' M') = 0 := by
      have hac : expMeasure θ ≪ volume := by
        rw [TauCeti.Probability.expMeasure_eq_withDensity]
        exact withDensity_absolutelyContinuous volume _
      filter_upwards [hac.ae_le hae_vol] with u hu
      by_cases huI : u ∈ Set.Ioc 0 T
      · exact hu huI
      · have hemp : Prod.mk u ⁻¹' M' = ∅ := by
          ext τ; simp [M', huI]
        simp [hemp]
    have hM'_exp : ((expMeasure θ).prod ρ) M' = 0 := by
      rw [Measure.prod_apply hM'_meas]
      exact lintegral_eq_zero_iff (measurable_measure_prodMk_left hM'_meas) |>.mpr hae_exp
    refine eventuallyEq_iff_exists_mem.mpr ⟨M'ᶜ, mem_ae_iff.mpr (by simpa using hM'_exp), ?_⟩
    intro p hp
    by_cases hpI : p.1 ∈ Set.Ioc 0 T
    · simp only [hpI, ↓reduceIte]
      by_contra hne
      exact hp ⟨hM_sub hne, hpI, trivial⟩
    · simp [hpI]
  let gA_K : ℝ × (ℕ → ℝ) → ℝ := fun p ↦ if p.1 ∈ Set.Ioc 0 T then K p else 0
  have hgA_K_sm : StronglyMeasurable gA_K := by
    have heq : gA_K = (Set.Ioc 0 T ×ˢ Set.univ).indicator K := by
      ext p
      by_cases hp : p.1 ∈ Set.Ioc 0 T
      · simp only [gA_K, hp, ↓reduceIte]
        rw [Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ p.2))]
      · simp only [gA_K, hp, ↓reduceIte]
        rw [Set.indicator_of_notMem (show p ∉ Set.Ioc 0 T ×ˢ Set.univ from fun h ↦ hp h.1)]
    rw [heq]
    exact hK_sm.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hpull_A : ∀ (Φ : ℝ → PureDeathSample → ℝ),
      (∀ {s : ℝ} {τ : ℕ → ℝ}, s ∈ Set.Ioc 0 T → s ≤ τ j →
        Φ s (x, τ) = Φ s (x, Function.update τ j u₀)) →
      ∀ p : ℝ × (ℕ → ℝ),
        (if (Function.update p.2 j p.1) j ∈ Set.Ioc 0 T then
          Φ ((Function.update p.2 j p.1) j) (x, Function.update p.2 j p.1) else 0) =
        if p.1 ∈ Set.Ioc 0 T then Φ p.1 (x, Function.update p.2 j u₀) else 0 := by
    intro Φ hΦ p
    simp only [Function.update_self]
    by_cases hp : p.1 ∈ Set.Ioc 0 T
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
        hΦ hp (by simp), Function.update_idem]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
  let f_ρ : (ℕ → ℝ) → ℝ := fun τ ↦ if τ j ∈ Set.Ioc 0 T then H (τ j) (x, τ) else 0
  have hmp_split : MeasurePreserving (splitEquiv j)
      (ρ.prod (expMeasure θ)) ((expMeasure θ).prod ρ) :=
    measurePreserving_splitEquiv hθ j
  have hmp_unsplit : MeasurePreserving (splitEquiv j).symm
      ((expMeasure θ).prod ρ) (ρ.prod (expMeasure θ)) :=
    hmp_split.symm (splitEquiv j)
  have hcomp_unsplit : ((fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1) ∘ (splitEquiv j).symm) =
      fun p : ℝ × (ℕ → ℝ) ↦ if p.1 ∈ Set.Ioc 0 T then Htilde p else 0 := by
    ext p
    exact hpull_A H (fun hs hle ↦ hH_eq_Htilde hs hle) p
  have hA_meas_upd : AEStronglyMeasurable
      (fun p : ℝ × (ℕ → ℝ) ↦ if p.1 ∈ Set.Ioc 0 T then Htilde p else 0)
      ((expMeasure θ).prod ρ) :=
    hgA_K_sm.aestronglyMeasurable.congr hae_exp_K.symm
  have hf_ρ_meas : AEStronglyMeasurable f_ρ ρ := by
    have hm_prod : AEStronglyMeasurable (fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1)
        (ρ.prod (expMeasure θ)) := by
      have hm1 := hA_meas_upd.comp_measurePreserving hmp_split
      rwa [← hcomp_unsplit, Function.comp_assoc, MeasurableEquiv.symm_comp_self,
        Function.comp_id] at hm1
    exact hm_prod.prodMk_right.exists.choose_spec
  have hIntA : Integrable
      (fun ω : PureDeathSample ↦ if ω.2 j ∈ Set.Ioc 0 T then |H (ω.2 j) ω| else 0)
      (pureDegradationMeasure θ x) := by
    have hm_abs_ρ : AEStronglyMeasurable (fun τ : ℕ → ℝ ↦ |f_ρ τ|) ρ := by
      simpa [Real.norm_eq_abs] using hf_ρ_meas.norm
    have hm_snd : AEStronglyMeasurable (fun ω : PureDeathSample ↦ |f_ρ ω.2|)
        (pureDegradationMeasure θ x) := by
      rw [pureDegradationMeasure_eq_prod]
      exact hm_abs_ρ.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := Measure.dirac x) (ν := ρ))
    have hae_abs : (fun ω : PureDeathSample ↦ |f_ρ ω.2|) =ᵐ[pureDegradationMeasure θ x]
        fun ω : PureDeathSample ↦ if ω.2 j ∈ Set.Ioc 0 T then |H (ω.2 j) ω| else 0 := by
      filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
      rw [isGoodDeathSample_iff] at hω
      dsimp only [f_ρ]
      have hωeq : (x, ω.2) = ω := Prod.ext hω.1.symm rfl
      rw [hωeq]
      split_ifs <;> simp
    exact ⟨hm_snd.congr hae_abs, hFinA⟩
  have hInt_abs_K : Integrable (fun p ↦ ‖gA_K p‖) ((expMeasure θ).prod ρ) := by
    have h1 : Integrable
        (fun τ : ℕ → ℝ ↦ if τ j ∈ Set.Ioc 0 T then |H (τ j) (x, τ)| else 0) ρ :=
      hmp_x.integrable_comp_of_integrable hIntA
    have h2 := hmp_upd.integrable_comp_of_integrable h1
    have hpt : ((fun τ : ℕ → ℝ ↦ if τ j ∈ Set.Ioc 0 T then |H (τ j) (x, τ)| else 0) ∘
          fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 j p.1) =
        fun p : ℝ × (ℕ → ℝ) ↦ if p.1 ∈ Set.Ioc 0 T then |Htilde p| else 0 := by
      ext p
      exact hpull_A (fun s ω ↦ |H s ω|)
        (fun hs hle ↦ congr_arg abs (hH hs.1 fun r hr ↦
          past_eq_of_update_gt hle (hs.2.trans hu₀T.le) hr)) p
    rw [hpt] at h2
    refine h2.congr ?_
    filter_upwards [hae_exp_K] with p hp
    dsimp only [gA_K] at hp ⊢
    rw [Real.norm_eq_abs]
    split_ifs at hp ⊢
    · exact congr_arg abs hp
    · simp
  have hInt_gA_K : Integrable gA_K ((expMeasure θ).prod ρ) :=
    (integrable_norm_iff hgA_K_sm.aestronglyMeasurable).mp hInt_abs_K
  have hInt_A_ρ : Integrable f_ρ ρ := by
    have hprod : Integrable (fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1) (ρ.prod (expMeasure θ)) := by
      have h1 : Integrable (((fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1) ∘ (splitEquiv j).symm))
          ((expMeasure θ).prod ρ) := by
        rw [hcomp_unsplit]
        exact hInt_gA_K.congr hae_exp_K.symm
      exact (hmp_unsplit.integrable_comp_emb (splitEquiv j).symm.measurableEmbedding).mp h1
    have hm_fst : AEStronglyMeasurable (fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1)
        (ρ.prod (expMeasure θ)) := hprod.aestronglyMeasurable
    have hout := ((integrable_prod_iff hm_fst).mp hprod).2
    have hout' : Integrable (fun τ : ℕ → ℝ ↦ ‖f_ρ τ‖) ρ := by
      refine hout.congr (Eventually.of_forall fun τ ↦ ?_)
      simp [integral_const, probReal_univ]
    exact (integrable_norm_iff hf_ρ_meas).mp hout'
  have hInt_A_P : Integrable
      (fun ω : PureDeathSample ↦ if ω.2 j ∈ Set.Ioc 0 T then H (ω.2 j) ω else 0)
      (pureDegradationMeasure θ x) := by
    have h1 : Integrable (f_ρ ∘ Prod.snd) (pureDegradationMeasure θ x) := by
      rw [pureDegradationMeasure_eq_prod]
      exact (measurePreserving_snd (μ := Measure.dirac x) (ν := ρ)).integrable_comp_of_integrable
        hInt_A_ρ
    refine h1.congr ?_
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
    have hωeq : (x, ω.2) = ω := Prod.ext hω1.symm rfl
    simp [f_ρ, hωeq]
  have hInt_K : Integrable K (ν.prod ρ) := by
    obtain ⟨hae_slice, hInt_outer⟩ :=
      (integrable_prod_iff' hgA_K_sm.aestronglyMeasurable).mp hInt_gA_K
    have hpos_c : 0 < θ * Real.exp (-(θ * T)) := mul_pos hθ (Real.exp_pos _)
    have hbound : ∀ s ∈ Set.Ioc 0 T, ∀ τ : ℕ → ℝ,
        ‖K (s, τ)‖ ≤ (θ * Real.exp (-(θ * T)))⁻¹ * (θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖) := by
      intro s hs τ
      have hexp_le : Real.exp (-(θ * T)) ≤ Real.exp (-(θ * s)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      have h1 : θ * Real.exp (-(θ * T)) * ‖K (s, τ)‖ ≤ θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hθ.le) (norm_nonneg _)
      calc
        ‖K (s, τ)‖ = (θ * Real.exp (-(θ * T)))⁻¹ * (θ * Real.exp (-(θ * T)) * ‖K (s, τ)‖) := by
          field_simp [hpos_c.ne']
        _ ≤ (θ * Real.exp (-(θ * T)))⁻¹ * (θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos_c.le)
    refine (integrable_prod_iff' hK_sm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hae_slice] with τ hτ
      have hτ_n := hτ.norm
      rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hθ] at hτ_n
      have hτ_Ioc : Integrable (fun s ↦ θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖) ν := by
        refine (hτ_n.mono_set Set.Ioc_subset_Ioi_self).congr_fun ?_ measurableSet_Ioc
        intro s hs
        dsimp only [gA_K]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
        simp [smul_eq_mul, mul_assoc]
      refine (hτ_Ioc.const_mul (θ * Real.exp (-(θ * T)))⁻¹).mono'
        (hK_sm.comp_measurable measurable_prodMk_right).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun s hs ↦ hbound s hs τ
    · refine (hInt_outer.const_mul (θ * Real.exp (-(θ * T)))⁻¹).mono'
        hK_sm.norm.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards [hae_slice] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθ]
      have hrew : ∫ u in Set.Ioi 0, (θ * Real.exp (-(θ * u))) • ‖gA_K (u, τ)‖ =
          ∫ s, θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖ ∂ν := by
        have hind : (fun u ↦ (θ * Real.exp (-(θ * u))) • ‖gA_K (u, τ)‖) =
            (Set.Ioc 0 T).indicator (fun s ↦ θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖) := by
          ext u
          by_cases hu : u ∈ Set.Ioc 0 T
          · simp only [gA_K, hu, ↓reduceIte, smul_eq_mul, mul_assoc]
            rw [Set.indicator_of_mem hu]
          · simp only [gA_K, hu, ↓reduceIte, norm_zero, smul_zero]
            rw [Set.indicator_of_notMem hu]
        rw [hind, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]
      rw [hrew, ← integral_const_mul]
      have hτ_n := hτ.norm
      rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hθ] at hτ_n
      have hτ_Ioc : Integrable (fun s ↦ θ * Real.exp (-(θ * s)) * ‖K (s, τ)‖) ν := by
        refine (hτ_n.mono_set Set.Ioc_subset_Ioi_self).congr_fun ?_ measurableSet_Ioc
        intro s hs
        dsimp only [gA_K]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
        simp [smul_eq_mul, mul_assoc]
      have hK_τ : Integrable (fun s ↦ ‖K (s, τ)‖) ν := by
        refine (hτ_Ioc.const_mul (θ * Real.exp (-(θ * T)))⁻¹).mono'
          (hK_sm.norm.comp_measurable measurable_prodMk_right).aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hbound s hs τ
      refine integral_mono_ae hK_τ (hτ_Ioc.const_mul _) ?_
      change ∀ᵐ s ∂ν, _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun s hs ↦ hbound s hs τ
  have hlhs_eq : (∫ ω, (if ω.2 j ∈ Set.Ioc 0 T then H (ω.2 j) ω else 0)
        ∂(pureDegradationMeasure θ x)) =
      ∫ τ, (∫ s, θ * Real.exp (-(θ * s)) * K (s, τ) ∂ν) ∂ρ := by
    rw [← hmp_x.integral_comp hemb_x]
    change ∫ τ, f_ρ τ ∂ρ = _
    have hprod_eq : (∫ τ, f_ρ τ ∂ρ) =
        ∫ q : (ℕ → ℝ) × ℝ, f_ρ q.1 ∂(ρ.prod (expMeasure θ)) := by
      have hInt_fst : Integrable (fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1) (ρ.prod (expMeasure θ)) :=
        (measurePreserving_fst (μ := ρ) (ν := expMeasure θ)).integrable_comp_of_integrable
          hInt_A_ρ
      rw [integral_prod (fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1) hInt_fst]
      simp [probReal_univ]
    rw [hprod_eq, ← hmp_unsplit.integral_comp' (fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1)]
    change ∫ p, ((fun q : (ℕ → ℝ) × ℝ ↦ f_ρ q.1) ∘ (splitEquiv j).symm) p
      ∂((expMeasure θ).prod ρ) = _
    rw [hcomp_unsplit, integral_congr_ae hae_exp_K, integral_prod_symm _ hInt_gA_K]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθ]
    have hind : (fun u ↦ (θ * Real.exp (-(θ * u))) • gA_K (u, τ)) =
        (Set.Ioc 0 T).indicator (fun s ↦ θ * Real.exp (-(θ * s)) * K (s, τ)) := by
      ext u
      by_cases hu : u ∈ Set.Ioc 0 T
      · simp only [gA_K, hu, ↓reduceIte, smul_eq_mul, mul_assoc]
        rw [Set.indicator_of_mem hu]
      · simp only [gA_K, hu, ↓reduceIte, smul_zero]
        rw [Set.indicator_of_notMem hu]
    rw [hind, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]
  let G : ℝ × (ℕ → ℝ) → ℝ := fun q ↦ θ * (if q.1 < q.2 j then (1 : ℝ) else 0) * K q
  have hG_sm : StronglyMeasurable G := by
    have hm_ind : Measurable fun q : ℝ × (ℕ → ℝ) ↦ if q.1 < q.2 j then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
        measurable_const measurable_const
    exact (stronglyMeasurable_const.mul hm_ind.stronglyMeasurable).mul hK_sm
  have hInt_G : Integrable G (ν.prod ρ) := by
    refine (hInt_K.norm.const_mul θ).mono' hG_sm.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos hθ, mul_nonneg hθ.le (abs_nonneg _)]
  have hae_K_slice : ∀ᵐ τ ∂ρ, (fun s ↦ Htilde (s, τ)) =ᵐ[ν] (fun s ↦ K (s, τ)) := by
    have hswap : ∀ᵐ z : (ℕ → ℝ) × ℝ ∂(ρ.prod ν), Htilde z.swap = K z.swap :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hm_Htilde.ae_eq_mk
    exact Measure.ae_ae_of_ae_prod hswap
  have hG_slice := ((integrable_prod_iff' hG_sm.aestronglyMeasurable).mp hInt_G).1
  have hConj2 : ∀ᵐ τ ∂ρ,
      IntegrableOn (fun s ↦ θ * (if s < τ j then (1 : ℝ) else 0) * H s (x, τ))
        (Set.Ioc 0 T) volume := by
    filter_upwards [hae_K_slice, hG_slice] with τ hτ_eq hτ_int
    change Integrable _ ν
    refine hτ_int.congr ?_
    have hIoc_ae : ∀ᵐ s ∂ν, s ∈ Set.Ioc 0 T :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs ↦ hs)
    filter_upwards [hτ_eq, hIoc_ae] with s hs_eq hsI
    dsimp only [G]
    by_cases hlt : s < τ j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
        hH_eq_Htilde hsI hlt.le, hs_eq]
    · simp [hlt]
  have hae_B_eq : (fun τ : ℕ → ℝ ↦
        ∫ s in Set.Ioc 0 T, θ * (if s < τ j then (1 : ℝ) else 0) * H s (x, τ)) =ᵐ[ρ]
      fun τ : ℕ → ℝ ↦ ∫ s, G (s, τ) ∂ν := by
    filter_upwards [hae_K_slice] with τ hτ_eq
    change (∫ s, _ ∂ν) = ∫ s, G (s, τ) ∂ν
    refine integral_congr_ae ?_
    have hIoc_ae : ∀ᵐ s ∂ν, s ∈ Set.Ioc 0 T :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs ↦ hs)
    filter_upwards [hτ_eq, hIoc_ae] with s hs_eq hsI
    dsimp only [G]
    by_cases hlt : s < τ j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
        hH_eq_Htilde hsI hlt.le, hs_eq]
    · simp [hlt]
  have hInt_B_K : Integrable (fun τ : ℕ → ℝ ↦ ∫ s, G (s, τ) ∂ν) ρ := by
    have hout := ((integrable_prod_iff' hG_sm.aestronglyMeasurable).mp hInt_G).2
    exact hout.mono' hG_sm.integral_prod_left.aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ norm_integral_le_integral_norm _)
  have hInt_B_ρ : Integrable
      (fun τ : ℕ → ℝ ↦ ∫ s in Set.Ioc 0 T, θ * (if s < τ j then (1 : ℝ) else 0) * H s (x, τ))
      ρ :=
    hInt_B_K.congr hae_B_eq.symm
  have hInt_B_P : Integrable
      (fun ω : PureDeathSample ↦
        ∫ s in Set.Ioc 0 T, θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω)
      (pureDegradationMeasure θ x) :=
    (hmp_x.integrable_comp_emb hemb_x).mp hInt_B_ρ
  let μ₃ := (expMeasure θ).prod (ν.prod ρ)
  let F₃ : ℝ × (ℝ × (ℕ → ℝ)) → ℝ :=
    fun p ↦ θ * (if p.2.1 < p.1 then (1 : ℝ) else 0) * K p.2
  have hF₃_sm : StronglyMeasurable F₃ := by
    have hm_ind : Measurable fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦
        if p.2.1 < p.1 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
        measurable_const measurable_const
    exact (stronglyMeasurable_const.mul hm_ind.stronglyMeasurable).mul
      (hK_sm.comp_measurable measurable_snd)
  have hInt_F₃ : Integrable F₃ μ₃ := by
    have hdom : Integrable (fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦ θ * ‖K p.2‖) μ₃ :=
      (measurePreserving_snd (μ := expMeasure θ)
        (ν := ν.prod ρ)).integrable_comp_of_integrable (hInt_K.norm.const_mul θ)
    refine hdom.mono' hF₃_sm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F₃]
    rw [Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos hθ, mul_nonneg hθ.le (abs_nonneg _)]
  have hae_F₃_upd : F₃ =ᵐ[μ₃]
      (G ∘ fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦ (p.2.1, Function.update p.2.2 j p.1)) := by
    have hae1 := hmp_s_upd.quasiMeasurePreserving.ae_eq_comp hm_Htilde.ae_eq_mk
    have hae2 := (Measure.quasiMeasurePreserving_snd (μ := expMeasure θ)
      (ν := ν.prod ρ)).ae_eq_comp hm_Htilde.ae_eq_mk
    filter_upwards [hae1, hae2] with p hp1 hp2
    have hHt : Htilde (p.2.1, Function.update p.2.2 j p.1) = Htilde p.2 := by
      simp [Htilde, Function.update_idem]
    have hK_eq : K p.2 = K (p.2.1, Function.update p.2.2 j p.1) := by
      calc
        K p.2 = Htilde p.2 := hp2.symm
        _ = Htilde (p.2.1, Function.update p.2.2 j p.1) := hHt.symm
        _ = K (p.2.1, Function.update p.2.2 j p.1) := hp1
    simp [F₃, G, Function.update_self, hK_eq]
  have hrhs_eq : (∫ ω, (∫ s in Set.Ioc 0 T, θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω)
        ∂(pureDegradationMeasure θ x)) =
      ∫ τ, (∫ s, θ * Real.exp (-(θ * s)) * K (s, τ) ∂ν) ∂ρ := by
    rw [← hmp_x.integral_comp hemb_x]
    change (∫ τ, (∫ s in Set.Ioc 0 T, θ * (if s < τ j then (1 : ℝ) else 0) * H s (x, τ)) ∂ρ) = _
    rw [integral_congr_ae hae_B_eq, ← integral_prod_symm _ hInt_G, ← hmp_s_upd.map_eq,
      integral_map hmp_s_upd.measurable.aemeasurable
        (by rw [hmp_s_upd.map_eq]; exact hG_sm.aestronglyMeasurable)]
    change ∫ p, (G ∘ fun p : ℝ × (ℝ × (ℕ → ℝ)) ↦ (p.2.1, Function.update p.2.2 j p.1)) p ∂μ₃ = _
    rw [← integral_congr_ae hae_F₃_upd]
    change ∫ p, F₃ p ∂((expMeasure θ).prod (ν.prod ρ)) = _
    rw [integral_prod_symm _ hInt_F₃]
    have hinner_eq : (fun q : ℝ × (ℕ → ℝ) ↦ ∫ u, F₃ (u, q) ∂(expMeasure θ)) =ᵐ[ν.prod ρ]
        fun q : ℝ × (ℕ → ℝ) ↦ θ * Real.exp (-(θ * q.1)) * K q := by
      have hIoc_prod : ∀ᵐ q : ℝ × (ℕ → ℝ) ∂(ν.prod ρ), q.1 ∈ Set.Ioc 0 T :=
        (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ρ)).ae
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs ↦ hs))
      filter_upwards [hIoc_prod] with q hq
      have hind : (fun u : ℝ ↦ F₃ (u, q)) =
          fun u : ℝ ↦ (θ * K q) * (Set.Ioi q.1).indicator (fun _ ↦ (1 : ℝ)) u := by
        ext u
        by_cases hu : q.1 < u
        · simp only [F₃, hu, ↓reduceIte, mul_one]; rw [Set.indicator_of_mem hu]; ring
        · simp only [F₃, hu, ↓reduceIte, mul_zero, zero_mul]; rw [Set.indicator_of_notMem hu]; ring
      rw [hind, integral_const_mul, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
        mul_one, TauCeti.Probability.measureReal_Ioi_expMeasure hθ q.1,
        ite_eq_left_iff.mpr fun h ↦ (h hq.1.le).elim]
      ring
    have hInt_expK : Integrable
        (fun q : ℝ × (ℕ → ℝ) ↦ θ * Real.exp (-(θ * q.1)) * K q) (ν.prod ρ) := by
      have hsm : StronglyMeasurable
          (fun q : ℝ × (ℕ → ℝ) ↦ θ * Real.exp (-(θ * q.1)) * K q) :=
        (stronglyMeasurable_const.mul
          (((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable
            ).stronglyMeasurable)).mul hK_sm
      refine (hInt_K.norm.const_mul θ).mono' hsm.aestronglyMeasurable ?_
      have hIoc_prod : ∀ᵐ q : ℝ × (ℕ → ℝ) ∂(ν.prod ρ), q.1 ∈ Set.Ioc 0 T :=
        (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ρ)).ae
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs ↦ hs))
      filter_upwards [hIoc_prod] with q hq
      have hexp_le : Real.exp (-(θ * q.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hq.1])
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hθ.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        θ * Real.exp (-(θ * q.1)) * ‖K q‖ ≤ θ * 1 * ‖K q‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hθ.le) (norm_nonneg _)
        _ = θ * ‖K q‖ := by ring
    rw [integral_congr_ae hinner_eq, integral_prod_symm _ hInt_expK]
  exact ⟨hInt_A_P, hConj2, hInt_B_P, hlhs_eq.trans hrhs_eq.symm⟩

/-- Verification that the infinite-product exponential lifetime realization of the pure
degradation network `S → ∅` satisfies `IsReactionProcess`. -/
theorem isReactionProcess_pureDegradation {θ : ℝ} (hθ : 0 < θ) :
    IsReactionProcess (pureDegradationNetwork θ hθ.le)
      (pureDegradationMeasure θ) pureDegradationState pureDegradationCount where
  isProbabilityMeasure x := isProbabilityMeasure_pureDegradationMeasure hθ x
  measurable_state := measurable_uncurry_pureDegradationState
  measurable_count := measurable_uncurry_pureDegradationCount
  ae_trajectory x := (ae_isGoodDeathSample hθ x).mono fun _ hω ↦ isReactionTrajectory_of_good hθ hω
  memLp_count x k T _ := by
    have : IsProbabilityMeasure (pureDegradationMeasure θ x) :=
      isProbabilityMeasure_pureDegradationMeasure hθ x
    have hm : Measurable (fun ω : PureDeathSample ↦ (pureDegradationCount k T ω : ℝ)) :=
      Measurable.of_discrete.comp
        ((measurable_uncurry_pureDegradationCount k).comp (measurable_const.prodMk measurable_id))
    refine MemLp.of_bound hm.aestronglyMeasurable (x 0 : ℝ) ?_
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    have hle : pureDegradationCount k T ω ≤ x 0 := by
      rw [count_eq_card_le_of_good hω k T]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle
  memLp_integratedPropensity x k T hT := by
    have : IsProbabilityMeasure (pureDegradationMeasure θ x) :=
      isProbabilityMeasure_pureDegradationMeasure hθ x
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    have hm_int : StronglyMeasurable
        (fun ω : PureDeathSample ↦
          ∫ s in (0 : ℝ)..T, (pureDegradationNetwork θ hθ.le).propensity k
            (pureDegradationState s ω)) := by
      have heq : (fun ω : PureDeathSample ↦
            ∫ s in (0 : ℝ)..T, (pureDegradationNetwork θ hθ.le).propensity k
              (pureDegradationState s ω)) =
          fun ω : PureDeathSample ↦ ∫ s, θ * (pureDegradationState s ω 0 : ℝ) ∂ν := by
        ext ω; rw [intervalIntegral.integral_of_le hT]; simp [ν]
      rw [heq]
      have hm_joint : Measurable
          (Function.uncurry fun (s : ℝ) (ω : PureDeathSample) ↦
            θ * (pureDegradationState s ω 0 : ℝ)) :=
        measurable_const.mul (Measurable.of_discrete.comp
          ((measurable_pi_apply 0).comp measurable_uncurry_pureDegradationState))
      exact hm_joint.stronglyMeasurable.integral_prod_left
    refine MemLp.of_bound hm_int.aestronglyMeasurable (θ * (x 0 : ℝ) * |T - 0|) ?_
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    rw [pureDegradationNetwork_propensity]
    have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
    have hle : pureDegradationState s ω 0 ≤ x 0 := by
      rw [pureDegradationState_apply, hω1]
      exact Nat.sub_le _ _
    have hnn : 0 ≤ θ * (pureDegradationState s ω 0 : ℝ) :=
      mul_nonneg hθ.le (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hθ.le
  hasDerivWithinAt_expectedOutput f _ x t ht :=
    hasDerivWithinAt_expectedOutput_pureDegradation hθ f x ht
  integral_compensated_eq_zero x k T hT H hH hm hIntCount _ := by
    have : IsProbabilityMeasure (expSeqMeasure θ) := isProbabilityMeasure_expSeqMeasure hθ
    rcases hT.eq_or_lt with rfl | hTpos
    · have hzero : ∀ ω : PureDeathSample,
          compensatedIntegral (pureDegradationCount k · ω)
            (fun s ↦ (pureDegradationNetwork θ hθ.le).propensity k (pureDegradationState s ω))
            (H · ω) 0 0 = 0 := fun ω ↦ by simp [compensatedIntegral_apply, countingIntegral_apply]
      simp_rw [hzero]
      simp
    · classical
      have hFin_j : ∀ j ∈ Finset.range (x 0),
          HasFiniteIntegral
            (fun ω : PureDeathSample ↦ if ω.2 j ∈ Set.Ioc 0 T then |H (ω.2 j) ω| else 0)
            (pureDegradationMeasure θ x) := by
        intro j hj
        refine hIntCount.hasFiniteIntegral.mono' ?_
        filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
        rw [countingIntegral_eq_sum_of_good hω k (fun s ↦ |H s ω|) T]
        have hnn : 0 ≤ (if ω.2 j ∈ Set.Ioc 0 T then |H (ω.2 j) ω| else 0) := by
          split_ifs <;> positivity
        rw [Real.norm_of_nonneg hnn]
        refine Finset.single_le_sum
          (f := fun i ↦ if ω.2 i ∈ Set.Ioc 0 T then |H (ω.2 i) ω| else 0)
          (fun i _ ↦ ?_) hj
        split_ifs <;> positivity
      have hcoord := fun j (hj : j ∈ Finset.range (x 0)) ↦
        integral_coord_compensated_eq hθ x hTpos j hH hm (hFin_j j hj)
      have hae_A : (fun ω : PureDeathSample ↦
            countingIntegral (pureDegradationCount k · ω) (H · ω) 0 T) =ᵐ[
              pureDegradationMeasure θ x]
          fun ω : PureDeathSample ↦
            ∑ j ∈ Finset.range (x 0), if ω.2 j ∈ Set.Ioc 0 T then H (ω.2 j) ω else 0 := by
        filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
        exact countingIntegral_eq_sum_of_good hω k (H · ω) T
      have hInt_sumA : Integrable
          (fun ω : PureDeathSample ↦
            ∑ j ∈ Finset.range (x 0), if ω.2 j ∈ Set.Ioc 0 T then H (ω.2 j) ω else 0)
          (pureDegradationMeasure θ x) :=
        MeasureTheory.integrable_finsetSum (Finset.range (x 0)) fun j hj ↦ (hcoord j hj).1
      have hInt_A : Integrable
          (fun ω : PureDeathSample ↦
            countingIntegral (pureDegradationCount k · ω) (H · ω) 0 T)
          (pureDegradationMeasure θ x) :=
        hInt_sumA.congr hae_A.symm
      have hae_int_seq : ∀ᵐ τ ∂(expSeqMeasure θ), ∀ j ∈ Finset.range (x 0),
          IntegrableOn (fun s ↦ θ * (if s < τ j then (1 : ℝ) else 0) * H s (x, τ))
            (Set.Ioc 0 T) volume :=
        (eventually_all_finset (Finset.range (x 0))).mpr fun j hj ↦ (hcoord j hj).2.1
      have hae_int_P : ∀ᵐ ω ∂(pureDegradationMeasure θ x), ∀ j ∈ Finset.range (x 0),
          IntegrableOn (fun s ↦ θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s (x, ω.2))
            (Set.Ioc 0 T) volume := by
        rw [pureDegradationMeasure_eq_prod]
        exact (Measure.quasiMeasurePreserving_snd (μ := Measure.dirac x)
          (ν := expSeqMeasure θ)).ae hae_int_seq
      have hae_B : (fun ω : PureDeathSample ↦
            ∫ s in (0 : ℝ)..T,
              (pureDegradationNetwork θ hθ.le).propensity k (pureDegradationState s ω) * H s ω)
          =ᵐ[pureDegradationMeasure θ x]
          fun ω : PureDeathSample ↦
            ∑ j ∈ Finset.range (x 0),
              ∫ s in Set.Ioc 0 T, θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω := by
        filter_upwards [ae_isGoodDeathSample hθ x, hae_int_P] with ω hω hω_int
        have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
        have hpt : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
            (pureDegradationNetwork θ hθ.le).propensity k (pureDegradationState s ω) * H s ω =
              ∑ j ∈ Finset.range (x 0), θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun s hs ↦ ?_
          rw [pureDegradationNetwork_propensity, state_eq_card_gt_of_good hω hs.1.le,
            Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [intervalIntegral.integral_of_le hTpos.le, integral_congr_ae hpt,
          MeasureTheory.integral_finsetSum (Finset.range (x 0)) fun j hj ↦ ?_]
        have hω_eq : (x, ω.2) = ω := Prod.ext hω1.symm rfl
        simpa [hω_eq] using (hω_int j hj).integrable
      have hInt_sumB : Integrable
          (fun ω : PureDeathSample ↦
            ∑ j ∈ Finset.range (x 0),
              ∫ s in Set.Ioc 0 T, θ * (if s < ω.2 j then (1 : ℝ) else 0) * H s ω)
          (pureDegradationMeasure θ x) :=
        MeasureTheory.integrable_finsetSum (Finset.range (x 0)) fun j hj ↦ (hcoord j hj).2.2.1
      have hInt_B : Integrable
          (fun ω : PureDeathSample ↦
            ∫ s in (0 : ℝ)..T,
              (pureDegradationNetwork θ hθ.le).propensity k (pureDegradationState s ω) * H s ω)
          (pureDegradationMeasure θ x) :=
        hInt_sumB.congr hae_B.symm
      have hcomp_eq : (fun ω : PureDeathSample ↦
            compensatedIntegral (pureDegradationCount k · ω)
              (fun s ↦ (pureDegradationNetwork θ hθ.le).propensity k (pureDegradationState s ω))
              (H · ω) 0 T) =
          fun ω : PureDeathSample ↦
            countingIntegral (pureDegradationCount k · ω) (H · ω) 0 T -
              ∫ s in (0 : ℝ)..T,
                (pureDegradationNetwork θ hθ.le).propensity k (pureDegradationState s ω) * H s ω :=
        funext fun _ ↦ compensatedIntegral_apply _ _ _ _ _
      rw [hcomp_eq, integral_sub hInt_A hInt_B, integral_congr_ae hae_A, integral_congr_ae hae_B,
        MeasureTheory.integral_finsetSum (Finset.range (x 0)) (fun j hj ↦ (hcoord j hj).1),
        MeasureTheory.integral_finsetSum (Finset.range (x 0)) (fun j hj ↦ (hcoord j hj).2.2.1)]
      exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j hj ↦ (hcoord j hj).2.2.2)

/-- Closed-form output variance `𝒲(x, f, t) = x_0 e^{-θ t} (1 - e^{-θ t})` for `f(y) = y_0` in
the pure degradation network. -/
theorem pureDegradation_variance {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    varianceOutput (pureDegradationMeasure θ) pureDegradationState x
      (fun y ↦ (y 0 : ℝ)) t =
      (x 0 : ℝ) * Real.exp (-(θ * t)) * (1 - Real.exp (-(θ * t))) := by
  have hproc := isReactionProcess_pureDegradation hθ
  have : IsProbabilityMeasure (pureDegradationMeasure θ x) := hproc.isProbabilityMeasure x
  have hm : Measurable (fun ω : PureDeathSample ↦ (pureDegradationState t ω 0 : ℝ)) :=
    Measurable.of_discrete.comp ((measurable_pi_apply 0).comp (hproc.measurable_state_at t))
  have hmem : MemLp (fun ω : PureDeathSample ↦ (pureDegradationState t ω 0 : ℝ)) 2
      (pureDegradationMeasure θ x) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (x 0 : ℝ) ?_
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    have hω1 : ω.1 = x := ((isGoodDeathSample_iff x ω).mp hω).1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), pureDegradationState_apply, hω1]
    exact_mod_cast Nat.sub_le (x 0) _
  rw [varianceOutput_apply, ProbabilityTheory.variance_eq_sub hmem,
    ← expectedOutput_apply (pureDegradationMeasure θ) pureDegradationState x
      (fun y ↦ (y 0 : ℝ)) t,
    pureDegradation_first_moment hθ x ht]
  have hm2 : (pureDegradationMeasure θ x)[(fun ω : PureDeathSample ↦
        (pureDegradationState t ω 0 : ℝ)) ^ 2] =
      expectedOutput (pureDegradationMeasure θ) pureDegradationState x
        (fun y ↦ (y 0 : ℝ) ^ 2) t := by
    rw [expectedOutput_apply]
    rfl
  rw [hm2, pureDegradation_second_moment hθ x ht]
  have hexp2 : Real.exp (-(2 * θ * t)) = Real.exp (-(θ * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2]; ring

end PureDegradationProcess

end Papers.arxiv_2512_06294
