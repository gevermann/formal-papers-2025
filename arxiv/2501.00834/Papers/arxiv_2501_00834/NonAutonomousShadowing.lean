module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.ParallelGluing

/-!
# Non-Autonomous Parallel Dyadic Gluing and Shadowing

Formalization of Theorem `t:main-na` from Section 5 of Michael Blank, *Inheritance of shadowing
for dynamical semigroups* (`arXiv:2501.00834v1`), proving that strong single-perturbation
approximation with a summable decay rate `φ` implies both `(U, U)`-shadowing and
`(A, A)`-shadowing for surjective non-autonomous dynamical systems on complete metric spaces
whenever either each step map `F k` has closed graph in `X × X` (requiring no Lipschitz or
continuity assumption) or `φ` has finite support (requiring no closed-graph or continuity
assumption at all).

## Main declarations

- **Non-autonomous `(U, U)` and `(A, A)` shadowing (Theorem `t:main-na`)**:
  `HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_and_average`,
  `HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform`,
  `HasNAStrongSinglePerturbation.hasNAShadowingProp_average`,
  `HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_or_average`,
  `HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_and_average_of_continuous`, and
  `HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_and_average_of_finiteSupport`.

## Source correspondence

- Section 5: non-autonomous single-perturbation approximation and Theorem `\ref{t:main-na}`.
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

section NonAutonomousGluing

variable {X : Type*} [MetricSpace X]

private lemma na_int_ediv_eq_iff {t d m : ℤ} (hd : 0 < d) :
    t / d = m ↔ m * d ≤ t ∧ t < (m + 1) * d := by
  have h1 := Int.mul_ediv_add_emod t d
  have h2 := Int.emod_nonneg t hd.ne'
  have h3 := Int.emod_lt_of_pos t hd
  have hcomm : (t / d) * d = d * (t / d) := mul_comm _ _
  constructor
  · rintro rfl; constructor <;> linarith
  · rintro ⟨hlo, hhi⟩; set q := t / d
    rcases lt_trichotomy q m with hlt | rfl | hgt
    · have := mul_le_mul_of_nonneg_right (by omega : q + 1 ≤ m) hd.le; linarith
    · rfl
    · have := mul_le_mul_of_nonneg_right (by omega : m + 1 ≤ q) hd.le; linarith

private noncomputable def extendNABlock (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) (u : ℤ → X) (a b : ℤ) : ℤ → X :=
  let rec fwd : ℕ → X
    | 0 => u b
    | k + 1 => F (b + k) (fwd k)
  let rec bwd : ℕ → X
    | 0 => u a
    | k + 1 => Classical.choose (hFsurj (a - (k + 1)) (bwd k))
  fun t ↦ if t < a then bwd (a - t).toNat else if b < t then fwd (t - b).toNat else u t

omit [MetricSpace X] in
private lemma extendNABlock_eq_of_mem (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) (u : ℤ → X) {a b t : ℤ}
    (ha : a ≤ t) (hb : t ≤ b) : extendNABlock F hFsurj u a b t = u t := by
  simp [extendNABlock, not_lt.mpr ha, not_lt.mpr hb]

omit [MetricSpace X] in
private lemma extendNABlock_step_left (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) (u : ℤ → X) {a b t : ℤ}
    (hab : a ≤ b) (ht : t < a) :
    extendNABlock F hFsurj u a b (t + 1) = F t (extendNABlock F hFsurj u a b t) := by
  have hk : (a - t).toNat = (a - (t + 1)).toNat + 1 := by omega
  have hidx : a - (((a - (t + 1)).toNat : ℤ) + 1) = t := by omega
  simp only [extendNABlock, ht, ↓reduceIte, hk, extendNABlock.bwd]
  have hchoose := Classical.choose_spec
    (hFsurj (a - (((a - (t + 1)).toNat : ℤ) + 1))
      (extendNABlock.bwd F hFsurj u a (a - (t + 1)).toNat))
  have hstep : extendNABlock.bwd F hFsurj u a (a - (t + 1)).toNat =
      F t (Classical.choose (hFsurj (a - (((a - (t + 1)).toNat : ℤ) + 1))
        (extendNABlock.bwd F hFsurj u a (a - (t + 1)).toNat))) :=
    hchoose.symm.trans (congrFun (congrArg F hidx) _)
  by_cases ht1 : t + 1 < a
  · simp only [ht1, ↓reduceIte]; exact hstep
  · have hb0 : extendNABlock.bwd F hFsurj u a (a - (t + 1)).toNat = u a := by
      rw [show a - (t + 1) = 0 by omega]; simp [extendNABlock.bwd]
    rw [ite_eq_right ht1, ite_eq_right (show ¬ b < t + 1 by omega),
      congrArg u (show t + 1 = a by omega)]
    exact hb0.symm.trans hstep

omit [MetricSpace X] in
private lemma extendNABlock_step_right (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) (u : ℤ → X) {a b t : ℤ}
    (hab : a ≤ b) (ht : b ≤ t) :
    extendNABlock F hFsurj u a b (t + 1) = F t (extendNABlock F hFsurj u a b t) := by
  have hk : (t + 1 - b).toNat = (t - b).toNat + 1 := by omega
  have hidx : b + ((t - b).toNat : ℤ) = t := by omega
  simp only [extendNABlock, show ¬ t < a by omega, show ¬ t + 1 < a by omega,
    show b < t + 1 by omega, ↓reduceIte, hk, extendNABlock.fwd, hidx]
  by_cases hbt : b < t
  · simp only [hbt, ↓reduceIte]
  · simp only [show t = b by omega, lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero,
      extendNABlock.fwd]

private def IsNABlockTrajectory (F : NonAutonomousSystem X) (n : ℕ) (u : ℤ → X) : Prop :=
  ∀ m t : ℤ, dyadicOffset n + m * ((2 : ℤ) ^ n) ≤ t →
    t + 1 < dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) → u (t + 1) = F t (u t)

private lemma naBlockGluing_perturbationSet (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (n : ℕ) (u : ℤ → X) (hu : IsNABlockTrajectory F n u) (m : ℤ)
    (hgap : naStepGap F (dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1)
      (u (dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1))
      (u (dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1 + 1)) ≠ 0) :
    naPerturbationSet F
      (extendNABlock F hFsurj u
        (dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n))
        (dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1)) =
      {(dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1 + 1) - 1} := by
  let k := stepIndex n m
  let a := dyadicOffset n + k * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (k + 2) * ((2 : ℤ) ^ n) - 1
  let s₀ := dyadicOffset n + (k + 1) * ((2 : ℤ) ^ n) - 1
  change naPerturbationSet F (extendNABlock F hFsurj u a b) = {(s₀ + 1) - 1}
  have h2n : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide)
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  rw [add_sub_cancel_right]; ext t
  simp only [mem_naPerturbationSet_iff, mem_singleton_iff]
  constructor
  · intro ht; by_contra hne
    have hstep : extendNABlock F hFsurj u a b (t + 1) =
        F t (extendNABlock F hFsurj u a b t) := by
      rcases lt_trichotomy t a with hta | rfl | hta
      · exact extendNABlock_step_left F hFsurj u hab hta
      · by_cases htb : a + 1 ≤ b
        · rw [extendNABlock_eq_of_mem F hFsurj u (by omega) htb,
            extendNABlock_eq_of_mem F hFsurj u le_rfl (by omega)]
          refine hu k a le_rfl ?_
          have hsplit : (k + 1) * ((2 : ℤ) ^ n) = k * ((2 : ℤ) ^ n) + (2 : ℤ) ^ n := by ring
          dsimp only [a, s₀] at hne ⊢; omega
        · rw [show a = b by omega]; exact extendNABlock_step_right F hFsurj u le_rfl le_rfl
      · by_cases htb : t + 1 ≤ b
        · rw [extendNABlock_eq_of_mem F hFsurj u (by omega) htb,
            extendNABlock_eq_of_mem F hFsurj u (by omega) (by omega)]
          by_cases hmid : t < s₀
          · exact hu k t (by dsimp only [a] at hta; omega) (by dsimp only [s₀] at hmid; omega)
          · refine hu (k + 1) t (by dsimp only [s₀] at hmid hne; omega) ?_
            have hsplit : (k + 1 + 1) * ((2 : ℤ) ^ n) = (k + 2) * ((2 : ℤ) ^ n) := by ring
            dsimp only [b] at htb; omega
        · exact extendNABlock_step_right F hFsurj u hab (by omega)
    rw [hstep, dist_self] at ht; exact lt_irrefl _ ht
  · rintro rfl
    have hs₀_a : a ≤ s₀ := by dsimp only [a, s₀]; nlinarith
    have hs₀1_b : s₀ + 1 ≤ b := by dsimp only [s₀, b]; nlinarith
    rw [extendNABlock_eq_of_mem F hFsurj u (by omega) hs₀1_b,
      extendNABlock_eq_of_mem F hFsurj u hs₀_a (by omega)]
    simp only [naStepGap_apply] at hgap
    exact lt_of_le_of_ne dist_nonneg (Ne.symm hgap)

private noncomputable def naBlockGluing (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) {φ : ℤ → ℝ}
    (hA : HasNAStrongSinglePerturbation F φ)
    (n : ℕ) (u : ℤ → X) (hu : IsNABlockTrajectory F n u) (m : ℤ) : ℤ → X :=
  let a := dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1
  let s₀ := dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1
  if hgap : naStepGap F s₀ (u s₀) (u (s₀ + 1)) = 0 then u
  else Classical.choose ((hasNAStrongSinglePerturbation_iff.mp hA).2 (s₀ + 1)
    (extendNABlock F hFsurj u a b)
    (naBlockGluing_perturbationSet F hFsurj n u hu m hgap))

private lemma naBlockGluing_spec (F : NonAutonomousSystem X)
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) {φ : ℤ → ℝ}
    (hA : HasNAStrongSinglePerturbation F φ)
    (n : ℕ) (u : ℤ → X) (hu : IsNABlockTrajectory F n u) (m : ℤ) :
    let w := naBlockGluing F hFsurj hA n u hu m
    let b := dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1
    let s₀ := dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1
    (∀ t : ℤ, dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) ≤ t →
      t + 1 < dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) →
      w (t + 1) = F t (w t)) ∧
    (∀ t : ℤ, dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) ≤ t →
      t < dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) →
      dist (w t) (u t) ≤ φ (t - (s₀ + 1)) * naStepGap F s₀ (u s₀) (u (s₀ + 1))) ∧
    dist (F b (w b)) (F b (u b)) ≤ φ ((2 : ℤ) ^ n) * naStepGap F s₀ (u s₀) (u (s₀ + 1)) := by
  unfold naBlockGluing; dsimp only
  let a := dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1
  let s₀ := dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1
  have ha_eq : dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) = a :=
    dyadicOffset_succ_add_mul n m
  have hb_eq : dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) - 1 = b := by
    have := dyadicOffset_succ_add_mul n (m + 1)
    dsimp only [b] at this ⊢; simp only [stepIndex_apply] at this ⊢
    split_ifs at this ⊢ <;> linarith
  split_ifs with hgap
  · refine ⟨fun t hlo hhi ↦ ?_, fun t _ _ ↦ by rw [dist_self, hgap, mul_zero],
        by rw [dist_self, hgap, mul_zero]⟩
    by_cases ht : t < s₀
    · exact hu (stepIndex n m) t (by linarith) (by dsimp only [s₀] at ht; omega)
    · by_cases hteq : t = s₀
      · subst hteq; exact (eq_of_dist_eq_zero (by simpa [s₀, naStepGap_apply] using hgap)).symm
      · refine hu (stepIndex n m + 1) t (by dsimp only [s₀] at ht hteq; omega) ?_
        have : (stepIndex n m + 1 + 1) * ((2 : ℤ) ^ n) =
            (stepIndex n m + 2) * ((2 : ℤ) ^ n) := by ring
        dsimp only [b] at hb_eq; omega
  · set hex := (hasNAStrongSinglePerturbation_iff.mp hA).2 (s₀ + 1)
      (extendNABlock F hFsurj u a b)
      (naBlockGluing_perturbationSet F hFsurj n u hu m hgap)
    rcases Classical.choose_spec hex with ⟨hw_traj, hw_appr⟩
    have h2n : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide)
    have hab : a ≤ b := by dsimp only [a, b]; nlinarith
    have hs₀_a : a ≤ s₀ := by dsimp only [a, s₀]; nlinarith
    have hs₀1_b : s₀ + 1 ≤ b := by dsimp only [s₀, b]; nlinarith
    refine ⟨fun t _ _ ↦ isNATrajectory_iff.mp hw_traj t, fun t hlo hhi ↦ ?_, ?_⟩
    · have h1 := naApproximatesStrongly_iff.mp hw_appr t
      rw [show s₀ + 1 - 1 = s₀ by ring,
        extendNABlock_eq_of_mem F hFsurj u (by linarith) (by omega),
        extendNABlock_eq_of_mem F hFsurj u hs₀_a (by omega),
        extendNABlock_eq_of_mem F hFsurj u (by omega) hs₀1_b] at h1
      simpa only [naStepGap_apply] using h1
    · have hb1 := naApproximatesStrongly_iff.mp hw_appr (b + 1)
      have hwb := isNATrajectory_iff.mp hw_traj b
      have hext_b1 : extendNABlock F hFsurj u a b (b + 1) = F b (u b) := by
        rw [extendNABlock_step_right F hFsurj u hab le_rfl,
          extendNABlock_eq_of_mem F hFsurj u hab le_rfl]
      rw [hwb, hext_b1, show s₀ + 1 - 1 = s₀ by ring,
        extendNABlock_eq_of_mem F hFsurj u hs₀_a (by omega),
        extendNABlock_eq_of_mem F hFsurj u (by omega) hs₀1_b,
        show b + 1 - (s₀ + 1) = (2 : ℤ) ^ n by dsimp only [b, s₀]; ring] at hb1
      simpa only [naStepGap_apply] using hb1

private theorem hasNAShadowingProp_uniform_and_average_core
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (hA : HasNAStrongSinglePerturbation F φ) (hφsum : Summable φ)
    (hlim : ∀ (z : ℕ → ℤ → X) (x : ℤ → X),
      (∀ n, IsNABlockTrajectory F n (z n)) →
      (∀ n t, φ (t - dyadicShift n t) = 0 → z (n + 1) t = z n t) →
      (∀ t : ℤ, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds (x t))) → IsNATrajectory F x) :
    HasNAShadowingProp F .uniform .uniform ∧ HasNAShadowingProp F .average .average := by
  have hφ0 : ∀ k, 0 ≤ φ k := (hasNAStrongSinglePerturbation_iff.mp hA).1
  let ψ : ℤ → ℝ := fun k ↦ symmRate φ k + symmRate φ (k + 1)
  have hψ0 : ∀ k, 0 ≤ ψ k := fun k ↦ add_nonneg (symmRate_nonneg hφ0 k) (symmRate_nonneg hφ0 _)
  have hψsum : Summable ψ := (summable_symmRate hφ0 hφsum).add
    ((summable_symmRate hφ0 hφsum).comp_injective (add_left_injective 1))
  have hφ_le_ψ : ∀ k, φ k ≤ ψ k := fun k ↦
    (le_symmRate φ k).trans (le_add_of_nonneg_right (symmRate_nonneg hφ0 (k + 1)))
  have hφ2n_le_ψ : ∀ n : ℕ, φ ((2 : ℤ) ^ n) ≤ ψ ((2 : ℤ) ^ n - 1) := fun n ↦ by
    dsimp only [ψ]; rw [sub_add_cancel]
    exact (le_symmRate φ _).trans (le_add_of_nonneg_left (symmRate_nonneg hφ0 _))
  set Ψ := ∑' k : ℤ, ψ k; set E := Real.exp Ψ
  have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0; have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hbuild : ∀ y : ℤ → X, ∃ (z : ℕ → ℤ → X) (γ : ℕ → ℤ → ℝ),
      z 0 = y ∧ (∀ n, IsNABlockTrajectory F n (z n)) ∧
      (∀ n m, γ n m = naStepGap F (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1)
        (z n (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1))
        (z n (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n)))) ∧
      (∀ n m, γ (n + 1) m ≤
        γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
          ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2)) ∧
      (∀ n t, dist (z (n + 1) t) (z n t) ≤
        ψ (t - dyadicShift n t) *
          γ n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))))) ∧
      (∀ n t, φ (t - dyadicShift n t) = 0 → z (n + 1) t = z n t) := by
    intro y
    let pair : ∀ n : ℕ, Σ' u : ℤ → X, IsNABlockTrajectory F n u :=
      Nat.rec (motive := fun n ↦ Σ' u : ℤ → X, IsNABlockTrajectory F n u)
        ⟨y, fun m t hlo hhi ↦ by simp only [pow_zero, mul_one] at hlo hhi; omega⟩
        fun n ih ↦
          ⟨fun t ↦ naBlockGluing F hFsurj hA n ih.1 ih.2
              ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))) t,
            fun m t hlo hhi ↦ by
              simp only [Nat.succ_eq_add_one] at hlo hhi ⊢
              have hd : (0 : ℤ) < (2 : ℤ) ^ (n + 1) := by positivity
              rw [(na_int_ediv_eq_iff (m := m) hd).mpr ⟨by linarith, by linarith⟩,
                (na_int_ediv_eq_iff (m := m) hd).mpr ⟨by linarith, by linarith⟩]
              exact (naBlockGluing_spec F hFsurj hA n ih.1 ih.2 m).1 t hlo hhi⟩
    let z : ℕ → ℤ → X := fun n ↦ (pair n).1
    let γ : ℕ → ℤ → ℝ := fun n m ↦
      naStepGap F (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1)
        (z n (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1))
        (z n (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n)))
    have hz_step_phi : ∀ n t, dist (z (n + 1) t) (z n t) ≤
        φ (t - dyadicShift n t) *
          γ n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)))) := by
      intro n t; let q := (t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))
      obtain ⟨hlo, hhi⟩ := (na_int_ediv_eq_iff
        (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n + 1))).mp (rfl : q = _)
      have hspec := (naBlockGluing_spec F hFsurj hA n (pair n).1 (pair n).2 q).2.1
        t (by linarith) (by linarith)
      rw [show t - (dyadicOffset n + (stepIndex n q + 1) * ((2 : ℤ) ^ n) - 1 + 1) =
        t - dyadicShift n t by rw [sub_add_cancel, dyadicShift_eq_of_div (rfl : q = _)],
        sub_add_cancel] at hspec; exact hspec
    refine ⟨z, γ, rfl, fun n ↦ (pair n).2, fun _ _ ↦ rfl, ?_,
      fun n t ↦ (hz_step_phi n t).trans
        (mul_le_mul_of_nonneg_right (hφ_le_ψ _) (naStepGap_nonneg _ _ _ _)),
      fun n t h0 ↦ dist_le_zero.mp ((hz_step_phi n t).trans_eq (by rw [h0, zero_mul]))⟩
    intro n m
    let t := dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) - 1
    have hd : (0 : ℤ) < (2 : ℤ) ^ (n + 1) := by positivity
    have hdiv1 : (t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m := by
      rw [na_int_ediv_eq_iff hd]; dsimp only [t]; constructor <;> nlinarith
    have hdiv2 : (t + 1 - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m + 1 := by
      rw [na_int_ediv_eq_iff hd]; dsimp only [t]; constructor <;> nlinarith
    have hoff2 : (t + 1) - dyadicShift n (t + 1) = -((2 : ℤ) ^ n) := by
      rw [dyadicShift_eq_of_div hdiv2]; dsimp only [t]
      have hsucc := dyadicOffset_succ_add_mul n (m + 1)
      simp only [stepIndex_apply] at hsucc ⊢; split_ifs at hsucc ⊢ <;> linarith
    have hs2 := hz_step_phi n (t + 1); rw [hdiv2, hoff2, dist_comm] at hs2
    have hγ1 : γ (n + 1) m = dist (F t (z (n + 1) t)) (z (n + 1) (t + 1)) := by
      dsimp only [γ, t]; rw [sub_add_cancel, naStepGap_apply]
    have hsucc : dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) =
        dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) := by
      have := dyadicOffset_succ_add_mul n (m + 1)
      simp only [stepIndex_apply] at this ⊢; split_ifs at this ⊢ <;> linarith
    have hb_eq : dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1 = t := by
      dsimp only [t]; linarith
    have hγ2 : γ n (stepIndex n m + 1) = dist (F t (z n t)) (z n (t + 1)) := by
      dsimp only [γ, t]
      rw [show stepIndex n m + 1 + 1 = stepIndex n m + 2 by ring, hsucc, sub_add_cancel,
        naStepGap_apply]
    have hγ3 : γ n (stepIndex n (m + 1)) = γ n (stepIndex n m + 2) := by
      congr 1; by_cases hn : Even n <;> simp [stepIndex_apply, hn] <;> ring
    rw [hγ1, hγ2]; rw [hγ3] at hs2
    have hzt : z (n + 1) t = naBlockGluing F hFsurj hA n (pair n).1 (pair n).2 m t := by
      dsimp only [z, pair]; rw [hdiv1]
    have hright := (naBlockGluing_spec F hFsurj hA n (pair n).1 (pair n).2 m).2.2
    rw [hb_eq, ← hzt, show dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1 + 1 =
      dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) by ring] at hright
    have htri : dist (F t (z (n + 1) t)) (z (n + 1) (t + 1)) ≤
        dist (F t (z (n + 1) t)) (F t (z n t)) + dist (F t (z n t)) (z n (t + 1)) +
          dist (z n (t + 1)) (z (n + 1) (t + 1)) :=
      (dist_triangle _ _ _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
    have hm1 : φ ((2 : ℤ) ^ n) * γ n (stepIndex n m) ≤
        ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) :=
      mul_le_mul_of_nonneg_right (hφ2n_le_ψ n) (naStepGap_nonneg _ _ _ _)
    have hm2 : φ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2) ≤
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2) :=
      mul_le_mul_of_nonneg_right (hφ_le_ψ _) (naStepGap_nonneg _ _ _ _)
    linarith
  have hbound_δ : ∀ δ > 0, Ψ * E * (δ / (Ψ * E + 1)) ≤ δ := fun δ hδ ↦ by
    have h1 : Ψ * E / (Ψ * E + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [mul_nonneg hΨ0 hE0]
    have h2 : Ψ * E * (δ / (Ψ * E + 1)) = (Ψ * E / (Ψ * E + 1)) * δ := by ring
    nlinarith [hδ.le]
  refine ⟨?_, ?_⟩
  · rw [hasNAShadowingProp_iff]; intro δ hδ; let ε := δ / (Ψ * E + 1)
    refine ⟨ε, by positivity, fun y hy ↦ ?_⟩; rw [isNAPseudoTrajectory_uniform_iff] at hy
    obtain ⟨z, γ, hz0, hblk, hγ_eq, hγ_rec, hz_step, hz_eq⟩ := hbuild y
    have hγ0_eq : ∀ m, γ 0 m = dist (F m (y m)) (y (m + 1)) := fun m ↦ by
      simp [hγ_eq, hz0, dyadicOffset_zero, naStepGap_apply]
    obtain ⟨x, hx_lim, hunif, _⟩ := exists_dyadic_limit_shadowing (γ := γ) hψ0 hψsum
      (dist_nonneg.trans (hy 0)) hz0
      (fun n m ↦ by rw [hγ_eq]; exact naStepGap_nonneg _ _ _ _)
      (fun m ↦ by rw [hγ0_eq]; exact hy m) hγ_rec hz_step
    exact ⟨x, hlim z x hblk hz_eq hx_lim, shadows_uniform_iff.mpr fun t ↦
      (shadows_uniform_iff.mp (hunif ε (fun m ↦ by rw [hγ0_eq]; exact hy m)) t).trans
        (hbound_δ δ hδ)⟩
  · rw [hasNAShadowingProp_iff]; intro δ hδ; let ε := δ / (Ψ * E + 1)
    refine ⟨ε, by positivity, fun y hy ↦ ?_⟩; rw [isNAPseudoTrajectory_average_iff] at hy
    rcases hasNABoundedGaps_iff.mp hy.1 with ⟨B, hB0, hB⟩
    obtain ⟨z, γ, hz0, hblk, hγ_eq, hγ_rec, hz_step, hz_eq⟩ := hbuild y
    have hγ0_eq : γ 0 = fun m ↦ dist (F m (y m)) (y (m + 1)) := funext fun m ↦ by
      simp [hγ_eq, hz0, dyadicOffset_zero, naStepGap_apply]
    obtain ⟨x, hx_lim, _, havg⟩ := exists_dyadic_limit_shadowing (γ := γ) hψ0 hψsum hB0 hz0
      (fun n m ↦ by rw [hγ_eq]; exact naStepGap_nonneg _ _ _ _)
      (fun m ↦ by rw [hγ0_eq]; exact hB m) hγ_rec hz_step
    exact ⟨x, hlim z x hblk hz_eq hx_lim, shadows_average_iff.mpr
      ((shadows_average_iff.mp (havg ε (by rw [hγ0_eq]; exact hy.2))).mono_right
        (hbound_δ δ hδ))⟩

/-- Theorem `t:main-na`: strong single-perturbation approximation with summable `φ` on a
complete metric space implies both `(U, U)`-shadowing and `(A, A)`-shadowing for any surjective
non-autonomous dynamical system whose step maps `F k` have closed graphs in `X × X` (with no
Lipschitz or continuity assumptions on `F`). -/
theorem HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_and_average
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (hFgraph : ∀ k : ℤ, IsClosed {p : X × X | p.2 = F k p.1})
    (hA : HasNAStrongSinglePerturbation F φ) (hφsum : Summable φ) :
    HasNAShadowingProp F .uniform .uniform ∧ HasNAShadowingProp F .average .average :=
  hasNAShadowingProp_uniform_and_average_core hFsurj hA hφsum fun z x hblk _ hx_lim ↦
    isNATrajectory_iff.mpr fun t ↦
      (hFgraph t).mem_of_tendsto ((hx_lim t).prodMk_nhds (hx_lim (t + 1)))
        ((eventually_ge_atTop (t.natAbs + 4)).mono fun n hn ↦ by
          obtain ⟨h1, h2⟩ := dyadicOffset_covers n t hn
          exact hblk n 0 t (by simpa using h1) (by simpa using h2))

/-- Strong single-perturbation approximation with summable `φ` on a complete metric space implies
`(U, U)`-shadowing (`HasNAShadowingProp F .uniform .uniform`). -/
theorem HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (hFgraph : ∀ k : ℤ, IsClosed {p : X × X | p.2 = F k p.1})
    (hA : HasNAStrongSinglePerturbation F φ) (hφsum : Summable φ) :
    HasNAShadowingProp F .uniform .uniform :=
  (hA.hasNAShadowingProp_uniform_and_average hFsurj hFgraph hφsum).1

/-- Strong single-perturbation approximation with summable `φ` on a complete metric space implies
`(A, A)`-shadowing (`HasNAShadowingProp F .average .average`). -/
theorem HasNAStrongSinglePerturbation.hasNAShadowingProp_average
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (hFgraph : ∀ k : ℤ, IsClosed {p : X × X | p.2 = F k p.1})
    (hA : HasNAStrongSinglePerturbation F φ) (hφsum : Summable φ) :
    HasNAShadowingProp F .average .average :=
  (hA.hasNAShadowingProp_uniform_and_average hFsurj hFgraph hφsum).2

/-- Disjunctive form of Theorem `t:main-na` matching `F ∈ 𝒮(U, U) ∪ 𝒮(A, A)`. -/
theorem HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_or_average
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (hFgraph : ∀ k : ℤ, IsClosed {p : X × X | p.2 = F k p.1})
    (hA : HasNAStrongSinglePerturbation F φ) (hφsum : Summable φ) :
    HasNAShadowingProp F .uniform .uniform ∨ HasNAShadowingProp F .average .average :=
  Or.inl (hA.hasNAShadowingProp_uniform hFsurj hFgraph hφsum)

/-- Continuous-map specialization of Theorem `t:main-na` (requiring no Lipschitz bound). -/
theorem HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_and_average_of_continuous
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k)) (hFcont : ∀ k : ℤ, Continuous (F k))
    (hA : HasNAStrongSinglePerturbation F φ) (hφsum : Summable φ) :
    HasNAShadowingProp F .uniform .uniform ∧ HasNAShadowingProp F .average .average :=
  hA.hasNAShadowingProp_uniform_and_average hFsurj
    (fun k ↦ isClosed_eq continuous_snd ((hFcont k).comp continuous_fst)) hφsum

/-- Discontinuous finite-support Theorem `t:main-na`: when `φ` has finite support, `(U, U)`- and
`(A, A)`-shadowing hold for any surjective non-autonomous system with no continuity or
closed-graph hypothesis on `F` whatsoever. -/
theorem HasNAStrongSinglePerturbation.hasNAShadowingProp_uniform_and_average_of_finiteSupport
    [CompleteSpace X] {F : NonAutonomousSystem X} {φ : ℤ → ℝ}
    (hFsurj : ∀ k : ℤ, Function.Surjective (F k))
    (hA : HasNAStrongSinglePerturbation F φ) (hφfin : (Function.support φ).Finite) :
    HasNAShadowingProp F .uniform .uniform ∧ HasNAShadowingProp F .average .average := by
  refine hasNAShadowingProp_uniform_and_average_core hFsurj hA
    (summable_of_ne_finset_zero (s := hφfin.toFinset)
      fun k hk ↦ Function.notMem_support.mp (by simpa using hk)) fun z x hblk hz_eq hx_lim ↦ ?_
  rw [isNATrajectory_iff]; intro t
  obtain ⟨n, ⟨⟨hzt, hzt1⟩, hn4⟩⟩ := (((eventually_eq_of_finiteSupport_dyadicShift hφfin hz_eq
    hx_lim t).and (eventually_eq_of_finiteSupport_dyadicShift hφfin hz_eq hx_lim (t + 1))).and
      (eventually_ge_atTop (t.natAbs + 4))).exists
  obtain ⟨h1, h2⟩ := dyadicOffset_covers n t hn4
  rw [← hzt, ← hzt1]; exact hblk n 0 t (by simpa using h1) (by simpa using h2)

end NonAutonomousGluing

end Papers.arxiv_2501_00834
