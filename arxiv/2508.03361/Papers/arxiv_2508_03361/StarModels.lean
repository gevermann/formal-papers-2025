module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.OrliczHoeffding
public import Papers.arxiv_2508_03361.StarBottleneck
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Random Temporal Graphs on Stars: Birthday Renewal and Concentration

Formalization of the i.i.d. renewal law of birthday collision gaps, explicit expectation bounds,
and sub-Gaussian concentration of non-centre visit times in Baguley, Göbel, Klodt, Skretas,
Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `unifSeqMeasure`, `measurable_collisionTime`, `measurable_birthdayGap`,
  `measurable_visitTime_toNat`: uniform sequence measure and measurability of stopping/visit
  times.
- `iIndepFun_birthdayGap`, `identDistrib_birthdayGap`: i.i.d. renewal property of birthday gaps
  under `unifSeqMeasure k`.
- `measureReal_birthdayGap_gt_eq_prod`, `measureReal_birthdayGap_gt_le_exp`,
  `integral_birthdayGap_eq_sum`, `integral_birthdayGap_bounds`: exact tail distribution
  (`eq:birthdayupper`), expectation formula, and explicit bounds
  $\sqrt{\pi k / 2} - 2/5 \le \mathbb{E}[\tau_1] \le \sqrt{\pi k / 2} + 8/5$ (`eq:Etau`).
- `measureReal_birthdayGap_abs_ge_le`, `psiOrliczNorm_birthdayGap_le`, `birthdayConcConst`,
  `birthday_sum_concentration_explicit`, `birthday_sum_concentration`,
  `visitTime_noncentres_concentration`: sub-Gaussian norm of $\tau_1$, concentration of $t_\ell$
  around $\ell \mathbb{E}[\tau_1]$ (`lem:birthday`), and concentration of $T_{\mathcal{G}}(L)$
  (`clm:covingcentres`).

## Source correspondence

- Section 5.2 (`arXiv:2508.03361v1`, `main.tex` L1546–1610): `eq:Etau`, `eq:birthdayupper`,
  `lem:birthday`, `clm:covingcentres`.

## Formalization Notes

- In the proof of `lem:birthday` (`arXiv:2508.03361v1`, `main.tex` L1573), the text states
  "$(t-1)(t-2) \le t^2/5$" for $t \ge 3$ (a typographical reversal for $(t-1)(t-2) \ge t^2/5$) and
  only checks $t \in [0, 2]$ before concluding $\mathbb{P}[\tau_1 \ge t] \le 2 e^{-t^2/(10k)}$ for
  all real $t \ge 0$. Because $\tau_1$ takes integer values, for real $u \in (2, 3]$ we have
  $\{\tau_1 \ge u\} = \{\tau_1 > 2\}$, which has probability $1 - 1/k \le 2 e^{-u^2/(10k)}$ for
  every $k \ge 1$; hence the displayed tail inequality itself holds as stated for all real
  $t \ge 0$ and all $k \ge 1$.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal BigOperators

/-! ### Law of birthday gaps `τ_i` and expectation bounds (`eq:birthdayupper`, `eq:Etau`) -/

/-- Infinite i.i.d. uniform product probability measure on `ℕ → Fin k`. -/
noncomputable abbrev unifSeqMeasure (k : ℕ) : Measure (ℕ → Fin k) :=
  unifBoxMeasure k

theorem unifSeqMeasure_def (k : ℕ) :
    unifSeqMeasure k = unifBoxMeasure k := rfl

theorem isProbabilityMeasure_unifSeqMeasure {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (unifSeqMeasure k) :=
  isProbabilityMeasure_unifBoxMeasure hk

private theorem collisionTime_le_congr {α : Type*} [Fintype α] {X₁ X₂ : ℕ → α} (i t : ℕ)
    (h : ∀ s < t, X₁ s = X₂ s) :
    collisionTime X₁ i ≤ t ↔ collisionTime X₂ i ≤ t := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have hstep : ∀ (Y Z : ℕ → α), (∀ s < t, Y s = Z s) →
        (∀ r ≤ t, collisionTime Y i ≤ r ↔ collisionTime Z i ≤ r) →
        collisionTime Y (i + 1) ≤ t → collisionTime Z (i + 1) ≤ t := by
      intro Y Z hYZ hih hle
      have hrepY : HasRepeatIn Y (collisionTime Y i) t :=
        (collisionTime_succ_le_iff Y i t).mp hle
      have ha_le : collisionTime Y i ≤ t := by
        rcases (hasRepeatIn_iff Y (collisionTime Y i) t).mp hrepY with ⟨p, q, hp, hpq, hq, _⟩
        omega
      have hZY : collisionTime Z i ≤ collisionTime Y i :=
        (hih (collisionTime Y i) ha_le).mp le_rfl
      have hb_le : collisionTime Z i ≤ t := le_trans hZY ha_le
      have hYZ_i : collisionTime Y i ≤ collisionTime Z i :=
        (hih (collisionTime Z i) hb_le).mpr le_rfl
      have ha_eq : collisionTime Y i = collisionTime Z i := le_antisymm hYZ_i hZY
      rw [collisionTime_succ_le_iff, ← ha_eq]
      exact (hasRepeatIn_congr hYZ).mp hrepY
    have hih : ∀ r ≤ t, collisionTime X₁ i ≤ r ↔ collisionTime X₂ i ≤ r := fun r hr ↦
      ih r (fun s hs ↦ h s (lt_of_lt_of_le hs hr))
    exact ⟨hstep X₁ X₂ h hih,
      hstep X₂ X₁ (fun s hs ↦ (h s hs).symm) (fun r hr ↦ (hih r hr).symm)⟩

private theorem collisionTime_eq_congr {α : Type*} [Fintype α] {X₁ X₂ : ℕ → α} (i t : ℕ)
    (h : ∀ s < t, X₁ s = X₂ s) :
    collisionTime X₁ i = t ↔ collisionTime X₂ i = t := by
  cases t with
  | zero =>
    simp only [Nat.le_zero.symm]
    exact collisionTime_le_congr i 0 h
  | succ t =>
    simp only [Nat.eq_iff_le_and_ge]
    have h1 := collisionTime_le_congr i (t + 1) h
    have h2 := collisionTime_le_congr i t (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))
    omega

private theorem birthdayGap_zero_eq_congr {α : Type*} [Fintype α] {X₁ X₂ : ℕ → α} (d : ℕ)
    (h : ∀ s < d, X₁ s = X₂ s) :
    birthdayGap X₁ 0 = d ↔ birthdayGap X₂ 0 = d := by
  simp only [birthdayGap_def, collisionTime_zero, Nat.sub_zero]
  exact collisionTime_eq_congr 1 d h

private theorem collisionTime_succ_eq_add_shift {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    collisionTime X (i + 1) =
      collisionTime X i + collisionTime (fun s ↦ X (collisionTime X i + s)) 1 := by
  let m := collisionTime X i
  let Y : ℕ → α := fun s ↦ X (m + s)
  have hiff : ∀ d : ℕ, HasRepeatIn X m (m + d) ↔ HasRepeatIn Y 0 d := by
    intro d
    simp only [hasRepeatIn_iff, Y]
    constructor
    · rintro ⟨p, q, hmp, hpq, hqmd, hEq⟩
      refine ⟨p - m, q - m, Nat.zero_le _, by omega, by omega, ?_⟩
      rw [Nat.add_sub_of_le hmp, Nat.add_sub_of_le (le_trans hmp (le_of_lt hpq))]
      exact hEq
    · rintro ⟨p, q, _, hpq, hqd, hEq⟩
      exact ⟨m + p, m + q, Nat.le_add_right m p, by omega, by omega, hEq⟩
  apply le_antisymm
  · rw [collisionTime_succ_le_iff]
    have hrep0 : HasRepeatIn Y 0 (collisionTime Y 1) := by
      simpa only [collisionTime_zero] using hasRepeatIn_collisionTime_succ Y 0
    exact (hiff (collisionTime Y 1)).mpr hrep0
  · have hm_le : m ≤ collisionTime X (i + 1) :=
      (collisionTime_strictMono X).monotone (Nat.le_succ i)
    have hsub : collisionTime Y 1 ≤ collisionTime X (i + 1) - m := by
      rw [collisionTime_succ_le_iff, collisionTime_zero, ← hiff, Nat.add_sub_of_le hm_le]
      exact hasRepeatIn_collisionTime_succ X i
    dsimp only [Y, m] at hsub hm_le
    omega

private theorem birthdayGap_eq_shift {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    birthdayGap X i = birthdayGap (fun s ↦ X (collisionTime X i + s)) 0 := by
  rw [birthdayGap_def, collisionTime_succ_eq_add_shift, Nat.add_sub_cancel_left,
    birthdayGap_def, collisionTime_zero, Nat.sub_zero]

/-- Measurability of `collisionTime · i` on `ℕ → Fin k`. -/
theorem measurable_collisionTime (k i : ℕ) :
    Measurable (fun X : ℕ → Fin k ↦ collisionTime X i) := by
  by_cases hk : 0 < k
  · let B := i * (k + 1)
    let proj : (ℕ → Fin k) → (Fin B → Fin k) := fun X r ↦ X r.1
    let trunc : (Fin B → Fin k) → ℕ := fun y ↦
      collisionTime (fun s ↦ if hs : s < B then y ⟨s, hs⟩ else ⟨0, hk⟩) i
    have heq : (fun X : ℕ → Fin k ↦ collisionTime X i) = trunc ∘ proj := by
      funext X
      simp only [Function.comp_apply, trunc, proj]
      symm
      apply (collisionTime_eq_congr i (collisionTime X i) fun s hs ↦ ?_).mpr rfl
      have hle := collisionTime_le_mul_card_add_one X i
      simp only [Fintype.card_fin] at hle
      have hsB : s < B := lt_of_lt_of_le hs hle
      simp [hsB]
    rw [heq]
    exact (measurable_of_countable trunc).comp
      (Measurable.of_eval fun r : Fin B ↦ measurable_pi_apply r.1)
  · have hk0 : k = 0 := by omega
    subst hk0
    intro s _
    have hemp : (fun X : ℕ → Fin 0 ↦ collisionTime X i) ⁻¹' s = ∅ := by
      ext X
      exact Fin.elim0 (X 0)
    rw [hemp]
    exact MeasurableSet.empty

/-- Measurability of `birthdayGap · i` on `ℕ → Fin k`. -/
theorem measurable_birthdayGap (k i : ℕ) :
    Measurable (fun X : ℕ → Fin k ↦ birthdayGap X i) := by
  have heq : (fun X : ℕ → Fin k ↦ birthdayGap X i) =
      fun X ↦ collisionTime X (i + 1) - collisionTime X i := by
    funext X; exact birthdayGap_def X i
  rw [heq]
  exact (measurable_collisionTime k (i + 1)).sub (measurable_collisionTime k i)

private theorem unifSeqMeasure_prefix_finset {k : ℕ} (hk : 0 < k) (T : ℕ)
    (S : Finset (Fin T → Fin k)) :
    unifSeqMeasure k {b : ℕ → Fin k | (fun i : Fin T ↦ b i.1) ∈ S} =
      (S.card : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹) ^ T := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  let proj : (ℕ → Fin k) → (Fin T → Fin k) := fun b i ↦ b i.1
  have hmap : (unifSeqMeasure k).map proj =
      Measure.infinitePi (fun _ : Fin T ↦ uniformOnFinset (Finset.univ : Finset (Fin k))) := by
    rw [unifSeqMeasure, unifBoxMeasure_def]
    simpa [proj] using Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))
      (f := Fin.val) Fin.val_injective
  have hpre : {b : ℕ → Fin k | proj b ∈ S} = proj ⁻¹' (S : Set (Fin T → Fin k)) := rfl
  have hpm : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [hpre, ← Measure.map_apply hpm S.measurableSet, hmap,
    show (S : Set _) = ⋃ x ∈ S, ({x} : Set _) by ext; simp,
    measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun x _ ↦ measurableSet_singleton x)]
  simp [uniformOnFinset_singleton (Finset.mem_univ _)]

private theorem unifSeqMeasure_prefix_set {k : ℕ} (hk : 0 < k) (M : ℕ)
    (S : Set (Fin M → Fin k)) :
    unifSeqMeasure k {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ S} =
      ((Nat.card {y : Fin M → Fin k // y ∈ S} : ℕ) : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹) ^ M := by
  classical
  let Sf : Finset (Fin M → Fin k) := Finset.univ.filter fun y ↦ y ∈ S
  have hSf_eq : {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ S} =
      {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ Sf} := by
    ext X; simp [Sf]
  have hcard : Sf.card = Nat.card {y : Fin M → Fin k // y ∈ S} := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  rw [hSf_eq, ← hcard]
  exact unifSeqMeasure_prefix_finset hk M Sf

private theorem unifSeqMeasure_prefix_block {k : ℕ} (hk : 0 < k) (M L : ℕ)
    (S₁ : Set (Fin M → Fin k)) (S₂ : Set (Fin L → Fin k)) :
    unifSeqMeasure k {X : ℕ → Fin k |
        (fun r : Fin M ↦ X r.1) ∈ S₁ ∧ (fun r : Fin L ↦ X (M + r.1)) ∈ S₂} =
      unifSeqMeasure k {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ S₁} *
        unifSeqMeasure k {X : ℕ → Fin k | (fun r : Fin L ↦ X r.1) ∈ S₂} := by
  classical
  let S₁₂ : Set (Fin (M + L) → Fin k) :=
    {y | (fun r : Fin M ↦ y ⟨r.1, by omega⟩) ∈ S₁ ∧
      (fun r : Fin L ↦ y ⟨M + r.1, by omega⟩) ∈ S₂}
  have hpre : {X : ℕ → Fin k |
      (fun r : Fin M ↦ X r.1) ∈ S₁ ∧ (fun r : Fin L ↦ X (M + r.1)) ∈ S₂} =
      {X : ℕ → Fin k | (fun r : Fin (M + L) ↦ X r.1) ∈ S₁₂} := by
    ext X; simp [S₁₂]
  rw [hpre, unifSeqMeasure_prefix_set hk (M + L) S₁₂,
    unifSeqMeasure_prefix_set hk M S₁, unifSeqMeasure_prefix_set hk L S₂]
  let eSplit : {y : Fin (M + L) → Fin k // y ∈ S₁₂} ≃
      {y₁ : Fin M → Fin k // y₁ ∈ S₁} × {y₂ : Fin L → Fin k // y₂ ∈ S₂} :=
    { toFun := fun y ↦
        (⟨fun r ↦ y.1 ⟨r.1, by omega⟩, y.2.1⟩, ⟨fun r ↦ y.1 ⟨M + r.1, by omega⟩, y.2.2⟩)
      invFun := fun p ↦
        ⟨fun r ↦ if hr : r.1 < M then p.1.1 ⟨r.1, hr⟩ else p.2.1 ⟨r.1 - M, by omega⟩,
         ⟨by
            convert p.1.2 using 1
            ext r
            simp [r.2],
          by
            convert p.2.2 using 1
            ext r
            have hnot : ¬ M + r.1 < M := by omega
            simp [hnot]⟩⟩
      left_inv := fun y ↦ by
        apply Subtype.ext
        funext r
        by_cases hr : r.1 < M
        · simp [hr]
        · have hidx : (⟨M + (r.1 - M), by omega⟩ : Fin (M + L)) = r := by ext; simp; omega
          simp [hr, hidx]
      right_inv := fun p ↦ by
        refine Prod.ext (Subtype.ext (funext fun r ↦ ?_)) (Subtype.ext (funext fun r ↦ ?_))
        · simp [r.2]
        · have hnot : ¬ M + r.1 < M := by omega
          simp [hnot] }
  rw [Nat.card_congr eSplit, Nat.card_prod, Nat.cast_mul, pow_add]
  ring

private theorem hasLaw_birthdayGap_seq {k : ℕ} (hk : 0 < k) :
    HasLaw (fun (X : ℕ → Fin k) (i : ℕ) ↦ birthdayGap X i)
      (Measure.infinitePi (fun _ : ℕ ↦ (unifSeqMeasure k).map (fun X ↦ birthdayGap X 0)))
      (unifSeqMeasure k) := by
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  let P := unifSeqMeasure k
  let Q : Measure ℕ := P.map (fun X : ℕ → Fin k ↦ birthdayGap X 0)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_birthdayGap k 0).aemeasurable).mpr
      inferInstance
  have hfin : ∀ (n : ℕ) (d : Fin n → ℕ),
      P {X : ℕ → Fin k | ∀ i : Fin n, birthdayGap X i.1 = d i} = ∏ i : Fin n, Q {d i} := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro d
      let dInit : Fin n → ℕ := Fin.init d
      let M : ℕ := ∑ i : Fin n, dInit i
      let L : ℕ := k + 1
      let extM : (Fin M → Fin k) → (ℕ → Fin k) := fun y s ↦
        if hs : s < M then y ⟨s, hs⟩ else ⟨0, hk⟩
      let S₁ : Set (Fin M → Fin k) :=
        {y | ∀ i : Fin n, birthdayGap (extM y) i.1 = dInit i}
      let S₂ : Set (Fin L → Fin k) :=
        {z | birthdayGap (fun s ↦ if hs : s < L then z ⟨s, hs⟩ else ⟨0, hk⟩) 0 = d (Fin.last n)}
      have hcol_det : ∀ X : ℕ → Fin k,
          (∀ i : Fin n, birthdayGap X i.1 = dInit i) → collisionTime X n = M := by
        intro X hX
        rw [collisionTime_eq_sum_birthdayGap, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ hX i
      have hS₁_iff : ∀ X : ℕ → Fin k,
          (∀ i : Fin n, birthdayGap X i.1 = dInit i) ↔ (fun r : Fin M ↦ X r.1) ∈ S₁ := by
        intro X
        simp only [S₁, Set.mem_ofPred_eq]
        constructor
        · intro hX
          have hM : collisionTime X n = M := hcol_det X hX
          have hcongr : ∀ r ≤ n, collisionTime (extM (fun r : Fin M ↦ X r.1)) r =
              collisionTime X r := by
            intro r hr
            apply (collisionTime_eq_congr r (collisionTime X r) fun s hs ↦ ?_).mpr rfl
            have hsM : s < M := by
              rw [← hM]
              exact lt_of_lt_of_le hs ((collisionTime_strictMono X).monotone hr)
            simp [extM, hsM]
          intro i
          rw [birthdayGap_def, hcongr (i.1 + 1) i.2, hcongr i.1 (Nat.le_of_lt i.2),
            ← birthdayGap_def]
          exact hX i
        · intro hY
          have hM : collisionTime (extM (fun r : Fin M ↦ X r.1)) n = M := hcol_det _ hY
          have hcongr : ∀ r ≤ n, collisionTime X r =
              collisionTime (extM (fun r : Fin M ↦ X r.1)) r := by
            intro r hr
            apply (collisionTime_eq_congr r (collisionTime (extM (fun r : Fin M ↦ X r.1)) r)
              fun s hs ↦ ?_).mpr rfl
            have hsM : s < M := by
              rw [← hM]
              exact lt_of_lt_of_le hs ((collisionTime_strictMono _).monotone hr)
            simp [extM, hsM]
          intro i
          rw [birthdayGap_def, hcongr (i.1 + 1) i.2, hcongr i.1 (Nat.le_of_lt i.2),
            ← birthdayGap_def]
          exact hY i
      have hS₂_iff : ∀ Y : ℕ → Fin k,
          birthdayGap Y 0 = d (Fin.last n) ↔ (fun r : Fin L ↦ Y r.1) ∈ S₂ := by
        intro Y
        simp only [S₂, Set.mem_ofPred_eq]
        by_cases hdL : d (Fin.last n) ≤ L
        · exact birthdayGap_zero_eq_congr (d (Fin.last n)) fun s hs ↦ by
            have hsL : s < L := lt_of_lt_of_le hs hdL
            simp [hsL]
        · have h1 : birthdayGap Y 0 ≠ d (Fin.last n) := by
            have hle := birthdayGap_le_card_add_one Y 0
            simp only [Fintype.card_fin] at hle
            omega
          have h2 : birthdayGap (fun s ↦ if s < L then Y s else ⟨0, hk⟩) 0 ≠
              d (Fin.last n) := by
            have hle := birthdayGap_le_card_add_one
              (fun s ↦ if s < L then Y s else ⟨0, hk⟩) 0
            simp only [Fintype.card_fin] at hle
            omega
          exact iff_of_false h1 h2
      have hset_eq : {X : ℕ → Fin k | ∀ i : Fin (n + 1), birthdayGap X i.1 = d i} =
          {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ S₁ ∧ (fun r : Fin L ↦ X (M + r.1)) ∈ S₂} := by
        ext X
        simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ']
        constructor
        · rintro ⟨hinit, hlast⟩
          have h1 := (hS₁_iff X).mp hinit
          have hM := hcol_det X hinit
          have hlast' : birthdayGap (fun s ↦ X (M + s)) 0 = d (Fin.last n) := by
            rw [← hM, ← birthdayGap_eq_shift]
            exact hlast
          exact ⟨h1, (hS₂_iff (fun s ↦ X (M + s))).mp hlast'⟩
        · rintro ⟨h1, h2⟩
          have hinit := (hS₁_iff X).mpr h1
          have hM := hcol_det X hinit
          have hlast' := (hS₂_iff (fun s ↦ X (M + s))).mpr h2
          rw [← hM, ← birthdayGap_eq_shift] at hlast'
          exact ⟨hinit, hlast'⟩
      have hP1 : P {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ S₁} =
          ∏ i : Fin n, Q {dInit i} := by
        have heq1 : {X : ℕ → Fin k | (fun r : Fin M ↦ X r.1) ∈ S₁} =
             {X : ℕ → Fin k | ∀ i : Fin n, birthdayGap X i.1 = dInit i} := by
          ext X; exact (hS₁_iff X).symm
        rw [heq1]
        exact ih dInit
      have hP2 : P {X : ℕ → Fin k | (fun r : Fin L ↦ X r.1) ∈ S₂} = Q {d (Fin.last n)} := by
        have heq2 : {X : ℕ → Fin k | (fun r : Fin L ↦ X r.1) ∈ S₂} =
            (fun X : ℕ → Fin k ↦ birthdayGap X 0) ⁻¹' {d (Fin.last n)} := by
          ext X; exact (hS₂_iff X).symm
        rw [heq2, ← Measure.map_apply (measurable_birthdayGap k 0) (measurableSet_singleton _)]
      rw [hset_eq, unifSeqMeasure_prefix_block hk M L S₁ S₂, hP1, hP2, Fin.prod_univ_castSucc]
      rfl
  refine ⟨(measurable_pi_iff.mpr fun i ↦ measurable_birthdayGap k i).aemeasurable, ?_⟩
  refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
  classical
  let N := s.sup id + 1
  let emb : s → Fin N := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  let T : Fin N → Finset (Fin (k + 2)) := fun j ↦
    if hj : j.1 ∈ s then Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ t j.1)
    else Finset.univ
  let Sfin : Finset (Fin N → Fin (k + 2)) := Fintype.piFinset T
  let cell : (Fin N → Fin (k + 2)) → Set (ℕ → Fin k) := fun y ↦
    {X : ℕ → Fin k | ∀ j : Fin N, birthdayGap X j.1 = (y j).1}
  have hpre : (fun (X : ℕ → Fin k) (i : ℕ) ↦ birthdayGap X i) ⁻¹' ((s : Set ℕ).pi t) =
      ⋃ y ∈ Sfin, cell y := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion,
      Set.mem_ofPred_eq, Sfin, Fintype.mem_piFinset, T, cell]
    constructor
    · intro hX
      have hlt : ∀ j : Fin N, birthdayGap X j.1 < k + 2 := fun j ↦ by
        have hle := birthdayGap_le_card_add_one X j.1
        simp only [Fintype.card_fin] at hle
        omega
      refine ⟨fun j : Fin N ↦ ⟨birthdayGap X j.1, hlt j⟩, fun j ↦ ?_, fun j ↦ rfl⟩
      by_cases hj : j.1 ∈ s
      · simp [hj, hX j.1 hj]
      · simp [hj]
    · rintro ⟨y, hy, hyX⟩ i hi
      have hmem := hy (emb ⟨i, hi⟩)
      simp only [emb, hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [hyX (emb ⟨i, hi⟩)]
      exact hmem
  have hdisj_cell : (Sfin : Set (Fin N → Fin (k + 2))).PairwiseDisjoint cell :=
    fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun X h1 h2 ↦
      hne (funext fun j ↦ Fin.ext ((h1 j).symm.trans (h2 j)))
  have hmeas_cell : ∀ y ∈ Sfin, MeasurableSet (cell y) := fun y _ ↦ by
    have heq : cell y = (fun (X : ℕ → Fin k) (j : Fin N) ↦ birthdayGap X j.1) ⁻¹'
        {fun j : Fin N ↦ (y j).1} := by
      ext X; simp [cell, funext_iff]
    rw [heq]
    exact (measurable_pi_iff.mpr fun j : Fin N ↦ measurable_birthdayGap k j.1)
      (measurableSet_singleton _)
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_birthdayGap k i)
      (.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete),
    hpre, measure_biUnion_finset hdisj_cell hmeas_cell]
  have hcell_val : ∀ y : Fin N → Fin (k + 2),
      unifSeqMeasure k (cell y) = ∏ j : Fin N, Q {(y j).1} := fun y ↦
    hfin N (fun j ↦ (y j).1)
  simp_rw [hcell_val]
  dsimp only [Sfin]
  rw [← Finset.prod_univ_sum T (fun _ d ↦ Q {d.1})]
  have hQ_supp : ∀ A : Set ℕ,
      ∑ d ∈ Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A), Q {d.1} = Q A := by
    intro A
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A) : Finset (Fin (k + 2))) :
          Set (Fin (k + 2)))
        (fun d : Fin (k + 2) ↦ ({d.1} : Set ℕ)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr (Fin.val_ne_of_ne hne)
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    have hnull : Q (A \ ⋃ d ∈ Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A), {d.1}) = 0 := by
      rw [Measure.map_apply (measurable_birthdayGap k 0) MeasurableSet.of_discrete]
      have hemp : (fun X : ℕ → Fin k ↦ birthdayGap X 0) ⁻¹'
          (A \ ⋃ d ∈ Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A), {d.1}) = ∅ := by
        ext X
        simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_singleton_iff, exists_prop, Set.mem_empty_iff_false,
          iff_false, not_and, not_exists]
        intro hA hnot
        have hle := birthdayGap_le_card_add_one X 0
        simp only [Fintype.card_fin] at hle
        exact hnot ⟨birthdayGap X 0, by omega⟩ hA rfl
      rw [hemp, measure_empty]
    have hsub :
        (⋃ d ∈ Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A), ({d.1} : Set ℕ)) ⊆ A := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_singleton_iff, exists_prop] at hx
      rcases hx with ⟨d, hd, rfl⟩
      exact hd
    have hunion : (⋃ d ∈ Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A), ({d.1} : Set ℕ)) ∪
        (A \ ⋃ d ∈ Finset.univ.filter (fun d : Fin (k + 2) ↦ d.1 ∈ A), {d.1}) = A :=
      Set.union_sdiff_cancel hsub
    conv_rhs => rw [← hunion]
    rw [measure_union (Set.disjoint_sdiff_right) MeasurableSet.of_discrete, hnull, add_zero]
  have hfactor : ∀ j : Fin N,
      ∑ d ∈ T j, Q {d.1} = Q (if j.1 ∈ s then t j.1 else Set.univ) := by
    intro j
    by_cases hj : j.1 ∈ s
    · simp only [T, hj, ↓reduceDIte, ↓reduceIte]
      exact hQ_supp (t j.1)
    · simp only [T, hj, ↓reduceDIte, ↓reduceIte]
      simpa using hQ_supp Set.univ
  simp_rw [hfactor]
  have hpart : (∏ j : Fin N, Q (if j.1 ∈ s then t j.1 else Set.univ)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ∈ s),
        Q (if j.1 ∈ s then t j.1 else Set.univ)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ∉ s),
        Q (if j.1 ∈ s then t j.1 else Set.univ)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hpart]
  have hsecond : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ∉ s),
      Q (if j.1 ∈ s then t j.1 else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hnot : j.1 ∉ s := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hsecond, mul_one]
  refine Finset.prod_bij
    (fun (j : Fin N) (_ : j ∈ Finset.univ.filter fun j : Fin N ↦ j.1 ∈ s) ↦ j.1)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    (fun j hj ↦ by
      have hjs : j.1 ∈ s := (Finset.mem_filter.mp hj).2
      simp [hjs, Q, P])

theorem iIndepFun_birthdayGap {k : ℕ} (hk : 0 < k) :
    iIndepFun (fun i (X : ℕ → Fin k) ↦ birthdayGap X i) (unifSeqMeasure k) := by
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  let Q : Measure ℕ := (unifSeqMeasure k).map (fun X : ℕ → Fin k ↦ birthdayGap X 0)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_birthdayGap k 0).aemeasurable).mpr
      inferInstance
  have hlaw := hasLaw_birthdayGap_seq hk
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_birthdayGap k i)]
  rw [hlaw.map_eq]
  congrm Measure.infinitePi fun i ↦ ?_
  have heval : ((unifSeqMeasure k).map (fun (X : ℕ → Fin k) (j : ℕ) ↦ birthdayGap X j)).map
      (fun f : ℕ → ℕ ↦ f i) = (unifSeqMeasure k).map (fun X : ℕ → Fin k ↦ birthdayGap X i) := by
    rw [Measure.map_map (measurable_pi_apply i)
      (measurable_pi_iff.mpr fun j ↦ measurable_birthdayGap k j)]
    rfl
  rw [← heval, hlaw.map_eq, Measure.infinitePi_map_eval]

theorem identDistrib_birthdayGap {k : ℕ} (hk : 0 < k) (i : ℕ) :
    IdentDistrib (fun X : ℕ → Fin k ↦ birthdayGap X i)
      (fun X : ℕ → Fin k ↦ birthdayGap X 0) (unifSeqMeasure k) (unifSeqMeasure k) where
  aemeasurable_fst := (measurable_birthdayGap k i).aemeasurable
  aemeasurable_snd := (measurable_birthdayGap k 0).aemeasurable
  map_eq := by
    have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
    let Q : Measure ℕ := (unifSeqMeasure k).map (fun X : ℕ → Fin k ↦ birthdayGap X 0)
    have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (measurable_birthdayGap k 0).aemeasurable).mpr
        inferInstance
    have hlaw := hasLaw_birthdayGap_seq hk
    have heval : ((unifSeqMeasure k).map (fun (X : ℕ → Fin k) (j : ℕ) ↦ birthdayGap X j)).map
        (fun f : ℕ → ℕ ↦ f i) = (unifSeqMeasure k).map (fun X : ℕ → Fin k ↦ birthdayGap X i) := by
      rw [Measure.map_map (measurable_pi_apply i)
        (measurable_pi_iff.mpr fun j ↦ measurable_birthdayGap k j)]
      rfl
    rw [← heval, hlaw.map_eq, Measure.infinitePi_map_eval]

private theorem card_injective_fin (t k : ℕ) (htk : t ≤ k) :
    ((Finset.univ : Finset (Fin t → Fin k)).filter Function.Injective).card =
      ∏ i ∈ Finset.range t, (k - i) := by
  induction t with
  | zero =>
    have hinj : ∀ f : Fin 0 → Fin k, Function.Injective f := fun _ a ↦ Fin.elim0 a
    simp [hinj]
  | succ t ih =>
    have htk' : t ≤ k := Nat.le_of_succ_le htk
    let Sprev := (Finset.univ : Finset (Fin t → Fin k)).filter Function.Injective
    let Scurr := (Finset.univ : Finset (Fin (t + 1) → Fin k)).filter Function.Injective
    let fiber (y : Fin t → Fin k) : Finset (Fin k) :=
      Finset.univ \ Finset.univ.image y
    have hfib : ∀ y ∈ Sprev, (fiber y).card = k - t := fun y hy ↦ by
      have hy_inj : Function.Injective y := (Finset.mem_filter.mp hy).2
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    have hbij : Scurr.card = (Sprev.sigma fiber).card := by
      refine Finset.card_bij (fun x _ ↦ ⟨Fin.init x, x (Fin.last t)⟩) ?_ ?_ ?_
      · intro x hx
        have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_sigma, Sprev, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_image, not_exists]
        refine ⟨fun a b hab ↦ Fin.castSucc_inj.mp (hx_inj hab), fun j ↦ ?_⟩
        intro hEq
        have hcast : j.castSucc = Fin.last t := hx_inj hEq
        exact absurd (congrArg Fin.val hcast) (by simp; omega)
      · intro x₁ _ x₂ _ h
        funext i
        exact Fin.lastCases (by simpa using congrArg Sigma.snd h)
          (fun j ↦ congrFun (congrArg Sigma.fst h) j) i
      · rintro ⟨y, z⟩ hyz
        simp only [Finset.mem_sigma, Sprev, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_image, not_exists] at hyz
        refine ⟨Fin.snoc y z, ?_, by ext <;> simp⟩
        simp only [Scurr, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a b
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
          refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab'
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
          exact absurd hab'.symm (hyz.2 b')
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
          exact absurd hab' (hyz.2 a')
        · simp only [Fin.snoc_castSucc] at hab'
          exact congrArg Fin.castSucc (hyz.1 hab')
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      ih htk', Finset.prod_range_succ, mul_comm]

/-- **Exact tail distribution (`eq:birthdayupper`)** (`arXiv:2508.03361v1`, Section 5.2): for
`0 < k` and every `t : ℕ`,
`ℙ[τ_1 > t] = ∏_{i = 0}^{t - 1} (1 - i / k)`. -/
theorem measureReal_birthdayGap_gt_eq_prod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (unifSeqMeasure k).real {X : ℕ → Fin k | t < birthdayGap X 0} =
      ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
  by_cases htk : t ≤ k
  · let S : Finset (Fin t → Fin k) := Finset.univ.filter Function.Injective
    have hev : {X : ℕ → Fin k | t < birthdayGap X 0} =
        {X : ℕ → Fin k | (fun r : Fin t ↦ X r.1) ∈ S} := by
      ext X
      simp only [Set.mem_ofPred_eq, birthdayGap_def, collisionTime_zero, Nat.sub_zero,
        lt_collisionTime_succ_iff, hasRepeatIn_iff, S, Finset.mem_filter, Finset.mem_univ,
        true_and]
      push Not
      constructor
      · intro hno a b hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno a.1 b.1 (Nat.zero_le _) hlt b.2 hab
        · exact hno b.1 a.1 (Nat.zero_le _) hgt a.2 hab.symm
      · intro hinj i j _ hij hjt hEq
        have hi : (⟨i, lt_trans hij hjt⟩ : Fin t) = ⟨j, hjt⟩ := hinj hEq
        exact absurd (congrArg Fin.val hi) (Nat.ne_of_lt hij)
    rw [hev, Measure.real, unifSeqMeasure_prefix_finset hk t S, card_injective_fin t k htk,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_prod]
    have hpow : ((k : ℝ)⁻¹) ^ t = ∏ _ ∈ Finset.range t, (k : ℝ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) htk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    rw [Nat.cast_sub hik]
    field_simp
  · push Not at htk
    have hemp : {X : ℕ → Fin k | t < birthdayGap X 0} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hle := birthdayGap_le_card_add_one X 0
      simp only [Fintype.card_fin] at hle
      omega
    rw [hemp, measureReal_empty, eq_comm]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr htk) ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    simp [div_self hk_ne]

/-- **Exponential tail bound (`eq:birthdayupper`)**: for `0 < k` and every `t : ℕ`,
`ℙ[τ_1 > t] ≤ exp(-t (t - 1) / (2 k))`. -/
theorem measureReal_birthdayGap_gt_le_exp {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (unifSeqMeasure k).real {X : ℕ → Fin k | t < birthdayGap X 0} ≤
      Real.exp (-((t : ℝ) * ((t : ℝ) - 1)) / (2 * (k : ℝ))) := by
  by_cases htk : t ≤ k
  · rw [measureReal_birthdayGap_gt_eq_prod hk t]
    have hterm : ∀ i ∈ Finset.range t,
        1 - (i : ℝ) / (k : ℝ) ≤ Real.exp (-(i : ℝ) / (k : ℝ)) := fun i _ ↦ by
      have h1 := Real.add_one_le_exp (-(i : ℝ) / (k : ℝ))
      have hneg : -(i : ℝ) / (k : ℝ) = -((i : ℝ) / (k : ℝ)) := neg_div _ _
      linarith
    have hnonneg : ∀ i ∈ Finset.range t, 0 ≤ 1 - (i : ℝ) / (k : ℝ) := fun i hi ↦ by
      have hik : (i : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) htk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [sub_nonneg, div_le_one hk_pos]
      exact hik
    refine (Finset.prod_le_prod₀ hnonneg hterm).trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum : ∑ i ∈ Finset.range t, (-(i : ℝ) / (k : ℝ)) =
        -((t : ℝ) * ((t : ℝ) - 1)) / (2 * (k : ℝ)) := by
      clear htk hterm hnonneg
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
        field_simp
        ring
    exact le_of_eq hsum
  · push Not at htk
    have hemp : {X : ℕ → Fin k | t < birthdayGap X 0} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hle := birthdayGap_le_card_add_one X 0
      simp only [Fintype.card_fin] at hle
      omega
    rw [hemp, measureReal_empty]
    exact Real.exp_nonneg _

/-- Exact expectation formula for $\tau_1$:
`𝔼[τ_1] = ∑_{t = 0}^{k} ∏_{i = 0}^{t - 1} (1 - i / k)`. -/
theorem integral_birthdayGap_eq_sum {k : ℕ} (hk : 0 < k) :
    ∫ X : ℕ → Fin k, (birthdayGap X 0 : ℝ) ∂(unifSeqMeasure k) =
      ∑ t ∈ Finset.range (k + 1), ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  have hpoint : ∀ X : ℕ → Fin k, (birthdayGap X 0 : ℝ) =
      ∑ t ∈ Finset.range (k + 1),
        ({X' : ℕ → Fin k | t < birthdayGap X' 0}.indicator (1 : (ℕ → Fin k) → ℝ) X) := by
    intro X
    have hle : birthdayGap X 0 ≤ k + 1 := by
      have h := birthdayGap_le_card_add_one X 0
      simpa only [Fintype.card_fin] using h
    have hcard : ((Finset.range (k + 1)).filter (fun t ↦ t < birthdayGap X 0)).card =
        birthdayGap X 0 := by
      have hfilt : (Finset.range (k + 1)).filter (fun t ↦ t < birthdayGap X 0) =
          Finset.range (birthdayGap X 0) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    have hsum_nat : ∑ t ∈ Finset.range (k + 1), (if t < birthdayGap X 0 then (1 : ℝ) else 0) =
        (birthdayGap X 0 : ℝ) := by rw [Finset.sum_boole, hcard]
    rw [← hsum_nat]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t < birthdayGap X 0 <;> simp [Set.indicator, ht]
  have hmeas_ev : ∀ t : ℕ, MeasurableSet {X' : ℕ → Fin k | t < birthdayGap X' 0} := fun t ↦
    measurableSet_lt measurable_const (measurable_birthdayGap k 0)
  have hint : ∀ t ∈ Finset.range (k + 1),
      Integrable ({X' : ℕ → Fin k | t < birthdayGap X' 0}.indicator (1 : (ℕ → Fin k) → ℝ))
        (unifSeqMeasure k) := fun t _ ↦
    (integrable_const (1 : ℝ)).indicator (hmeas_ev t)
  simp_rw [hpoint]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator_one (hmeas_ev t), ← measureReal_birthdayGap_gt_eq_prod hk t]

private theorem log_one_add_ge_sub_half_sq {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (1 + x) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have d1 : HasDerivAt (fun z ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    have d2 : HasDerivAt (fun z ↦ z - z ^ 2 / 2) (1 - x) x := by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      exact ((hasDerivAt_id x).sub hp).congr_deriv (by ring)
    exact (d1.sub d2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by have hx0 : 0 ≤ x := interior_subset hx; positivity)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  rw [hg0] at hle; dsimp only [g] at hle; linarith

private theorem exp_sub_one_le_div_one_sub {z : ℝ} (_ : 0 ≤ z) (hz1 : z < 1) :
    Real.exp z - 1 ≤ z / (1 - z) := by
  have h1z : 0 < 1 - z := by linarith
  have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h2 : Real.exp z * (1 - z) ≤ 1 := by
    calc Real.exp z * (1 - z) ≤ Real.exp z * Real.exp (-z) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg z)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ h1z]; linarith

private theorem sum_prod_eq_integral_pow_exp {k : ℕ} (hk : 0 < k) :
    (∑ t ∈ Finset.range (k + 1), ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) =
      ∫ x in Set.Ioi (0 : ℝ), (1 + x / (k : ℝ)) ^ k * Real.exp (-x) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hterm_le : ∀ t : ℕ, t ≤ k →
      (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) =
        ((k.choose t : ℝ) * (t.factorial : ℝ)) / (k : ℝ) ^ t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro htk
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le htk)]
      have hchoose : ((k.choose (t + 1) : ℝ) * ((t + 1).factorial : ℝ)) =
          ((k.choose t : ℝ) * (t.factorial : ℝ)) * ((k : ℝ) - (t : ℝ)) := by
        have hnat : k.choose (t + 1) * (t + 1).factorial = k.choose t * t.factorial * (k - t) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial htk
          have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le htk)
          have hfac2 : (k - t).factorial = (k - t) * (k - (t + 1)).factorial := by
            rw [show k - t = (k - (t + 1)) + 1 by omega, Nat.factorial_succ]
          apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k - (t + 1)))
          calc k.choose (t + 1) * (t + 1).factorial * (k - (t + 1)).factorial
              = k.factorial := h1
            _ = k.choose t * t.factorial * (k - t).factorial := h2.symm
            _ = k.choose t * t.factorial * (k - t) * (k - (t + 1)).factorial := by
                rw [hfac2]; ring
        have hcast : ((k.choose (t + 1) * (t + 1).factorial : ℕ) : ℝ) =
            ((k.choose t * t.factorial * (k - t) : ℕ) : ℝ) := congrArg Nat.cast hnat
        push_cast [Nat.cast_sub (Nat.le_of_succ_le htk)] at hcast
        exact hcast
      rw [hchoose, pow_succ]
      field_simp
  have hint_pow : ∀ t : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ t * Real.exp (-x)) (Set.Ioi 0) := by
    intro t
    have hconv := Real.GammaIntegral_convergent (s := (t : ℝ) + 1) (by positivity)
    refine hconv.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hval_pow : ∀ t : ℕ,
      ∫ x in Set.Ioi (0 : ℝ), x ^ t * Real.exp (-x) = (t.factorial : ℝ) := by
    intro t
    have hg := Real.Gamma_eq_integral (s := (t : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial t] at hg
    rw [hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hexpand : ∀ x : ℝ, (1 + x / (k : ℝ)) ^ k * Real.exp (-x) =
      ∑ t ∈ Finset.range (k + 1),
        ((k.choose t : ℝ) / (k : ℝ) ^ t) * (x ^ t * Real.exp (-x)) := fun x ↦ by
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [one_pow, mul_one, div_pow]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun t _ ↦ (hint_pow t).const_mul _]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [integral_const_mul, hval_pow t, hterm_le t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  ring

/-- **Explicit expectation bounds (`eq:Etau`)** (`arXiv:2508.03361v1`, Section 5.2, citing
Wielandt / Knuth): for every `k ≥ 1`,
`√(π k / 2) - 2 / 5 ≤ 𝔼[τ_1] ≤ √(π k / 2) + 8 / 5`. -/
theorem integral_birthdayGap_bounds {k : ℕ} (hk : 0 < k) :
    Real.sqrt (Real.pi * (k : ℝ) / 2) - 2 / 5 ≤
      ∫ X : ℕ → Fin k, (birthdayGap X 0 : ℝ) ∂(unifSeqMeasure k) ∧
    ∫ X : ℕ → Fin k, (birthdayGap X 0 : ℝ) ∂(unifSeqMeasure k) ≤
      Real.sqrt (Real.pi * (k : ℝ) / 2) + 8 / 5 := by
  rw [integral_birthdayGap_eq_sum hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hb_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hgauss : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / (2 * (k : ℝ))) =
      Real.sqrt (Real.pi * (k : ℝ) / 2) := by
    have hg := integral_gaussian_Ioi (1 / (2 * (k : ℝ)))
    have heq : (fun x : ℝ ↦ Real.exp (-(1 / (2 * (k : ℝ))) * x ^ 2)) =
        (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (k : ℝ)))) := by
      ext x; exact congrArg Real.exp (by ring)
    rw [heq] at hg; rw [hg]
    have hdiv : Real.pi / (1 / (2 * (k : ℝ))) = 2 * (Real.pi * (k : ℝ)) := by field_simp
    rw [hdiv, show 2 * (Real.pi * (k : ℝ)) = 4 * (Real.pi * (k : ℝ) / 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have hint_gauss : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (k : ℝ)))) (Set.Ioi 0) := by
    have hi := (integrable_exp_neg_mul_sq hb_pos).integrableOn (s := Set.Ioi 0)
    refine hi.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    exact congrArg Real.exp (by ring)
  have hint_poly :
      IntegrableOn (fun x : ℝ ↦ (1 + x / (k : ℝ)) ^ k * Real.exp (-x)) (Set.Ioi 0) := by
    have hexpand : (fun x : ℝ ↦ (1 + x / (k : ℝ)) ^ k * Real.exp (-x)) =
        fun x ↦ ∑ t ∈ Finset.range (k + 1),
          ((k.choose t : ℝ) / (k : ℝ) ^ t) * (x ^ t * Real.exp (-x)) := by
      ext x; rw [add_comm, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [one_pow, mul_one, div_pow]; ring
    rw [hexpand]
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have hconv := Real.GammaIntegral_convergent (s := (t : ℝ) + 1) (by positivity)
    exact (hconv.congr_fun (fun x _ ↦ by
      simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]) measurableSet_Ioi).const_mul _
  constructor
  · rw [sum_prod_eq_integral_pow_exp hk]
    have hle_int : Real.sqrt (Real.pi * (k : ℝ) / 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), (1 + x / (k : ℝ)) ^ k * Real.exp (-x) := by
      rw [← hgauss]
      refine setIntegral_mono_on hint_gauss hint_poly measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      have hlog := log_one_add_ge_sub_half_sq (show 0 ≤ x / (k : ℝ) by positivity)
      have hmul : x - x ^ 2 / (2 * (k : ℝ)) ≤ (k : ℝ) * Real.log (1 + x / (k : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hk_pos)
        have h2 : (k : ℝ) * (x / (k : ℝ) - (x / (k : ℝ)) ^ 2 / 2) =
            x - x ^ 2 / (2 * (k : ℝ)) := by field_simp
        linarith
      have hexp : Real.exp (-x ^ 2 / (2 * (k : ℝ))) ≤
          Real.exp ((k : ℝ) * Real.log (1 + x / (k : ℝ)) - x) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]
        linarith
      have hrhs : Real.exp ((k : ℝ) * Real.log (1 + x / (k : ℝ)) - x) =
          (1 + x / (k : ℝ)) ^ k * Real.exp (-x) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul,
          Real.exp_log (by positivity : 0 < 1 + x / (k : ℝ))]
      rwa [hrhs] at hexp
    linarith
  · by_cases hk5 : k < 5
    · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      interval_cases k
      · have hsum : (∑ t ∈ Finset.range (1 + 1),
            ∏ i ∈ Finset.range t, (1 - (i : ℝ) / ((1 : ℕ) : ℝ))) = 2 := by
          simp [Finset.sum_range_succ]
          norm_num
        rw [hsum]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (Real.pi * ((1 : ℕ) : ℝ) / 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          norm_num
          linarith
        linarith
      · have hsum : (∑ t ∈ Finset.range (2 + 1),
            ∏ i ∈ Finset.range t, (1 - (i : ℝ) / ((2 : ℕ) : ℝ))) = 5 / 2 := by
          simp [Finset.sum_range_succ]
          norm_num
        rw [hsum]
        have hsqrt : (3 / 2 : ℝ) ≤ Real.sqrt (Real.pi * ((2 : ℕ) : ℝ) / 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          norm_num
          linarith
        linarith
      · have hsum : (∑ t ∈ Finset.range (3 + 1),
            ∏ i ∈ Finset.range t, (1 - (i : ℝ) / ((3 : ℕ) : ℝ))) = 26 / 9 := by
          simp [Finset.sum_range_succ]
          norm_num
        rw [hsum]
        have hsqrt : (2 : ℝ) ≤ Real.sqrt (Real.pi * ((3 : ℕ) : ℝ) / 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          norm_num
          linarith
        linarith
      · have hsum : (∑ t ∈ Finset.range (4 + 1),
            ∏ i ∈ Finset.range t, (1 - (i : ℝ) / ((4 : ℕ) : ℝ))) = 103 / 32 := by
          simp [Finset.sum_range_succ]
          norm_num
        rw [hsum]
        have hsqrt : (12 / 5 : ℝ) ≤ Real.sqrt (Real.pi * ((4 : ℕ) : ℝ) / 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          norm_num
          linarith
        linarith
    · push Not at hk5
      have hk5_real : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      have hsplit :
          (∑ t ∈ Finset.range (k + 1), ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) =
            2 + ∑ t ∈ Finset.Ico 2 (k + 1), ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
        have hk2 : 2 ≤ k + 1 := by omega
        rw [← Finset.sum_range_add_sum_Ico _ hk2, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      rw [hsplit]
      have hterm_exp : ∀ t ∈ Finset.Ico 2 (k + 1),
          (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) ≤
            Real.exp (-((t : ℝ) * ((t : ℝ) - 1)) / (2 * (k : ℝ))) := fun t _ ↦ by
        rw [← measureReal_birthdayGap_gt_eq_prod hk t]
        exact measureReal_birthdayGap_gt_le_exp hk t
      have hterm_int : ∀ t ∈ Finset.Ico 2 (k + 1),
          Real.exp (-((t : ℝ) * ((t : ℝ) - 1)) / (2 * (k : ℝ))) ≤
            ∫ s in ((t - 1 : ℕ) : ℝ)..(t : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) := by
        intro t ht
        have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
        have hle_cast : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
        have hsub_eq : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(s * (s - 1)) / (2 * (k : ℝ)))) := by
          fun_prop
        have hconst : Real.exp (-((t : ℝ) * ((t : ℝ) - 1)) / (2 * (k : ℝ))) =
            ∫ _ in ((t - 1 : ℕ) : ℝ)..(t : ℝ),
              Real.exp (-((t : ℝ) * ((t : ℝ) - 1)) / (2 * (k : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hsub_eq]
          ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle_cast intervalIntegrable_const
          (hcont.intervalIntegrable _ _) fun s hs ↦ ?_
        rw [hsub_eq] at hs
        have hs_ge1 : 1 ≤ s := by
          have ht2' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
          linarith [hs.1]
        refine Real.exp_le_exp.mpr ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [hs.1, hs.2]
      have hsum_int : (∑ t ∈ Finset.Ico 2 (k + 1),
          ∫ s in ((t - 1 : ℕ) : ℝ)..(t : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ)))) =
          ∫ s in (1 : ℝ)..(k : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) := by
        have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(s * (s - 1)) / (2 * (k : ℝ)))) := by
          fun_prop
        have hshift_sum : ∀ m : ℕ,
            (∑ t ∈ Finset.Ico 2 (m + 2),
              ∫ s in ((t - 1 : ℕ) : ℝ)..(t : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ)))) =
            ∫ s in (1 : ℝ)..((m + 1 : ℕ) : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_Ico_succ_top (by omega), ihm]
            have hsub1 : (((m + 2) - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
              rw [show m + 2 - 1 = m + 1 by omega]
            rw [hsub1]
            exact intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        have hk_eq : k + 1 = (k - 1) + 2 := by omega
        have hk_eq2 : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
          rw [show k - 1 + 1 = k by omega]
        rw [hk_eq, hshift_sum (k - 1), hk_eq2]
      have hint_shift : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))))
          (Set.Ioi 1) := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
        have hemb := measurableEmbedding_addRight (1 : ℝ)
        have hpre : (fun u : ℝ ↦ u + 1) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by ext u; simp
        rw [← (hmp.integrableOn_comp_preimage hemb), hpre]
        refine hint_gauss.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
        simp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
      have hIoc_le_Ioi : (∫ s in (1 : ℝ)..(k : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ)))) ≤
          ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
        rw [intervalIntegral.integral_of_le hk1]
        exact setIntegral_mono_set hint_shift
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
          (Filter.Eventually.of_forall fun s hs ↦ Set.mem_Ioi.mpr (Set.mem_Ioc.mp hs).1)
      have hshift_half : (∫ s in Set.Ioi (1 : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ)))) =
          Real.exp (1 / (8 * (k : ℝ))) *
            ∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ))) := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (1 / 2 : ℝ)
        have hemb := measurableEmbedding_addRight (1 / 2 : ℝ)
        have hpre : (fun u : ℝ ↦ u + 1 / 2) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (1 / 2 : ℝ) := by
          ext u; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
        rw [← hmp.setIntegral_preimage_emb hemb _ (Set.Ioi (1 : ℝ)), hpre, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [← Real.exp_add]; congr 1; field_simp; ring
      have hsplit_gauss : Real.sqrt (Real.pi * (k : ℝ) / 2) =
          (∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ)))) +
            ∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ))) := by
        rw [← hgauss, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            (hint_gauss.mono_set Set.Ioc_subset_Ioi_self)
            (hint_gauss.mono_set (Set.Ioi_subset_Ioi (by norm_num))),
          Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
      have hhalf_lb : (1 / 2 : ℝ) * Real.exp (-1 / (8 * (k : ℝ))) ≤
          ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ))) := by
        have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * (k : ℝ)))) := by fun_prop
        have hconst : (1 / 2 : ℝ) * Real.exp (-1 / (8 * (k : ℝ))) =
            ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-1 / (8 * (k : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (hcont.intervalIntegrable _ _) fun u hu ↦ ?_
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
        have hmul := mul_le_mul_of_nonneg_right hu_sq (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ))
        linarith
      have hIoi_half_ub : (∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ)))) ≤
          Real.sqrt (Real.pi * (k : ℝ) / 2) - (1 / 2 : ℝ) * Real.exp (-1 / (8 * (k : ℝ))) := by
        linarith [hsplit_gauss, hhalf_lb]
      have hprod_ub : Real.exp (1 / (8 * (k : ℝ))) *
          ∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ))) ≤
          Real.exp (1 / (8 * (k : ℝ))) * Real.sqrt (Real.pi * (k : ℝ) / 2) - 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hIoi_half_ub (Real.exp_nonneg (1 / (8 * (k : ℝ))))
        have hcancel : Real.exp (1 / (8 * (k : ℝ))) *
            ((1 / 2 : ℝ) * Real.exp (-1 / (8 * (k : ℝ)))) = 1 / 2 := by
          rw [show (1 / 2 : ℝ) * Real.exp (-1 / (8 * (k : ℝ))) =
            Real.exp (-1 / (8 * (k : ℝ))) * (1 / 2) by ring, ← mul_assoc, ← Real.exp_add]
          simp [neg_div]
        linarith
      have hexp_diff : (Real.exp (1 / (8 * (k : ℝ))) - 1) *
          Real.sqrt (Real.pi * (k : ℝ) / 2) ≤ 1 / 10 := by
        have hz0 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ)) := by positivity
        have hz1 : 1 / (8 * (k : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have he1 := exp_sub_one_le_div_one_sub hz0 hz1
        have hrew : (1 / (8 * (k : ℝ))) / (1 - 1 / (8 * (k : ℝ))) = 1 / (8 * (k : ℝ) - 1) := by
          field_simp
        rw [hrew] at he1
        have hmul := mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg (Real.pi * (k : ℝ) / 2))
        refine hmul.trans ?_
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 10)]
        have hsq_le : (10 * Real.sqrt (Real.pi * (k : ℝ) / 2)) ^ 2 ≤ (8 * (k : ℝ) - 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          nlinarith
        have hnonneg_lhs : 0 ≤ 10 * Real.sqrt (Real.pi * (k : ℝ) / 2) := by positivity
        have hnonneg_rhs : 0 ≤ 8 * (k : ℝ) - 1 := by linarith
        nlinarith [sq_nonneg (10 * Real.sqrt (Real.pi * (k : ℝ) / 2) - (8 * (k : ℝ) - 1))]
      have hsum_le : (∑ t ∈ Finset.Ico 2 (k + 1),
          ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) ≤
          Real.exp (1 / (8 * (k : ℝ))) * Real.sqrt (Real.pi * (k : ℝ) / 2) - 1 / 2 := by
        calc (∑ t ∈ Finset.Ico 2 (k + 1), ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)))
            ≤ ∑ t ∈ Finset.Ico 2 (k + 1),
                ∫ s in ((t - 1 : ℕ) : ℝ)..(t : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) :=
              Finset.sum_le_sum fun t ht ↦ (hterm_exp t ht).trans (hterm_int t ht)
          _ = ∫ s in (1 : ℝ)..(k : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) := hsum_int
          _ ≤ ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(s * (s - 1)) / (2 * (k : ℝ))) := hIoc_le_Ioi
          _ = Real.exp (1 / (8 * (k : ℝ))) *
                ∫ u in Set.Ioi (1 / 2 : ℝ), Real.exp (-u ^ 2 / (2 * (k : ℝ))) := hshift_half
          _ ≤ Real.exp (1 / (8 * (k : ℝ))) *
                Real.sqrt (Real.pi * (k : ℝ) / 2) - 1 / 2 := hprod_ub
      linarith

/-! ### Sub-Gaussian concentration: `lem:birthday` and `clm:covingcentres` -/

/-- Uniform sub-Gaussian tail bound for $\tau_1$ (`arXiv:2508.03361v1`, Section 5.2, proof of
`lem:birthday`): for all $k \ge 1$ and all real $u \ge 0$,
`ℙ[|τ_1| ≥ u] ≤ 2 exp(-u^2 / (10 k))`. -/
theorem measureReal_birthdayGap_abs_ge_le {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    (unifSeqMeasure k).real {X : ℕ → Fin k | u ≤ |(birthdayGap X 0 : ℝ)|} ≤
      2 * Real.exp (-u ^ 2 / (10 * (k : ℝ))) := by
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have habs_eq : {X : ℕ → Fin k | u ≤ |(birthdayGap X 0 : ℝ)|} =
      {X : ℕ → Fin k | u ≤ (birthdayGap X 0 : ℝ)} := by
    ext X
    simp only [Set.mem_ofPred_eq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (birthdayGap X 0))]
  rw [habs_eq]
  have htriv : ∀ {x : ℝ}, x ≤ 1 / 2 → (1 : ℝ) ≤ 2 * Real.exp (-x) := fun {x} hx ↦ by
    have hexp : Real.exp x ≤ 2 := by
      calc Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hx
        _ ≤ 1 + (1 / 2 : ℝ) / (1 - 1 / 2) := by
            linarith [exp_sub_one_le_div_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
        _ = 2 := by norm_num
    have hpos_exp : 0 < Real.exp x := Real.exp_pos x
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div hpos_exp]
    exact hexp
  by_cases hu2 : u ≤ 2
  · rw [neg_div]
    refine measureReal_le_one.trans (htriv ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · push Not at hu2
    by_cases hu3 : u ≤ 3
    · have hev2 : {X : ℕ → Fin k | u ≤ (birthdayGap X 0 : ℝ)} =
          {X : ℕ → Fin k | 2 < birthdayGap X 0} := by
        ext X
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hle
          by_contra hle2
          have hle2' : (birthdayGap X 0 : ℝ) ≤ 2 := by exact_mod_cast Nat.not_lt.mp hle2
          linarith
        · intro hgt2
          have hge3 : (3 : ℝ) ≤ (birthdayGap X 0 : ℝ) := by exact_mod_cast hgt2
          linarith
      rw [hev2]
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        rw [measureReal_birthdayGap_gt_eq_prod hk 2, Finset.prod_range_succ, Finset.prod_range_one]
        norm_num
        positivity
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        rw [neg_div]
        refine measureReal_le_one.trans (htriv ?_)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    · push Not at hu3
      let m : ℕ := Nat.ceil u - 1
      have hm_ge3 : 3 ≤ m := by
        have hceil : 3 < Nat.ceil u := Nat.lt_ceil.mpr hu3
        omega
      have hm_ge3_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
      have hm_sub : u - 1 ≤ (m : ℝ) := by
        have hceil_pos : 1 ≤ Nat.ceil u := by omega
        have hcast : (m : ℝ) = (Nat.ceil u : ℝ) - 1 := by
          dsimp only [m]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        linarith [Nat.le_ceil u]
      have hev_m : {X : ℕ → Fin k | u ≤ (birthdayGap X 0 : ℝ)} =
          {X : ℕ → Fin k | m < birthdayGap X 0} := by
        ext X
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hle
          have hceil : Nat.ceil u ≤ birthdayGap X 0 := Nat.ceil_le.mpr hle
          omega
        · intro hgt
          have hceil : Nat.ceil u ≤ birthdayGap X 0 := by omega
          exact Nat.ceil_le.mp hceil
      rw [hev_m]
      refine (measureReal_birthdayGap_gt_le_exp hk m).trans ?_
      have hquad : u ^ 2 / (10 * (k : ℝ)) ≤ (m : ℝ) * ((m : ℝ) - 1) / (2 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (u - 1) * (u - 2) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have h2 : u ^ 2 ≤ 5 * ((u - 1) * (u - 2)) := by
          nlinarith [mul_nonneg (show 0 ≤ u - 3 by linarith) (show 0 ≤ 4 * u - 3 by linarith)]
        nlinarith
      calc Real.exp (-((m : ℝ) * ((m : ℝ) - 1)) / (2 * (k : ℝ)))
          ≤ Real.exp (-u ^ 2 / (10 * (k : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have hneg : -((m : ℝ) * ((m : ℝ) - 1)) / (2 * (k : ℝ)) =
                  -((m : ℝ) * ((m : ℝ) - 1) / (2 * (k : ℝ))) := by ring
              have hneg2 : -u ^ 2 / (10 * (k : ℝ)) = -(u ^ 2 / (10 * (k : ℝ))) := by ring
              rw [hneg, hneg2]
              exact neg_le_neg hquad
        _ ≤ 2 * Real.exp (-u ^ 2 / (10 * (k : ℝ))) := by
              linarith [Real.exp_nonneg (-u ^ 2 / (10 * (k : ℝ)))]

/-- Sub-Gaussian $\psi_2$-Orlicz norm bound `‖τ_1‖_{ψ_2} ≤ √(30 k)` (`arXiv:2508.03361v1`,
Section 5.2, `main.tex` L1579). -/
theorem psiOrliczNorm_birthdayGap_le {k : ℕ} (hk : 0 < k) :
    psiOrliczNorm 2 (fun X : ℕ → Fin k ↦ (birthdayGap X 0 : ℝ)) (unifSeqMeasure k) ≤
      Real.sqrt (30 * (k : ℝ)) := by
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_pos : 0 < Real.sqrt (10 * (k : ℝ)) := by positivity
  have hcast_meas : Measurable (fun X : ℕ → Fin k ↦ (birthdayGap X 0 : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_birthdayGap k 0)
  have hbound := psiOrliczNorm_two_le_of_tail
    hcast_meas.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) hs_pos
    (fun u hu ↦ by
      rw [Real.sq_sqrt (by positivity)]
      exact measureReal_birthdayGap_abs_ge_le hk hu)
  refine hbound.trans (le_of_eq ?_)
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Universal constant `c = 1 / 1440 > 0` in the sub-Gaussian concentration bounds `lem:birthday`
and `clm:covingcentres`. -/
noncomputable def birthdayConcConst : ℝ := (1440 : ℝ)⁻¹

theorem birthdayConcConst_pos : 0 < birthdayConcConst := by
  rw [birthdayConcConst]; norm_num

/-- **Lemma `lem:birthday` (explicit constant)** (`arXiv:2508.03361v1`, Section 5.2): for all
`k ≥ 1`, `ℓ : ℕ`, and `t ≥ 0`,
`ℙ[|t_ℓ - ℓ · 𝔼[τ_1]| ≥ t] ≤ 2 exp(-t^2 / (1440 ℓ k))`. -/
theorem birthday_sum_concentration_explicit {k : ℕ} (hk : 0 < k) (ℓ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (unifSeqMeasure k).real
      {X : ℕ → Fin k |
        t ≤ |(collisionTime X ℓ : ℝ) -
          (ℓ : ℝ) * ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)|} ≤
      2 * Real.exp (-t ^ 2 / (1440 * (ℓ : ℝ) * (k : ℝ))) := by
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let μτ : ℝ := ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)
  let Z : ℕ → (ℕ → Fin k) → ℝ := fun i X ↦ (birthdayGap X i : ℝ)
  have hnat_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hZ_indep : iIndepFun Z (unifSeqMeasure k) :=
    (iIndepFun_birthdayGap hk).comp (fun _ (n : ℕ) ↦ (n : ℝ)) (fun _ ↦ hnat_meas)
  have hZ_meas : ∀ i ∈ Finset.range ℓ, AEStronglyMeasurable (Z i) (unifSeqMeasure k) :=
    fun i _ ↦ (hnat_meas.comp (measurable_birthdayGap k i)).aestronglyMeasurable
  have hZ_int : ∀ i : ℕ, ∫ X, Z i X ∂(unifSeqMeasure k) = μτ := fun i ↦
    ((identDistrib_birthdayGap hk i).comp hnat_meas).integral_eq
  have hZ_tail : ∀ i ∈ Finset.range ℓ, ∀ u : ℝ, 0 ≤ u →
      (unifSeqMeasure k).real {X | u ≤ |Z i X|} ≤
        2 * Real.exp (-u ^ 2 / (Real.sqrt (10 * (k : ℝ))) ^ 2) := by
    intro i _ u hu
    rw [Real.sq_sqrt (by positivity)]
    have hlaw_eq : (unifSeqMeasure k).real {X | u ≤ |Z i X|} =
        (unifSeqMeasure k).real {X | u ≤ |(birthdayGap X 0 : ℝ)|} := by
      have hid := (identDistrib_birthdayGap hk i).comp hnat_meas
      rw [Measure.real, Measure.real]
      change ((unifSeqMeasure k)
          (((Nat.cast : ℕ → ℝ) ∘ fun X ↦ birthdayGap X i) ⁻¹' {x : ℝ | u ≤ |x|})).toReal =
        ((unifSeqMeasure k)
          (((Nat.cast : ℕ → ℝ) ∘ fun X ↦ birthdayGap X 0) ⁻¹' {x : ℝ | u ≤ |x|})).toReal
      rw [← Measure.map_apply (hnat_meas.comp (measurable_birthdayGap k i))
          (measurableSet_le measurable_const continuous_abs.measurable),
        ← Measure.map_apply (hnat_meas.comp (measurable_birthdayGap k 0))
          (measurableSet_le measurable_const continuous_abs.measurable),
        hid.map_eq]
    rw [hlaw_eq]
    exact measureReal_birthdayGap_abs_ge_le hk hu
  have hconc := hZ_indep.measureReal_abs_sum_sub_integral_ge_le_of_tail (s := Finset.range ℓ)
    (K := 2) (σ := fun _ ↦ Real.sqrt (10 * (k : ℝ))) (by norm_num)
    (fun _ _ ↦ by positivity) hZ_meas hZ_tail ht
  have hev_eq : {X : ℕ → Fin k | t ≤ |(collisionTime X ℓ : ℝ) - (ℓ : ℝ) * μτ|} =
      {X : ℕ → Fin k | t ≤ |∑ i ∈ Finset.range ℓ, (Z i X - ∫ Y, Z i Y ∂(unifSeqMeasure k))|} := by
    ext X
    simp only [Set.mem_ofPred_eq, collisionTime_eq_sum_birthdayGap, Nat.cast_sum, hZ_int,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rfl
  rw [hev_eq]
  refine hconc.trans (le_of_eq ?_)
  have hden : 48 * (1 + (2 : ℝ)) * ∑ _ ∈ Finset.range ℓ, (Real.sqrt (10 * (k : ℝ))) ^ 2 =
      1440 * (ℓ : ℝ) * (k : ℝ) := by
    simp only [Real.sq_sqrt (by positivity : 0 ≤ 10 * (k : ℝ)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [hden]

/-- **Lemma `lem:birthday`** (`arXiv:2508.03361v1`, Section 5.2): there exists a universal
constant $c > 0$ such that for any $k \ge 1$, $\ell \in \mathbb{N}$, and $t \ge 0$,
$\mathbb{P}[|t_\ell - \ell \cdot \mathbb{E}[\tau_1]| \ge t] \le 2 \exp(-c t^2 / (\ell k))$. -/
theorem birthday_sum_concentration :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ} (_ : 0 < k) (ℓ : ℕ) {t : ℝ} (_ : 0 ≤ t),
      (unifSeqMeasure k).real
        {X : ℕ → Fin k |
          t ≤ |(collisionTime X ℓ : ℝ) -
            (ℓ : ℝ) * ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)|} ≤
        2 * Real.exp (-c * t ^ 2 / ((ℓ : ℝ) * (k : ℝ))) := by
  refine ⟨birthdayConcConst, birthdayConcConst_pos, fun {k} hk ℓ {t} ht ↦ ?_⟩
  refine (birthday_sum_concentration_explicit hk ℓ ht).trans (le_of_eq ?_)
  congr 2
  rw [birthdayConcConst]
  field_simp

/-- Measurability of `(visitTime · R).toNat` on `TemporalGraph V` for finite `V`. -/
theorem measurable_visitTime_toNat {V : Type*} [Finite V] (R : Set V) :
    Measurable (fun G : TemporalGraph V ↦ (visitTime G R).toNat) := by
  have hle_meas : ∀ T : ℕ, MeasurableSet {G : TemporalGraph V | visitTime G R ≤ (T : ℕ∞)} := by
    intro T
    let proj : TemporalGraph V → (Fin T → SimpleGraph V) := fun G i ↦ G i.1
    have hcongr : ∀ G₁ G₂ : TemporalGraph V, (∀ s < T, G₁ s = G₂ s) →
        (visitTime G₁ R ≤ (T : ℕ∞) ↔ visitTime G₂ R ≤ (T : ℕ∞)) := by
      intro G₁ G₂ hG
      simp only [visitTime_le_natCast_iff]
      refine forall_congr' fun v ↦ ?_
      have hexp : ∀ (H₁ H₂ : TemporalGraph V), (∀ s < T, H₁ s = H₂ s) →
          ExploresIn H₁ R v T → ExploresIn H₂ R v T := by
        rintro H₁ H₂ hH ⟨u, w, hw⟩
        refine ⟨u,
          { length := w.length
            verts := w.verts
            times := w.times
            start_eq := w.start_eq
            end_eq := w.end_eq
            times_lt := w.times_lt
            times_strictMono := w.times_strictMono
            adj := fun i ↦ by rw [← hH (w.times i) (w.times_lt i)]; exact w.adj i }, hw⟩
      exact ⟨hexp G₁ G₂ hG, hexp G₂ G₁ fun s hs ↦ (hG s hs).symm⟩
    have hpre : {G : TemporalGraph V | visitTime G R ≤ (T : ℕ∞)} =
        proj ⁻¹' {H : Fin T → SimpleGraph V |
          visitTime (fun s ↦ if hs : s < T then H ⟨s, hs⟩ else ⊥) R ≤ (T : ℕ∞)} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact hcongr G _ fun s hs ↦ by simp [proj, hs]
    rw [hpre]
    have hpm : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    exact hpm MeasurableSet.of_discrete
  intro s _
  have hunion : (fun G : TemporalGraph V ↦ (visitTime G R).toNat) ⁻¹' s =
      ⋃ m ∈ s, (fun G : TemporalGraph V ↦ (visitTime G R).toNat) ⁻¹' {m} := by
    ext G; simp
  rw [hunion]
  refine MeasurableSet.biUnion s.to_countable fun m _ ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have heq : (fun G : TemporalGraph V ↦ (visitTime G R).toNat) ⁻¹' {0} =
        {G : TemporalGraph V | visitTime G R ≤ (0 : ℕ∞)} ∪
          (⋃ T : ℕ, {G : TemporalGraph V | visitTime G R ≤ (T : ℕ∞)})ᶜ := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases hG : visitTime G R with
      | top => simp
      | coe n =>
        simp only [ENat.toNat_natCast, nonpos_iff_eq_zero, Nat.cast_eq_zero]
        exact ⟨Or.inl, fun h ↦ h.elim id fun hall ↦ absurd le_rfl (hall n)⟩
    rw [heq]
    exact (hle_meas 0).union (MeasurableSet.iUnion hle_meas).compl
  · have heq : (fun G : TemporalGraph V ↦ (visitTime G R).toNat) ⁻¹' {m} =
        {G : TemporalGraph V | visitTime G R ≤ (m : ℕ∞)} \
          {G : TemporalGraph V | visitTime G R ≤ ((m - 1 : ℕ) : ℕ∞)} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      cases hG : visitTime G R with
      | top => simp [Ne.symm hm0]
      | coe n =>
        simp only [ENat.toNat_natCast, Nat.cast_le]
        omega
    rw [heq]
    exact (hle_meas m).diff (hle_meas (m - 1))

/-- **Corollary `clm:covingcentres`** (`arXiv:2508.03361v1`, Section 5.2): let $S$ be a set of
$k \ge 1$ distinct $n$-vertex stars on `Fin n` with centre set $K = \mathrm{starCentres}(S)$ and
non-centres $L = [n] \setminus K$ of cardinality $\ell = |L| \ge 2$. For $\mathcal{G} \sim
(S, \mathrm{unif})$ and every $t \ge 0$,
$\mathbb{P}[|T_{\mathcal{G}}(L) - \ell \cdot \mathbb{E}[\tau_1]| \ge t + k + 1] \le
2 \exp(-c t^2 / (\ell k))$, where $c = \mathrm{birthdayConcConst} > 0$. -/
theorem visitTime_noncentres_concentration {n k : ℕ} (hk : 0 < k)
    (S : Finset (SimpleGraph (Fin n))) (hS_card : S.card = k)
    (hS_stars : ∀ F ∈ S, ∃ c : Fin n, F = starAt c)
    (hL : 2 ≤ (Finset.univ \ starCentres S).card)
    {t : ℝ} (ht : 0 ≤ t) :
    let K := starCentres S
    let L := Finset.univ \ K
    let Eτ := ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)
    (rstMeasure (uniformOnFinset S)).real
      {G : TemporalGraph (Fin n) |
        t + (k : ℝ) + 1 ≤ |((visitTime G (L : Set (Fin n))).toNat : ℝ) - (L.card : ℝ) * Eτ|} ≤
      2 * Real.exp (-birthdayConcConst * t ^ 2 / ((L.card : ℝ) * (k : ℝ))) := by
  classical
  intro K L Eτ
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hk)
  have : IsProbabilityMeasure (uniformOnFinset S) := isProbabilityMeasure_uniformOnFinset hS_ne
  have : IsProbabilityMeasure (rstMeasure (uniformOnFinset S)) :=
    inferInstanceAs (IsProbabilityMeasure (rstMeasure (uniformOnFinset S)))
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  have hn3 : 3 ≤ Fintype.card (Fin n) := by
    have hsub : K ⊆ Finset.univ := Finset.subset_univ K
    have hK_ne : K.Nonempty := by
      rcases hS_ne with ⟨F, hF⟩
      rcases hS_stars F hF with ⟨c, rfl⟩
      exact ⟨c, (mem_starCentres_iff S c).mpr hF⟩
    have hcard_univ := Finset.card_sdiff_add_card_eq_card hsub
    have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr hK_ne
    have hL' : 2 ≤ (Finset.univ \ K).card := hL
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_univ ⊢
    omega
  have hK_card : K.card = k := (card_starCentres hn3 hS_stars).trans hS_card
  let eK : Fin k ≃ K := (K.equivFinOfCardEq hK_card).symm
  let starTG : (ℕ → Fin k) → TemporalGraph (Fin n) := fun X s ↦ starAt (eK (X s)).1
  have hstar_inj : Function.Injective (fun i : Fin k ↦ starAt (eK i).1) := fun i j hEq ↦
    eK.injective (Subtype.ext (starAt_injective hn3 hEq))
  have himg_S : (Finset.univ.image fun i : Fin k ↦ starAt (eK i).1) = S := by
    rw [← image_starAt_starCentres hS_stars]
    ext F
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨(eK i).1, (eK i).2, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨eK.symm ⟨c, hc⟩, by simp⟩
  have hunif_map : (uniformOnFinset (Finset.univ : Finset (Fin k))).map
      (fun i : Fin k ↦ starAt (eK i).1) = uniformOnFinset S := by
    ext B _
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      uniformOnFinset_apply, uniformOnFinset_apply, ← himg_S,
      Finset.card_image_of_injective _ hstar_inj]
    congr 1
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hstar_inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hi : starAt (eK i).1 ∈ B <;> simp [Set.indicator, hi]
  have hmap_tg : (unifSeqMeasure k).map starTG = rstMeasure (uniformOnFinset S) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
      isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
    rw [unifSeqMeasure, unifBoxMeasure_def, rstMeasure_def, ← hunif_map]
    simpa [starTG] using
      Measure.infinitePi_map_pi
        (μ := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))
        (f := fun _ (i : Fin k) ↦ starAt (eK i).1) (fun _ ↦ measurable_of_countable _)
  have hstarTG_meas : Measurable starTG := Measurable.of_eval fun s ↦
    (measurable_of_countable (fun i : Fin k ↦ starAt (eK i).1)).comp (measurable_pi_apply s)
  let Ev : Set (TemporalGraph (Fin n)) :=
    {G | t + (k : ℝ) + 1 ≤ |((visitTime G (L : Set (Fin n))).toNat : ℝ) - (L.card : ℝ) * Eτ|}
  have hEv_meas : MeasurableSet Ev := by
    have hnat_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
    have hmeas_fn : Measurable (fun G : TemporalGraph (Fin n) ↦
        |((visitTime G (L : Set (Fin n))).toNat : ℝ) - (L.card : ℝ) * Eτ|) :=
      continuous_abs.measurable.comp
        ((hnat_meas.comp (measurable_visitTime_toNat (L : Set (Fin n)))).sub_const _)
    exact hmeas_fn measurableSet_Ici
  have hpull : (rstMeasure (uniformOnFinset S)).real Ev =
      (unifSeqMeasure k).real (starTG ⁻¹' Ev) := by
    rw [Measure.real, Measure.real, ← hmap_tg, Measure.map_apply hstarTG_meas hEv_meas]
  have hsub_ev : starTG ⁻¹' Ev ⊆
      {X : ℕ → Fin k | t ≤ |(collisionTime X L.card : ℝ) - (L.card : ℝ) * Eτ|} := by
    intro X hX
    simp only [Set.mem_preimage, Ev, Set.mem_ofPred_eq] at hX ⊢
    let Y : ℕ → K := fun s ↦ eK (X s)
    have hbounds := visitTime_noncentres_bounds K (starTG X) Y (fun _ ↦ rfl) hL
    have hcol_eq1 : collisionTime Y (L.card - 1) = collisionTime X (L.card - 1) :=
      collisionTime_comp_injective eK.injective (L.card - 1)
    have hcol_eq2 : collisionTime Y L.card = collisionTime X L.card :=
      collisionTime_comp_injective eK.injective L.card
    rw [hcol_eq1] at hbounds
    rw [hcol_eq2] at hbounds
    have hfin_vt : visitTime (starTG X) (L : Set (Fin n)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbounds.2
    have hvt_lo : collisionTime X (L.card - 1) ≤ (visitTime (starTG X) (L : Set (Fin n))).toNat :=
      Nat.cast_le.mp (hbounds.1.trans_eq (ENat.natCast_toNat hfin_vt).symm)
    have hvt_hi : (visitTime (starTG X) (L : Set (Fin n))).toNat ≤ collisionTime X L.card :=
      ENat.toNat_le_of_le_natCast hbounds.2
    have hL_ge2 : 2 ≤ L.card := hL
    have hgap : collisionTime X L.card - collisionTime X (L.card - 1) ≤ k + 1 := by
      have hL1 : L.card - 1 + 1 = L.card := Nat.sub_add_cancel (by omega)
      have hg := birthdayGap_le_card_add_one X (L.card - 1)
      rw [birthdayGap_def, hL1, Fintype.card_fin] at hg
      exact hg
    have hdiff_nat : collisionTime X L.card - (visitTime (starTG X) (L : Set (Fin n))).toNat ≤
        k + 1 := by omega
    have hdiff_real : |((visitTime (starTG X) (L : Set (Fin n))).toNat : ℝ) -
        (collisionTime X L.card : ℝ)| ≤ (k : ℝ) + 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hvt_hi))]
      have hcast : ((collisionTime X L.card -
          (visitTime (starTG X) (L : Set (Fin n))).toNat : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdiff_nat
      rw [Nat.cast_sub hvt_hi, Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have htri : |((visitTime (starTG X) (L : Set (Fin n))).toNat : ℝ) - (L.card : ℝ) * Eτ| ≤
        (k : ℝ) + 1 + |(collisionTime X L.card : ℝ) - (L.card : ℝ) * Eτ| := by
      calc |((visitTime (starTG X) (L : Set (Fin n))).toNat : ℝ) - (L.card : ℝ) * Eτ|
          = |(((visitTime (starTG X) (L : Set (Fin n))).toNat : ℝ) - (collisionTime X L.card : ℝ)) +
              ((collisionTime X L.card : ℝ) - (L.card : ℝ) * Eτ)| := by ring_nf
        _ ≤ |((visitTime (starTG X) (L : Set (Fin n))).toNat : ℝ) - (collisionTime X L.card : ℝ)| +
              |(collisionTime X L.card : ℝ) - (L.card : ℝ) * Eτ| := abs_add_le _ _
        _ ≤ (k : ℝ) + 1 + |(collisionTime X L.card : ℝ) - (L.card : ℝ) * Eτ| := by linarith
    linarith
  rw [hpull]
  refine (measureReal_mono hsub_ev).trans ?_
  refine (birthday_sum_concentration_explicit hk L.card ht).trans (le_of_eq ?_)
  congr 2
  rw [birthdayConcConst]
  field_simp

end Papers.arxiv_2508_03361
