module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.ProcessCoupling
public import Papers.arxiv_2510_15473.ProcessProperties

import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Equal-Law Transfer, Semigroup Restart, and Shift Invariance

Formalizes congruence, semigroup restart, equal-law process transfer between `hsRun` and
`standardRun`, and shift/product invariance for `(τ_g, τ_l)`-good matching sequences and fair coin
processes (`arXiv:2510.15473v1`). All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_15473

section ProcessLawsAndShiftInvariance

private lemma measure_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Bool} (hm : Measurable f)
    (hf : P.real {ω | f ω = true} = 1 / 2) (b : Bool) : P {ω | f ω = b} = (1 / 2 : ℝ≥0∞) := by
  have hr : P.real {ω | f ω = b} = 1 / 2 := by
    cases b
    · rw [show {ω | f ω = false} = (f ⁻¹' {true})ᶜ by ext; simp,
        measureReal_compl (hm (MeasurableSet.singleton true)), probReal_univ]
      change 1 - P.real {ω | f ω = true} = 1 / 2; rw [hf]; norm_num
    · exact hf
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def, hr,
    ENNReal.ofReal_div_of_pos two_pos]; norm_num

private lemma indepFun_prod_pair {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → β₁}
    {Y₂ : Ω → β₂} (mX₁ : Measurable X₁) (mX₂ : Measurable X₂) (mY₁ : Measurable Y₁)
    (mY₂ : Measurable Y₂) (hX : IndepFun X₁ X₂ P) (hY : IndepFun Y₁ Y₂ P)
    (hXY : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P) :
    IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P := by
  let R₁ := Set.image2 (fun A B ↦ X₁ ⁻¹' A ∩ Y₁ ⁻¹' B) {A | MeasurableSet A} {B | MeasurableSet B}
  let R₂ := Set.image2 (fun C D ↦ X₂ ⁻¹' C ∩ Y₂ ⁻¹' D) {C | MeasurableSet C} {D | MeasurableSet D}
  have hp₁ : IsPiSystem R₁ := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, by ext; simp; tauto⟩
  have hp₂ : IsPiSystem R₂ := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, by ext; simp; tauto⟩
  have hg₁ : MeasurableSpace.comap (fun ω ↦ (X₁ ω, Y₁ ω)) inferInstance =
      MeasurableSpace.generateFrom R₁ := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]; congr 1; ext S
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, h1⟩, h2⟩ ↦ ⟨a, ha, b, hb, by rw [← h1] at h2; exact h2⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a ×ˢ b, ⟨a, ha, b, hb, rfl⟩, h⟩⟩
  have hg₂ : MeasurableSpace.comap (fun ω ↦ (X₂ ω, Y₂ ω)) inferInstance =
      MeasurableSpace.generateFrom R₂ := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]; congr 1; ext S
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, h1⟩, h2⟩ ↦ ⟨a, ha, b, hb, by rw [← h1] at h2; exact h2⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a ×ˢ b, ⟨a, ha, b, hb, rfl⟩, h⟩⟩
  refine IndepSets.indep (mX₁.prodMk mY₁).comap_le (mX₂.prodMk mY₂).comap_le hp₁ hp₂ hg₁ hg₂ <|
    (IndepSets_iff _ _ _).mpr ?_
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  have h1 := (hXY.comp measurable_fst measurable_fst).measure_inter_preimage_eq_mul A₁ B₁ hA₁ hB₁
  have h2 := (hXY.comp measurable_snd measurable_snd).measure_inter_preimage_eq_mul A₂ B₂ hA₂ hB₂
  dsimp only [Function.comp_def] at h1 h2
  rw [Set.inter_inter_inter_comm,
    show X₁ ⁻¹' A₁ ∩ X₂ ⁻¹' A₂ = (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (A₁ ×ˢ A₂) from rfl,
    show Y₁ ⁻¹' B₁ ∩ Y₂ ⁻¹' B₂ = (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (B₁ ×ˢ B₂) from rfl,
    hXY.measure_inter_preimage_eq_mul (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (hA₁.prod hA₂) (hB₁.prod hB₂),
    show (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (A₁ ×ˢ A₂) = X₁ ⁻¹' A₁ ∩ X₂ ⁻¹' A₂ from rfl,
    show (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (B₁ ×ˢ B₂) = Y₁ ⁻¹' B₁ ∩ Y₂ ⁻¹' B₂ from rfl,
    hX.measure_inter_preimage_eq_mul A₁ A₂ hA₁ hA₂, hY.measure_inter_preimage_eq_mul B₁ B₂ hB₁ hB₂,
    mul_mul_mul_comm, ← h1, ← h2]

/-- Congruence of `hsRun` for sequences agreeing on rounds `1 ≤ s ≤ t`. -/
theorem hsRun_congr_pos {V T : Type*} [Fintype T] {G : SimpleGraph V}
    {M₁ M₂ : ℕ → Subgraph G} {hM₁ : ∀ t, (M₁ t).IsMatching} {hM₂ : ∀ t, (M₂ t).IsMatching}
    {c₁ c₂ : ℕ → Sym2 V → ℕ → Bool} (cfg₀ : TokenConfig V T) {t : ℕ}
    (hM : ∀ s, 1 ≤ s → s ≤ t → M₁ s = M₂ s) (hc : ∀ s, 1 ≤ s → s ≤ t → c₁ s = c₂ s) :
    hsRun M₁ hM₁ c₁ cfg₀ t = hsRun M₂ hM₂ c₂ cfg₀ t := by
  have hs (A B : Subgraph G) (hA : A.IsMatching) (hB : B.IsMatching) (hAB : A = B) {u v}
      (huv : u = v) (cfg : TokenConfig V T) : hsStep A hA u cfg = hsStep B hB v cfg := by
    subst hAB huv; rfl
  induction t with | zero => simp [hsRun_zero] | succ t ih =>
    rw [hsRun_succ, hsRun_succ,
      ih (fun s h1 h2 ↦ hM s h1 (by omega)) (fun s h1 h2 ↦ hc s h1 (by omega))]
    exact hs _ _ _ _ (hM (t + 1) (by omega) le_rfl) (hc (t + 1) (by omega) le_rfl) _

/-- Congruence of `standardRun` for sequences agreeing on rounds `1 ≤ s ≤ t`. -/
theorem standardRun_congr_pos {V : Type*} {G : SimpleGraph V}
    {M₁ M₂ : ℕ → Subgraph G} {hM₁ : ∀ t, (M₁ t).IsMatching} {hM₂ : ∀ t, (M₂ t).IsMatching}
    {c₁ c₂ : ℕ → Sym2 V → Bool} (x₀ : V → ℕ) {t : ℕ}
    (hM : ∀ s, 1 ≤ s → s ≤ t → M₁ s = M₂ s) (hc : ∀ s, 1 ≤ s → s ≤ t → c₁ s = c₂ s) :
    standardRun M₁ hM₁ c₁ x₀ t = standardRun M₂ hM₂ c₂ x₀ t := by
  have hs (A B : Subgraph G) (hA : A.IsMatching) (hB : B.IsMatching) (hAB : A = B) {u v}
      (huv : u = v) x : standardStep A hA u x = standardStep B hB v x := by subst hAB huv; rfl
  induction t with | zero => simp [standardRun_zero] | succ t ih =>
    rw [standardRun_succ, standardRun_succ,
      ih (fun s h1 h2 ↦ hM s h1 (by omega)) (fun s h1 h2 ↦ hc s h1 (by omega))]
    exact hs _ _ _ _ (hM (t + 1) (by omega) le_rfl) (hc (t + 1) (by omega) le_rfl) _

/-- Restart / semigroup property of `hsRun` at round `t₀`. -/
theorem hsRun_add {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool) (cfg₀ : TokenConfig V T)
    (t₀ k : ℕ) : hsRun M hM coins cfg₀ (t₀ + k) =
      hsRun (fun s ↦ M (t₀ + s)) (fun s ↦ hM (t₀ + s)) (fun s ↦ coins (t₀ + s))
        (hsRun M hM coins cfg₀ t₀) k := by
  induction k with | zero => simp [hsRun_zero] | succ k ih =>
    rw [← Nat.add_assoc, hsRun_succ, hsRun_succ, ih, Nat.add_assoc]

/-- Restart / semigroup property of `standardRun` at round `t₀`. -/
theorem standardRun_add {V : Type*} {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool) (x₀ : V → ℕ) (t₀ k : ℕ) :
    standardRun M hM coins x₀ (t₀ + k) = standardRun (fun s ↦ M (t₀ + s))
      (fun s ↦ hM (t₀ + s)) (fun s ↦ coins (t₀ + s)) (standardRun M hM coins x₀ t₀) k := by
  induction k with | zero => simp [standardRun_zero] | succ k ih =>
    rw [← Nat.add_assoc, standardRun_succ, standardRun_succ, ih, Nat.add_assoc]

private lemma map_sCoins_eq_fairStdCoinPi {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {sCoins : ℕ → Sym2 V → Ω → Bool}
    (hm : ∀ t e, Measurable (sCoins t e))
    (hf : ∀ t e, P.real {ω | sCoins t e ω = true} = 1 / 2)
    (hi : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P) :
    P.map (fun ω (p : ℕ × Sym2 V) ↦ sCoins p.1 p.2 ω) = fairStdCoinPi V := by
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun (p : ℕ × Sym2 V) ω ↦ sCoins p.1 p.2 ω) fun p ↦ hm p.1 p.2).mp hi
  rw [fairStdCoinPi_def, h]; congr 1; funext ⟨t, e⟩; refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply (hm t e) (MeasurableSet.singleton b), fairCoinHalf_singleton, ← one_div]
  exact measure_eq_half (hm t e) (hf t e) b

private lemma map_M_sCoins_eq_prod {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hmM : ∀ t, Measurable (M t))
    {sCoins : ℕ → Sym2 V → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hs : IsFairStandardCoinProcess M sCoins P) :
    P.map (fun ω ↦ (fun t ↦ M t ω, fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2 ω)) =
      (P.map (fun ω t ↦ M t ω)).prod (fairStdCoinPi V) := by
  obtain ⟨hsm, hsf, hsi, hsM⟩ := (isFairStandardCoinProcess_iff _ _ _).mp hs
  rw [← map_sCoins_eq_fairStdCoinPi hsm hsf hsi]
  exact (hsM.comp (φ := id) (ψ := fun (f : ℕ → Sym2 V → Bool) (p : ℕ × Sym2 V) ↦ f p.1 p.2)
      measurable_id (measurable_pi_iff.2 fun (p : ℕ × Sym2 V) ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))).map_prod_eq_prod_map_map
    (measurable_pi_iff.2 hmM).aemeasurable
    (measurable_pi_iff.2 fun (p : ℕ × Sym2 V) ↦ hsm p.1 p.2).aemeasurable

/-- Equal-law transfer: if `M₁` and `M₂` have the same distribution, `(hsRun ...).load` under
`(M₁, coins₁)` has the exact same process distribution as `standardRun` under `(M₂, sCoins₂)`. -/
theorem hsRun_load_map_eq_standardRun_map {V T Ω₁ Ω₂ : Type*} [Finite V] [Fintype T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (M₁ : ℕ → Ω₁ → Subgraph G) (hM₁ : ∀ t ω, (M₁ t ω).IsMatching) (hmM₁ : ∀ t, Measurable (M₁ t))
    (coins₁ : ℕ → Sym2 V → ℕ → Ω₁ → Bool) {P₁ : Measure Ω₁}
    (hc₁ : IsFairCoinProcess M₁ coins₁ P₁) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    (M₂ : ℕ → Ω₂ → Subgraph G) (hM₂ : ∀ t ω, (M₂ t ω).IsMatching) (hmM₂ : ∀ t, Measurable (M₂ t))
    (sCoins₂ : ℕ → Sym2 V → Ω₂ → Bool) {P₂ : Measure Ω₂}
    (hs₂ : IsFairStandardCoinProcess M₂ sCoins₂ P₂)
    (hlaw : P₁.map (fun ω t ↦ M₁ t ω) = P₂.map (fun ω t ↦ M₂ t ω)) :
    P₁.map (fun ω t ↦ (hsRun (fun s ↦ M₁ s ω) (fun s ↦ hM₁ s ω)
        (fun s e h ↦ coins₁ s e h ω) cfg₀ t).load) =
      P₂.map (fun ω t ↦ standardRun (fun s ↦ M₂ s ω) (fun s ↦ hM₂ s ω)
        (fun s e ↦ sCoins₂ s e ω) cfg₀.load t) := by
  classical
  have := Fintype.ofFinite V
  have := ((isFairCoinProcess_iff _ _ _).mp hc₁).2.2.1.isProbabilityMeasure
  have := ((isFairStandardCoinProcess_iff _ _ _).mp hs₂).2.2.1.isProbabilityMeasure
  have hs₁ := isFairStandardCoinProcess_coupled M₁ hM₁ hmM₁ coins₁ cfg₀ hc₁
  let res t (x : (ℕ → Subgraph G) × (ℕ × Sym2 V → Bool)) :
      (Fin (t + 1) → Subgraph G) × (Fin (t + 1) × Sym2 V → Bool) :=
    (fun i ↦ x.1 i.1, fun i ↦ x.2 (i.1.1, i.2))
  let ψ t (y : (Fin (t + 1) → Subgraph G) × (Fin (t + 1) × Sym2 V → Bool)) : V → ℕ :=
    if h : ∀ i, (y.1 i).IsMatching then standardRun (fun s ↦ if hs : s ≤ t then
        y.1 ⟨s, Nat.lt_succ_of_le hs⟩ else y.1 ⟨0, Nat.zero_lt_succ _⟩)
      (fun s ↦ by split_ifs <;> exact h _)
      (fun s e ↦ if hs : s ≤ t then y.2 (⟨s, Nat.lt_succ_of_le hs⟩, e) else false)
      cfg₀.load t else 0
  let Φ (x : (ℕ → Subgraph G) × (ℕ × Sym2 V → Bool)) (t : ℕ) : V → ℕ := ψ t (res t x)
  let hψ t : Measurable (ψ t) :=
    have : Finite ((Fin (t + 1) → Subgraph G) × (Fin (t + 1) × Sym2 V → Bool)) := inferInstance
    fun _ _ ↦ (Set.toFinite _).measurableSet
  let hres t : Measurable (res t) :=
    (measurable_pi_iff.2 fun (i : Fin (t + 1)) ↦
      (measurable_pi_apply i.1).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun (i : Fin (t + 1) × Sym2 V) ↦
        (measurable_pi_apply (i.1.1, i.2)).comp measurable_snd)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun t ↦ (hψ t).comp (hres t)
  have hΦ_eq (m : ℕ → Subgraph G) (hm : ∀ s, (m s).IsMatching) c t :
      Φ (m, c) t = standardRun m hm (fun s e ↦ c (s, e)) cfg₀.load t := by
    dsimp only [Φ, ψ, res]; split_ifs with h
    · exact standardRun_congr_pos cfg₀.load (fun s _ hs ↦ by simp [hs])
        (fun s _ hs ↦ funext fun e ↦ by simp [hs])
    · exact absurd (fun (i : Fin (t + 1)) ↦ hm i.1) h
  have h1 : (fun ω t ↦ (hsRun (fun s ↦ M₁ s ω) (fun s ↦ hM₁ s ω)
        (fun s e h ↦ coins₁ s e h ω) cfg₀ t).load) =
      Φ ∘ (fun ω ↦
        (fun t ↦ M₁ t ω, fun p ↦ coupledStandardCoins M₁ hM₁ coins₁ cfg₀ p.1 p.2 ω)) := by
    ext ω t v; rw [hsRun_load_eq_standardRun_coupled M₁ hM₁ coins₁ hvalid ω t]
    exact congrFun (hΦ_eq (fun s ↦ M₁ s ω) (fun s ↦ hM₁ s ω)
      (fun p ↦ coupledStandardCoins M₁ hM₁ coins₁ cfg₀ p.1 p.2 ω) t).symm v
  have h2 : (fun ω t ↦ standardRun (fun s ↦ M₂ s ω) (fun s ↦ hM₂ s ω)
        (fun s e ↦ sCoins₂ s e ω) cfg₀.load t) =
      Φ ∘ (fun ω ↦ (fun t ↦ M₂ t ω, fun p ↦ sCoins₂ p.1 p.2 ω)) := by
    ext ω t v
    exact congrFun (hΦ_eq (fun s ↦ M₂ s ω) (fun s ↦ hM₂ s ω)
      (fun p ↦ sCoins₂ p.1 p.2 ω) t).symm v
  rw [h1, h2, ← Measure.map_map hΦ ((measurable_pi_iff.2 hmM₁).prodMk (measurable_pi_iff.2 fun p ↦
      ((isFairStandardCoinProcess_iff _ _ _).mp hs₁).1 p.1 p.2)),
    ← Measure.map_map hΦ ((measurable_pi_iff.2 hmM₂).prodMk (measurable_pi_iff.2 fun p ↦
      ((isFairStandardCoinProcess_iff _ _ _).mp hs₂).1 p.1 p.2)),
    map_M_sCoins_eq_prod hmM₁ hs₁, map_M_sCoins_eq_prod hmM₂ hs₂, hlaw]

/-- Fixed-matching specialization of `hsRun_load_map_eq_standardRun_map`. -/
theorem hsRun_load_map_eq_standardRun_map_fixed {V T Ω₁ Ω₂ : Type*} [Finite V] [Fintype T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins₁ : ℕ → Sym2 V → ℕ → Ω₁ → Bool) {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    (hc₁_m : ∀ t e h, Measurable (coins₁ t e h))
    (hc₁_f : ∀ t e h, P₁.real {ω | coins₁ t e h ω = true} = 1 / 2)
    (hc₁_i : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins₁ p.1 p.2.1 p.2.2) P₁)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    (sCoins₂ : ℕ → Sym2 V → Ω₂ → Bool) {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (hs₂_m : ∀ t e, Measurable (sCoins₂ t e))
    (hs₂_f : ∀ t e, P₂.real {ω | sCoins₂ t e ω = true} = 1 / 2)
    (hs₂_i : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins₂ p.1 p.2) P₂) :
    P₁.map (fun ω t ↦ (hsRun M hM (fun s e h ↦ coins₁ s e h ω) cfg₀ t).load) =
      P₂.map (fun ω t ↦ standardRun M hM (fun s e ↦ sCoins₂ s e ω) cfg₀.load t) := by
  let _ : MeasurableSpace (Subgraph G) := ⊤
  exact hsRun_load_map_eq_standardRun_map (fun t _ ↦ M t) (fun t _ ↦ hM t)
    (fun _ ↦ measurable_const)
    coins₁ ((isFairCoinProcess_iff _ _ _).mpr ⟨hc₁_m, hc₁_f, hc₁_i, indepFun_const_left _ _⟩)
    cfg₀ hvalid (fun t _ ↦ M t) (fun t _ ↦ hM t) (fun _ ↦ measurable_const) sCoins₂
    ((isFairStandardCoinProcess_iff _ _ _).mpr ⟨hs₂_m, hs₂_f, hs₂_i, indepFun_const_left _ _⟩)
    (by simp [Measure.map_const])

/-- Shift invariance of marginal `(τ_g, τ_l)`-goodness. -/
theorem IsMarginallyGoodMatchingSeq.shift {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω}
    (h : IsMarginallyGoodMatchingSeq M τg τl P) (t₀ : ℕ) :
    IsMarginallyGoodMatchingSeq (fun s ↦ M (t₀ + s)) τg τl P := by
  obtain ⟨h1, h2⟩ := (isMarginallyGoodMatchingSeq_iff M τg τl P).mp h
  have hsh ω a b : matrixProd (fun s ↦ balancingMatrix (M (t₀ + s) ω)) a b =
      matrixProd (fun s ↦ balancingMatrix (M s ω)) (t₀ + a) (t₀ + b) :=
    matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) t₀ a b
  refine (isMarginallyGoodMatchingSeq_iff _ τg τl P).mpr ⟨fun t ↦ ?_, fun t u ↦ ?_⟩
  · simp_rw [hsh, ← Nat.add_assoc]; exact h1 (t₀ + t)
  · simp_rw [hsh, ← Nat.add_assoc]; exact h2 (t₀ + t) u

/-- Shift invariance of `(τ_g, τ_l)`-good matching sequences. -/
theorem IsGoodMatchingSeq.shift {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω}
    [MeasurableSpace (Subgraph G)] (h : IsGoodMatchingSeq M τg τl P) (t₀ : ℕ) :
    IsGoodMatchingSeq (fun s ↦ M (t₀ + s)) τg τl P := by
  obtain ⟨hmarg, hind, hmatch, hmeas⟩ := (isGoodMatchingSeq_iff M τg τl P).mp h
  exact (isGoodMatchingSeq_iff _ τg τl P).mpr ⟨hmarg.shift t₀,
    hind.precomp (add_right_injective t₀), fun t ω ↦ hmatch (t₀ + t) ω, fun t ↦ hmeas (t₀ + t)⟩

/-- Lifting `(τ_g, τ_l)`-goodness from `P` to the left factor of `P.prod ν`. -/
theorem IsGoodMatchingSeq.prod_left {V Ω Ω' : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω} (ν : Measure Ω')
    [IsProbabilityMeasure ν] (h : IsGoodMatchingSeq M τg τl P) :
    IsGoodMatchingSeq (fun s (p : Ω × Ω') ↦ M s p.1) τg τl (P.prod ν) := by
  obtain ⟨hmarg, hind, hmatch, hmeas⟩ := (isGoodMatchingSeq_iff M τg τl P).mp h
  obtain ⟨h1, h2⟩ := (isMarginallyGoodMatchingSeq_iff M τg τl P).mp hmarg
  have := hind.isProbabilityMeasure
  have hfst (S : Set Ω) : P.real S = (P.prod ν).real (Prod.fst ⁻¹' S) := by
    rw [Measure.real_def, Measure.real_def, show Prod.fst ⁻¹' S = S ×ˢ Set.univ by ext ⟨a, b⟩; simp,
      Measure.prod_prod, measure_univ, mul_one]
  have hind' : iIndepFun (fun s (p : Ω × Ω') ↦ M s p.1) (P.prod ν) :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S {sets} hS ↦ by
      rw [show (⋂ i ∈ S, (fun p : Ω × Ω' ↦ M i p.1) ⁻¹' sets i) =
          Prod.fst ⁻¹' (⋂ i ∈ S, M i ⁻¹' sets i) by ext; simp,
        measurePreserving_fst.measure_preimage
          (Finset.measurableSet_biInter _ fun i hi ↦ hmeas i (hS i hi)).nullMeasurableSet,
        iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind S hS]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [show (fun p : Ω × Ω' ↦ M i p.1) ⁻¹' sets i = Prod.fst ⁻¹' (M i ⁻¹' sets i) from rfl,
          measurePreserving_fst.measure_preimage (hmeas i (hS i hi)).nullMeasurableSet]
  refine (isGoodMatchingSeq_iff _ τg τl (P.prod ν)).mpr
    ⟨(isMarginallyGoodMatchingSeq_iff _ _ _ _).mpr ⟨fun t ↦ ?_, fun t u ↦ ?_⟩,
    hind', fun t p ↦ hmatch t p.1, fun t ↦ (hmeas t).comp measurable_fst⟩
  · have ht := h1 t; rwa [hfst] at ht
  · have hu := h2 t u; rwa [hfst] at hu

/-- Shift invariance of `IsFairCoinProcess`. -/
theorem IsFairCoinProcess.shift {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} (h : IsFairCoinProcess M coins P)
    (t₀ : ℕ) : IsFairCoinProcess (fun s ↦ M (t₀ + s)) (fun s ↦ coins (t₀ + s)) P := by
  obtain ⟨hm, hf, hi, hMF⟩ := (isFairCoinProcess_iff M coins P).mp h
  exact (isFairCoinProcess_iff _ _ P).mpr ⟨fun s e h' ↦ hm (t₀ + s) e h',
    fun s e h' ↦ hf (t₀ + s) e h',
    hi.precomp (g := fun p : ℕ × Sym2 V × ℕ ↦ (t₀ + p.1, p.2)) fun p₁ p₂ hp ↦ by
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at hp; exact Prod.ext (by omega) hp.2,
    hMF.comp (φ := fun (g : ℕ → Subgraph G) s ↦ g (t₀ + s))
      (ψ := fun (f : ℕ → Sym2 V → ℕ → Bool) s e h' ↦ f (t₀ + s) e h')
      (measurable_pi_iff.2 fun s ↦ measurable_pi_apply (t₀ + s))
      (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun h' ↦
        (measurable_pi_apply h').comp
          ((measurable_pi_apply e).comp (measurable_pi_apply (t₀ + s))))⟩

/-- Shift invariance of `IsFairStandardCoinProcess`. -/
theorem IsFairStandardCoinProcess.shift {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    {sCoins : ℕ → Sym2 V → Ω → Bool} {P : Measure Ω} (h : IsFairStandardCoinProcess M sCoins P)
    (t₀ : ℕ) : IsFairStandardCoinProcess (fun s ↦ M (t₀ + s)) (fun s ↦ sCoins (t₀ + s)) P := by
  obtain ⟨hm, hf, hi, hMF⟩ := (isFairStandardCoinProcess_iff M sCoins P).mp h
  exact (isFairStandardCoinProcess_iff _ _ P).mpr ⟨fun s e ↦ hm (t₀ + s) e,
    fun s e ↦ hf (t₀ + s) e,
    hi.precomp (g := fun p : ℕ × Sym2 V ↦ (t₀ + p.1, p.2)) fun p₁ p₂ hp ↦ by
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at hp; exact Prod.ext (by omega) hp.2,
    hMF.comp (φ := fun (g : ℕ → Subgraph G) s ↦ g (t₀ + s))
      (ψ := fun (f : ℕ → Sym2 V → Bool) s e ↦ f (t₀ + s) e)
      (measurable_pi_iff.2 fun s ↦ measurable_pi_apply (t₀ + s))
      (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦
        (measurable_pi_apply e).comp (measurable_pi_apply (t₀ + s)))⟩

private lemma indepFun_past_future_aux {V Ω γ : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G} {P : Measure Ω}
    (hmM : ∀ t, Measurable (M t)) (hiM : iIndepFun M P) {c : ℕ → γ → Ω → Bool}
    (hmc : ∀ t k, Measurable (c t k)) (hic : iIndepFun (fun p : ℕ × γ ↦ c p.1 p.2) P)
    (hMc : IndepFun (fun ω t ↦ M t ω) (fun ω t k ↦ c t k ω) P) (t₀ : ℕ) :
    IndepFun
      (fun ω ↦ (fun s : Fin (t₀ + 1) ↦ M s.1 ω, fun (s : Fin (t₀ + 1)) k ↦ c s.1 k ω))
      (fun ω ↦ (fun s : ℕ ↦ M (t₀ + s + 1) ω, fun (s : ℕ) k ↦ c (t₀ + s + 1) k ω)) P := by
  have := hiM.isProbabilityMeasure
  let S₁ : Set ℕ := {s | s ≤ t₀}; let S₂ : Set ℕ := {s | t₀ + 1 ≤ s}
  have hM_pf : IndepFun (fun ω (s : Fin (t₀ + 1)) ↦ M s.1 ω) (fun ω (s : ℕ) ↦ M (t₀ + s + 1) ω) P :=
    (hiM.indepFun_set S₁ S₂ (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [S₁, S₂, Set.mem_ofPred_eq] at h1 h2; omega) hmM).comp
      (φ := fun (g : S₁ → Subgraph G) (s : Fin (t₀ + 1)) ↦ g ⟨s.1, Nat.le_of_lt_succ s.isLt⟩)
      (ψ := fun (g : S₂ → Subgraph G) (s : ℕ) ↦ g ⟨t₀ + s + 1, by change t₀ + 1 ≤ _; omega⟩)
      (measurable_pi_iff.2 fun (s : Fin (t₀ + 1)) ↦
        measurable_pi_apply (⟨s.1, Nat.le_of_lt_succ s.isLt⟩ : S₁))
      (measurable_pi_iff.2 fun (s : ℕ) ↦
        measurable_pi_apply (⟨t₀ + s + 1, by change t₀ + 1 ≤ _; omega⟩ : S₂))
  let T₁ : Set (ℕ × γ) := {p | p.1 ≤ t₀}; let T₂ : Set (ℕ × γ) := {p | t₀ + 1 ≤ p.1}
  have hc_pf : IndepFun (fun ω (s : Fin (t₀ + 1)) k ↦ c s.1 k ω)
      (fun ω (s : ℕ) k ↦ c (t₀ + s + 1) k ω) P :=
    (hic.indepFun_set T₁ T₂ (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [T₁, T₂, Set.mem_ofPred_eq] at h1 h2; omega) fun p ↦ hmc p.1 p.2).comp
      (φ := fun (g : T₁ → Bool) (s : Fin (t₀ + 1)) k ↦ g ⟨(s.1, k), Nat.le_of_lt_succ s.isLt⟩)
      (ψ := fun (g : T₂ → Bool) (s : ℕ) k ↦ g ⟨(t₀ + s + 1, k), by change t₀ + 1 ≤ _; omega⟩)
      (measurable_pi_iff.2 fun (s : Fin (t₀ + 1)) ↦ measurable_pi_iff.2 fun (k : γ) ↦
        measurable_pi_apply (⟨(s.1, k), Nat.le_of_lt_succ s.isLt⟩ : T₁))
      (measurable_pi_iff.2 fun (s : ℕ) ↦ measurable_pi_iff.2 fun (k : γ) ↦
        measurable_pi_apply (⟨(t₀ + s + 1, k), by change t₀ + 1 ≤ _; omega⟩ : T₂))
  have hM_c : IndepFun (fun ω ↦ (fun s : Fin (t₀ + 1) ↦ M s.1 ω, fun s : ℕ ↦ M (t₀ + s + 1) ω))
      (fun ω ↦ (fun (s : Fin (t₀ + 1)) k ↦ c s.1 k ω, fun (s : ℕ) k ↦ c (t₀ + s + 1) k ω)) P :=
    hMc.comp ((measurable_pi_iff.2 fun (s : Fin (t₀ + 1)) ↦ measurable_pi_apply s.1).prodMk
        (measurable_pi_iff.2 fun (s : ℕ) ↦ measurable_pi_apply (t₀ + s + 1)))
      ((measurable_pi_iff.2 fun (s : Fin (t₀ + 1)) ↦ measurable_pi_apply s.1).prodMk
        (measurable_pi_iff.2 fun (s : ℕ) ↦ measurable_pi_apply (t₀ + s + 1)))
  exact indepFun_prod_pair (measurable_pi_iff.2 fun s ↦ hmM s.1)
    (measurable_pi_iff.2 fun s ↦ hmM (t₀ + s + 1))
    (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun k ↦ hmc s.1 k)
    (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun k ↦ hmc (t₀ + s + 1) k) hM_pf hc_pf hM_c

/-- Independence of past `(M, coins)` up to round `t₀` and future `(M, coins)` after round `t₀`. -/
theorem indepFun_past_future_of_goodMatchingSeq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω}
    (hM : IsGoodMatchingSeq M τg τl P) {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    (hc : IsFairCoinProcess M coins P) (t₀ : ℕ) :
    IndepFun
      (fun ω ↦ (fun s : Fin (t₀ + 1) ↦ M s.1 ω, fun (s : Fin (t₀ + 1)) e h ↦ coins s.1 e h ω))
      (fun ω ↦ (fun s : ℕ ↦ M (t₀ + s + 1) ω, fun (s : ℕ) e h ↦ coins (t₀ + s + 1) e h ω)) P := by
  obtain ⟨_, hiM, _, hmM⟩ := (isGoodMatchingSeq_iff M τg τl P).mp hM
  obtain ⟨hmc, _, hic, hMc⟩ := (isFairCoinProcess_iff M coins P).mp hc
  have hMc' : IndepFun (fun ω t ↦ M t ω) (fun ω t (p : Sym2 V × ℕ) ↦ coins t p.1 p.2 ω) P :=
    hMc.comp (φ := id) (ψ := fun (f : ℕ → Sym2 V → ℕ → Bool) (t : ℕ) (p : Sym2 V × ℕ) ↦ f t p.1 p.2)
      measurable_id (measurable_pi_iff.2 fun (t : ℕ) ↦ measurable_pi_iff.2 fun (p : Sym2 V × ℕ) ↦
        (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp (measurable_pi_apply t)))
  exact (indepFun_past_future_aux hmM hiM (fun t (p : Sym2 V × ℕ) ↦ hmc t p.1 p.2) hic hMc' t₀).comp
    (measurable_fst.prodMk (measurable_pi_iff.2 fun (s : Fin (t₀ + 1)) ↦ measurable_pi_iff.2 fun
      (e : Sym2 V) ↦ measurable_pi_iff.2 fun (h : ℕ) ↦
        ((measurable_pi_apply (e, h)).comp (measurable_pi_apply s)).comp measurable_snd))
    (measurable_fst.prodMk (measurable_pi_iff.2 fun (s : ℕ) ↦ measurable_pi_iff.2 fun
      (e : Sym2 V) ↦ measurable_pi_iff.2 fun (h : ℕ) ↦
        ((measurable_pi_apply (e, h)).comp (measurable_pi_apply s)).comp measurable_snd))

/-- Independence of past `(M, sCoins)` up to round `t₀` and future `(M, sCoins)` after `t₀`. -/
theorem indepFun_past_future_standard_of_goodMatchingSeq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω}
    (hM : IsGoodMatchingSeq M τg τl P) {sCoins : ℕ → Sym2 V → Ω → Bool}
    (hc : IsFairStandardCoinProcess M sCoins P) (t₀ : ℕ) :
    IndepFun
      (fun ω ↦ (fun s : Fin (t₀ + 1) ↦ M s.1 ω, fun (s : Fin (t₀ + 1)) e ↦ sCoins s.1 e ω))
      (fun ω ↦ (fun s : ℕ ↦ M (t₀ + s + 1) ω, fun (s : ℕ) e ↦ sCoins (t₀ + s + 1) e ω)) P := by
  obtain ⟨_, hiM, _, hmM⟩ := (isGoodMatchingSeq_iff M τg τl P).mp hM
  obtain ⟨hmc, _, hic, hMc⟩ := (isFairStandardCoinProcess_iff M sCoins P).mp hc
  exact indepFun_past_future_aux hmM hiM hmc hic hMc t₀

end ProcessLawsAndShiftInvariance

end Papers.arxiv_2510_15473
