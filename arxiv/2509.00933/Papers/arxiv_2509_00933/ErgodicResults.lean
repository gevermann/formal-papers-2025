module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassima Ait Sadi, Rezki Chemlal,
   "Irrational eigenvalues of D-Dimensional Cellular automata", arXiv:2509.00933,
   https://arxiv.org/abs/2509.00933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.LusinTrace
public import Papers.arxiv_2509_00933.GilmanClassification
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Ergodic Spectral Obstructions for $D$-Dimensional Cellular Automata

This module formalizes the core ergodic spectral results of Section 3.2 (and Abstract /
Introduction claims) of `arXiv:2509.00933`:

* Eventually periodic trace sets `Q_n` and `Q_n(k)` (`periodicTraceSet`, `periodicTraceSetBounded`,
  measurability, and exact `F⁻¹`-invariance).
* The Koopman `L²` Cesàro--Lusin obstruction (`ae_eq_zero_on_of_subset_periodicTraceSet`) and
  absence of measurable irrational eigenvalues when `μ (Q_n) = 1` for all `n`.
* Separation witness `xorCA` showing that membership in `⋂ n, Q_n` does not imply
  `μ`-equicontinuity.
* Global periodicity `∃ p > 0, F^[p] = id` and rationality of measurable eigenvalues for surjective
  equicontinuous cellular automata.
* Shift-invariance and zero--one law for `equicontinuityPts F`, yielding both the unconditional
  spectral obstruction when `0 < μ (equicontinuityPts F)` (matching the Abstract) and the
  pointwise / cylinder dichotomies.

## Main declarations

* `Papers.arxiv_2509_00933.periodicTraceSet`,
  `Papers.arxiv_2509_00933.periodicTraceSetBounded`,
  `Papers.arxiv_2509_00933.ae_eq_zero_on_of_subset_periodicTraceSet`,
  `Papers.arxiv_2509_00933.not_irrational_of_forall_measure_periodicTraceSet_eq_one`.
* `Papers.arxiv_2509_00933.xorCA`, `Papers.arxiv_2509_00933.remark1_separation_witness`.
* `Papers.arxiv_2509_00933.exists_iterate_eq_id_of_surjective_isEquicontinuousCA`,
  `Papers.arxiv_2509_00933.not_irrational_of_surjective_isEquicontinuousCA`.
* `Papers.arxiv_2509_00933.preimage_shift_equicontinuityPts_eq`,
  `Papers.arxiv_2509_00933.measure_equicontinuityPts_eq_zero_or_one`,
  `Papers.arxiv_2509_00933.periodicTraceSet_eq_univ_dim_zero`,
  `Papers.arxiv_2509_00933.not_irrational_of_measure_equicontinuityPts_pos_unconditional`,
  `Papers.arxiv_2509_00933.ae_eq_zero_or_rational_of_measure_equicontinuityPts_pos`,
  `Papers.arxiv_2509_00933.not_irrational_of_measure_equicontinuityPts_pos`.

## Source correspondence

Corresponds to Abstract (line 59), Introduction (line 96), and Section 3.2: Definition 13
(lines 408--422), Lemma 14 (`\label{lemma}`, lines 424--522), Remark 15 (lines 525--527),
Proposition 16 (lines 531--549), Proposition 17 (`\label{propn}`, lines 553--577), and Corollary
18 (lines 580--582) of `Some_spectrale_properties_of_D_dimensional_CA.tex` (`arXiv:2509.00933`).

## Formalization Notes

* Definition 13 (lines 412--413) and Lemma 14 proof (lines 478--482): compiling counterexamples
  appear in `Papers.arxiv_2509_00933.BlockingSpectral`; Lemma 14 and Proposition 17 themselves
  hold unconditionally and are proved here via Koopman `L²` Cesàro averaging and Lusin
  approximation.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_00933

private lemma borelSpace_alphabet {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] : BorelSpace A :=
  ⟨le_antisymm (fun _ _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete _))
    (MeasurableSpace.generateFrom_le fun s _ ↦ s.toFinite.measurableSet)⟩

private lemma iterate_add_eq_of_isPeriodicPt {X : Type*} {F : X → X} {x : X} {m p : ℕ}
    (hper : Function.IsPeriodicPt F p (F^[m] x)) : ∀ t ≥ m, F^[t + p] x = F^[t] x := fun t ht ↦ by
  rw [show t + p = (t - m) + (p + m) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, hper.eq, ← Function.iterate_add_apply,
    show (t - m) + m = t by omega]

private lemma integrable_sq_norm_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) (C : ℝ) (hbd : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (C ^ 2) <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2

private lemma false_of_measure_pos_of_ae_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) (hpos : 0 < μ S) {g : X → ℂ}
    (hne : ∀ x ∈ S, g x ≠ 0) (hae0 : ∀ᵐ x ∂(μ.restrict S), g x = 0) : False := by
  have h : ∀ᵐ x ∂(μ.restrict S), False :=
    hae0.and (ae_restrict_mem hS) |>.mono fun x ⟨hx0, hxS⟩ ↦ hne x hxS hx0
  exact hpos.ne' (by simpa using ae_iff.mp h)

section PeriodicTraceSets

variable {d : ℕ} {A : Type*}

/-- The set `Q_n` of configurations whose central trace `t ↦ (F^[t] x)|_{symBox d n}` is
eventually periodic. -/
def periodicTraceSet (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n : ℕ) :
    Set ((Fin d → ℤ) → A) :=
  {x | ∃ m p : ℕ, 0 < p ∧ ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v}

/-- Definitional unfolding of `periodicTraceSet`. -/
theorem periodicTraceSet_def (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n : ℕ) :
    periodicTraceSet F n =
      {x | ∃ m p : ℕ, 0 < p ∧ ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v} := rfl

/-- Membership characterization for `periodicTraceSet`. -/
@[simp, grind =]
theorem mem_periodicTraceSet_iff {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {n : ℕ}
    {x : (Fin d → ℤ) → A} : x ∈ periodicTraceSet F n ↔
      ∃ m p : ℕ, 0 < p ∧ ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v := Iff.rfl

/-- Equivalent `t + i * p` form of membership in `periodicTraceSet`. -/
theorem mem_periodicTraceSet_iff_iterate_mul {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {n : ℕ}
    {x : (Fin d → ℤ) → A} : x ∈ periodicTraceSet F n ↔
      ∃ m p : ℕ, 0 < p ∧ ∀ t ≥ m, ∀ i : ℕ, ∀ v ∈ symBox d n, F^[t + i * p] x v = F^[t] x v := by
  refine ⟨fun ⟨m, p, hp, hper⟩ ↦ ⟨m, p, hp, fun t ht i v hv ↦ ?_⟩, fun ⟨m, p, hp, hper⟩ ↦
    ⟨m, p, hp, fun t ht v hv ↦ by simpa only [one_mul] using hper t ht 1 v hv⟩⟩
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_mul, ← add_assoc, hper (t + i * p) (by omega) v hv, ih]

/-- The set `Q_n(k)` of configurations in `Q_n` with eventual period `1 ≤ p ≤ k`. -/
def periodicTraceSetBounded (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n k : ℕ) :
    Set ((Fin d → ℤ) → A) :=
  {x | ∃ m p : ℕ, 1 ≤ p ∧ p ≤ k ∧ ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v}

/-- Definitional unfolding of `periodicTraceSetBounded`. -/
theorem periodicTraceSetBounded_def (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n k : ℕ) :
    periodicTraceSetBounded F n k =
      {x | ∃ m p : ℕ, 1 ≤ p ∧ p ≤ k ∧
        ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v} := rfl

/-- Membership characterization for `periodicTraceSetBounded`. -/
@[simp, grind =]
theorem mem_periodicTraceSetBounded_iff {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {n k : ℕ}
    {x : (Fin d → ℤ) → A} : x ∈ periodicTraceSetBounded F n k ↔
      ∃ m p : ℕ, 1 ≤ p ∧ p ≤ k ∧ ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v := Iff.rfl

/-- `Q_n = ⋃ k, Q_n(k)`. -/
theorem periodicTraceSet_eq_iUnion (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n : ℕ) :
    periodicTraceSet F n = ⋃ k : ℕ, periodicTraceSetBounded F n k := by
  ext x; simp only [mem_periodicTraceSet_iff, Set.mem_iUnion, mem_periodicTraceSetBounded_iff]
  exact ⟨fun ⟨m, p, hp, h⟩ ↦ ⟨p, m, p, hp, le_rfl, h⟩, fun ⟨_, m, p, hp, _, h⟩ ↦ ⟨m, p, hp, h⟩⟩

/-- `Q_n(k)` is monotone in the period bound `k`. -/
theorem periodicTraceSetBounded_mono (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n : ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : periodicTraceSetBounded F n k₁ ⊆ periodicTraceSetBounded F n k₂ :=
  fun _ ⟨m, p, hp1, hpk, h⟩ ↦ ⟨m, p, hp1, hpk.trans hk, h⟩

/-- `Q_n` is antitone in the window radius `n`. -/
theorem periodicTraceSet_antitone (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) {m n : ℕ}
    (hmn : m ≤ n) : periodicTraceSet F n ⊆ periodicTraceSet F m := fun _ ⟨m₀, p, hp, h⟩ ↦
  ⟨m₀, p, hp, fun t ht v hv ↦ h t ht v (mem_symBox_iff.mpr ((mem_symBox_iff.mp hv).trans hmn))⟩

/-- `Q_n(k)` is Borel measurable for any continuous self-map `F` over a finite discrete alphabet. -/
theorem measurableSet_periodicTraceSetBounded [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : Continuous F) (n k : ℕ) :
    MeasurableSet (periodicTraceSetBounded F n k) := by
  let _ : BorelSpace A := borelSpace_alphabet
  have heq : periodicTraceSetBounded F n k = ⋃ (m : ℕ) (p : ℕ) (_ : 1 ≤ p ∧ p ≤ k),
      ⋂ (t : ℕ) (_ : m ≤ t) (v : symBox d n), {x | F^[t + p] x v.1 = F^[t] x v.1} := by
    ext x; simp only [mem_periodicTraceSetBounded_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, p, hp1, hpk, h⟩ ↦ ⟨m, p, ⟨hp1, hpk⟩, fun t ht v ↦ h t ht v.1 v.2⟩,
      fun ⟨m, p, ⟨hp1, hpk⟩, h⟩ ↦ ⟨m, p, hp1, hpk, fun t ht v hv ↦ h t ht ⟨v, hv⟩⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun v ↦
      (isClosed_eq ((continuous_apply v.1).comp (hF.iterate (t + p)))
        ((continuous_apply v.1).comp (hF.iterate t))).measurableSet

/-- `Q_n` is Borel measurable for any continuous self-map `F` over a finite discrete alphabet. -/
theorem measurableSet_periodicTraceSet [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : Continuous F) (n : ℕ) :
    MeasurableSet (periodicTraceSet F n) :=
  periodicTraceSet_eq_iUnion F n ▸ MeasurableSet.iUnion (measurableSet_periodicTraceSetBounded hF n)

/-- `Q_n` is exactly invariant under `F⁻¹`: `F ⁻¹' Q_n = Q_n`. -/
theorem preimage_periodicTraceSet_eq (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (n : ℕ) :
    F ⁻¹' periodicTraceSet F n = periodicTraceSet F n := by
  ext x; simp only [Set.mem_preimage, mem_periodicTraceSet_iff]
  refine ⟨fun ⟨m, p, hp, h⟩ ↦ ⟨m + 1, p, hp, fun t ht v hv ↦ ?_⟩,
    fun ⟨m, p, hp, h⟩ ↦ ⟨m, p, hp, fun t ht v hv ↦ ?_⟩⟩
  · rw [show t + p = ((t - 1) + p).succ by omega, Function.iterate_succ_apply,
      show t = (t - 1).succ by omega, Function.iterate_succ_apply]
    exact h (t - 1) (by omega) v hv
  · rw [← Function.iterate_succ_apply F (t + p) x, ← Function.iterate_succ_apply F t x,
      show (t + p).succ = t.succ + p by omega]
    exact h t.succ (by omega) v hv

end PeriodicTraceSets

section CesaroLusinObstruction

private lemma exp_two_pi_I_mul_pow_ne_one {α : ℝ} (hirr : Irrational α) {p : ℕ} (hp : 0 < p) :
    (Complex.exp (2 * Real.pi * Complex.I * α)) ^ p ≠ 1 := by
  intro hpow; rw [← Complex.exp_nat_mul] at hpow
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpow
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpa : (p : ℝ) * α = (k : ℝ) := by
    exact_mod_cast mul_right_cancel₀ h2piI (by linear_combination hk :
      ((p : ℂ) * (α : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I))
  refine hirr ⟨(k : ℚ) / (p : ℚ), ?_⟩; push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr (by linarith)

private lemma tendsto_cesaro_pow_mul_eventuallyPeriodic {z : ℂ} (hz_norm : ‖z‖ = 1)
    {p m : ℕ} (hzp : z ^ p ≠ 1) {a : ℕ → ℂ} (ha_bd : ∀ k, ‖a k‖ ≤ 1)
    (ha_per : ∀ t ≥ m, a (t + p) = a t) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, z ^ k * a k) atTop (𝓝 0) := by
  have h1zp_pos : 0 < ‖(1 : ℂ) - z ^ p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp.symm)
  let C : ℝ := (2 * (m + p) : ℝ) / ‖(1 : ℂ) - z ^ p‖
  have hbd_sum (s : Finset ℕ) (j : ℕ → ℕ) : ‖∑ k ∈ s, z ^ j k * a k‖ ≤ (s.card : ℝ) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
      rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]; exact ha_bd k).trans (by simp)
  have hnorm_bound (N : ℕ) (hN : m + p ≤ N) :
      ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, z ^ k * a k‖ ≤ (N : ℝ)⁻¹ * C := by
    set S : ℂ := ∑ k ∈ Finset.range N, z ^ k * a k
    have hshift : ∑ k ∈ Finset.Ico (m + p) N, z ^ k * a k =
        ∑ k ∈ Finset.Ico m (N - p), z ^ (k + p) * a k := by
      have hIco : Finset.Ico (m + p) N = (Finset.Ico m (N - p)).map (addRightEmbedding p) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_map, addRightEmbedding_apply]
        exact ⟨fun _ ↦ ⟨j - p, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, ⟨_, _⟩, _⟩ ↦ by omega⟩
      rw [hIco, Finset.sum_map]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [addRightEmbedding_apply, ha_per k (Finset.mem_Ico.mp hk).1]
    have hmul : (1 - z ^ p) * S = (∑ k ∈ Finset.range (m + p), z ^ k * a k) -
        (∑ k ∈ Finset.range m, z ^ (k + p) * a k) -
        ∑ k ∈ Finset.Ico (N - p) N, z ^ (k + p) * a k := by
      have h1 : S = (∑ k ∈ Finset.range (m + p), z ^ k * a k) +
          ∑ k ∈ Finset.Ico (m + p) N, z ^ k * a k :=
        (Finset.sum_range_add_sum_Ico (fun k ↦ z ^ k * a k) hN).symm
      have h2 : z ^ p * S = ∑ k ∈ Finset.range N, z ^ (k + p) * a k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
      have h3 : ∑ k ∈ Finset.range N, z ^ (k + p) * a k =
          (∑ k ∈ Finset.range m, z ^ (k + p) * a k) +
            (∑ k ∈ Finset.Ico m (N - p), z ^ (k + p) * a k) +
            ∑ k ∈ Finset.Ico (N - p) N, z ^ (k + p) * a k := by
        rw [← Finset.sum_range_add_sum_Ico (fun k ↦ z ^ (k + p) * a k) (Nat.sub_le N p),
          ← Finset.sum_range_add_sum_Ico (fun k ↦ z ^ (k + p) * a k) (by omega : m ≤ N - p)]
      rw [sub_mul, one_mul, h2, h3, h1, hshift]; ring
    have hb1 := hbd_sum (Finset.range (m + p)) (fun k ↦ k)
    have hb2 := hbd_sum (Finset.range m) (· + p)
    have hb3 := hbd_sum (Finset.Ico (N - p) N) (· + p)
    simp only [Finset.card_range, Nat.card_Ico, show N - (N - p) = p by omega,
      Nat.cast_add] at hb1 hb2 hb3
    have hS_prod : ‖(1 - z ^ p)‖ * ‖S‖ ≤ 2 * (m + p : ℝ) := by
      rw [← norm_mul, hmul]
      have := norm_sub_le ((∑ k ∈ Finset.range (m + p), z ^ k * a k) -
        ∑ k ∈ Finset.range m, z ^ (k + p) * a k) (∑ k ∈ Finset.Ico (N - p) N, z ^ (k + p) * a k)
      have := norm_sub_le (∑ k ∈ Finset.range (m + p), z ^ k * a k)
        (∑ k ∈ Finset.range m, z ^ (k + p) * a k)
      linarith
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' h1zp_pos).mpr hS_prod)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨m + p, fun N hN ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hnorm_bound N hN⟩)
    (by simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C)

private lemma norm_cesaro_le_one {X : Type*} {F : X → X} {z : ℂ} (hz : ‖z‖ = 1)
    {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ ≤ 1) (N : ℕ) (x : X) :
    ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, z ^ k * φ (F^[k] x)‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ k ∈ Finset.range N, z ^ k * φ (F^[k] x)‖ ≤ (N : ℝ) := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]; exact hφ _).trans (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans
      (by rw [inv_mul_cancel₀ hNpos.ne'])

private lemma cesaro_L2_setIntegral_le {X : Type*} [MeasurableSpace X] {F : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving F μ μ)
    {c : ℂ} (hc_norm : ‖c‖ = 1) {g' φ : X → ℂ} (hg'_meas : Measurable g')
    (hφ_meas : Measurable φ) (hg'_bd : ∀ x, ‖g' x‖ ≤ 1) (hφ_bd : ∀ x, ‖φ x‖ ≤ 1)
    (hg'_iter : ∀ k : ℕ, g' ∘ F^[k] =ᵐ[μ] fun x ↦ c ^ k * g' x) (S : Set X) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in S, ‖g' x - (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (c⁻¹) ^ k * φ (F^[k] x)‖ ^ 2 ∂μ ≤
      ∫ x, ‖g' x - φ x‖ ^ 2 ∂μ := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  have hc_inv : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc_norm, inv_one]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  let ψ : X → ℂ := fun x ↦ (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (c⁻¹) ^ k * φ (F^[k] x)
  have hψ_meas : Measurable ψ := measurable_const.mul <| Finset.measurable_sum _
    fun k _ ↦ measurable_const.mul (hφ_meas.comp (hmp.iterate k).measurable)
  have hae : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range N, g' (F^[k] x) = c ^ k * g' x :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦ hg'_iter k
  have hpt : (fun x ↦ ‖g' x - ψ x‖ ^ 2) ≤ᵐ[μ]
      fun x ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖g' (F^[k] x) - φ (F^[k] x)‖ ^ 2 := by
    filter_upwards [hae] with x hx
    have hsub : g' x - ψ x =
        (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (c⁻¹) ^ k * (g' (F^[k] x) - φ (F^[k] x)) := by
      have hgx : g' x = (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (c⁻¹) ^ k * g' (F^[k] x) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ g' x) fun k hk ↦ by
          rw [hx k hk, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc_ne, one_pow, one_mul],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_ne, one_mul]
      conv_lhs => rw [hgx]
      dsimp [ψ]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hnorm_sum : ‖g' x - ψ x‖ ≤
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖g' (F^[k] x) - φ (F^[k] x)‖ := by
      rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_pow, hc_inv, one_pow, one_mul]))
        (inv_nonneg.mpr hNpos.le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k ↦ ‖g' (F^[k] x) - φ (F^[k] x)‖) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
    calc ‖g' x - ψ x‖ ^ 2
        ≤ ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖g' (F^[k] x) - φ (F^[k] x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((∑ k ∈ Finset.range N, ‖g' (F^[k] x) - φ (F^[k] x)‖ ^ 2) * N) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖g' (F^[k] x) - φ (F^[k] x)‖ ^ 2 := by
          field_simp [hNpos.ne']
  have hterm_int (k : ℕ) : Integrable (fun x ↦ ‖g' (F^[k] x) - φ (F^[k] x)‖ ^ 2) μ :=
    integrable_sq_norm_of_le ((hg'_meas.sub hφ_meas).comp (hmp.iterate k).measurable) 2 fun x ↦
      (norm_sub_le _ _).trans (by linarith [hg'_bd (F^[k] x), hφ_bd (F^[k] x)])
  have hlhs_int : Integrable (fun x ↦ ‖g' x - ψ x‖ ^ 2) μ :=
    integrable_sq_norm_of_le (hg'_meas.sub hψ_meas) 2 fun x ↦
      (norm_sub_le _ _).trans (by linarith [hg'_bd x, norm_cesaro_le_one (F := F) hc_inv hφ_bd N x])
  have hstep2 := integral_mono_ae hlhs_int
    ((integrable_finsetSum _ fun k _ ↦ hterm_int k).const_mul _) hpt
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hterm_int k] at hstep2
  have hmp_eq (k : ℕ) : ∫ x, ‖g' (F^[k] x) - φ (F^[k] x)‖ ^ 2 ∂μ = ∫ x, ‖g' x - φ x‖ ^ 2 ∂μ := by
    have hmap := integral_map (μ := μ) (hmp.iterate k).measurable.aemeasurable
      ((hg'_meas.sub hφ_meas).norm.pow_const 2).aestronglyMeasurable
    rw [(hmp.iterate k).map_eq] at hmap; exact hmap.symm
  simp_rw [hmp_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hNpos.ne', one_mul] at hstep2
  exact (setIntegral_le_integral (s := S) hlhs_int (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
    hstep2

private lemma ae_eq_zero_on_of_measurePreserving_subset_periodicTraceSet {d : ℕ} {A : Type*}
    [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {μ : Measure ((Fin d → ℤ) → A)}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving F μ μ)
    {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ} (heig : IsMeasurableEigenvalue F μ α g)
    (hirr : Irrational α) {S : Set ((Fin d → ℤ) → A)} (hS_meas : MeasurableSet S)
    (hS_sub : ∀ n : ℕ, S ⊆ periodicTraceSet F n) :
    ∀ᵐ x ∂(μ.restrict S), g x = 0 := by
  classical
  let _ : BorelSpace A := borelSpace_alphabet
  obtain ⟨heig_asm, -, heig_comp⟩ := isMeasurableEigenvalue_iff.mp heig
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)
  have hc_norm : ‖c‖ = 1 := hmp.norm_eq_one_of_isKoopmanEigenfunction heig
  have hc_inv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc_norm, inv_one]
  let g₀ : ((Fin d → ℤ) → A) → ℂ := heig_asm.mk g
  have hg₀_meas : Measurable g₀ := heig_asm.stronglyMeasurable_mk.measurable
  have hgg₀ : g =ᵐ[μ] g₀ := heig_asm.ae_eq_mk
  have hg₀_eig : g₀ ∘ F =ᵐ[μ] fun x ↦ c * g₀ x :=
    (hmp.quasiMeasurePreserving.ae_eq_comp hgg₀).symm.trans
      (heig_comp.trans (hgg₀.mono fun _ hx ↦ congrArg (c * ·) hx))
  let g' : ((Fin d → ℤ) → A) → ℂ := fun x ↦ if g₀ x = 0 then 0 else g₀ x / (‖g₀ x‖ : ℂ)
  have hg'_meas : Measurable g' := Measurable.ite (hg₀_meas (measurableSet_singleton 0))
    measurable_const (hg₀_meas.div (Complex.measurable_ofReal.comp hg₀_meas.norm))
  have hg'_norm (x : (Fin d → ℤ) → A) : ‖g' x‖ ≤ 1 := by
    dsimp [g']; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hg'_eig : g' ∘ F =ᵐ[μ] fun x ↦ c * g' x := hg₀_eig.mono fun x hx ↦ by
    dsimp [g', Function.comp_apply] at hx ⊢; by_cases h0 : g₀ x = 0
    · simp [hx, h0]
    · have hFx0 : g₀ (F x) ≠ 0 := by rw [hx]; exact mul_ne_zero (Complex.exp_ne_zero _) h0
      simp only [hFx0, h0, ↓reduceIte]; rw [hx, norm_mul, hc_norm, one_mul, mul_div_assoc]
  have hg'_iter : ∀ k : ℕ, g' ∘ F^[k] =ᵐ[μ] fun x ↦ c ^ k * g' x := fun k ↦ by
    induction k with
    | zero => exact Eventually.of_forall fun _ ↦ by simp
    | succ k ih =>
      rw [show g' ∘ F^[k + 1] = (g' ∘ F^[k]) ∘ F by ext _; simp]
      exact (hmp.quasiMeasurePreserving.ae_eq_comp ih).trans
        (hg'_eig.mono fun _ hx ↦ by dsimp [Function.comp_apply] at hx ⊢; rw [hx]; ring)
  have hg'_sq_int := integrable_sq_norm_of_le (μ := μ) hg'_meas 1 hg'_norm
  have hint_le_eps (ε : ℝ) (hε : 0 < ε) : ∫ x in S, ‖g' x‖ ^ 2 ∂μ ≤ ε ^ 2 := by
    obtain ⟨K, hK_cl, hK_lt, hK_cont⟩ := hg'_meas.exists_isClosed_compl_lt_continuousOn μ
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε ^ 2 / 16))
    obtain ⟨δ, hδ, hK_δ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_cl.isCompact.uniformContinuousOn_of_continuous hK_cont) (ε / 2) (half_pos hε)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
    let pat : ((Fin d → ℤ) → A) → (symBox d n → A) := fun x v ↦ x v.1
    let φ₀ : (symBox d n → A) → ℂ := fun w ↦ if h : ∃ z ∈ K, pat z = w then g' h.choose else 0
    let φ : ((Fin d → ℤ) → A) → ℂ := φ₀ ∘ pat
    have hφ_meas : Measurable φ :=
      (continuous_of_discreteTopology.comp (continuous_pi fun v ↦ continuous_apply v.1)).measurable
    have hφ_norm (x : (Fin d → ℤ) → A) : ‖φ x‖ ≤ 1 := by
      dsimp [φ, φ₀]; split_ifs with h
      · exact hg'_norm h.choose
      · simp
    have hφ_K (x : (Fin d → ℤ) → A) (hxK : x ∈ K) : ‖g' x - φ x‖ < ε / 2 := by
      have hex : ∃ z ∈ K, pat z = pat x := ⟨x, hxK, rfl⟩
      rw [show φ x = g' hex.choose by simp only [φ, φ₀, Function.comp_apply, hex, ↓reduceDIte]]
      simpa only [Complex.dist_eq] using hK_δ x hxK hex.choose hex.choose_spec.1 (by
        rw [dist_eq_caDist]; exact lt_trans (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦
          (congrFun hex.choose_spec.2 ⟨v, mem_symBox_iff.mpr hv⟩).symm) hn)
    have hdiff_bd_pt (x : (Fin d → ℤ) → A) : ‖g' x - φ x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hg'_norm x, hφ_norm x])
    have hdiff_int : Integrable (fun x ↦ ‖g' x - φ x‖ ^ 2) μ :=
      integrable_sq_norm_of_le (hg'_meas.sub hφ_meas) 2 hdiff_bd_pt
    have hdiff_bd : ∫ x, ‖g' x - φ x‖ ^ 2 ∂μ ≤ ε ^ 2 / 2 := by
      rw [← integral_add_compl hK_cl.measurableSet hdiff_int]
      have hK_int := setIntegral_mono_on hdiff_int.integrableOn
        (integrableOn_const (C := (ε / 2) ^ 2) (hs := measure_ne_top μ K))
        hK_cl.measurableSet fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hφ_K x hx).le 2
      have hKc_int := setIntegral_mono_on hdiff_int.integrableOn
        (integrableOn_const (C := (4 : ℝ)) (hs := measure_ne_top μ Kᶜ))
        hK_cl.isOpen_compl.measurableSet fun x _ ↦
          by nlinarith [norm_nonneg (g' x - φ x), hdiff_bd_pt x]
      rw [setIntegral_const, smul_eq_mul] at hK_int hKc_int
      have hμK : μ.real K ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ K)
      have hμKc : μ.real Kᶜ ≤ ε ^ 2 / 16 := ENNReal.toReal_le_of_le_ofReal (by positivity) hK_lt.le
      nlinarith [sq_nonneg (ε / 2)]
    let ψ : ℕ → ((Fin d → ℤ) → A) → ℂ := fun N x ↦
      (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (c⁻¹) ^ k * φ (F^[k] x)
    have hψ_meas (N : ℕ) : Measurable (ψ N) := measurable_const.mul <| Finset.measurable_sum _
      fun k _ ↦ measurable_const.mul (hφ_meas.comp (hmp.iterate k).measurable)
    have hψ_norm (N : ℕ) (x : (Fin d → ℤ) → A) : ‖ψ N x‖ ≤ 1 :=
      norm_cesaro_le_one hc_inv_norm hφ_norm N x
    have hψ_int_tendsto : Tendsto (fun N ↦ ∫ x in S, ‖ψ N x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      have hdom : Tendsto (fun N ↦ ∫ x in S, ‖ψ N x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ in S, (0 : ℝ) ∂μ)) :=
        tendsto_integral_of_dominated_convergence (μ := μ.restrict S) (fun _ ↦ (1 : ℝ))
          (fun N ↦ ((hψ_meas N).norm.pow_const 2).aestronglyMeasurable) (integrable_const (1 : ℝ))
          (fun N ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one,
              abs_of_nonneg (norm_nonneg _)]; exact hψ_norm N x)
          ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hxS ↦ by
            obtain ⟨m, p, hp, hper⟩ := mem_periodicTraceSet_iff.mp (hS_sub n hxS)
            have hcp : (c⁻¹) ^ p ≠ 1 := by
              rw [inv_pow, inv_ne_one]; exact exp_two_pi_I_mul_pow_ne_one hirr hp
            simpa only [zero_pow two_ne_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp <|
              tendsto_cesaro_pow_mul_eventuallyPeriodic hc_inv_norm hcp
                (fun k ↦ hφ_norm (F^[k] x))
                (fun t ht ↦ congrArg φ₀ (funext fun v ↦ hper t ht v.1 v.2))).pow 2))
      simpa only [integral_zero] using hdom
    refine ge_of_tendsto (by simpa only [mul_zero, add_zero] using
      (hψ_int_tendsto.const_mul 2).const_add (ε ^ 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hψ_sq : Integrable (fun x ↦ ‖ψ N x‖ ^ 2) (μ.restrict S) :=
      integrable_sq_norm_of_le (hψ_meas N) 1 (hψ_norm N)
    have hsub_sq : Integrable (fun x ↦ ‖g' x - ψ N x‖ ^ 2) (μ.restrict S) :=
      integrable_sq_norm_of_le (hg'_meas.sub (hψ_meas N)) 2
        fun x ↦ (norm_sub_le _ _).trans (by linarith [hg'_norm x, hψ_norm N x])
    have hmono : ∫ x in S, ‖g' x‖ ^ 2 ∂μ ≤
        ∫ x in S, (2 * ‖g' x - ψ N x‖ ^ 2 + 2 * ‖ψ N x‖ ^ 2) ∂μ :=
      integral_mono hg'_sq_int.integrableOn ((hsub_sq.const_mul 2).add (hψ_sq.const_mul 2))
        fun x ↦ (pow_le_pow_left₀ (norm_nonneg _) (by
          simpa only [sub_add_cancel] using norm_add_le (g' x - ψ N x) (ψ N x)) 2).trans
          (by nlinarith [sq_nonneg (‖g' x - ψ N x‖ - ‖ψ N x‖)])
    rw [integral_add (hsub_sq.const_mul 2) (hψ_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hL2 := (cesaro_L2_setIntegral_le hmp hc_norm hg'_meas hφ_meas hg'_norm hφ_norm
      hg'_iter S hN).trans hdiff_bd
    linarith
  have hint_zero : ∫ x in S, ‖g' x‖ ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    by_contra hpos; push Not at hpos
    have hle := hint_le_eps (Real.sqrt ((∫ x in S, ‖g' x‖ ^ 2 ∂μ) / 2))
      (Real.sqrt_pos.mpr (half_pos hpos))
    rw [Real.sq_sqrt (half_pos hpos).le] at hle; linarith
  filter_upwards [ae_restrict_of_ae hgg₀, (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    hg'_sq_int.integrableOn).mp hint_zero] with x hgx hnorm0
  have hg'0 : g' x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  rw [hgx]; dsimp [g'] at hg'0; split_ifs at hg'0 with h0
  · exact h0
  · exact absurd hg'0 (div_ne_zero h0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)))

/-- **Koopman `L²` Cesàro--Lusin obstruction**: for any surjective cellular automaton `F` and any
measurable eigenfunction `g` with irrational eigenvalue `α`, `g` vanishes almost everywhere on any
measurable subset `S ⊆ ⋂ n, Q_n`. -/
theorem ae_eq_zero_on_of_subset_periodicTraceSet {d : ℕ} {A : Type*}
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hirr : Irrational α) {S : Set ((Fin d → ℤ) → A)} (hS_meas : MeasurableSet S)
    (hS_sub : ∀ n : ℕ, S ⊆ periodicTraceSet F n) :
    ∀ᵐ x ∂((uniformBernoulliMeasure d A).restrict S), g x = 0 :=
  ae_eq_zero_on_of_measurePreserving_subset_periodicTraceSet
    (hF.measurePreserving_of_surjective hsurj) heig hirr hS_meas hS_sub

/-- If a surjective cellular automaton `F` satisfies `μ (Q_n) = 1` for every `n : ℕ`, then `F` has
no irrational measurable eigenvalues with respect to `uniformBernoulliMeasure d A`. -/
theorem not_irrational_of_forall_measure_periodicTraceSet_eq_one {d : ℕ} {A : Type*}
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F)
    (hQ : ∀ n : ℕ, uniformBernoulliMeasure d A (periodicTraceSet F n) = 1)
    {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g) :
    ¬ Irrational α := fun hirr ↦ by
  let S : Set ((Fin d → ℤ) → A) := ⋂ n : ℕ, periodicTraceSet F n
  have hSc_zero : uniformBernoulliMeasure d A Sᶜ = 0 := Set.compl_iInter _ ▸
    measure_iUnion_null fun n ↦ by
      rw [measure_compl (measurableSet_periodicTraceSet hF.1 n) (measure_ne_top _ _),
        measure_univ, hQ n, tsub_self]
  have h0 := ae_eq_zero_on_of_subset_periodicTraceSet hF hsurj heig hirr
    (MeasurableSet.iInter fun n ↦ measurableSet_periodicTraceSet hF.1 n)
    (Set.iInter_subset (periodicTraceSet F))
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSc_zero)] at h0
  exact (isMeasurableEigenvalue_iff.mp heig).2.1 h0

end CesaroLusinObstruction

section RemarkOneWitness

/-- The one-dimensional additive XOR cellular automaton `(xorCA x)_i = x_i + x_{i+1}` over `Fin 2`.
-/
def xorCA (x : (Fin 1 → ℤ) → Fin 2) (i : Fin 1 → ℤ) : Fin 2 := x i + x (i + fun _ ↦ 1)

/-- Definitional unfolding of `xorCA`. -/
theorem xorCA_def (x : (Fin 1 → ℤ) → Fin 2) (i : Fin 1 → ℤ) :
    xorCA x i = x i + x (i + fun _ ↦ 1) := rfl

/-- Pointwise evaluation of `xorCA`. -/
@[simp, grind =]
theorem xorCA_apply (x : (Fin 1 → ℤ) → Fin 2) (i : Fin 1 → ℤ) :
    xorCA x i = x i + x (i + fun _ ↦ 1) := rfl

/-- `xorCA` is a radius-`1` cellular automaton. -/
theorem isCellularAutomaton_xorCA : IsCellularAutomaton xorCA := by
  let f : (symBox 1 1 → Fin 2) → Fin 2 := fun w ↦
    w ⟨0, mem_symBox_iff.mpr (by simp)⟩ +
      w ⟨fun _ ↦ 1, mem_symBox_iff.mpr (latticeNorm_le_iff.mpr fun _ ↦ by decide)⟩
  have heq : xorCA = caOfLocalRule 1 f := by ext x m; simp [xorCA_apply, caOfLocalRule_apply, f]
  exact heq ▸ isCellularAutomaton_caOfLocalRule 1 f

private lemma fin2_add_self (a : Fin 2) : a + a = 0 := by fin_cases a <;> rfl

private def xorPre (y : (Fin 1 → ℤ) → Fin 2) : ℤ → Fin 2
  | Int.ofNat n => ∑ k ∈ Finset.range n, y (fun _ ↦ (k : ℤ))
  | Int.negSucc n => ∑ k ∈ Finset.range (n + 1), y (fun _ ↦ -((k + 1 : ℕ) : ℤ))

/-- `xorCA` is surjective on `(Fin 1 → ℤ) → Fin 2`. -/
theorem surjective_xorCA : Function.Surjective xorCA := fun y ↦
  ⟨fun v ↦ xorPre y (v 0), funext fun v ↦ by
    rw [xorCA_apply]
    have hv : (fun _ : Fin 1 ↦ v 0) = v := funext fun s ↦ by rw [Subsingleton.elim s 0]
    have hstep (z : ℤ) : xorPre y z + xorPre y (z + 1) = y (fun _ ↦ z) := by
      cases z with
      | ofNat n =>
        change xorPre y (Int.ofNat n) + xorPre y (Int.ofNat (n + 1)) = _
        simp only [xorPre, Finset.sum_range_succ, ← add_assoc, fin2_add_self, zero_add]; rfl
      | negSucc n => cases n with
        | zero =>
          change xorPre y (Int.negSucc 0) + xorPre y (Int.ofNat 0) = _
          simp only [xorPre, zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
            Finset.sum_empty, add_zero]; rfl
        | succ m =>
          change xorPre y (Int.negSucc (m + 1)) + xorPre y (Int.negSucc m) = _
          simp only [xorPre, Finset.sum_range_succ, add_right_comm, fin2_add_self, zero_add]
          exact congrArg y (funext fun _ ↦ by omega)
    simpa only [Pi.add_apply, hv] using hstep (v 0)⟩

/-- `xorCA` preserves `uniformBernoulliMeasure 1 (Fin 2)` by Hedlund's theorem. -/
theorem measurePreserving_xorCA :
    MeasurePreserving xorCA (uniformBernoulliMeasure 1 (Fin 2))
      (uniformBernoulliMeasure 1 (Fin 2)) :=
  isCellularAutomaton_xorCA.measurePreserving_of_surjective surjective_xorCA

private lemma xorCA_iterate_add (t : ℕ) (x y : (Fin 1 → ℤ) → Fin 2) :
    xorCA^[t] (x + y) = xorCA^[t] x + xorCA^[t] y := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih]; ext i; simp only [xorCA_apply,
      Pi.add_apply]; abel_nf

private lemma xorCA_iterate_zero (t : ℕ) : xorCA^[t] (0 : (Fin 1 → ℤ) → Fin 2) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; ext i; simp [xorCA_apply]

private lemma xorCA_iterate_eval_zero_eq (t : ℕ) (z : (Fin 1 → ℤ) → Fin 2)
    (hz : ∀ s < t, z (fun _ ↦ (s : ℤ)) = 0) :
    xorCA^[t] z (fun _ ↦ 0) = z (fun _ ↦ (t : ℤ)) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (xorCA z) fun s hs ↦ by
      rw [xorCA_apply, hz s (by omega), show (fun _ : Fin 1 ↦ (s : ℤ)) + (fun _ ↦ (1 : ℤ)) =
        fun _ ↦ ((s + 1 : ℕ) : ℤ) by ext _; simp, hz (s + 1) (by omega), zero_add],
      xorCA_apply, hz t (Nat.lt_succ_self t), zero_add]
    exact congrArg z (funext fun _ ↦ by simp)

/-- Separation witness: the zero configuration lies in `Q_n` for every `n` under the surjective CA
`xorCA`, yet `xorCA` is almost expansive and `0` is not a `μ`-equicontinuity point. -/
theorem remark1_separation_witness :
    (∀ n : ℕ, (0 : (Fin 1 → ℤ) → Fin 2) ∈ periodicTraceSet xorCA n) ∧
      IsAlmostExpansive xorCA (uniformBernoulliMeasure 1 (Fin 2)) ∧
      ¬ IsMuEquicontinuousPt xorCA (uniformBernoulliMeasure 1 (Fin 2)) 0 := by
  have hnull (x : (Fin 1 → ℤ) → Fin 2) :
      uniformBernoulliMeasure 1 (Fin 2) (bernoulliEqClass xorCA (-1) 1 x) = 0 := by
    have hsub_nat (y : (Fin 1 → ℤ) → Fin 2) (hy : y ∈ bernoulliEqClass xorCA (-1) 1 x) (k : ℕ) :
        y (fun _ ↦ (k : ℤ)) = x (fun _ ↦ (k : ℤ)) := by
      have hz0 (t : ℕ) : xorCA^[t] (y + x) (fun _ ↦ 0) = 0 := by
        rw [xorCA_iterate_add, Pi.add_apply, hy t 0 (by omega) (by omega), fin2_add_self]
      have hk : y (fun _ ↦ (k : ℤ)) + x (fun _ ↦ (k : ℤ)) = 0 := by
        induction k using Nat.strong_induction_on with
        | ind k ih => rw [← Pi.add_apply, ← xorCA_iterate_eval_zero_eq k (y + x) ih, hz0 k]
      rw [← add_zero (y (fun _ ↦ (k : ℤ))), ← fin2_add_self (x (fun _ ↦ (k : ℤ))), ← add_assoc, hk,
        zero_add]
    have hle_pow (N : ℕ) : uniformBernoulliMeasure 1 (Fin 2)
        (bernoulliEqClass xorCA (-1) 1 x) ≤ ((2 : ℝ≥0∞)⁻¹) ^ N :=
      (measure_mono (t := SymbolicDynamics.FullShift.cylinder (rectBox (fun _ : Fin 1 ↦ N)) x)
        fun y hy ↦ SymbolicDynamics.FullShift.mem_cylinder.mpr fun v hv ↦ by
          rw [show v = fun _ ↦ ((v 0).toNat : ℤ) from funext fun s ↦ by
            rw [Subsingleton.elim s 0]
            exact (Int.toNat_of_nonneg (mem_rectBox_iff.mp hv 0).1).symm]
          exact hsub_nat y hy (v 0).toNat).trans
        (by rw [uniformBernoulliMeasure_cylinder, card_rectBox]; simp)
    exact le_antisymm (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) hle_pow) bot_le
  refine ⟨fun _ ↦ ⟨0, 1, zero_lt_one, fun _ _ _ _ ↦ by simp [xorCA_iterate_zero]⟩,
    ⟨1, zero_lt_one, by simpa using hnull⟩, fun hmu ↦ ?_⟩
  have hzero : (fun n : ℕ ↦ (uniformBernoulliMeasure 1 (Fin 2)).real
      (symCylinder1D n 0 ∩ bernoulliEqClass xorCA (-(1 : ℕ) : ℤ) (1 : ℕ) 0) /
      (uniformBernoulliMeasure 1 (Fin 2)).real (symCylinder1D n 0)) = fun _ ↦ (0 : ℝ) := by
    ext n; simp [Measure.real, le_antisymm ((measure_mono Set.inter_subset_right).trans
      (by simpa using (hnull 0).le)) bot_le]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (hzero ▸ hmu 1 zero_lt_one))

end RemarkOneWitness

section PropositionThree

variable {d : ℕ} {A : Type*}

/-- Every surjective equicontinuous cellular automaton over a finite discrete alphabet is globally
periodic: `∃ p > 0, F^[p] = id`. -/
theorem exists_iterate_eq_id_of_surjective_isEquicontinuousCA [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hF : IsCellularAutomaton F) (hsurj : Function.Surjective F)
    (heq : IsEquicontinuousCA F) :
    ∃ p : ℕ, 0 < p ∧ F^[p] = id := by
  classical
  by_cases hA : IsEmpty A
  · exact ⟨1, zero_lt_one, funext fun x ↦ isEmptyElim (x 0)⟩
  rw [not_isEmpty_iff] at hA
  have hloc (x : (Fin d → ℤ) → A) : ∃ N : ℕ,
      ∀ y ∈ SymbolicDynamics.FullShift.cylinder (symBox d N) x,
        ∀ n : ℕ, F^[n] y 0 = F^[n] x 0 := by
    obtain ⟨δ, hδ, hball⟩ := mem_equicontinuityPts_iff.mp (heq x) 1 zero_lt_one
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨N, fun y hy n ↦ (caDist_lt_inv_two_pow_iff (n := 0).mp (by
      simpa only [pow_zero] using hball y (lt_trans (caDist_lt_inv_two_pow_iff.mpr fun i hi ↦
        (SymbolicDynamics.FullShift.mem_cylinder.mp hy i (mem_symBox_iff.mpr hi)).symm) hN) n)
      0 (by simp)).symm⟩
  choose N hN using hloc
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : (Fin d → ℤ) → A ↦ SymbolicDynamics.FullShift.cylinder (symBox d (N x)) x)
    (fun _ ↦ SymbolicDynamics.FullShift.isOpen_cylinder _ _)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, SymbolicDynamics.FullShift.mem_cylinder.mpr fun _ _ ↦ rfl⟩)
  let M : ℕ := T.sup N
  have hunif (y z : (Fin d → ℤ) → A) (hyz : ∀ v ∈ symBox d M, y v = z v) (n : ℕ) :
      F^[n] y 0 = F^[n] z 0 := by
    obtain ⟨x, hxT, hyx⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hTcov (Set.mem_univ y)
    rw [hN x y hyx n, hN x z (SymbolicDynamics.FullShift.mem_cylinder.mpr fun v hv ↦ by
      rw [← hyz v (mem_symBox_iff.mpr ((mem_symBox_iff.mp hv).trans (Finset.le_sup hxT)))]
      exact SymbolicDynamics.FullShift.mem_cylinder.mp hyx v hv) n]
  let rule : ℕ → (symBox d M → A) → A := fun n w ↦
    F^[n] (fun u ↦ if hu : u ∈ symBox d M then w ⟨u, hu⟩ else Classical.arbitrary A) 0
  have hfactor (n : ℕ) (x : (Fin d → ℤ) → A) (v : Fin d → ℤ) :
      F^[n] x v = rule n (fun u ↦ x (v + u.1)) := by
    rw [show F^[n] x v = F^[n] (SymbolicDynamics.FullShift.shift v x) 0 by
      rw [hF.shift_iterate n v x, SymbolicDynamics.FullShift.shift_apply, add_zero]]
    exact hunif _ _ (fun u hu ↦ by simp [SymbolicDynamics.FullShift.shift_apply, hu]) n
  obtain ⟨m₁, m₂, hne, hreq⟩ := Finite.exists_ne_map_eq_of_infinite rule
  have hF_eq : F^[m₁] = F^[m₂] := by ext x v; rw [hfactor m₁ x v, hfactor m₂ x v, hreq]
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm hreq.symm hF_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, funext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj.iterate m₁ y
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hF_eq, id_eq]

/-- Every surjective equicontinuous cellular automaton over a finite nonempty discrete alphabet
has no irrational measurable eigenvalues with respect to `uniformBernoulliMeasure d A`. -/
theorem not_irrational_of_surjective_isEquicontinuousCA [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) (heq : IsEquicontinuousCA F)
    {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g) :
    ¬ Irrational α := by
  obtain ⟨p, hp, hFp⟩ := exists_iterate_eq_id_of_surjective_isEquicontinuousCA hF hsurj heq
  refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
  rw [Set.eq_univ_of_forall (s := periodicTraceSet F n) fun _ ↦
    ⟨0, p, hp, fun _ _ _ _ ↦ by rw [Function.iterate_add_apply, hFp, id_eq]⟩, measure_univ]

end PropositionThree

section PropositionFourAndCorollary

variable {d : ℕ} {A : Type*}

/-- Finite-cylinder equicontinuity neighborhood `isEquicCyl F k m`: configurations `x` whose
`symBox d m` cylinder stays inside the `symBox d k` cylinder of `F^[n] x` for all `n : ℕ`. -/
def isEquicCyl (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k m : ℕ) :
    Set ((Fin d → ℤ) → A) :=
  {x | ∀ y ∈ SymbolicDynamics.FullShift.cylinder (symBox d m) x,
    ∀ n : ℕ, ∀ v ∈ symBox d k, F^[n] y v = F^[n] x v}

/-- Membership characterization for `isEquicCyl`. -/
@[simp, grind =]
theorem mem_isEquicCyl_iff {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k m : ℕ}
    {x : (Fin d → ℤ) → A} : x ∈ isEquicCyl F k m ↔
      ∀ y ∈ SymbolicDynamics.FullShift.cylinder (symBox d m) x,
        ∀ n : ℕ, ∀ v ∈ symBox d k, F^[n] y v = F^[n] x v := Iff.rfl

/-- `isEquicCyl F k m` is open in the product topology whenever `A` is discrete. -/
theorem isOpen_isEquicCyl [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k m : ℕ) : IsOpen (isEquicCyl F k m) := by
  rw [isOpen_iff_forall_mem_open]; intro x hx
  refine ⟨SymbolicDynamics.FullShift.cylinder (symBox d m) x, fun x' hx' y hy n v hv ↦ ?_,
    SymbolicDynamics.FullShift.isOpen_cylinder _ _, fun _ _ ↦ rfl⟩
  rw [hx y (fun u hu ↦ (hy u hu).trans (hx' u hu)) n v hv, hx x' hx' n v hv]

/-- Characterization `equicontinuityPts F = ⋂ k, ⋃ m, isEquicCyl F k m`. -/
theorem equicontinuityPts_eq_iInter_iUnion_isEquicCyl [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    equicontinuityPts F = ⋂ k : ℕ, ⋃ m : ℕ, isEquicCyl F k m := by
  ext x; simp only [mem_equicontinuityPts_iff, Set.mem_iInter, Set.mem_iUnion, mem_isEquicCyl_iff]
  refine ⟨fun hx k ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hx ((2 : ℝ)⁻¹ ^ k) (pow_pos (by norm_num) k)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨m, fun y hy n v hv ↦ (caDist_lt_inv_two_pow_iff.mp (hball y (lt_trans
      (caDist_lt_inv_two_pow_iff.mpr fun u hu ↦ (hy u (mem_symBox_iff.mpr hu)).symm) hm) n)
      v (mem_symBox_iff.mp hv)).symm⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨m, hm⟩ := hx k
    exact ⟨(2 : ℝ)⁻¹ ^ m, pow_pos (by norm_num) m, fun y hy n ↦ lt_trans
      (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦ (hm y (fun u hu ↦
        (caDist_lt_inv_two_pow_iff.mp hy u (mem_symBox_iff.mp hu)).symm)
        n v (mem_symBox_iff.mpr hv)).symm) hk⟩

/-- The set `equicontinuityPts F` is $G_\delta$. -/
theorem isGδ_equicontinuityPts [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : IsGδ (equicontinuityPts F) :=
  equicontinuityPts_eq_iInter_iUnion_isEquicCyl F ▸
    IsGδ.iInter_of_isOpen fun k ↦ isOpen_iUnion fun m ↦ isOpen_isEquicCyl F k m

/-- `equicontinuityPts F` is Borel measurable over any finite discrete alphabet. -/
theorem measurableSet_equicontinuityPts [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : MeasurableSet (equicontinuityPts F) := by
  let _ : BorelSpace A := borelSpace_alphabet
  rw [equicontinuityPts_eq_iInter_iUnion_isEquicCyl]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
    (isOpen_isEquicCyl F k m).measurableSet

/-- Every equicontinuity point of a cellular automaton lies in `periodicTraceSet F n` for all `n`.
-/
theorem equicontinuityPts_subset_periodicTraceSet [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hF : IsCellularAutomaton F) (n : ℕ) :
    equicontinuityPts F ⊆ periodicTraceSet F n := fun _ hx ↦
  eventuallyPeriodic_trace_of_equicontinuityPt hF.2 hx n

private lemma mem_equicontinuityPts_shift [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) (v : Fin d → ℤ)
    {x : (Fin d → ℤ) → A} (hx : x ∈ equicontinuityPts F) :
    SymbolicDynamics.FullShift.shift v x ∈ equicontinuityPts F := by
  rw [equicontinuityPts_eq_iInter_iUnion_isEquicCyl] at hx ⊢
  refine Set.mem_iInter.mpr fun k ↦ ?_
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx (k + latticeNorm v))
  refine Set.mem_iUnion.mpr ⟨m + latticeNorm v, fun y hy n w hw ↦ ?_⟩
  let y' : (Fin d → ℤ) → A := SymbolicDynamics.FullShift.shift (-v) y
  have hy'_cyl : y' ∈ SymbolicDynamics.FullShift.cylinder (symBox d m) x := fun u hu ↦ by
    have hnorm : latticeNorm (-v + u) ≤ m + latticeNorm v :=
      (latticeNorm_add_le (-v) u).trans <| by
        rw [latticeNorm_neg, add_comm]
        exact Nat.add_le_add_right (mem_symBox_iff.mp hu) _
    have hvu := SymbolicDynamics.FullShift.mem_cylinder.mp hy (-v + u) (mem_symBox_iff.mpr hnorm)
    simpa only [y', SymbolicDynamics.FullShift.shift_apply, add_neg_cancel_left] using hvu
  have hvw : v + w ∈ symBox d (k + latticeNorm v) := mem_symBox_iff.mpr <|
    (latticeNorm_add_le v w).trans <| by
      rw [add_comm]
      exact Nat.add_le_add_right (mem_symBox_iff.mp hw) _
  have heq := hm y' hy'_cyl n (v + w) hvw
  have hshift_y : SymbolicDynamics.FullShift.shift v y' = y := by
    ext u; simp [y', SymbolicDynamics.FullShift.shift_apply]
  have h1 : F^[n] y w = F^[n] y' (v + w) := by
    conv_lhs => rw [← hshift_y]
    rw [hF.shift_iterate n v y', SymbolicDynamics.FullShift.shift_apply]
  have h2 : F^[n] (SymbolicDynamics.FullShift.shift v x) w = F^[n] x (v + w) := by
    rw [hF.shift_iterate n v x, SymbolicDynamics.FullShift.shift_apply]
  rw [h1, h2, heq]

/-- The equicontinuity set of a cellular automaton is invariant under every lattice shift. -/
theorem preimage_shift_equicontinuityPts_eq [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) (v : Fin d → ℤ) :
    SymbolicDynamics.FullShift.shift v ⁻¹' equicontinuityPts F = equicontinuityPts F := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_equicontinuityPts_shift hF v hx⟩
  have hneg := mem_equicontinuityPts_shift hF (-v) hx
  have hcancel : SymbolicDynamics.FullShift.shift (-v) (SymbolicDynamics.FullShift.shift v x) = x :=
    by ext u; simp [SymbolicDynamics.FullShift.shift_apply]
  rwa [hcancel] at hneg

/-- In dimension `d = 0`, every configuration over a finite alphabet is spatially periodic and
hence lies in `periodicTraceSet F n` for every `n : ℕ`. -/
theorem periodicTraceSet_eq_univ_dim_zero [Finite A] [TopologicalSpace A]
    {F : ((Fin 0 → ℤ) → A) → ((Fin 0 → ℤ) → A)} (hF : IsCellularAutomaton F) (n : ℕ) :
    periodicTraceSet F n = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx_sp : IsSpatiallyPeriodic x := ⟨Fin.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0⟩
  obtain ⟨m, p, hp, hper⟩ := isEventuallyPeriodic_of_isSpatiallyPeriodic hF.2 hx_sp
  exact ⟨m, p, hp, fun t ht v _ ↦ congrFun (iterate_add_eq_of_isPeriodicPt hper t ht) v⟩

section Prop4Measure

variable [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Zero--one law for equicontinuity points: in any positive dimension `0 < d`, the set of
equicontinuity points of a cellular automaton has uniform Bernoulli measure `0` or `1`. -/
theorem measure_equicontinuityPts_eq_zero_or_one
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) (hd : 0 < d) :
    uniformBernoulliMeasure d A (equicontinuityPts F) = 0 ∨
      uniformBernoulliMeasure d A (equicontinuityPts F) = 1 := by
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  let v : Fin d → ℤ := Pi.single ⟨0, hd⟩ (1 : ℤ)
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h ⟨0, hd⟩
  have hErg := ergodic_shift_uniformBernoulli (A := A) hv
  have hmeas := measurableSet_equicontinuityPts F
  have hae : SymbolicDynamics.FullShift.shift v ⁻¹' equicontinuityPts F =ᵐ[
      uniformBernoulliMeasure d A] equicontinuityPts F := by
    rw [preimage_shift_equicontinuityPts_eq hF v]
  rcases hErg.measure_self_or_compl_eq_zero hmeas.nullMeasurableSet hae with h0 | hc0
  · exact Or.inl h0
  · right
    have hsum := measure_add_measure_compl (μ := uniformBernoulliMeasure d A) hmeas
    rwa [hc0, add_zero, measure_univ] at hsum

/-- Unconditional spectral obstruction from positive-measure equicontinuity set: if `F` is a
surjective cellular automaton over a finite nonempty discrete alphabet with
`0 < uniformBernoulliMeasure d A (equicontinuityPts F)`, then `F` has no irrational measurable
eigenvalues. -/
theorem not_irrational_of_measure_equicontinuityPts_pos_unconditional
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hpos : 0 < uniformBernoulliMeasure d A (equicontinuityPts F)) : ¬ Irrational α := by
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
    rw [periodicTraceSet_eq_univ_dim_zero hF n, measure_univ]
  · have h1 : uniformBernoulliMeasure d A (equicontinuityPts F) = 1 :=
      (measure_equicontinuityPts_eq_zero_or_one hF hd).resolve_left hpos.ne'
    refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
    exact le_antisymm (prob_le_one (s := periodicTraceSet F n))
      (h1 ▸ measure_mono (equicontinuityPts_subset_periodicTraceSet hF n))

private lemma ae_eq_zero_or_rational_of_open_subset_equicontinuityPts
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    {U : Set ((Fin d → ℤ) → A)} (hUo : IsOpen U) (hsub : U ⊆ equicontinuityPts F) :
    ¬ Irrational α ∨ ∀ᵐ x ∂((uniformBernoulliMeasure d A).restrict U), g x = 0 := by
  let _ : BorelSpace A := borelSpace_alphabet
  exact Classical.em (Irrational α) |>.symm.imp_right fun hirr ↦
    ae_eq_zero_on_of_subset_periodicTraceSet hF hsurj heig hirr hUo.measurableSet
      fun n ↦ hsub.trans (equicontinuityPts_subset_periodicTraceSet hF n)

private lemma not_irrational_of_open_subset_equicontinuityPts
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    {U : Set ((Fin d → ℤ) → A)} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hsub : U ⊆ equicontinuityPts F) : ¬ Irrational α := by
  let _ := isOpenPosMeasure_uniformBernoulliMeasure d A
  exact not_irrational_of_measure_equicontinuityPts_pos_unconditional hF hsurj heig
    (lt_of_lt_of_le (hUo.measure_pos _ hUne) (measure_mono hsub))

/-- Dichotomy on `equicontinuityPts F`: if `F` is a surjective cellular automaton with
positive-measure equicontinuity set and measurable eigenfunction `g` for eigenvalue `α`, then
either `α` is rational or `g` vanishes almost everywhere on the non-null set
`equicontinuityPts F`. -/
theorem ae_eq_zero_or_rational_of_measure_equicontinuityPts_pos
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hpos : 0 < uniformBernoulliMeasure d A (equicontinuityPts F)) :
    ¬ Irrational α ∨
      ((uniformBernoulliMeasure d A).restrict (equicontinuityPts F) ≠ 0 ∧
        ∀ᵐ x ∂((uniformBernoulliMeasure d A).restrict (equicontinuityPts F)), g x = 0) :=
  Or.inl (not_irrational_of_measure_equicontinuityPts_pos_unconditional hF hsurj heig hpos)

/-- If a surjective cellular automaton `F` has `0 < μ (equicontinuityPts F)` and measurable
eigenfunction `g` nonzero on all of `equicontinuityPts F`, then the eigenvalue `α` cannot be
irrational. -/
theorem not_irrational_of_measure_equicontinuityPts_pos
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hpos : 0 < uniformBernoulliMeasure d A (equicontinuityPts F))
    (hne : ∀ x ∈ equicontinuityPts F, g x ≠ 0) : ¬ Irrational α := fun hirr ↦
  false_of_measure_pos_of_ae_zero (measurableSet_equicontinuityPts F) hpos hne
    (ae_eq_zero_on_of_subset_periodicTraceSet hF hsurj heig hirr
      (measurableSet_equicontinuityPts F) (equicontinuityPts_subset_periodicTraceSet hF))

/-- Cylinder equicontinuity dichotomy (pattern cylinder form): if `equicontinuityPts F` contains a
pattern cylinder `patternCylinder u i`, then either `α` is rational or `g` vanishes almost
everywhere on `patternCylinder u i`. -/
theorem ae_eq_zero_or_rational_of_patternCylinder_subset_equicontinuityPts
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    {k : Fin d → ℕ} {u : rectBox k → A} {i : Fin d → ℤ}
    (hsub : patternCylinder u i ⊆ equicontinuityPts F) :
    ¬ Irrational α ∨
      ∀ᵐ x ∂((uniformBernoulliMeasure d A).restrict (patternCylinder u i)), g x = 0 :=
  ae_eq_zero_or_rational_of_open_subset_equicontinuityPts hF hsurj heig
    (isOpen_patternCylinder u i) hsub

/-- Unconditional rationality when `equicontinuityPts F` contains a pattern cylinder
`patternCylinder u i`. -/
theorem not_irrational_of_patternCylinder_subset_equicontinuityPts
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    {k : Fin d → ℕ} {u : rectBox k → A} {i : Fin d → ℤ}
    (hsub : patternCylinder u i ⊆ equicontinuityPts F) : ¬ Irrational α :=
  not_irrational_of_open_subset_equicontinuityPts hF hsurj heig (isOpen_patternCylinder u i)
    (patternCylinder_nonempty u i) hsub

/-- Cylinder equicontinuity dichotomy (`FullShift.cylinder` form): if `equicontinuityPts F` contains
a cylinder `SymbolicDynamics.FullShift.cylinder U x₀`, then either `α` is rational or `g` vanishes
almost everywhere on that cylinder. -/
theorem ae_eq_zero_or_rational_of_cylinder_subset_equicontinuityPts
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    {U : Finset (Fin d → ℤ)} {x₀ : (Fin d → ℤ) → A}
    (hsub : SymbolicDynamics.FullShift.cylinder U x₀ ⊆ equicontinuityPts F) :
    ¬ Irrational α ∨
      ∀ᵐ x ∂((uniformBernoulliMeasure d A).restrict
        (SymbolicDynamics.FullShift.cylinder U x₀)), g x = 0 :=
  ae_eq_zero_or_rational_of_open_subset_equicontinuityPts hF hsurj heig
    (SymbolicDynamics.FullShift.isOpen_cylinder U x₀) hsub

/-- Unconditional rationality when `equicontinuityPts F` contains a cylinder
`SymbolicDynamics.FullShift.cylinder U x₀`. -/
theorem not_irrational_of_cylinder_subset_equicontinuityPts
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    {U : Finset (Fin d → ℤ)} {x₀ : (Fin d → ℤ) → A}
    (hsub : SymbolicDynamics.FullShift.cylinder U x₀ ⊆ equicontinuityPts F) : ¬ Irrational α :=
  not_irrational_of_open_subset_equicontinuityPts hF hsurj heig
    (SymbolicDynamics.FullShift.isOpen_cylinder U x₀) ⟨x₀, fun _ _ ↦ rfl⟩ hsub

end Prop4Measure

end PropositionFourAndCorollary

end Papers.arxiv_2509_00933
