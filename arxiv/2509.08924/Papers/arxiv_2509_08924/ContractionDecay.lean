module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2509_08924.ContractionRate

/-!
# Uniform Exponential Contraction Thresholds and Expectation Decay

Formalizes the interpolated contraction rate $\mu_\lambda(\omega) = \lambda \kappa(\omega) +
(1 - \lambda)$, the measurable random threshold $T_{\lambda, r}(\omega) \in \mathbb{N}_{\ge 2}$,
uniform exponential decay of $\sup_{|s| \le r} \max(c(\varphi_{s,s+t}), c(\varphi_{s-t,s}))$, and
expectation convergence to $0$ from Section 3.1 of Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».muRate`, `thresholdT`: interpolated contraction rate and measurable
  random threshold $T_{\lambda, r} = T_{\lambda, \lceil r \rceil}$.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.ae_iSup_contractionCoeff_le_muRate_floor`,
  `ae_iSup_contractionCoeff_le_muRate_rpow`, `ae_iSup_contractionCoeff_le_muRate_rpow_nat`:
  uniform exponential contraction bounds.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.tendsto_lintegral_iSup_contractionCoeff_zero`,
  `tendsto_integral_iSup_contractionCoeff_zero`, `tendsto_integral_max_contractionCoeff_zero`,
  `tendsto_integral_contractionCoeff_nat_zero`: dominated convergence of expectations to $0$.

## Source correspondence

Corresponds to `Sections/3_basic_results.tex`, Subsection 3.1:
* `\label{lemma:cnum_to_0}` (`\label{eq:cnum_to_0}`, `\label{eq:T_r}`): `muRate`, `thresholdT`,
  `thresholdT_eq_natCeil`, `ae_iSup_contractionCoeff_le_muRate_floor`,
  `ae_iSup_contractionCoeff_le_muRate_rpow`, `ae_iSup_contractionCoeff_le_muRate_rpow_nat`.
* `\label{lemma:expectation_of_cnum_to_0}`: `tendsto_lintegral_iSup_contractionCoeff_zero`,
  `tendsto_integral_iSup_contractionCoeff_zero`, `tendsto_integral_max_contractionCoeff_zero`,
  `tendsto_integral_contractionCoeff_nat_zero`.

-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_08924

section ContractionDecay

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

private lemma contractionCoeff_comp_le_of_both {φ ψ : SuperOp D}
    (hφ : φ ∈ BothPosFaithfulCone D) (hψ : ψ ∈ BothPosFaithfulCone D) :
    contractionCoeff (φ.comp ψ) ≤ contractionCoeff φ * contractionCoeff ψ :=
  contractionCoeff_comp_le ((mem_bothPosFaithfulCone_iff φ).mp hφ).1
    ((mem_bothPosFaithfulCone_iff ψ).mp hψ).1

/-- Interpolated contraction rate $\mu_\lambda(\omega) = \lambda \kappa(\omega) + (1 - \lambda)$
for $\lambda \in (0, 1)$. -/
noncomputable def muRate (prop : DynamicalPropagator env D) (lam : ℝ) (ω : Ω) : ℝ :=
  lam * prop.contractionRate ω + (1 - lam)

lemma muRate_def (prop : DynamicalPropagator env D) (lam : ℝ) :
    muRate prop lam = fun ω ↦ lam * prop.contractionRate ω + (1 - lam) := by rfl

@[fun_prop]
lemma measurable_muRate (prop : DynamicalPropagator env D) (lam : ℝ) :
    Measurable (muRate prop lam) :=
  (measurable_const.mul prop.measurable_contractionRate).add measurable_const

lemma muRate_pos (prop : DynamicalPropagator env D) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ω : Ω) : 0 < muRate prop lam ω := by
  have h1 : 0 ≤ lam * prop.contractionRate ω := mul_nonneg hlam0 (prop.contractionRate_nonneg ω)
  dsimp [muRate]; linarith

lemma muRate_le_one (prop : DynamicalPropagator env D) {lam : ℝ} (hlam0 : 0 ≤ lam) (ω : Ω) :
    muRate prop lam ω ≤ 1 := by
  have h1 : lam * prop.contractionRate ω ≤ lam * 1 :=
    mul_le_mul_of_nonneg_left (prop.contractionRate_le_one ω) hlam0
  dsimp [muRate]; linarith

lemma muRate_lt_one_ae (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {lam : ℝ} (hlam0 : 0 < lam) :
    ∀ᵐ ω ∂env.ℙ, muRate prop lam ω < 1 := by
  filter_upwards [prop.contractionRate_lt_one_ae h1 h2] with ω hlt
  have hmul : lam * prop.contractionRate ω < lam * 1 := mul_lt_mul_of_pos_left hlt hlam0
  dsimp [muRate]; linarith

omit [StandardBorelSpace Ω] in
private lemma measurable_nat_sInf (P : ℕ → Ω → Prop) (hP0 : ∀ ω, ¬ P 0 ω)
    (hP : ∀ n : ℕ, MeasurableSet {ω | P n ω}) : Measurable (fun ω ↦ sInf {n : ℕ | P n ω}) := by
  classical
  have hsingle : ∀ k : ℕ, MeasurableSet ((fun ω ↦ sInf {n : ℕ | P n ω}) ⁻¹' {k}) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have heq : (fun ω ↦ sInf {n : ℕ | P n ω}) ⁻¹' {(0 : ℕ)} = (⋃ n : ℕ, {ω | P n ω})ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion,
          mem_ofPred_eq, not_exists]
        refine ⟨fun h0 n hn ↦ ?_, fun hall ↦ ?_⟩
        · have hm := Nat.sInf_mem (s := {m : ℕ | P m ω}) ⟨n, hn⟩
          rw [h0] at hm; exact hP0 ω hm
        · have hemp : {m : ℕ | P m ω} = ∅ := Set.eq_empty_of_forall_notMem hall
          rw [hemp, Nat.sInf_empty]
      rw [heq]; exact (MeasurableSet.iUnion hP).compl
    · have heq : (fun ω ↦ sInf {n : ℕ | P n ω}) ⁻¹' {k} =
          {ω | P k ω} ∩ ⋂ j ∈ Finset.range k, {ω | P j ω}ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
          Finset.mem_range, mem_compl_iff]
        refine ⟨fun hsk ↦ ?_, fun ⟨hPk, hlt⟩ ↦ ?_⟩
        · have hne : {n : ℕ | P n ω}.Nonempty := by
            by_contra he; rw [not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hsk
            exact hk.ne hsk
          have hm := Nat.sInf_mem hne; rw [hsk] at hm
          exact ⟨hm, fun j hjk hPj ↦ hjk.not_ge (hsk ▸ Nat.sInf_le hPj)⟩
        · refine le_antisymm (Nat.sInf_le hPk) ?_
          by_contra! hlt_s
          have hm : P (sInf {n : ℕ | P n ω}) ω := Nat.sInf_mem (s := {n : ℕ | P n ω}) ⟨k, hPk⟩
          exact hlt _ hlt_s hm
      rw [heq]; exact (hP k).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)
  intro U _
  have hU : (fun ω ↦ sInf {n : ℕ | P n ω}) ⁻¹' U =
      ⋃ k : ℕ, if k ∈ U then (fun ω ↦ sInf {n : ℕ | P n ω}) ⁻¹' {k} else ∅ := by
    ext ω; simp only [mem_preimage, mem_iUnion]
    exact ⟨fun hω ↦ ⟨sInf {n : ℕ | P n ω}, by simp [hω]⟩, fun ⟨k, hk⟩ ↦ by
      split_ifs at hk with hkU
      · simpa [mem_singleton_iff.mp hk] using hkU
      · exact hk.elim⟩
  rw [hU]
  exact MeasurableSet.iUnion fun k ↦ by split_ifs; exacts [hsingle k, MeasurableSet.empty]

private noncomputable def latticeStepOf (prop : DynamicalPropagator env D) (lam : ℝ)
    (a b : ℕ → ℝ) (ω : Ω) : ℕ := by
  classical
  exact sInf {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, n ≤ p →
    (if prop.φ (a p) (b p) ω ∈ BothPosFaithfulCone D then
      contractionCoeff (prop.φ (a p) (b p) ω) else 1) ≤ (muRate prop lam ω) ^ p}

private lemma measurable_latticeStepOf (prop : DynamicalPropagator env D) (lam : ℝ)
    {a b : ℕ → ℝ} (hab : ∀ p, a p ≤ b p) : Measurable (latticeStepOf prop lam a b) := by
  classical
  refine measurable_nat_sInf _ (fun _ h0 ↦ by omega) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have heq : {ω : Ω | 1 ≤ n ∧ ∀ p : ℕ, n ≤ p →
        (if prop.φ (a p) (b p) ω ∈ BothPosFaithfulCone D then
          contractionCoeff (prop.φ (a p) (b p) ω) else 1) ≤ (muRate prop lam ω) ^ p} =
        ⋂ p : ℕ, if n ≤ p then {ω : Ω |
          (if prop.φ (a p) (b p) ω ∈ BothPosFaithfulCone D then
            contractionCoeff (prop.φ (a p) (b p) ω) else 1) ≤
            (muRate prop lam ω) ^ p} else Set.univ := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun ⟨_, h⟩ p ↦ by split_ifs with hnp; exacts [h p hnp, mem_univ ω],
        fun h ↦ ⟨hn, fun p hnp ↦ by simpa [hnp] using h p⟩⟩
    rw [heq]; refine MeasurableSet.iInter fun p ↦ ?_
    split_ifs
    · exact measurableSet_le ((measurable_ite_bothPosFaithfulCone_contractionCoeff D 1).comp
        (prop.measurable_φ (hab p))) ((measurable_muRate prop lam).pow_const p)
    · exact MeasurableSet.univ

/-- Measurable random threshold $T_{\lambda, r}(\omega) \in \mathbb{N}_{\ge 2}$ satisfying
$T_{\lambda, r} = T_{\lambda, \lceil r \rceil}$. -/
noncomputable def thresholdT (prop : DynamicalPropagator env D) (lam : ℝ) (r : ℝ) (ω : Ω) : ℕ :=
  max 2 ((Finset.Icc (-(Nat.ceil r : ℤ)) (Nat.ceil r : ℤ)).sup
    (fun m : ℤ ↦ max
      (latticeStepOf prop lam (fun _ ↦ (m : ℝ)) (fun p ↦ (m : ℝ) + (p : ℝ)) ω)
      (latticeStepOf prop lam (fun p ↦ (m : ℝ) - (p : ℝ)) (fun _ ↦ (m : ℝ)) ω)) + 1)

lemma two_le_thresholdT (prop : DynamicalPropagator env D) (lam : ℝ) (r : ℝ) (ω : Ω) :
    2 ≤ thresholdT prop lam r ω := le_max_left 2 _

lemma thresholdT_eq_natCeil (prop : DynamicalPropagator env D) (lam : ℝ) (r : ℝ) :
    thresholdT prop lam r = thresholdT prop lam (Nat.ceil r : ℝ) := by
  ext ω; simp only [thresholdT, Nat.ceil_natCast]

@[fun_prop]
lemma measurable_thresholdT (prop : DynamicalPropagator env D) (lam : ℝ) (r : ℝ) :
    Measurable (thresholdT prop lam r) := by
  have hm_sup : ∀ s : Finset ℤ,
      Measurable (fun ω : Ω ↦ s.sup fun m : ℤ ↦ max
        (latticeStepOf prop lam (fun _ ↦ (m : ℝ)) (fun p ↦ (m : ℝ) + (p : ℝ)) ω)
        (latticeStepOf prop lam (fun p ↦ (m : ℝ) - (p : ℝ)) (fun _ ↦ (m : ℝ)) ω)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact measurable_const
    | @insert m s _ ih =>
      simp_rw [Finset.sup_insert]
      have h1 := measurable_latticeStepOf prop lam
        (a := fun _ ↦ (m : ℝ)) (b := fun p ↦ (m : ℝ) + (p : ℝ))
        fun p ↦ by linarith [Nat.cast_nonneg (α := ℝ) p]
      have h2 := measurable_latticeStepOf prop lam
        (a := fun p ↦ (m : ℝ) - (p : ℝ)) (b := fun _ ↦ (m : ℝ))
        fun p ↦ by linarith [Nat.cast_nonneg (α := ℝ) p]
      exact (h1.max h2).max ih
  exact measurable_const.max ((hm_sup _).add measurable_const)

/-- For any $\lambda \in (0, 1)$, almost surely for all $r \ge 0$ and
$t \ge T_{\lambda, r}(\omega)$,
$\sup_{|s| \le r} \max(c(\varphi_{s,s+t}^\omega), c(\varphi_{s-t,s}^\omega)) \le
\mu_\lambda(\omega)^{\lfloor t \rfloor - 1}$. -/
theorem DynamicalPropagator.ae_iSup_contractionCoeff_le_muRate_floor
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᵐ ω ∂env.ℙ, ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, (thresholdT prop lam r ω : ℝ) ≤ t →
      (⨆ s ∈ Set.Icc (-r) r,
        max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) ≤
          (muRate prop lam ω) ^ (Nat.floor t - 1) := by
  have hlim_pos := prop.ae_tendsto_rpow_contractionCoeff_atTop h1
  have hlim_neg := prop.ae_tendsto_rpow_contractionCoeff_atBot h1
  have hinv_κ := prop.isEssentiallyInvariantFun_contractionRate h1
  have hlattice : ∀ᵐ ω ∂env.ℙ, ∀ m : ℤ,
      (∀ p : ℕ,
        latticeStepOf prop lam (fun _ ↦ (m : ℝ)) (fun q ↦ (m : ℝ) + (q : ℝ)) ω ≤ p →
          contractionCoeff (prop.φ (m : ℝ) ((m : ℝ) + (p : ℝ)) ω) ≤ (muRate prop lam ω) ^ p) ∧
      (∀ p : ℕ,
        latticeStepOf prop lam (fun q ↦ (m : ℝ) - (q : ℝ)) (fun _ ↦ (m : ℝ)) ω ≤ p →
          contractionCoeff (prop.φ ((m : ℝ) - (p : ℝ)) (m : ℝ) ω) ≤ (muRate prop lam ω) ^ p) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    filter_upwards [prop.ae_valid, h1, prop.contractionRate_lt_one_ae h1 h2, hinv_κ (m : ℝ),
      (env.measurePreserving (m : ℝ)).quasiMeasurePreserving.ae hlim_pos,
      (env.measurePreserving (m : ℝ)).quasiMeasurePreserving.ae hlim_neg] with
      ω ⟨_, _, hcov⟩ hcone hκ_lt hκ_m hpos_m hneg_m
    have hlt_μ : prop.contractionRate (env.θ (m : ℝ) ω) < muRate prop lam ω := by
      rw [hκ_m]; dsimp [muRate]; nlinarith
    have hex_plus : ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, n ≤ p →
        contractionCoeff (prop.φ (m : ℝ) ((m : ℝ) + (p : ℝ)) ω) ≤ (muRate prop lam ω) ^ p := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hpos_m.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hlt_μ))
      refine ⟨N + 1, by omega, fun p hp ↦ ?_⟩
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsh := hcov (m : ℝ) (Nat.cast_nonneg p)
      rw [zero_add, add_comm (p : ℝ) (m : ℝ)] at hsh; rw [hsh]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (contractionCoeff_nonneg _) _)
        (hN p (by omega)).le hp0.le
      rwa [← Real.rpow_mul (contractionCoeff_nonneg _), inv_mul_cancel₀ hp0.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
    have hex_minus : ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, n ≤ p →
        contractionCoeff (prop.φ ((m : ℝ) - (p : ℝ)) (m : ℝ) ω) ≤ (muRate prop lam ω) ^ p := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hneg_m.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
          (Iio_mem_nhds hlt_μ))
      refine ⟨N + 1, by omega, fun p hp ↦ ?_⟩
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsh := hcov (m : ℝ) (neg_nonpos.mpr (Nat.cast_nonneg p))
      rw [zero_add, neg_add_eq_sub] at hsh; rw [hsh]
      have hlt_p : (contractionCoeff (prop.φ (-(p : ℝ)) 0 (env.θ (m : ℝ) ω))) ^ (|-(p : ℝ)|⁻¹) ≤
          muRate prop lam ω := (hN p (by omega)).le
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg p)] at hlt_p
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (contractionCoeff_nonneg _) _) hlt_p hp0.le
      rwa [← Real.rpow_mul (contractionCoeff_nonneg _), inv_mul_cancel₀ hp0.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
    classical
    obtain ⟨n₁, hn₁, h₁⟩ := hex_plus
    obtain ⟨n₂, hn₂, h₂⟩ := hex_minus
    have hcone₁ : ∀ p : ℕ, prop.φ (m : ℝ) ((m : ℝ) + (p : ℝ)) ω ∈ BothPosFaithfulCone D :=
      fun p ↦ hcone (by linarith [Nat.cast_nonneg (α := ℝ) p])
    have hcone₂ : ∀ p : ℕ, prop.φ ((m : ℝ) - (p : ℝ)) (m : ℝ) ω ∈ BothPosFaithfulCone D :=
      fun p ↦ hcone (by linarith [Nat.cast_nonneg (α := ℝ) p])
    have hm₁ := Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, n ≤ p →
      (if prop.φ (m : ℝ) ((m : ℝ) + (p : ℝ)) ω ∈ BothPosFaithfulCone D then
        contractionCoeff (prop.φ (m : ℝ) ((m : ℝ) + (p : ℝ)) ω) else 1) ≤ (muRate prop lam ω) ^ p})
      ⟨n₁, hn₁, fun p hp ↦ by rw [ite_eq_left (hcone₁ p)]; exact h₁ p hp⟩
    have hm₂ := Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, n ≤ p →
      (if prop.φ ((m : ℝ) - (p : ℝ)) (m : ℝ) ω ∈ BothPosFaithfulCone D then
        contractionCoeff (prop.φ ((m : ℝ) - (p : ℝ)) (m : ℝ) ω) else 1) ≤ (muRate prop lam ω) ^ p})
      ⟨n₂, hn₂, fun p hp ↦ by rw [ite_eq_left (hcone₂ p)]; exact h₂ p hp⟩
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hs := hm₁.2 p hp; rwa [ite_eq_left (hcone₁ p)] at hs
    · have hs := hm₂.2 p hp; rwa [ite_eq_left (hcone₂ p)] at hs
  filter_upwards [prop.ae_valid, h1, hlattice] with ω ⟨_, hcoc, _⟩ hcone hlat r _ t ht
  have hμ_pos : 0 < muRate prop lam ω := muRate_pos prop hlam0.le hlam1 ω
  have ht2 : 2 ≤ t := (by exact_mod_cast two_le_thresholdT prop lam r ω : (2 : ℝ) ≤ _).trans ht
  let k : ℕ := Nat.floor t - 1
  have hf1 : 1 ≤ Nat.floor t := Nat.le_floor (by norm_num; linarith)
  have hk_cast : (k : ℝ) = (Nat.floor t : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub hf1, Nat.cast_one]
  refine ciSup_le fun s ↦ ?_
  by_cases hs : s ∈ Set.Icc (-r) r
  · simp only [hs, ciSup_pos]
    obtain ⟨hs_lo, hs_hi⟩ := hs
    let m₁ : ℤ := Int.ceil s
    let m₂ : ℤ := Int.floor s
    let R : ℤ := Nat.ceil r
    have hr_R : r ≤ (R : ℝ) := by exact_mod_cast Nat.le_ceil r
    have hm₂_ge : -R ≤ m₂ := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)
    have hm₁_le : m₁ ≤ R := Int.ceil_le.mpr (hs_hi.trans hr_R)
    have hm₂_m₁ : m₂ ≤ m₁ := Int.floor_le_ceil s
    have hm₁_mem : m₁ ∈ Finset.Icc (-R) R := Finset.mem_Icc.mpr ⟨hm₂_ge.trans hm₂_m₁, hm₁_le⟩
    have hm₂_mem : m₂ ∈ Finset.Icc (-R) R := Finset.mem_Icc.mpr ⟨hm₂_ge, hm₂_m₁.trans hm₁_le⟩
    have hk_ge_sup : (Finset.Icc (-R) R).sup
        (fun m : ℤ ↦ max
          (latticeStepOf prop lam (fun _ ↦ (m : ℝ)) (fun p ↦ (m : ℝ) + (p : ℝ)) ω)
          (latticeStepOf prop lam (fun p ↦ (m : ℝ) - (p : ℝ)) (fun _ ↦ (m : ℝ)) ω)) ≤ k := by
      have hft : thresholdT prop lam r ω ≤ Nat.floor t := Nat.le_floor ht
      dsimp only [R, k, thresholdT] at hft ⊢
      omega
    have hk_plus := (le_max_left _ _).trans ((Finset.le_sup (f := fun m : ℤ ↦ max
      (latticeStepOf prop lam (fun _ ↦ (m : ℝ)) (fun p ↦ (m : ℝ) + (p : ℝ)) ω)
      (latticeStepOf prop lam (fun p ↦ (m : ℝ) - (p : ℝ)) (fun _ ↦ (m : ℝ)) ω)) hm₁_mem).trans
        hk_ge_sup)
    have hk_minus := (le_max_right _ _).trans ((Finset.le_sup (f := fun m : ℤ ↦ max
      (latticeStepOf prop lam (fun _ ↦ (m : ℝ)) (fun p ↦ (m : ℝ) + (p : ℝ)) ω)
      (latticeStepOf prop lam (fun p ↦ (m : ℝ) - (p : ℝ)) (fun _ ↦ (m : ℝ)) ω)) hm₂_mem).trans
        hk_ge_sup)
    refine max_le ?_ ?_
    · have hs_m₁ : s ≤ (m₁ : ℝ) := Int.le_ceil s
      have hm₁_k : (m₁ : ℝ) ≤ (m₁ : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_st : (m₁ : ℝ) + (k : ℝ) ≤ s + t := by
        rw [hk_cast]; linarith [Int.ceil_lt_add_one s, Nat.floor_le (by linarith : 0 ≤ t)]
      have hc_le : contractionCoeff (prop.φ s (s + t) ω) ≤
          contractionCoeff (prop.φ (m₁ : ℝ) ((m₁ : ℝ) + (k : ℝ)) ω) := by
        rw [← hcoc (hs_m₁.trans hm₁_k) hk_st]
        refine ((contractionCoeff_comp_le_of_both (hcone hk_st)
          (hcone (hs_m₁.trans hm₁_k))).trans
          (mul_le_of_le_one_left (contractionCoeff_nonneg _)
            (contractionCoeff_le_one _))).trans ?_
        rw [← hcoc hs_m₁ hm₁_k]
        exact (contractionCoeff_comp_le_of_both (hcone hm₁_k) (hcone hs_m₁)).trans
          (mul_le_of_le_one_right (contractionCoeff_nonneg _) (contractionCoeff_le_one _))
      exact hc_le.trans ((hlat m₁).1 k hk_plus)
    · have hm₂_s : (m₂ : ℝ) ≤ s := Int.floor_le s
      have hk_m₂ : (m₂ : ℝ) - (k : ℝ) ≤ (m₂ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hst_k : s - t ≤ (m₂ : ℝ) - (k : ℝ) := by
        rw [hk_cast]; linarith [Int.sub_one_lt_floor s, Nat.floor_le (by linarith : 0 ≤ t)]
      have hc_le : contractionCoeff (prop.φ (s - t) s ω) ≤
          contractionCoeff (prop.φ ((m₂ : ℝ) - (k : ℝ)) (m₂ : ℝ) ω) := by
        rw [← hcoc (hst_k.trans hk_m₂) hm₂_s]
        have hstep1 := (contractionCoeff_comp_le_of_both (hcone hm₂_s)
          (hcone (hst_k.trans hk_m₂))).trans
          (mul_le_of_le_one_left (contractionCoeff_nonneg _) (contractionCoeff_le_one _))
        refine hstep1.trans ?_
        rw [← hcoc hst_k hk_m₂]
        exact (contractionCoeff_comp_le_of_both (hcone hk_m₂) (hcone hst_k)).trans
          (mul_le_of_le_one_right (contractionCoeff_nonneg _) (contractionCoeff_le_one _))
      exact hc_le.trans ((hlat m₂).2 k hk_minus)
  · have : IsEmpty (s ∈ Set.Icc (-r) r) := ⟨hs⟩
    rw [Real.iSup_of_isEmpty]
    exact pow_nonneg hμ_pos.le k

/-- For any $\lambda \in (0, 1)$, almost surely for all $r \ge 0$ and
$t \ge T_{\lambda, r}(\omega)$,
$\sup_{|s| \le r} \max(c(\varphi_{s,s+t}^\omega), c(\varphi_{s-t,s}^\omega)) \le
\mu_\lambda(\omega)^{t - 2}$. -/
theorem DynamicalPropagator.ae_iSup_contractionCoeff_le_muRate_rpow
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᵐ ω ∂env.ℙ, ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, (thresholdT prop lam r ω : ℝ) ≤ t →
      (⨆ s ∈ Set.Icc (-r) r,
        max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) ≤
          (muRate prop lam ω) ^ (t - 2) := by
  filter_upwards [prop.ae_iSup_contractionCoeff_le_muRate_floor h1 h2 hlam0 hlam1] with
    ω hω r hr t ht
  have ht2 : 2 ≤ t := (by exact_mod_cast two_le_thresholdT prop lam r ω : (2 : ℝ) ≤ _).trans ht
  have hf1 : 1 ≤ Nat.floor t := Nat.le_floor (by norm_num; linarith)
  have hk_cast : ((Nat.floor t - 1 : ℕ) : ℝ) = (Nat.floor t : ℝ) - 1 := by
    rw [Nat.cast_sub hf1, Nat.cast_one]
  refine (hω r hr t ht).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (muRate_pos prop hlam0.le hlam1 ω)
    (muRate_le_one prop hlam0.le ω) (by rw [hk_cast]; linarith [Nat.lt_floor_add_one t])

/-- Natural-radius specialization of `ae_iSup_contractionCoeff_le_muRate_rpow` (`r : ℕ`). -/
theorem DynamicalPropagator.ae_iSup_contractionCoeff_le_muRate_rpow_nat
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᵐ ω ∂env.ℙ, ∀ r : ℕ, ∀ t : ℝ, (thresholdT prop lam (r : ℝ) ω : ℝ) ≤ t →
      (⨆ s ∈ Set.Icc (-(r : ℝ)) (r : ℝ),
        max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) ≤
          (muRate prop lam ω) ^ (t - 2) := by
  filter_upwards [prop.ae_iSup_contractionCoeff_le_muRate_rpow h1 h2 hlam0 hlam1] with ω hω r t ht
  exact hω (r : ℝ) (Nat.cast_nonneg r) t ht

private noncomputable def decayMajorant (prop : DynamicalPropagator env D) (r t : ℝ) (ω : Ω) :
    ℝ := by
  classical
  exact if (thresholdT prop (1 / 2) r ω : ℝ) ≤ t then (muRate prop (1 / 2) ω) ^ (t - 2) else 1

private lemma decayMajorant_bounds (prop : DynamicalPropagator env D) (r t : ℝ) (ω : Ω) :
    0 ≤ decayMajorant prop r t ω ∧ decayMajorant prop r t ω ≤ 1 := by
  classical
  dsimp [decayMajorant]; split_ifs with ht
  · have hμ0 := muRate_pos prop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ω
    have hμ1 := muRate_le_one prop (by norm_num : (0 : ℝ) ≤ 1 / 2) ω
    have ht2 : 0 ≤ t - 2 := by
      have h2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
        exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
      linarith
    exact ⟨(Real.rpow_pos_of_pos hμ0 _).le, Real.rpow_le_one hμ0.le hμ1 ht2⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma integrable_decayMajorant (prop : DynamicalPropagator env D) (r t : ℝ) :
    Integrable (decayMajorant prop r t) env.ℙ := by
  classical
  have hm : Measurable (decayMajorant prop r t) :=
    Measurable.ite (measurableSet_le ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_thresholdT prop (1 / 2) r)) measurable_const)
      ((measurable_muRate prop (1 / 2)).pow_const (t - 2)) measurable_const
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨h0, h1⟩ := decayMajorant_bounds prop r t ω
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1

private lemma tendsto_integral_decayMajorant_zero (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2) (r : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ ω, decayMajorant prop r t ω ∂env.ℙ) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (decayMajorant prop r t) env.ℙ :=
    Eventually.of_forall fun t ↦ (integrable_decayMajorant prop r t).aestronglyMeasurable
  have hdom : ∀ᶠ t : ℝ in atTop, ∀ᵐ ω ∂env.ℙ, ‖decayMajorant prop r t ω‖ ≤ 1 :=
    Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
      obtain ⟨h0, h1⟩ := decayMajorant_bounds prop r t ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hpt : ∀ᵐ ω ∂env.ℙ, Tendsto (fun t : ℝ ↦ decayMajorant prop r t ω) atTop (𝓝 0) := by
    filter_upwards [muRate_lt_one_ae prop h1 h2 (by norm_num : (0 : ℝ) < 1 / 2)] with ω hμ_lt
    have hμ0 := muRate_pos prop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ω
    refine ((tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ_lt).comp
      (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (thresholdT prop (1 / 2) r ω : ℝ)] with t ht
    classical
    dsimp only [Function.comp_apply, id_eq, decayMajorant]
    rw [ite_eq_left ht, sub_eq_add_neg]
  simpa only [integral_zero] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas hdom
      (integrable_const 1) hpt

private lemma iSup_contractionCoeff_bounds (prop : DynamicalPropagator env D) {r : ℝ} (hr : 0 ≤ r)
    (t : ℝ) (ω : Ω) :
    0 ≤ (⨆ s ∈ Set.Icc (-r) r,
        max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) ∧
      (⨆ s ∈ Set.Icc (-r) r,
        max (contractionCoeff (prop.φ s (s + t) ω))
          (contractionCoeff (prop.φ (s - t) s ω))) ≤ 1 := by
  have hstep : ∀ s : ℝ, (⨆ (_ : s ∈ Set.Icc (-r) r),
      max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) ≤ 1 :=
    fun s ↦ by
      by_cases hs : s ∈ Set.Icc (-r) r
      · simp only [hs, ciSup_pos]
        exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)
      · have : IsEmpty (s ∈ Set.Icc (-r) r) := ⟨hs⟩; rw [Real.iSup_of_isEmpty]; exact zero_le_one
  refine ⟨?_, ciSup_le hstep⟩
  have hbdd : BddAbove (Set.range fun s : ℝ ↦ ⨆ (_ : s ∈ Set.Icc (-r) r),
      max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact hstep s⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr⟩
  refine le_trans ?_ (le_ciSup hbdd (0 : ℝ))
  simp only [h0, ciSup_pos]; exact le_max_of_le_left (contractionCoeff_nonneg _)

/-- For every $r \ge 0$, the upper Lebesgue expectation of
$\sup_{|s| \le r} \max(c(\varphi_{s,s+t}^\omega), c(\varphi_{s-t,s}^\omega))$ tends to $0$ as
$t \to \infty$. -/
theorem DynamicalPropagator.tendsto_lintegral_iSup_contractionCoeff_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t : ℝ ↦ ∫⁻ ω, ENNReal.ofReal (⨆ s ∈ Set.Icc (-r) r,
      max (contractionCoeff (prop.φ s (s + t) ω))
        (contractionCoeff (prop.φ (s - t) s ω))) ∂env.ℙ) atTop (𝓝 0) := by
  have hmaj_lim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (∫ ω, decayMajorant prop r t ω ∂env.ℙ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_integral_decayMajorant_zero prop h1 h2 r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_decayMajorant prop r t)
    (Eventually.of_forall fun ω ↦ (decayMajorant_bounds prop r t ω).1)]
  refine lintegral_mono_ae ((prop.ae_iSup_contractionCoeff_le_muRate_rpow h1 h2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mono fun ω hω ↦
      ENNReal.ofReal_le_ofReal ?_)
  classical
  dsimp [decayMajorant]; split_ifs with ht
  · exact hω r hr t ht
  · exact (iSup_contractionCoeff_bounds prop hr t ω).2

/-- When the bounded-interval supremum of contraction coefficients is almost-everywhere strongly
measurable for large $t$, its Bochner expectation tends to $0$ as $t \to \infty$. -/
theorem DynamicalPropagator.tendsto_integral_iSup_contractionCoeff_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {r : ℝ} (hr : 0 ≤ r)
    (hmeas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (fun ω ↦ ⨆ s ∈ Set.Icc (-r) r,
      max (contractionCoeff (prop.φ s (s + t) ω))
        (contractionCoeff (prop.φ (s - t) s ω))) env.ℙ) :
    Tendsto (fun t : ℝ ↦ ∫ ω, (⨆ s ∈ Set.Icc (-r) r,
      max (contractionCoeff (prop.φ s (s + t) ω))
        (contractionCoeff (prop.φ (s - t) s ω))) ∂env.ℙ) atTop (𝓝 0) := by
  have hbnd := prop.ae_iSup_contractionCoeff_le_muRate_rpow h1 h2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine squeeze_zero'
    (Eventually.of_forall fun t ↦ integral_nonneg fun ω ↦
      (iSup_contractionCoeff_bounds prop hr t ω).1) ?_
    (tendsto_integral_decayMajorant_zero prop h1 h2 r)
  filter_upwards [hmeas] with t ht_meas
  have hf_int : Integrable (fun ω ↦ ⨆ s ∈ Set.Icc (-r) r,
      max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) env.ℙ :=
    Integrable.mono' (integrable_const (1 : ℝ)) ht_meas (Eventually.of_forall fun ω ↦ by
      obtain ⟨h0, h1'⟩ := iSup_contractionCoeff_bounds prop hr t ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1')
  refine integral_mono_ae hf_int (integrable_decayMajorant prop r t) (hbnd.mono fun ω hω ↦ ?_)
  classical
  dsimp [decayMajorant]; split_ifs with ht
  · exact hω r hr t ht
  · exact (iSup_contractionCoeff_bounds prop hr t ω).2

/-- Unconditional Bochner expectation limit
$\lim_{t \to \infty} \mathbb{E}[\max(c(\varphi_{0,t}), c(\varphi_{-t,0}))] = 0$. -/
theorem DynamicalPropagator.tendsto_integral_max_contractionCoeff_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    Tendsto (fun t : ℝ ↦ ∫ ω,
      max (contractionCoeff (prop.φ 0 t ω)) (contractionCoeff (prop.φ (-t) 0 ω)) ∂env.ℙ)
        atTop (𝓝 0) := by
  have heq : ∀ t : ℝ, ∀ ω : Ω, (⨆ s ∈ Set.Icc (-(0 : ℝ)) 0,
      max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) =
        max (contractionCoeff (prop.φ 0 t ω)) (contractionCoeff (prop.φ (-t) 0 ω)) := fun t ω ↦ by
    refine le_antisymm (ciSup_le fun s ↦ ?_) ?_
    · by_cases hs : s ∈ Set.Icc (-(0 : ℝ)) 0
      · obtain rfl : s = 0 := le_antisymm hs.2 (by linarith [hs.1]); simp
      · have : IsEmpty (s ∈ Set.Icc (-(0 : ℝ)) 0) := ⟨hs⟩
        rw [Real.iSup_of_isEmpty]; exact le_max_of_le_left (contractionCoeff_nonneg _)
    · have hbdd : BddAbove (Set.range fun s : ℝ ↦ ⨆ (_ : s ∈ Set.Icc (-(0 : ℝ)) 0),
          max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω))) :=
        ⟨1, by
          rintro _ ⟨s, rfl⟩; dsimp only
          by_cases hs : s ∈ Set.Icc (-(0 : ℝ)) 0
          · simp only [hs, ciSup_pos]
            exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)
          · have : IsEmpty (s ∈ Set.Icc (-(0 : ℝ)) 0) := ⟨hs⟩
            rw [Real.iSup_of_isEmpty]; exact zero_le_one⟩
      refine le_trans ?_ (le_ciSup hbdd (0 : ℝ)); simp
  simpa only [heq] using prop.tendsto_integral_iSup_contractionCoeff_zero h1 h2 le_rfl (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp_rw [heq t]
    exact ((aemeasurable_contractionCoeff_comp (prop.measurable_φ ht).aemeasurable
      (h1.mono fun _ hω ↦ hω ht)).max (aemeasurable_contractionCoeff_comp
        (prop.measurable_φ (neg_nonpos.mpr ht)).aemeasurable
        (h1.mono fun _ hω ↦ hω (neg_nonpos.mpr ht)))).aestronglyMeasurable)

/-- Discrete-time Bochner expectation decay
$\lim_{n \to \infty} \mathbb{E}[c(\varphi_{0,n})] = 0$. -/
theorem DynamicalPropagator.tendsto_integral_contractionCoeff_nat_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    Tendsto (fun n : ℕ ↦ ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ contractionCoeff_nonneg _) (fun n ↦ ?_)
    ((prop.tendsto_integral_max_contractionCoeff_zero h1 h2).comp tendsto_natCast_atTop_atTop)
  have ht : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine integral_mono
    (Integrable.mono' (integrable_const (1 : ℝ))
      (aestronglyMeasurable_contractionCoeff_comp (prop.measurable_φ ht).aemeasurable
        (h1.mono fun _ hω ↦ hω ht))
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (contractionCoeff_nonneg _)]
        exact contractionCoeff_le_one _))
    (Integrable.mono' (integrable_const (1 : ℝ))
      (((aemeasurable_contractionCoeff_comp (prop.measurable_φ ht).aemeasurable
        (h1.mono fun _ hω ↦ hω ht)).max (aemeasurable_contractionCoeff_comp
          (prop.measurable_φ (neg_nonpos.mpr ht)).aemeasurable
          (h1.mono fun _ hω ↦ hω (neg_nonpos.mpr ht)))).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (contractionCoeff_nonneg _))]
        exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)))
    fun _ ↦ le_max_left _ _

end ContractionDecay

end Papers.arxiv_2509_08924
