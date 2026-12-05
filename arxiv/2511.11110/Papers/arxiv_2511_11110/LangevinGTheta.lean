module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.HypertriangleIntegral
public import Papers.arxiv_2511_11110.RandomFields

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Parameter Langevin Equation and the Noise Classes `𝓖_Θ` and `𝓖_{Θ,0}`

This module formalizes the multi-parameter Langevin differential equation (`Definition 2.21`,
`Example 2.22`, and `Remark 2.24`), the stationary-increment noise classes `𝓖_Θ` and `𝓖_{Θ,0}`
together with their equivalence relation (`Definition 2.26` and `Remark 2.27`), and the
transformations `𝓜_Θ` and `𝓜_Θ⁻¹` together with shared convergence-in-measure helpers used in
Section 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.langevinLHS` and `Papers.arxiv_2511_11110.SatisfiesLangevin`:
  integrated multi-parameter Langevin equation (`Definition 2.21` & `Remark 2.24`).
* `Papers.arxiv_2511_11110.langevinLHS_two` and
  `Papers.arxiv_2511_11110.SatisfiesLangevin.ae_rsIntegral_eq`: two-dimensional specialization
  (`Example 2.22`) and extension to arbitrary compact hyperrectangles and smooth integrands `g`.
* `Papers.arxiv_2511_11110.expRSApprox`, `Papers.arxiv_2511_11110.IsImproperExpRSIntegral`,
  `Papers.arxiv_2511_11110.HasContImproperExpRSIntegral`,
  `Papers.arxiv_2511_11110.MemGTheta`, `Papers.arxiv_2511_11110.MemGThetaZero`, and
  `Papers.arxiv_2511_11110.GThetaZeroEquiv`: improper exponential Riemann-Stieltjes integral
  `∫_{-∞}^t exp(Θ · u) dG(u)` and the noise classes `𝓖_Θ` and `𝓖_{Θ,0}` (`Definition 2.26` &
  `Remark 2.27`).
* `Papers.arxiv_2511_11110.mTheta` and `Papers.arxiv_2511_11110.mThetaInv`: the hypertriangle
  transformation `𝓜_Θ` and improper-integral inverse `𝓜_Θ⁻¹`.
* `Papers.arxiv_2511_11110.map_eq_of_ae_tendsto`,
  `Papers.arxiv_2511_11110.map_eq_of_tendstoInMeasure`,
  `Papers.arxiv_2511_11110.IsImproperExpRSIntegral.ae_rectIncrement_eq_rsIntegral`, and
  `Papers.arxiv_2511_11110.IsImproperExpRSIntegral.ae_rectIncrement_eq_rsIntegral_any`:
  distributional-limit and rectangular-increment lemmas for Section 4.

## Source correspondence

* Definition 2.21, Example 2.22, Remark 2.24 (`versio6.tex`, lines 382–417; cf. Remark 2.23,
  lines 408–412): `langevinLHS`, `SatisfiesLangevin`, `langevinLHS_two`,
  `SatisfiesLangevin.ae_rsIntegral_eq`.
* Definition 2.26 & Remark 2.27 (`versio6.tex`, lines 436–455; standing path continuity at line
  247): `expRSApprox`, `IsImproperExpRSIntegral`, `HasContImproperExpRSIntegral`, `MemGTheta`,
  `MemGThetaZero`, `GThetaZeroEquiv`, `MemGThetaZero.of_gThetaZeroEquiv`.

## Formalization notes

None.
-/

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

public section

namespace Papers.arxiv_2511_11110

section LangevinAndGTheta

variable {N : ℕ} {Ω : Type*}

private theorem continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Multi-parameter Langevin differential equation (Def 2.21, Ex 2.22, Rem 2.24) -/

/-- Left-hand side `∑_{u ⊆ {1, …, N}} (∏_{i ∈ u} Θ_i) ∫_0^t d_{-u} X(r) dr_u` of the integrated
multi-parameter Langevin equation at `t : Fin N → ℝ`. -/
noncomputable def langevinLHS (Θ : Fin N → ℝ) (X : (Fin N → ℝ) → Ω → ℝ)
    (t : Fin N → ℝ) (ω : Ω) : ℝ :=
  ∑ u : Finset (Fin N), (∏ i ∈ u, Θ i) * mixedRSIntegral u (fun _ ↦ 1) (fun r ↦ X r ω) 0 t

theorem langevinLHS_def (Θ : Fin N → ℝ) (X : (Fin N → ℝ) → Ω → ℝ) (t : Fin N → ℝ) (ω : Ω) :
    langevinLHS Θ X t ω =
      ∑ u : Finset (Fin N),
        (∏ i ∈ u, Θ i) * mixedRSIntegral u (fun _ ↦ 1) (fun r ↦ X r ω) 0 t := by
  rfl

/-- Two-dimensional specialization (`N = 2`): `langevinLHS Θ X t ω` expands into the four terms
corresponding to `d_{1,2} X + θ_1 d_2 X dt_1 + θ_2 d_1 X dt_2 + θ_1 θ_2 X dt_1 dt_2`. -/
theorem langevinLHS_two (Θ : Fin 2 → ℝ) (X : (Fin 2 → ℝ) → Ω → ℝ) (t : Fin 2 → ℝ) (ω : Ω) :
    langevinLHS Θ X t ω =
      rectIncrement (fun r ↦ X r ω) 0 t +
        Θ 0 * mixedRSIntegral ({0} : Finset (Fin 2)) (fun _ ↦ 1) (fun r ↦ X r ω) 0 t +
        Θ 1 * mixedRSIntegral ({1} : Finset (Fin 2)) (fun _ ↦ 1) (fun r ↦ X r ω) 0 t +
        (Θ 0 * Θ 1) *
          (orientationSign Finset.univ 0 t *
            ∫ r in hyperrect (0 ⊓ t) (0 ⊔ t), X r ω) := by
  rw [langevinLHS_def]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.prod_empty, one_mul, mixedRSIntegral_empty,
    (hasOrientedRSIntegral_one (fun r ↦ X r ω) 0 t).rsIntegral_eq,
    Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), h01, mixedRSIntegral_univ]
  simp only [one_mul]
  ring

/-- A random field `X` with driving field `G` satisfies the multi-parameter Langevin equation
with parameter `Θ` under `P` if both `X` and `G` have a.e. continuous sample paths and, for every
`t : Fin N → ℝ`, the integrated Langevin equation from `0` to `t` holds `P`-almost surely. -/
def SatisfiesLangevin [MeasurableSpace Ω] (Θ : Fin N → ℝ) (X G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  HasAEContinuousPaths X P ∧ HasAEContinuousPaths G P ∧
    ∀ t : Fin N → ℝ,
      (fun ω ↦ langevinLHS Θ X t ω) =ᵐ[P] fun ω ↦ rectIncrement (fun r ↦ G r ω) 0 t

theorem satisfiesLangevin_def [MeasurableSpace Ω] (Θ : Fin N → ℝ) (X G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) :
    SatisfiesLangevin Θ X G P =
      (HasAEContinuousPaths X P ∧ HasAEContinuousPaths G P ∧
        ∀ t : Fin N → ℝ,
          (fun ω ↦ langevinLHS Θ X t ω) =ᵐ[P] fun ω ↦ rectIncrement (fun r ↦ G r ω) 0 t) := by
  rfl

private theorem continuous_mixedRSIntegral_one_right (u : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    Continuous fun t ↦ mixedRSIntegral u (fun _ ↦ 1) f 0 t := by
  have heq : (fun t ↦ mixedRSIntegral u (fun _ ↦ 1) f 0 t) =
      fun t ↦ ∑ w ∈ uᶜ.powerset, (-1 : ℝ) ^ w.card *
        orientedSubBoxIntegral u (fun r ↦ f (coordSplice (uᶜ ∩ w) 0 r)) 0 t t := by
    ext t
    rw [mixedRSIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def]
    have hin : ∀ p ∈ subBoxIcc u (0 ⊓ t) (0 ⊔ t),
        subRSIntegral uᶜ (fun _ ↦ 1) f 0 t (subBoxSplice u t p) =
          ∑ w ∈ uᶜ.powerset, (-1 : ℝ) ^ w.card *
            f (coordSplice (uᶜ ∩ w) 0 (subBoxSplice u t p)) := fun p _ ↦ by
      rw [(hasOrientedSubRSIntegral_one uᶜ f 0 t _).subRSIntegral_eq, subRectIncrement_def]
      refine Finset.sum_congr rfl fun w _ ↦ congrArg ((-1 : ℝ) ^ w.card * f ·) ?_
      ext i
      by_cases hiu : i ∈ u
      · have hiuc : i ∉ uᶜ := Finset.notMem_compl.mpr hiu
        have hi_inter : i ∉ uᶜ ∩ w := fun h ↦ hiuc (Finset.mem_inter.mp h).1
        rw [coordSplice_of_notMem _ _ hiuc, coordSplice_of_notMem _ _ hi_inter]
      · have hiuc : i ∈ uᶜ := Finset.mem_compl.mpr hiu
        rw [coordSplice_of_mem _ _ hiuc]
        by_cases hiw : i ∈ w
        · have hi_inter : i ∈ uᶜ ∩ w := Finset.mem_inter.mpr ⟨hiuc, hiw⟩
          simp [hiw, hi_inter]
        · have hi_inter : i ∉ uᶜ ∩ w := fun h ↦ hiw (Finset.mem_inter.mp h).2
          rw [coordSplice_of_notMem _ _ hiw, coordSplice_of_notMem _ _ hi_inter, subBoxSplice_def]
          simp [hiu]
    have hmeas : MeasurableSet (subBoxIcc u (0 ⊓ t) (0 ⊔ t)) := by
      rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [setIntegral_congr_fun hmeas hin]
    have hint_w : ∀ w ∈ uᶜ.powerset, IntegrableOn
        (fun p : u → ℝ ↦ (-1 : ℝ) ^ w.card * f (coordSplice (uᶜ ∩ w) 0 (subBoxSplice u t p)))
        (subBoxIcc u (0 ⊓ t) (0 ⊔ t)) := fun w _ ↦ by
      have hcont_p : Continuous fun p : u → ℝ ↦
          coordSplice (uᶜ ∩ w) 0 (subBoxSplice u t p) := by
        refine continuous_pi fun i ↦ ?_
        by_cases hiw : i ∈ uᶜ ∩ w
        · have h0 : (fun p : u → ℝ ↦ coordSplice (uᶜ ∩ w) 0 (subBoxSplice u t p) i) =
              fun _ ↦ 0 := funext fun _ ↦ by simp [hiw]
          rw [h0]; exact continuous_const
        · by_cases hiu : i ∈ u
          · have hpr : (fun p : u → ℝ ↦ coordSplice (uᶜ ∩ w) 0 (subBoxSplice u t p) i) =
                fun p ↦ p ⟨i, hiu⟩ := funext fun p ↦ by
              rw [coordSplice_of_notMem _ _ hiw, subBoxSplice_def]; simp [hiu]
            rw [hpr]; exact continuous_apply (⟨i, hiu⟩ : u)
          · have hct : (fun p : u → ℝ ↦ coordSplice (uᶜ ∩ w) 0 (subBoxSplice u t p) i) =
                fun _ ↦ t i := funext fun _ ↦ by
              rw [coordSplice_of_notMem _ _ hiw, subBoxSplice_def]; simp [hiu]
            rw [hct]; exact continuous_const
      exact (continuous_const.mul (hf.comp hcont_p)).continuousOn.integrableOn_compact
        (isCompact_subBoxIcc u (0 ⊓ t) (0 ⊔ t))
    rw [integral_finsetSum _ hint_w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_const_mul, orientedSubBoxIntegral_def, subBoxSetIntegral_def]
    ring
  rw [heq]
  refine continuous_finset_sum_aux uᶜ.powerset fun w _ ↦ continuous_const.mul ?_
  exact continuous_orientedSubBoxIntegral_right u _
    (hf.comp (continuous_coordSplice (uᶜ ∩ w) continuous_const continuous_id)) 0

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Pathwise global simultaneous Langevin identity: if `SatisfiesLangevin Θ X G P`, then for
`P`-almost every `ω`, `langevinLHS Θ X t ω = rectIncrement (G · ω) 0 t` holds simultaneously for
**all** `t : Fin N → ℝ`. -/
theorem SatisfiesLangevin.ae_forall_langevinLHS_eq {Θ : Fin N → ℝ}
    {X G : (Fin N → ℝ) → Ω → ℝ} (hL : SatisfiesLangevin Θ X G P) :
    ∀ᵐ ω ∂P, ∀ t : Fin N → ℝ, langevinLHS Θ X t ω = rectIncrement (fun r ↦ G r ω) 0 t := by
  have hrat : ∀ q : Fin N → ℚ,
      (fun ω ↦ langevinLHS Θ X (fun i ↦ (q i : ℝ)) ω) =ᵐ[P]
        fun ω ↦ rectIncrement (fun r ↦ G r ω) 0 (fun i ↦ (q i : ℝ)) :=
    fun q ↦ hL.2.2 (fun i ↦ (q i : ℝ))
  have hdense : DenseRange (fun (q : Fin N → ℚ) (i : Fin N) ↦ (q i : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  filter_upwards [hL.1.ae_continuous, hL.2.1.ae_continuous, MeasureTheory.ae_all_iff.mpr hrat] with
    ω hXcont hGcont hq
  have hL_cont : Continuous fun t ↦ langevinLHS Θ X t ω := by
    simp_rw [langevinLHS_def]
    exact continuous_finset_sum_aux Finset.univ fun u _ ↦
      continuous_const.mul (continuous_mixedRSIntegral_one_right u hXcont)
  have hR_cont : Continuous fun t ↦ rectIncrement (fun r ↦ G r ω) 0 t := by
    simp_rw [rectIncrement_def]
    exact continuous_finset_sum_aux Finset.univ fun v _ ↦
      continuous_const.mul (hGcont.comp (continuous_coordSplice v continuous_const continuous_id))
  exact congrFun (hdense.equalizer hL_cont hR_cont (funext hq))

/-- Multiple Riemann-Stieltjes differential form of `SatisfiesLangevin`: for `P`-almost every `ω`,
every endpoint pair `s t : Fin N → ℝ`, and every smooth integrand `g` on `[s ⊓ t, s ⊔ t]`,
`∑ u, (∏ i ∈ u, Θ i) * mixedRSIntegral u g (X · ω) s t = rsIntegral g (G · ω) s t`. -/
theorem SatisfiesLangevin.ae_rsIntegral_eq {Θ : Fin N → ℝ} {X G : (Fin N → ℝ) → Ω → ℝ}
    (hL : SatisfiesLangevin Θ X G P) :
    ∀ᵐ ω ∂P, ∀ (s t : Fin N → ℝ) {g : (Fin N → ℝ) → ℝ},
      HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)) →
        ∑ u : Finset (Fin N), (∏ i ∈ u, Θ i) * mixedRSIntegral u g (fun r ↦ X r ω) s t =
          rsIntegral g (fun r ↦ G r ω) s t := by
  have hzero_rs : ∀ (g : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ),
      HasOrientedRSIntegral g (fun _ ↦ 0) s t 0 := by
    intro g s t
    by_cases hN : N = 0
    · subst hN
      rw [hasOrientedRSIntegral_def, Finset.univ_eq_empty, hasOrientedSubRSIntegral_empty_iff]
      simp
    · exact hasOrientedRSIntegral_zero_of_indep ⟨0, Nat.pos_of_ne_zero hN⟩ g (fun _ _ ↦ rfl) s t
  filter_upwards [hL.1.ae_continuous, hL.2.1.ae_continuous, hL.ae_forall_langevinLHS_eq] with
    ω hXcont hGcont hω s t g hg
  let fG : (Fin N → ℝ) → ℝ := fun r ↦ rectIncrement (fun x ↦ G x ω) 0 r
  have hG_diff : rsIntegral g fG s t = rsIntegral g (fun r ↦ G r ω) s t := by
    have hI0 : HasOrientedRSIntegral g (fun r ↦ G r ω) s t
        (rsIntegral g (fun r ↦ G r ω) s t) := by
      have h := hasOrientedSubRSIntegral_of_cont_smooth (u := Finset.univ)
        hGcont.continuousOn hg (right_mem_hyperrect_inf_sup s t)
      exact hasOrientedRSIntegral_rsIntegral ⟨_, hasOrientedRSIntegral_def g _ s t _ ▸ h⟩
    have hzero_v : ∀ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        HasOrientedRSIntegral g (fun r ↦ (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω) s t 0 := by
      intro v hv
      obtain ⟨j, hjv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
      refine hasOrientedRSIntegral_zero_of_indep j g (fun x c ↦ ?_) s t
      congr 1; congr 1
      ext k; by_cases hkv : k ∈ v
      · simp [hkv]
      · have hkj : k ≠ j := fun h ↦ hkv (h ▸ hjv)
        simp [hkv, Function.update, hkj]
    have hsum_er : HasOrientedRSIntegral g
        (fun r ↦ ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
          (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω) s t 0 := by
      classical
      let S := (Finset.univ : Finset (Finset (Fin N))).erase ∅
      suffices ∀ A : Finset (Finset (Fin N)), (∀ v ∈ A,
          HasOrientedRSIntegral g (fun r ↦ (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω) s t 0) →
          HasOrientedRSIntegral g (fun r ↦ ∑ v ∈ A,
            (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω) s t 0 from this S hzero_v
      intro A hA
      induction A using Finset.induction_on with
      | empty => simpa using hzero_rs g s t
      | insert a A ha ih =>
          have hfn : (fun r ↦ ∑ v ∈ insert a A, (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω) =
              fun r ↦ (-1 : ℝ) ^ a.card * G (coordSplice a 0 r) ω +
                ∑ v ∈ A, (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω :=
            funext fun _ ↦ Finset.sum_insert ha
          rw [hfn]
          simpa using (hA a (Finset.mem_insert_self a A)).add_right
            (ih fun v hv ↦ hA v (Finset.mem_insert_of_mem hv))
    have htot : fG = fun r ↦ G r ω +
        ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
          (-1 : ℝ) ^ v.card * G (coordSplice v 0 r) ω := by
      ext r
      dsimp only [fG]
      rw [rectIncrement_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset _))]
      simp
    have hIfG : HasOrientedRSIntegral g fG s t (rsIntegral g (fun r ↦ G r ω) s t) := by
      rw [htot]; simpa using hI0.add_right hsum_er
    exact hIfG.rsIntegral_eq
  rw [← hG_diff, show fG = fun r ↦ langevinLHS Θ X r ω from funext fun r ↦ (hω r).symm]
  let term : Finset (Fin N) → (Fin N → ℝ) → ℝ := fun u r ↦
    (∏ i ∈ u, Θ i) * mixedRSIntegral u (fun _ ↦ 1) (fun x ↦ X x ω) 0 r
  have hterm_rs : ∀ u : Finset (Fin N),
      HasOrientedRSIntegral g (term u) s t
        ((∏ i ∈ u, Θ i) * mixedRSIntegral u g (fun x ↦ X x ω) s t) := by
    intro u
    have h_indef : (fun r ↦ mixedRSIntegral u (fun _ ↦ 1) (fun x ↦ X x ω) 0 r) =
        fun r ↦ orientedSubBoxIntegral u
          (fun z ↦ subRectIncrement uᶜ (fun x ↦ X x ω) 0 r z) 0 r r := by
      ext r
      rw [mixedRSIntegral_def, orientedSubBoxIntegral_def, orientedSubBoxIntegral_def]
      congr 1
      rw [subBoxSetIntegral_def, subBoxSetIntegral_def, subBoxIcc_def]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun p _ ↦ ?_
      exact (hasOrientedSubRSIntegral_one uᶜ (fun x ↦ X x ω) 0 r _).subRSIntegral_eq
    obtain ⟨⟨Iu, hIu⟩, hval_u⟩ :=
      rsIntegral_indefBoxIncrement_eq_mixedRSIntegral u hXcont hg 0
    have hIu' : HasOrientedRSIntegral g
        (fun r ↦ mixedRSIntegral u (fun _ ↦ 1) (fun x ↦ X x ω) 0 r) s t
        (mixedRSIntegral u g (fun x ↦ X x ω) s t) := by
      rw [h_indef, ← hval_u, hIu.rsIntegral_eq]; exact hIu
    exact hIu'.const_mul_right (∏ i ∈ u, Θ i)
  have hsum_all : ∀ A : Finset (Finset (Fin N)),
      HasOrientedRSIntegral g (fun r ↦ ∑ u ∈ A, term u r) s t
        (∑ u ∈ A, (∏ i ∈ u, Θ i) * mixedRSIntegral u g (fun x ↦ X x ω) s t) := by
    intro A
    classical
    induction A using Finset.induction_on with
    | empty => simpa using hzero_rs g s t
    | insert a A ha ih =>
        have hfn : (fun r ↦ ∑ u ∈ insert a A, term u r) =
            fun r ↦ term a r + ∑ u ∈ A, term u r := funext fun _ ↦ Finset.sum_insert ha
        rw [hfn, Finset.sum_insert ha]
        exact (hterm_rs a).add_right ih
  exact (hsum_all Finset.univ).rsIntegral_eq.symm

/-! ### Noise classes `𝓖_Θ`, `𝓖_{Θ,0}`, and equivalence (Def 2.26, Rem 2.27) -/

/-- Truncated improper exponential Riemann-Stieltjes integral
`∫_{(-s, …, -s)}^t exp(Θ · u) dG(u)`. -/
noncomputable def expRSApprox (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (s : ℝ) (t : Fin N → ℝ) (ω : Ω) : ℝ :=
  rsIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) (fun _ ↦ -s) t

omit [MeasurableSpace Ω] in
theorem expRSApprox_def (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (s : ℝ) (t : Fin N → ℝ) (ω : Ω) :
    expRSApprox Θ G s t ω =
      rsIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) (fun _ ↦ -s) t := by
  rfl

theorem aemeasurable_rsIntegral_exp_linear (Θ : Fin N → ℝ)
    {G : (Fin N → ℝ) → Ω → ℝ} (hG : HasAEContinuousPaths G P) (a b : Fin N → ℝ) :
    AEMeasurable (fun ω ↦ rsIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) a b)
      P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have heq : (fun ω ↦ rsIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) a b) =
        fun ω ↦ G b ω := by
      ext ω
      rw [rsIntegral_def, Finset.univ_eq_empty, subRSIntegral_empty]
      simp
    rw [heq]; exact hG.aemeasurable b
  · have : NeZero N := ⟨hN.ne'⟩
    let S : ℕ → Ω → ℝ := fun K ω ↦
      uniformOrientedRSSum (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) a b K
    have hS_meas : ∀ K, AEMeasurable (S K) P := fun K ↦ by
      simp_rw [S, uniformOrientedRSSum_def, subProdRSSum_def, subRSSum_def]
      refine AEMeasurable.const_mul ?_ _
      refine Finset.aemeasurable_fun_sum Finset.univ fun c _ ↦ ?_
      refine AEMeasurable.const_mul ?_ _
      simp_rw [subRectIncrement_def]
      exact Finset.aemeasurable_fun_sum _ fun w _ ↦ (hG.aemeasurable _).const_mul _
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun K ↦ S K ω) atTop
        (nhds (rsIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) a b)) := by
      filter_upwards [hG.ae_continuous] with ω hω
      obtain ⟨I, hI⟩ := exists_hasOrientedRSIntegral_exp_linear Θ hω a b
      rw [hI.rsIntegral_eq]
      exact tendsto_uniformOrientedRSSum hI
    exact aemeasurable_of_tendsto_metrizable_ae atTop hS_meas hlim

/-- Under `HasAEContinuousPaths G P`, every truncated integral `expRSApprox Θ G s t` is
`P`-almost everywhere measurable. -/
theorem aemeasurable_expRSApprox (Θ : Fin N → ℝ) {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : HasAEContinuousPaths G P) (s : ℝ) (t : Fin N → ℝ) :
    AEMeasurable (expRSApprox Θ G s t) P :=
  aemeasurable_rsIntegral_exp_linear Θ hG (fun _ ↦ -s) t

/-- `Y : PosOrthant N → Ω → ℝ` is the improper exponential Riemann-Stieltjes integral
`∫_{-∞}^t exp(Θ · u) dG(u)` under `P` if every marginal `Y y` is `P`-a.e. measurable and
`expRSApprox Θ G s t` converges in `P`-measure to `Y (expPos t)` as `s → ∞` for every `t`. -/
def IsImproperExpRSIntegral (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (Y : PosOrthant N → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ y : PosOrthant N, AEMeasurable (Y y) P) ∧
    ∀ t : Fin N → ℝ,
      TendstoInMeasure P (fun s ω ↦ expRSApprox Θ G s t ω) atTop (Y (expPos t))

theorem isImproperExpRSIntegral_def (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (Y : PosOrthant N → Ω → ℝ) (P : Measure Ω) :
    IsImproperExpRSIntegral Θ G Y P =
      ((∀ y : PosOrthant N, AEMeasurable (Y y) P) ∧
        ∀ t : Fin N → ℝ,
          TendstoInMeasure P (fun s ω ↦ expRSApprox Θ G s t ω) atTop (Y (expPos t))) := by
  rfl

theorem IsImproperExpRSIntegral.aemeasurable {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (h : IsImproperExpRSIntegral Θ G Y P) (y : PosOrthant N) : AEMeasurable (Y y) P :=
  h.1 y

theorem IsImproperExpRSIntegral.tendstoInMeasure {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (h : IsImproperExpRSIntegral Θ G Y P) (t : Fin N → ℝ) :
    TendstoInMeasure P (fun s ω ↦ expRSApprox Θ G s t ω) atTop (Y (expPos t)) := h.2 t

/-- Uniqueness of the improper exponential Riemann-Stieltjes integral up to `P`-almost-every
equality at every `y : PosOrthant N`. -/
theorem IsImproperExpRSIntegral.ae_eq {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    {Y₁ Y₂ : PosOrthant N → Ω → ℝ} (h₁ : IsImproperExpRSIntegral Θ G Y₁ P)
    (h₂ : IsImproperExpRSIntegral Θ G Y₂ P) (y : PosOrthant N) :
    Y₁ y =ᵐ[P] Y₂ y := by
  simpa [expPos_logPos] using tendstoInMeasure_ae_unique (h₁.2 (logPos y)) (h₂.2 (logPos y))

/-- Uniqueness of continuous-path improper exponential Riemann-Stieltjes integrals up to
`FieldsIndistinguishable`. -/
theorem IsImproperExpRSIntegral.indistinguishable {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    {Y₁ Y₂ : PosOrthant N → Ω → ℝ} (h₁ : IsImproperExpRSIntegral Θ G Y₁ P)
    (h₂ : IsImproperExpRSIntegral Θ G Y₂ P)
    (hY₁ : HasAEContinuousPosPaths Y₁ P) (hY₂ : HasAEContinuousPosPaths Y₂ P) :
    FieldsIndistinguishable Y₁ Y₂ P := by
  have h1' := hasAEContinuousPosPaths_def Y₁ P ▸ hY₁
  have h2' := hasAEContinuousPosPaths_def Y₂ P ▸ hY₂
  have hcomp₁ : HasAEContinuousPaths (fun t ω ↦ Y₁ (expPos t) ω) P := by
    rw [hasAEContinuousPaths_def]
    refine ⟨fun t ↦ h1'.1 (expPos t), ?_⟩
    filter_upwards [h1'.2] with ω hω
    exact hω.comp continuous_expPos
  have hcomp₂ : HasAEContinuousPaths (fun t ω ↦ Y₂ (expPos t) ω) P := by
    rw [hasAEContinuousPaths_def]
    refine ⟨fun t ↦ h2'.1 (expPos t), ?_⟩
    filter_upwards [h2'.2] with ω hω
    exact hω.comp continuous_expPos
  have hae : ∀ t : Fin N → ℝ, (fun ω ↦ Y₁ (expPos t) ω) =ᵐ[P] fun ω ↦ Y₂ (expPos t) ω :=
    fun t ↦ h₁.ae_eq h₂ (expPos t)
  have hind := fieldsIndistinguishable_of_forall_ae_eq hcomp₁ hcomp₂ hae
  rw [fieldsIndistinguishable_def] at hind ⊢
  filter_upwards [hind] with ω hω y
  simpa [expPos_logPos] using hω (logPos y)

/-- `G` admits an a.e. path-continuous improper exponential Riemann-Stieltjes integral with
parameter `Θ` under `P` if there exists `Y : PosOrthant N → Ω → ℝ` satisfying both
`IsImproperExpRSIntegral Θ G Y P` and `HasAEContinuousPosPaths Y P`. -/
def HasContImproperExpRSIntegral (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P ∧ HasAEContinuousPosPaths Y P

theorem hasContImproperExpRSIntegral_def (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) :
    HasContImproperExpRSIntegral Θ G P =
      ∃ Y : PosOrthant N → Ω → ℝ,
        IsImproperExpRSIntegral Θ G Y P ∧ HasAEContinuousPosPaths Y P := by
  rfl

theorem HasContImproperExpRSIntegral.exists_isImproperExpRSIntegral {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} (h : HasContImproperExpRSIntegral Θ G P) :
    ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P :=
  let ⟨Y, hY, _⟩ := h; ⟨Y, hY⟩

theorem IsImproperExpRSIntegral.hasContImproperExpRSIntegral {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (h : IsImproperExpRSIntegral Θ G Y P) (hY : HasAEContinuousPosPaths Y P) :
    HasContImproperExpRSIntegral Θ G P :=
  ⟨Y, h, hY⟩

/-- A field `G` belongs to the class `𝓖_Θ` under `P` if `G` has stationary increments, almost
surely continuous realizations, and admits an improper exponential Riemann-Stieltjes integral
`Y(e^t) = ∫_{-∞}^t exp(Θ · u) dG(u)`. -/
def MemGTheta (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  HasStationaryIncrements G P ∧ HasAEContinuousPaths G P ∧
    ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P

theorem memGTheta_def (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) :
    MemGTheta Θ G P =
      (HasStationaryIncrements G P ∧ HasAEContinuousPaths G P ∧
        ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P) := by
  rfl

theorem MemGTheta.hasStationaryIncrements {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (h : MemGTheta Θ G P) : HasStationaryIncrements G P := h.1

theorem MemGTheta.hasAEContinuousPaths {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (h : MemGTheta Θ G P) : HasAEContinuousPaths G P := h.2.1

theorem MemGTheta.exists_isImproperExpRSIntegral {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (h : MemGTheta Θ G P) : ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P := h.2.2

/-- A field `G` belongs to the subclass `𝓖_{Θ,0}` if `G ∈ 𝓖_Θ` and `G(t) = 0` `P`-almost surely
for every `t` on the zero-sum hyperplane `coordSum t = 0`. -/
def MemGThetaZero (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  MemGTheta Θ G P ∧ ∀ t : Fin N → ℝ, coordSum t = 0 → G t =ᵐ[P] 0

theorem memGThetaZero_def (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) :
    MemGThetaZero Θ G P =
      (MemGTheta Θ G P ∧ ∀ t : Fin N → ℝ, coordSum t = 0 → G t =ᵐ[P] 0) := by
  rfl

theorem MemGThetaZero.memGTheta {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (h : MemGThetaZero Θ G P) : MemGTheta Θ G P := h.1

theorem MemGThetaZero.ae_coordSum_zero {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (h : MemGThetaZero Θ G P) {t : Fin N → ℝ} (ht : coordSum t = 0) : G t =ᵐ[P] 0 := h.2 t ht

/-- Under `MemGThetaZero Θ G P`, almost every sample path `t ↦ G t ω` vanishes simultaneously at
**all** points `t` satisfying `coordSum t = 0`. -/
theorem MemGThetaZero.ae_forall_coordSum_zero {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGThetaZero Θ G P) :
    ∀ᵐ ω ∂P, ∀ t : Fin N → ℝ, coordSum t = 0 → G t ω = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : G 0 =ᵐ[P] 0 := hG.2 0 coordSum_zero
    filter_upwards [h0] with ω hω t _
    rw [Subsingleton.elim t 0]; exact hω
  · let i₀ : Fin N := ⟨0, hN⟩
    let projZero : (Fin N → ℝ) → Fin N → ℝ :=
      fun x ↦ Function.update x i₀ (-∑ j ∈ Finset.univ.erase i₀, x j)
    have hproj_sum : ∀ x, coordSum (projZero x) = 0 := fun x ↦ by
      simp only [coordSum_def, projZero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase i₀,
          Function.update x i₀ (-∑ k ∈ Finset.univ.erase i₀, x k) j =
          ∑ j ∈ Finset.univ.erase i₀, x j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest]; ring
    have hproj_id : ∀ t, coordSum t = 0 → projZero t = t := fun t ht ↦ by
      ext j; by_cases hj : j = i₀
      · subst hj
        simp only [projZero, Function.update_self]
        rw [coordSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at ht
        linarith
      · simp [projZero, hj]
    have hproj_cont : Continuous projZero :=
      continuous_id.update i₀
        ((continuous_finset_sum_aux _ fun j _ ↦ continuous_apply j).neg)
    have hrat : ∀ q : Fin N → ℚ, G (projZero fun i ↦ (q i : ℝ)) =ᵐ[P] 0 :=
      fun q ↦ hG.2 _ (hproj_sum _)
    have hdense : DenseRange (fun (q : Fin N → ℚ) (i : Fin N) ↦ (q i : ℝ)) :=
      DenseRange.piMap fun _ ↦ Rat.denseRange_cast
    filter_upwards [hG.1.2.1.ae_continuous, MeasureTheory.ae_all_iff.mpr hrat] with ω hcont hq t ht
    have hq' : (fun x ↦ G (projZero x) ω) ∘ (fun (q : Fin N → ℚ) i ↦ (q i : ℝ)) =
        (fun _ ↦ (0 : ℝ)) ∘ (fun (q : Fin N → ℚ) i ↦ (q i : ℝ)) := funext hq
    have hEq := congrFun (hdense.equalizer (hcont.comp hproj_cont) continuous_const hq') t
    change G (projZero t) ω = 0 at hEq
    rwa [hproj_id t ht] at hEq

/-- Equivalence relation on `𝓖_{Θ,0}`: `G` and `G'` are equivalent if for `P`-almost every `ω`,
their difference `F(t) = G'(t) - G(t)` admits a nonempty-proper-coordinate decomposition
`∑_{∅ ≠ v ⊊ {1, …, N}} f^{(v)}(t_v)` and vanishes for all `t` with `coordSum t = 0`. -/
def GThetaZeroEquiv (G G' : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, IsNonemptyProperCoordDecomp (fun t ↦ G' t ω - G t ω) ∧
    ∀ t : Fin N → ℝ, coordSum t = 0 → G' t ω - G t ω = 0

theorem gThetaZeroEquiv_def (G G' : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) :
    GThetaZeroEquiv G G' P =
      (∀ᵐ ω ∂P, IsNonemptyProperCoordDecomp (fun t ↦ G' t ω - G t ω) ∧
        ∀ t : Fin N → ℝ, coordSum t = 0 → G' t ω - G t ω = 0) := by
  rfl

theorem GThetaZeroEquiv.refl (G : (Fin N → ℝ) → Ω → ℝ) (P : Measure Ω) :
    GThetaZeroEquiv G G P := by
  refine Eventually.of_forall fun ω ↦ ⟨?_, fun t _ ↦ sub_self _⟩
  rw [isNonemptyProperCoordDecomp_def]
  exact ⟨fun _ _ ↦ 0, fun t ↦ by simp⟩

theorem GThetaZeroEquiv.symm {G G' : (Fin N → ℝ) → Ω → ℝ} (h : GThetaZeroEquiv G G' P) :
    GThetaZeroEquiv G' G P := by
  filter_upwards [h] with ω ⟨hF, h0⟩
  rw [isNonemptyProperCoordDecomp_def] at hF ⊢
  obtain ⟨f, hf⟩ := hF
  refine ⟨⟨fun v x ↦ -f v x, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have := congrArg Neg.neg (hf t)
    simpa [Finset.sum_neg_distrib] using this
  · linarith [h0 t ht]

theorem GThetaZeroEquiv.trans {G₁ G₂ G₃ : (Fin N → ℝ) → Ω → ℝ}
    (h₁₂ : GThetaZeroEquiv G₁ G₂ P) (h₂₃ : GThetaZeroEquiv G₂ G₃ P) :
    GThetaZeroEquiv G₁ G₃ P := by
  filter_upwards [h₁₂, h₂₃] with ω ⟨hF₁, h0₁⟩ ⟨hF₂, h0₂⟩
  rw [isNonemptyProperCoordDecomp_def] at hF₁ hF₂ ⊢
  obtain ⟨f₁, hf₁⟩ := hF₁
  obtain ⟨f₂, hf₂⟩ := hF₂
  refine ⟨⟨fun v x ↦ f₁ v x + f₂ v x, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · calc
      G₃ t ω - G₁ t ω = (G₂ t ω - G₁ t ω) + (G₃ t ω - G₂ t ω) := by ring
      _ = _ := by rw [hf₁ t, hf₂ t, ← Finset.sum_add_distrib]
  · linarith [h0₁ t ht, h0₂ t ht]

/-- Setoid of random fields under `GThetaZeroEquiv · · P`. -/
def gThetaZeroEquivSetoid (P : Measure Ω) : Setoid ((Fin N → ℝ) → Ω → ℝ) where
  r G G' := GThetaZeroEquiv G G' P
  iseqv := ⟨fun G ↦ GThetaZeroEquiv.refl G P, GThetaZeroEquiv.symm, GThetaZeroEquiv.trans⟩

theorem FieldsIndistinguishable.gThetaZeroEquiv {G G' : (Fin N → ℝ) → Ω → ℝ}
    (h : FieldsIndistinguishable G G' P) : GThetaZeroEquiv G G' P := by
  rw [fieldsIndistinguishable_def] at h
  filter_upwards [h] with ω hω
  refine ⟨?_, fun t _ ↦ by simp [hω t]⟩
  rw [isNonemptyProperCoordDecomp_def]
  exact ⟨fun _ _ ↦ 0, fun t ↦ by simp [hω t]⟩

omit [MeasurableSpace Ω] in
/-- Deterministic differential vanishing lemma: any function `F` admitting a proper-coordinate
decomposition has zero oriented Riemann-Stieltjes integral `∫_s^t g(u) dF(u) = 0` against every
integrand `g` on every hyperrectangle `[s, t]`. -/
theorem hasOrientedRSIntegral_zero_of_isProperCoordDecomp {F : (Fin N → ℝ) → ℝ}
    (hF : IsProperCoordDecomp F) (g : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    HasOrientedRSIntegral g F s t 0 := by
  rw [isProperCoordDecomp_def] at hF
  obtain ⟨H, hH⟩ := hF
  rw [funext hH]
  suffices ∀ A : Finset (Finset (Fin N)),
      (∀ u ∈ A, u ≠ Finset.univ) →
      HasOrientedRSIntegral g (fun r ↦ ∑ u ∈ A, H u (fun j ↦ r j.1)) s t 0 by
    exact this ((Finset.univ : Finset (Fin N)).powerset.erase Finset.univ)
      fun u hu ↦ (Finset.mem_erase.mp hu).1
  intro A hA
  classical
  induction A using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · rw [hasOrientedRSIntegral_def, Finset.univ_eq_empty, hasOrientedSubRSIntegral_empty_iff]
        simp
      · exact hasOrientedRSIntegral_zero_of_indep ⟨0, hN⟩ g (fun _ _ ↦ rfl) s t
  | insert u A hu ih =>
      have hu_ne : u ≠ Finset.univ := hA u (Finset.mem_insert_self u A)
      obtain ⟨j, hju⟩ : uᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hc ↦
        hu_ne (by simpa [hc] using (compl_compl u).symm)
      have hsingle : HasOrientedRSIntegral g (fun r ↦ H u (fun k ↦ r k.1)) s t 0 := by
        refine hasOrientedRSIntegral_zero_of_indep j g (fun x c ↦ ?_) s t
        congr 1; ext ⟨k, hku⟩
        have hkj : k ≠ j := fun h ↦ Finset.mem_compl.mp hju (h ▸ hku)
        simp [Function.update, hkj]
      have hfn : (fun r : Fin N → ℝ ↦ ∑ w ∈ insert u A, H w (fun k ↦ r k.1)) =
          fun r ↦ H u (fun k ↦ r k.1) + ∑ w ∈ A, H w (fun k ↦ r k.1) :=
        funext fun _ ↦ Finset.sum_insert hu
      rw [hfn]
      simpa using hsingle.add_right (ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw))

/-- Transfer of `IsImproperExpRSIntegral` across `GThetaZeroEquiv` when `G` has a.e. continuous
paths. -/
theorem IsImproperExpRSIntegral.of_gThetaZeroEquiv {Θ : Fin N → ℝ}
    {G G' : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsImproperExpRSIntegral Θ G Y P) (hG_cont : HasAEContinuousPaths G P)
    (heq : GThetaZeroEquiv G G' P) :
    IsImproperExpRSIntegral Θ G' Y P := by
  refine ⟨hY.aemeasurable, fun t ↦ ?_⟩
  have hae_approx : ∀ s : ℝ, expRSApprox Θ G s t =ᵐ[P] expRSApprox Θ G' s t := fun s ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · filter_upwards [heq] with ω ⟨_, h0⟩
      rw [expRSApprox_def, expRSApprox_def, rsIntegral_def, rsIntegral_def,
        Finset.univ_eq_empty, subRSIntegral_empty, subRSIntegral_empty]
      have ht0 : coordSum t = 0 := by rw [coordSum_def]; simp
      simp [sub_eq_zero.mp (h0 t ht0)]
    · have : NeZero N := ⟨hN.ne'⟩
      filter_upwards [hG_cont.ae_continuous, heq] with ω hGω ⟨hF, _⟩
      obtain ⟨I, hI⟩ := exists_hasOrientedRSIntegral_exp_linear Θ hGω (fun _ ↦ -s) t
      have hF0 := hasOrientedRSIntegral_zero_of_isProperCoordDecomp hF.isProperCoordDecomp
        (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun _ ↦ -s) t
      have hsplit : (fun r ↦ G' r ω) = fun r ↦ G r ω + (G' r ω - G r ω) :=
        funext fun _ ↦ by ring
      have hI' : HasOrientedRSIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i))
          (fun r ↦ G' r ω) (fun _ ↦ -s) t I := by
        rw [hsplit]; simpa using hI.add_right hF0
      rw [expRSApprox_def, expRSApprox_def, hI.rsIntegral_eq, hI'.rsIntegral_eq]
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ((tendstoInMeasure_iff_norm.mp (hY.tendstoInMeasure t)) ε hε).congr fun s ↦
    measure_congr ?_
  filter_upwards [hae_approx s] with ω hω
  simp [hω]

/-- Transfer of `HasContImproperExpRSIntegral` across `GThetaZeroEquiv` when `G` has a.e.
continuous paths. -/
theorem HasContImproperExpRSIntegral.of_gThetaZeroEquiv {Θ : Fin N → ℝ}
    {G G' : (Fin N → ℝ) → Ω → ℝ} (hGc : HasContImproperExpRSIntegral Θ G P)
    (hG_cont : HasAEContinuousPaths G P) (heq : GThetaZeroEquiv G G' P) :
    HasContImproperExpRSIntegral Θ G' P :=
  let ⟨Y, hY, hYcont⟩ := hGc
  ⟨Y, hY.of_gThetaZeroEquiv hG_cont heq, hYcont⟩

/-- If `G ∈ 𝓖_{Θ,0}` and `G'` has a.e. continuous paths with `GThetaZeroEquiv G G' P`, then
`G' ∈ 𝓖_{Θ,0}` and `G'` has the same improper exponential Riemann-Stieltjes integral as `G`. -/
theorem MemGThetaZero.of_gThetaZeroEquiv {Θ : Fin N → ℝ} {G G' : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGThetaZero Θ G P) (hG'_cont : HasAEContinuousPaths G' P)
    (heq : GThetaZeroEquiv G G' P) :
    MemGThetaZero Θ G' P := by
  have hrect_eq : ∀ s t : Fin N → ℝ,
      fieldRectIncrement G' s t =ᵐ[P] fieldRectIncrement G s t := fun s t ↦ by
    filter_upwards [heq] with ω ⟨hF, _⟩
    have h0 := rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr hF.isProperCoordDecomp s t
    have hsplit : (fun r ↦ G' r ω) = fun r ↦ G r ω + (G' r ω - G r ω) := funext fun _ ↦ by ring
    rw [fieldRectIncrement_apply, fieldRectIncrement_apply, hsplit, rectIncrement_add, h0, add_zero]
  have hstat : HasStationaryIncrements G' P := by
    rw [hasStationaryIncrements_def]
    refine ⟨hG'_cont.aemeasurable, fun n h s t ↦ ?_⟩
    have hae1 : (fun ω i ↦ fieldRectIncrement G' (s i + h) (t i + h) ω) =ᵐ[P]
        fun ω i ↦ fieldRectIncrement G (s i + h) (t i + h) ω := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr fun i : Fin n ↦
        hrect_eq (s i + h) (t i + h)] with ω hω using funext hω
    have hae2 : (fun ω i ↦ fieldRectIncrement G' (s i) (t i) ω) =ᵐ[P]
        fun ω i ↦ fieldRectIncrement G (s i) (t i) ω := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr fun i : Fin n ↦
        hrect_eq (s i) (t i)] with ω hω using funext hω
    exact (Measure.map_congr hae1).trans
      ((hG.1.1.map_fin_eq n h s t).trans (Measure.map_congr hae2).symm)
  obtain ⟨Y, hY⟩ := hG.memGTheta.exists_isImproperExpRSIntegral
  have hY' : IsImproperExpRSIntegral Θ G' Y P :=
    hY.of_gThetaZeroEquiv hG.memGTheta.hasAEContinuousPaths heq
  refine ⟨⟨hstat, hG'_cont, ⟨Y, hY'⟩⟩, fun t ht ↦ ?_⟩
  filter_upwards [hG.2 t ht, heq] with ω hG0 ⟨_, h0⟩
  change G' t ω = 0
  have hG0' : G t ω = 0 := hG0
  linarith [h0 t ht]

/-! ### Transformations `𝓜_Θ` and `𝓜_Θ⁻¹` -/

/-- The transformation `(𝓜_Θ Y)(t)`, mapping a field `Y` on `PosOrthant N` to
`signAdjustedHypertriangleRSIntegral (fun u ↦ exp (-∑ i, Θ i * u i)) (fun u ↦ Y (expPos u)) t`.
-/
noncomputable def mTheta (Θ : Fin N → ℝ) (Y : PosOrthant N → Ω → ℝ)
    (t : Fin N → ℝ) (ω : Ω) : ℝ :=
  signAdjustedHypertriangleRSIntegral (fun u ↦ Real.exp (-∑ i, Θ i * u i))
    (fun u ↦ Y (expPos u) ω) t

omit [MeasurableSpace Ω] in
theorem mTheta_def (Θ : Fin N → ℝ) (Y : PosOrthant N → Ω → ℝ) (t : Fin N → ℝ) (ω : Ω) :
    mTheta Θ Y t ω =
      signAdjustedHypertriangleRSIntegral (fun u ↦ Real.exp (-∑ i, Θ i * u i))
        (fun u ↦ Y (expPos u) ω) t := by
  rfl

/-- Chosen improper exponential Riemann-Stieltjes integral `(𝓜_Θ⁻¹ G)(y)` for `G ∈ 𝓖_Θ`: selects
a witness with `HasAEContinuousPosPaths` whenever `HasContImproperExpRSIntegral Θ G P` holds,
else an arbitrary `IsImproperExpRSIntegral` witness, and `0` when none exists. -/
noncomputable def mThetaInv (Θ : Fin N → ℝ) (G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) : PosOrthant N → Ω → ℝ :=
  by classical
     exact if hc : HasContImproperExpRSIntegral Θ G P then
       Classical.choose hc
     else if h : ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P then
       Classical.choose h
     else 0

private theorem mThetaInv_isImproperExpRSIntegral_of_exists {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ}
    (hex : ∃ Y : PosOrthant N → Ω → ℝ, IsImproperExpRSIntegral Θ G Y P) :
    IsImproperExpRSIntegral Θ G (mThetaInv Θ G P) P := by
  classical
  dsimp only [mThetaInv]
  by_cases hc : HasContImproperExpRSIntegral Θ G P
  · split_ifs
    exact (Classical.choose_spec hc).1
  · split_ifs
    exact Classical.choose_spec hex

theorem mThetaInv_isImproperExpRSIntegral {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) :
    IsImproperExpRSIntegral Θ G (mThetaInv Θ G P) P :=
  mThetaInv_isImproperExpRSIntegral_of_exists hG.2.2

theorem mThetaInv_hasAEContinuousPosPaths {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (hGc : HasContImproperExpRSIntegral Θ G P) :
    HasAEContinuousPosPaths (mThetaInv Θ G P) P := by
  classical
  dsimp only [mThetaInv]
  split_ifs
  exact (Classical.choose_spec hGc).2

/-- Any witness `Y` of `IsImproperExpRSIntegral Θ G Y P` agrees `P`-almost surely at every
`y : PosOrthant N` with `mThetaInv Θ G P`. -/
theorem IsImproperExpRSIntegral.ae_eq_mThetaInv {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsImproperExpRSIntegral Θ G Y P) (y : PosOrthant N) :
    Y y =ᵐ[P] mThetaInv Θ G P y :=
  hY.ae_eq (mThetaInv_isImproperExpRSIntegral_of_exists ⟨Y, hY⟩) y

/-- Any path-continuous witness `Y` of `IsImproperExpRSIntegral Θ G Y P` is indistinguishable
from `mThetaInv Θ G P`. -/
theorem IsImproperExpRSIntegral.indistinguishable_mThetaInv {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsImproperExpRSIntegral Θ G Y P) (hYcont : HasAEContinuousPosPaths Y P) :
    FieldsIndistinguishable Y (mThetaInv Θ G P) P :=
  hY.indistinguishable (mThetaInv_isImproperExpRSIntegral_of_exists ⟨Y, hY⟩) hYcont
    (mThetaInv_hasAEContinuousPosPaths ⟨Y, hY, hYcont⟩)

/-- `mThetaInv` respects `GThetaZeroEquiv` `P`-almost surely at every `y : PosOrthant N`
unconditionally for `G ∈ 𝓖_Θ`. -/
theorem mThetaInv_ae_eq_of_gThetaZeroEquiv {Θ : Fin N → ℝ} {G G' : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) (heq : GThetaZeroEquiv G G' P) (y : PosOrthant N) :
    mThetaInv Θ G P y =ᵐ[P] mThetaInv Θ G' P y :=
  ((mThetaInv_isImproperExpRSIntegral hG).of_gThetaZeroEquiv
    hG.hasAEContinuousPaths heq).ae_eq_mThetaInv y

/-- `mThetaInv` respects `GThetaZeroEquiv` up to `FieldsIndistinguishable` when `G` admits a
path-continuous improper exponential Riemann-Stieltjes integral. -/
theorem mThetaInv_indist_of_gThetaZeroEquiv {Θ : Fin N → ℝ} {G G' : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGThetaZero Θ G P) (hGc : HasContImproperExpRSIntegral Θ G P)
    (heq : GThetaZeroEquiv G G' P) :
    FieldsIndistinguishable (mThetaInv Θ G P) (mThetaInv Θ G' P) P :=
  ((mThetaInv_isImproperExpRSIntegral hG.memGTheta).of_gThetaZeroEquiv
    hG.memGTheta.hasAEContinuousPaths heq).indistinguishable_mThetaInv
    (mThetaInv_hasAEContinuousPosPaths hGc)

/-! ### Measure-theoretic convergence helpers for Lemmas 4.1 and 4.2 -/

/-- If `A s → X` and `B s → Z` in `P`-measure on a finite measure space and `P.map (A s) =
P.map (B s)` for every `s : ℝ`, then `P.map X = P.map Z`. -/
theorem map_eq_of_tendstoInMeasure [IsFiniteMeasure P] {k : ℕ}
    {A B : ℝ → Ω → Fin k → ℝ} {X Z : Ω → Fin k → ℝ}
    (hA_meas : ∀ s, AEMeasurable (A s) P) (hB_meas : ∀ s, AEMeasurable (B s) P)
    (hX_meas : AEMeasurable X P) (hZ_meas : AEMeasurable Z P)
    (hA_lim : TendstoInMeasure P A atTop X) (hB_lim : TendstoInMeasure P B atTop Z)
    (hmap : ∀ s : ℝ, P.map (A s) = P.map (B s)) :
    P.map X = P.map Z := by
  have : IsFiniteMeasure (P.map X) := P.isFiniteMeasure_map X
  have : IsFiniteMeasure (P.map Z) := P.isFiniteMeasure_map Z
  obtain ⟨ns, hns, haeA⟩ := hA_lim.exists_seq_tendsto_ae'
  have hB_sub : TendstoInMeasure P (fun m ω ↦ B (ns m) ω) atTop Z := by
    rw [tendstoInMeasure_iff_norm] at hB_lim ⊢
    intro ε hε
    exact (hB_lim ε hε).comp hns
  obtain ⟨ms, hms, haeB⟩ := hB_sub.exists_seq_tendsto_ae
  have haeA' : ∀ᵐ ω ∂P, Tendsto (fun j ↦ A (ns (ms j)) ω) atTop (nhds (X ω)) := by
    filter_upwards [haeA] with ω hω using hω.comp hms.tendsto_atTop
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ : (Fin k → ℝ) →ᵇ ℝ ↦ ?_
  have hint_eq : ∀ j : ℕ, ∫ y, φ y ∂(P.map (A (ns (ms j)))) =
      ∫ y, φ y ∂(P.map (B (ns (ms j)))) := fun j ↦ by rw [hmap (ns (ms j))]
  have hchgA : ∀ j : ℕ, ∫ y, φ y ∂(P.map (A (ns (ms j)))) = ∫ ω, φ (A (ns (ms j)) ω) ∂P :=
    fun j ↦ integral_map (hA_meas _) φ.continuous.stronglyMeasurable.aestronglyMeasurable
  have hchgB : ∀ j : ℕ, ∫ y, φ y ∂(P.map (B (ns (ms j)))) = ∫ ω, φ (B (ns (ms j)) ω) ∂P :=
    fun j ↦ integral_map (hB_meas _) φ.continuous.stronglyMeasurable.aestronglyMeasurable
  have hchgX : ∫ y, φ y ∂(P.map X) = ∫ ω, φ (X ω) ∂P :=
    integral_map hX_meas φ.continuous.stronglyMeasurable.aestronglyMeasurable
  have hchgZ : ∫ y, φ y ∂(P.map Z) = ∫ ω, φ (Z ω) ∂P :=
    integral_map hZ_meas φ.continuous.stronglyMeasurable.aestronglyMeasurable
  have hlimA : Tendsto (fun j ↦ ∫ ω, φ (A (ns (ms j)) ω) ∂P) atTop (nhds (∫ ω, φ (X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun j ↦ (φ.continuous.measurable.comp_aemeasurable (hA_meas _)).aestronglyMeasurable)
      (integrable_const ‖φ‖)
      (fun _ ↦ Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm _) ?_
    filter_upwards [haeA'] with ω hω using (φ.continuous.tendsto _).comp hω
  have hlimB : Tendsto (fun j ↦ ∫ ω, φ (B (ns (ms j)) ω) ∂P) atTop (nhds (∫ ω, φ (Z ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun j ↦ (φ.continuous.measurable.comp_aemeasurable (hB_meas _)).aestronglyMeasurable)
      (integrable_const ‖φ‖)
      (fun _ ↦ Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm _) ?_
    filter_upwards [haeB] with ω hω using (φ.continuous.tendsto _).comp hω
  have hlimB' : Tendsto (fun j ↦ ∫ ω, φ (A (ns (ms j)) ω) ∂P) atTop (nhds (∫ ω, φ (Z ω) ∂P)) := by
    refine hlimB.congr fun j ↦ ?_
    rw [← hchgB j, ← hint_eq j, hchgA j]
  rw [hchgX, hchgZ]
  exact tendsto_nhds_unique hlimA hlimB'

/-- If `U K → X` and `V K → Z` `P`-almost everywhere on a finite measure space and
`P.map (U K) = P.map (V K)` for every `K : ℕ`, then `P.map X = P.map Z`. -/
theorem map_eq_of_ae_tendsto [IsFiniteMeasure P] {k : ℕ}
    {U V : ℕ → Ω → Fin k → ℝ} {X Z : Ω → Fin k → ℝ}
    (hU_meas : ∀ K, AEMeasurable (U K) P) (hV_meas : ∀ K, AEMeasurable (V K) P)
    (hU_ae : ∀ᵐ ω ∂P, Tendsto (fun K ↦ U K ω) atTop (nhds (X ω)))
    (hV_ae : ∀ᵐ ω ∂P, Tendsto (fun K ↦ V K ω) atTop (nhds (Z ω)))
    (hmap : ∀ K : ℕ, P.map (U K) = P.map (V K)) :
    P.map X = P.map Z := by
  have hX_meas : AEMeasurable X P := aemeasurable_of_tendsto_metrizable_ae atTop hU_meas hU_ae
  have hZ_meas : AEMeasurable Z P := aemeasurable_of_tendsto_metrizable_ae atTop hV_meas hV_ae
  have : IsFiniteMeasure (P.map X) := P.isFiniteMeasure_map X
  have : IsFiniteMeasure (P.map Z) := P.isFiniteMeasure_map Z
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ : (Fin k → ℝ) →ᵇ ℝ ↦ ?_
  rw [integral_map hX_meas φ.continuous.stronglyMeasurable.aestronglyMeasurable,
    integral_map hZ_meas φ.continuous.stronglyMeasurable.aestronglyMeasurable]
  have ht1 : Tendsto (fun K ↦ ∫ ω, φ (U K ω) ∂P) atTop (nhds (∫ ω, φ (X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun K ↦ (φ.continuous.measurable.comp_aemeasurable (hU_meas K)).aestronglyMeasurable)
      (integrable_const ‖φ‖) (fun _ ↦ Eventually.of_forall fun _ ↦ φ.norm_coe_le_norm _) ?_
    filter_upwards [hU_ae] with ω hω using (φ.continuous.tendsto _).comp hω
  have ht2 : Tendsto (fun K ↦ ∫ ω, φ (V K ω) ∂P) atTop (nhds (∫ ω, φ (Z ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun K ↦ (φ.continuous.measurable.comp_aemeasurable (hV_meas K)).aestronglyMeasurable)
      (integrable_const ‖φ‖) (fun _ ↦ Eventually.of_forall fun _ ↦ φ.norm_coe_le_norm _) ?_
    filter_upwards [hV_ae] with ω hω using (φ.continuous.tendsto _).comp hω
  have ht2' : Tendsto (fun K ↦ ∫ ω, φ (U K ω) ∂P) atTop (nhds (∫ ω, φ (Z ω) ∂P)) := by
    refine ht2.congr fun K ↦ ?_
    have hiU := integral_map (hU_meas K) φ.continuous.stronglyMeasurable.aestronglyMeasurable
    have hiV := integral_map (hV_meas K) φ.continuous.stronglyMeasurable.aestronglyMeasurable
    rw [← hiV, ← hmap K, hiU]
  exact tendsto_nhds_unique ht1 ht2'

/-- Coordinatewise convergence in measure implies convergence in measure of `Fin k → ℝ`-valued
random vectors. -/
theorem tendstoInMeasure_pi_of_eval {k : ℕ} {l : Filter ℝ}
    {F : ℝ → Ω → Fin k → ℝ} {Z : Ω → Fin k → ℝ}
    (h : ∀ i : Fin k, TendstoInMeasure P (fun s ω ↦ F s ω i) l (fun ω ↦ Z ω i)) :
    TendstoInMeasure P F l Z := by
  by_cases hk : k = 0
  · subst hk
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hempty : ∀ s : ℝ, {ω : Ω | ε ≤ ‖F s ω - Z ω‖} = ∅ := fun s ↦ by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rw [show F s ω - Z ω = 0 from Subsingleton.elim _ _, norm_zero]
      exact hε
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h_each : ∀ i : Fin k,
        Tendsto (fun s ↦ P {ω | ε ≤ ‖F s ω i - Z ω i‖}) l (nhds 0) :=
      fun i ↦ (tendstoInMeasure_iff_norm.mp (h i)) ε hε
    have hsum : Tendsto (fun s ↦ ∑ i : Fin k, P {ω | ε ≤ ‖F s ω i - Z ω i‖}) l (nhds 0) := by
      have hfin : ∀ I : Finset (Fin k),
          Tendsto (fun s ↦ ∑ i ∈ I, P {ω | ε ≤ ‖F s ω i - Z ω i‖}) l (nhds 0) := fun I ↦ by
        classical
        induction I using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | insert a I ha ih =>
            have hadd : (fun s ↦ ∑ i ∈ insert a I, P {ω | ε ≤ ‖F s ω i - Z ω i‖}) =
                fun s ↦ P {ω | ε ≤ ‖F s ω a - Z ω a‖} +
                  ∑ i ∈ I, P {ω | ε ≤ ‖F s ω i - Z ω i‖} :=
              funext fun _ ↦ Finset.sum_insert ha
            rw [hadd]
            simpa using (h_each a).add ih
      exact hfin Finset.univ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun s ↦ ?_
    refine le_trans (measure_mono fun ω hω ↦ ?_) (measure_biUnion_finset_le Finset.univ _)
    simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
    by_contra! hlt
    have hnorm : ‖F s ω - Z ω‖ < ε :=
      (pi_norm_lt_iff hε).mpr fun i ↦ by simpa using hlt i (Finset.mem_univ i)
    linarith

/-- Finite sums preserve convergence in measure. -/
theorem tendstoInMeasure_finset_sum {ι : Type*} {l : Filter ℝ} (I : Finset ι)
    {F : ι → ℝ → Ω → ℝ} {Z : ι → Ω → ℝ}
    (h : ∀ i ∈ I, TendstoInMeasure P (F i) l (Z i)) :
    TendstoInMeasure P (fun s ω ↦ ∑ i ∈ I, F i s ω) l (fun ω ↦ ∑ i ∈ I, Z i ω) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simp only [Finset.sum_empty, sub_self, norm_zero, hε.not_ge, ofPred_false, measure_empty]
      exact tendsto_const_nhds
  | insert a I ha ih =>
      have ha0 := h a (Finset.mem_insert_self a I)
      have hI0 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
      rw [tendstoInMeasure_iff_norm] at ha0 hI0 ⊢
      intro ε hε
      have hhalf : 0 < ε / 2 := half_pos hε
      have hsum : Tendsto (fun s : ℝ ↦
          P {ω | ε / 2 ≤ ‖F a s ω - Z a ω‖} +
            P {ω | ε / 2 ≤ ‖(∑ i ∈ I, F i s ω) - ∑ i ∈ I, Z i ω‖}) l (nhds 0) := by
        simpa using (ha0 (ε / 2) hhalf).add (hI0 (ε / 2) hhalf)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ zero_le) fun s ↦ le_trans (measure_mono fun ω hω ↦ ?_)
          (measure_union_le _ _)
      simp only [Finset.sum_insert ha, mem_ofPred_eq, mem_union] at hω ⊢
      by_contra! hlt
      have htri : ‖(F a s ω + ∑ i ∈ I, F i s ω) - (Z a ω + ∑ i ∈ I, Z i ω)‖ ≤
          ‖F a s ω - Z a ω‖ + ‖(∑ i ∈ I, F i s ω) - ∑ i ∈ I, Z i ω‖ := by
        simpa [add_sub_add_comm] using
          norm_add_le (F a s ω - Z a ω) ((∑ i ∈ I, F i s ω) - ∑ i ∈ I, Z i ω)
      linarith [htri, hlt.1, hlt.2]

/-- Scalar multiplication preserves convergence in measure. -/
theorem tendstoInMeasure_const_mul (c : ℝ) {l : Filter ℝ}
    {F : ℝ → Ω → ℝ} {Z : Ω → ℝ} (h : TendstoInMeasure P F l Z) :
    TendstoInMeasure P (fun s ω ↦ c * F s ω) l (fun ω ↦ c * Z ω) := by
  by_cases hc : c = 0
  · subst hc
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [zero_mul, sub_self, norm_zero, hε.not_ge, ofPred_false, measure_empty]
    exact tendsto_const_nhds
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    rw [tendstoInMeasure_iff_norm] at h ⊢
    intro ε hε
    refine (h (ε / |c|) (div_pos hε hc_pos)).congr fun s ↦
      measure_congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [mem_ofPred_eq, ← mul_sub, norm_mul, Real.norm_eq_abs, ← div_le_iff₀' hc_pos]

/-- Product of a deterministic scalar vanishing at infinity with a family converging in measure
vanishes in measure on a finite measure space. -/
theorem tendstoInMeasure_mul_zero_of_tendsto_zero [IsFiniteMeasure P]
    {c : ℝ → ℝ} (hc : Tendsto c atTop (nhds 0))
    {F : ℝ → Ω → ℝ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hF : TendstoInMeasure P F atTop Z) :
    TendstoInMeasure P (fun u ω ↦ c u * F u ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let A : ℕ → Set Ω := fun m ↦ {ω | (m : ℝ) ≤ ‖Z ω‖}
  have hA_meas : ∀ m, NullMeasurableSet (A m) P := fun _ ↦
    hZ.norm.nullMeasurable measurableSet_Ici
  have hA_anti : Antitone A := fun _ _ hmn _ hω ↦ by
    simp only [A, mem_ofPred_eq] at hω ⊢; exact (Nat.cast_le.mpr hmn).trans hω
  have hA_inter : (⋂ m : ℕ, A m) = ∅ := by
    ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A, mem_ofPred_eq,
      not_le]; exact exists_nat_gt ‖Z ω‖
  have hA_lim : Tendsto (fun m : ℕ ↦ P (A m)) atTop (nhds 0) := by
    have h := tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
    rwa [hA_inter, measure_empty] at h
  rw [ENNReal.tendsto_nhds_zero] at hA_lim ⊢
  intro δ hδ
  have hδ2 : (0 : ENNReal) < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hA_lim (δ / 2) hδ2)
  have hc_lt : ∀ᶠ u in atTop, ‖c u‖ * ((M : ℝ) + 1) < ε := by
    have hlim : Tendsto (fun u ↦ ‖c u‖ * ((M : ℝ) + 1)) atTop (nhds 0) := by
      simpa using hc.norm.mul_const ((M : ℝ) + 1)
    exact hlim.eventually (gt_mem_nhds hε)
  have hF_small : ∀ᶠ u in atTop, P {ω | (1 : ℝ) ≤ ‖F u ω - Z ω‖} ≤ δ / 2 :=
    (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hF) 1 zero_lt_one)) (δ / 2) hδ2
  filter_upwards [hc_lt, hF_small] with u hu1 hu2
  have hsub : {ω | ε ≤ ‖c u * F u ω - 0‖} ⊆ A M ∪ {ω | (1 : ℝ) ≤ ‖F u ω - Z ω‖} := by
    intro ω hω
    simp only [sub_zero, mem_ofPred_eq, mem_union, A, norm_mul] at hω ⊢
    by_contra! hlt
    have hFn : ‖F u ω‖ ≤ ‖F u ω - Z ω‖ + ‖Z ω‖ := by
      simpa using norm_add_le (F u ω - Z ω) (Z ω)
    have hle : ‖c u‖ * ‖F u ω‖ ≤ ‖c u‖ * ((M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hlt.1, hlt.2]) (norm_nonneg _)
    linarith
  calc
    P {ω | ε ≤ ‖c u * F u ω - 0‖} ≤ P (A M ∪ {ω | (1 : ℝ) ≤ ‖F u ω - Z ω‖}) := measure_mono hsub
    _ ≤ P (A M) + P {ω | (1 : ℝ) ≤ ‖F u ω - Z ω‖} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add (hM M le_rfl) hu2
    _ = δ := ENNReal.add_halves δ

/-- Rectangular increment identity for an improper exponential RS integral: for any `x ≤ y`,
`rectIncrement (Y ∘ expPos) x y =ᵐ[P] ∫_x^y exp(Θ · r) dG(r)`. -/
theorem IsImproperExpRSIntegral.ae_rectIncrement_eq_rsIntegral [NeZero N] {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hGcont : HasAEContinuousPaths G P) (hY : IsImproperExpRSIntegral Θ G Y P)
    (x y : Fin N → ℝ) (hxy : ∀ i, x i ≤ y i) :
    (fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω) x y) =ᵐ[P]
      fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) x y := by
  have h1 : TendstoInMeasure P
      (fun u ω ↦ ∑ v : Finset (Fin N),
        (-1 : ℝ) ^ v.card * expRSApprox Θ G u (coordSplice v x y) ω)
      atTop (fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω) x y) := by
    have hsum := tendstoInMeasure_finset_sum Finset.univ
      (F := fun v u ω ↦ (-1 : ℝ) ^ v.card * expRSApprox Θ G u (coordSplice v x y) ω)
      (Z := fun v ω ↦ (-1 : ℝ) ^ v.card * Y (expPos (coordSplice v x y)) ω)
      fun v _ ↦ tendstoInMeasure_const_mul ((-1 : ℝ) ^ v.card) (hY.2 (coordSplice v x y))
    simpa [rectIncrement_def] using hsum
  let U₀ : ℝ := -(Finset.univ.image fun i : Fin N ↦ x i).min'
    (Finset.image_nonempty.mpr ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩)
  have h2 : TendstoInMeasure P
      (fun u ω ↦ ∑ v : Finset (Fin N),
        (-1 : ℝ) ^ v.card * expRSApprox Θ G u (coordSplice v x y) ω)
      atTop (fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) x y) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop U₀] with u hu
    have ha_le : ∀ i : Fin N, -u ≤ x i := fun i ↦ by
      have hmin : (Finset.univ.image fun j : Fin N ↦ x j).min'
          (Finset.image_nonempty.mpr ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩) ≤ x i :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      dsimp only [U₀] at hu
      linarith
    have hae_eq : (fun ω ↦ ∑ v : Finset (Fin N),
          (-1 : ℝ) ^ v.card * expRSApprox Θ G u (coordSplice v x y) ω) =ᵐ[P]
        fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) x y := by
      filter_upwards [hGcont.ae_continuous] with ω hω
      have htel := rectIncrement_rsIntegral_of_le (g := fun r ↦ Real.exp (∑ i, Θ i * r i))
        (f := fun r ↦ G r ω) (a := fun _ ↦ -u) ha_le hxy
        fun s' t' _ _ _ ↦ exists_hasOrientedRSIntegral_exp_linear Θ hω s' t'
      simpa [rectIncrement_def, expRSApprox_def] using htel
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_eq)
    intro heq
    have heq' : (∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card *
        expRSApprox Θ G u (coordSplice v x y) ω) =
        rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) x y := heq
    simp only [mem_ofPred_eq] at hω
    rw [heq', sub_self, norm_zero] at hω
    linarith
  exact tendstoInMeasure_ae_unique h1 h2

omit [MeasurableSpace Ω] in
/-- Orientation sign factoring for `rsIntegral`: over arbitrary endpoints `s, t : Fin N → ℝ`,
`rsIntegral g f s t = orientationSign Finset.univ s t * rsIntegral g f (s ⊓ t) (s ⊔ t)`. -/
theorem rsIntegral_eq_orientationSign_mul_inf_sup (g f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) :
    rsIntegral g f s t =
      orientationSign Finset.univ s t * rsIntegral g f (s ⊓ t) (s ⊔ t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hs : s = s ⊓ t := Subsingleton.elim _ _
    have ht : t = s ⊔ t := Subsingleton.elim _ _
    rw [Finset.univ_eq_empty, orientationSign_empty, one_mul, ← hs, ← ht]
  · have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have heq_iff : ∀ I : ℝ,
        HasOrientedRSIntegral g f s t I ↔
          HasOrientedRSIntegral g f (s ⊓ t) (s ⊔ t) (orientationSign Finset.univ s t * I) := by
      intro I
      rw [hasOrientedRSIntegral_def, hasOrientedRSIntegral_def,
        hasOrientedSubRSIntegral_of_nonempty_iff huniv,
        hasOrientedSubRSIntegral_of_nonempty_iff huniv]
      have hinf : (s ⊓ t) ⊓ (s ⊔ t) = s ⊓ t := by
        ext i; exact inf_eq_left.mpr inf_le_sup
      have hsup : (s ⊓ t) ⊔ (s ⊔ t) = s ⊔ t := by
        ext i; exact sup_eq_right.mpr inf_le_sup
      have hsign : orientationSign Finset.univ (s ⊓ t) (s ⊔ t) = 1 :=
        orientationSign_of_le fun _ _ ↦ inf_le_sup
      rw [hinf, hsup, hsign, one_mul]
      exact ⟨fun h ↦ h.congr_box huniv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun i hi ↦ (hi (Finset.mem_univ i)).elim),
        fun h ↦ h.congr_box huniv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun i hi ↦ (hi (Finset.mem_univ i)).elim)⟩
    classical
    by_cases hex : ∃ J, HasOrientedRSIntegral g f (s ⊓ t) (s ⊔ t) J
    · obtain ⟨J, hJ⟩ := hex
      have hI : HasOrientedRSIntegral g f s t (orientationSign Finset.univ s t * J) :=
        (heq_iff _).mpr <| by
          rwa [← mul_assoc, orientationSign_mul_self, one_mul]
      rw [hJ.rsIntegral_eq, hI.rsIntegral_eq]
    · have hex' : ¬ ∃ I, HasOrientedRSIntegral g f s t I := fun ⟨I, hI⟩ ↦
        hex ⟨_, (heq_iff I).mp hI⟩
      rw [rsIntegral_def, subRSIntegral_def, rsIntegral_def, subRSIntegral_def]
      simp only [hasOrientedRSIntegral_def] at hex hex'
      simp only [hex, hex', ↓reduceDIte, mul_zero]

/-- General-endpoint rectangular increment identity for an improper exponential RS integral: for
arbitrary `x y : Fin N → ℝ` (without requiring `x ≤ y`),
`rectIncrement (Y ∘ expPos) x y =ᵐ[P] ∫_x^y exp(Θ · r) dG(r)`. -/
theorem IsImproperExpRSIntegral.ae_rectIncrement_eq_rsIntegral_any [NeZero N] {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hGcont : HasAEContinuousPaths G P) (hY : IsImproperExpRSIntegral Θ G Y P)
    (x y : Fin N → ℝ) :
    (fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω) x y) =ᵐ[P]
      fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) x y := by
  filter_upwards [hY.ae_rectIncrement_eq_rsIntegral hGcont (x ⊓ y) (x ⊔ y)
    (fun _ ↦ inf_le_sup)] with ω hω
  rw [rectIncrement_eq_orientationSign_mul_inf_sup, rsIntegral_eq_orientationSign_mul_inf_sup, hω]

end LangevinAndGTheta

end Papers.arxiv_2511_11110

end
