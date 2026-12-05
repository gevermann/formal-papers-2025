module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22038.PropagationOfChaos

import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching

/-!
# Quantitative Finite-Horizon Propagation of Chaos Estimate

Formalization of exchangeability preservation and Proposition `\ref{prop:quant_poc}`
(`\eqref{eq:quant_poc_bound}`) under Assumption `\ref{ass:poc_checklist}`
(`\eqref{eq:poc_lipschitz}`) in Appendix `\ref{app:propagation_of_chaos}` of Wataru Nozawa,
*Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking System*
(`arXiv:2512.22038`, `main_1225.tex`).

## Main declarations (`Papers.arxiv_2512_22038.MeanFieldRating`)

* `isSymmetricMeasure_map_particleTraj`: exchangeability preservation of the interacting
  `N`-particle law at every time step `t`.
* `quant_propagation_of_chaos`: quantitative finite-horizon propagation of chaos
  `𝔼[W₂²(μ_t^N, μ_t)] ≤ C_T * (𝔼[W₂²(μ_0^N, μ_0)] + α_N(T))` with an `N`-independent constant
  `C_T` depending only on `T` and `C_Φ`, proved under standard Lean axioms.
* `exists_quant_propagation_of_chaos_witness`: non-degenerate witness showing all hypotheses of
  `quant_propagation_of_chaos` are jointly satisfiable.

## Source correspondence

* `main_1225.tex`:
  * Appendix `\ref{app:propagation_of_chaos}`, `\eqref{eq:poc_update}`, `\eqref{eq:poc_nonlinear}`,
    Assumption `\ref{ass:poc_checklist}` (`\eqref{eq:poc_lipschitz}`), and Proposition
    `\ref{prop:quant_poc}` (`\eqref{eq:quant_poc_bound}`, lines 1170–1280):
    `isSymmetricMeasure_map_particleTraj`, `quant_propagation_of_chaos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_22038.MeanFieldRating

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private noncomputable def particleTrajDet {Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (z₀ : Fin N → EuclideanSpace ℝ (Fin 2))
    (e : Fin T → Fin N → Ξ) : ℕ → Fin N → EuclideanSpace ℝ (Fin 2)
  | 0 => z₀
  | t + 1 =>
      if h : t < T then
        fun i ↦ Φ t (particleTrajDet Φ z₀ e t i)
          (particleEmpiricalMeasure (particleTrajDet Φ z₀ e t)) (e ⟨t, h⟩ i)
      else
        particleTrajDet Φ z₀ e t

private lemma particleTraj_eq_particleTrajDet {Ω Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : Ω → Fin T → Fin N → Ξ) (t : ℕ) (i : Fin N) (ω : Ω) :
    particleTraj Φ Z₀ ε t i ω = particleTrajDet Φ (Z₀ ω) (ε ω) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    by_cases h : t < T
    · rw [particleTraj_succ_of_lt Φ Z₀ ε h]
      simp only [particleTrajDet, h, ↓reduceDIte]
      have hfun : (fun j ↦ particleTraj Φ Z₀ ε t j ω) = particleTrajDet Φ (Z₀ ω) (ε ω) t :=
        funext fun j ↦ ih j
      rw [ih i, hfun]
    · rw [particleTraj_succ_of_ge Φ Z₀ ε (not_lt.mp h)]
      simp only [particleTrajDet, h, ↓reduceDIte]
      exact ih i

private lemma particleTrajDet_perm {Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (z₀ : Fin N → EuclideanSpace ℝ (Fin 2))
    (e : Fin T → Fin N → Ξ) (σ : Equiv.Perm (Fin N)) (t : ℕ) :
    particleTrajDet Φ (fun i ↦ z₀ (σ i)) (fun s i ↦ e s (σ i)) t =
      fun i ↦ particleTrajDet Φ z₀ e t (σ i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t < T
    · ext i
      simp only [particleTrajDet, h, ↓reduceDIte, ih, particleEmpiricalMeasure_comp_perm]
    · simp only [particleTrajDet, h, ↓reduceDIte, ih]

private lemma measurable_particleTrajDet {Ξ : Type*} [MeasurableSpace Ξ] {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (hΦ_emp : ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (t : ℕ) :
    Measurable fun p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) ↦
      particleTrajDet Φ p.1 p.2 t := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    by_cases h : t < T
    · simp only [particleTrajDet, h, ↓reduceDIte]
      refine Measurable.of_eval fun i ↦ ?_
      have harg : Measurable fun p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) ↦
          ((particleTrajDet Φ p.1 p.2 t i, particleTrajDet Φ p.1 p.2 t), p.2 ⟨t, h⟩ i) :=
        (((measurable_pi_apply i).comp ih).prodMk ih).prodMk
          ((measurable_pi_apply i).comp
            ((measurable_pi_apply (⟨t, h⟩ : Fin T)).comp measurable_snd))
      exact (hΦ_emp t h).comp harg
    · simp only [particleTrajDet, h, ↓reduceDIte]
      exact ih

private lemma particleTrajDet_eq_of_eq_lt {Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (z₀ : Fin N → EuclideanSpace ℝ (Fin 2)) {e₁ e₂ : Fin T → Fin N → Ξ} {t : ℕ}
    (he : ∀ s : Fin T, s.1 < t → e₁ s = e₂ s) :
    particleTrajDet Φ z₀ e₁ t = particleTrajDet Φ z₀ e₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs ↦ he s (Nat.lt_succ_of_lt hs)
    by_cases h : t < T
    · funext i
      simp only [particleTrajDet, h, ↓reduceDIte, ih']
      rw [he ⟨t, h⟩ (Nat.lt_succ_self t)]
    · simp only [particleTrajDet, h, ↓reduceDIte, ih']

private lemma measurePreserving_perm_noise {T N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)] (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun (e : Fin T → Fin N → Ξ) (s : Fin T) (i : Fin N) ↦ e s (σ i))
      (Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1)
      (Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1) := by
  have h := measurePreserving_pi
    (fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1)
    (fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1)
    fun s : Fin T ↦ measurePreserving_piCongrLeft (fun _ : Fin N ↦ ν_ε s.1) σ.symm
  convert h using 1
  funext e s i
  simpa [MeasurableEquiv.piCongrLeft] using
    (Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ Ξ) σ.symm (e s) (σ i)).symm

/-- Exchangeability preservation for the interacting `N`-particle system: if the initial particle
law `P.map Z₀` is permutation-invariant, then so is the joint `N`-particle law at every time step
`t`. -/
theorem isSymmetricMeasure_map_particleTraj {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N T : ℕ}
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : Ω → Fin T → Fin N → Ξ)
    (hΦ_emp : ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (hLaw : HasLaw (fun ω ↦ (Z₀ ω, ε ω))
      ((P.map Z₀).prod (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε t.1)) P)
    (hSym : ∀ σ : Equiv.Perm (Fin N), (P.map Z₀).map (fun x i ↦ x (σ i)) = P.map Z₀) (t : ℕ) :
    ∀ σ : Equiv.Perm (Fin N),
      (P.map fun ω i ↦ particleTraj Φ Z₀ ε t i ω).map (fun x i ↦ x (σ i)) =
        P.map fun ω i ↦ particleTraj Φ Z₀ ε t i ω := by
  have : IsProbabilityMeasure (P.map Z₀) :=
    (Measure.isProbabilityMeasure_map_iff hLaw.aemeasurable.fst).mpr inferInstance
  intro σ
  let f : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) →
      (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ particleTrajDet Φ p.1 p.2 t
  have hf_meas : Measurable f := measurable_particleTrajDet Φ hΦ_emp t
  have htraj : (fun ω i ↦ particleTraj Φ Z₀ ε t i ω) = f ∘ fun ω ↦ (Z₀ ω, ε ω) := by
    funext ω i; exact particleTraj_eq_particleTrajDet Φ Z₀ ε t i ω
  have hperm_meas : Measurable fun z : Fin N → EuclideanSpace ℝ (Fin 2) ↦ fun i ↦ z (σ i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hmp_z₀ : MeasurePreserving (fun z : Fin N → EuclideanSpace ℝ (Fin 2) ↦ fun i ↦ z (σ i))
      (P.map Z₀) (P.map Z₀) :=
    ⟨hperm_meas, hSym σ⟩
  have hmp_prod := hmp_z₀.prod (measurePreserving_perm_noise (T := T) ν_ε σ)
  rw [htraj, ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hLaw.aemeasurable,
    hLaw.map_eq, Measure.map_map hperm_meas hf_meas]
  have hcomp : (fun z : Fin N → EuclideanSpace ℝ (Fin 2) ↦ fun i ↦ z (σ i)) ∘ f =
      f ∘ Prod.map (fun z i ↦ z (σ i)) (fun e s i ↦ e s (σ i)) := by
    funext ⟨z₀, e⟩ i
    exact (congrFun (particleTrajDet_perm Φ z₀ e σ t) i).symm
  rw [hcomp, ← Measure.map_map hf_meas hmp_prod.measurable, hmp_prod.map_eq]

/-! ### Quantitative Propagation of Chaos (Proposition `prop:quant_poc`) -/

private lemma ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  by_cases ha : a = ∞
  · subst ha; simp
  · by_cases hb : b = ∞
    · subst hb; simp
    · lift a to ℝ≥0 using ha
      lift b to ℝ≥0 using hb
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private lemma w2Dist_sq_eq_ofReal_wassersteinEDist_sq {N : ℕ} [NeZero N]
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ ^ 2 =
      ENNReal.ofReal (w2Dist (particleEmpiricalMeasure x) μ ^ 2) := by
  have hne : TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (hasFiniteMoment_particleEmpiricalMeasure_two x)).mp hμ
  rw [ENNReal.ofReal_pow (w2Dist_nonneg _ _), w2Dist_def, ENNReal.ofReal_toReal hne]

private lemma wassersteinEDist_particleEmpiricalMeasure_sq_le {N : ℕ} (hN : 0 < N)
    (x y : Fin N → EuclideanSpace ℝ (Fin 2)) :
    TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) (particleEmpiricalMeasure y) ^ 2 ≤
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y i) ^ 2 := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [particleEmpiricalMeasure_eq_empiricalMeasureOfFintype x,
    particleEmpiricalMeasure_eq_empiricalMeasureOfFintype y,
    MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq x y]
  exact iInf_le _ (1 : Equiv.Perm (Fin N))

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_wassersteinEDist_sq_pi_lt_top {N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫⁻ x : Fin N → EuclideanSpace ℝ (Fin 2),
      TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ μ) < ∞ := by
  have : NeZero N := ⟨hN.ne'⟩
  let z0 : Fin N → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hz0 : particleEmpiricalMeasure z0 = Measure.dirac 0 := by
    rw [particleEmpiricalMeasure_def]
    simp only [z0, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_smul]
  have h0_fin : TauCeti.wassersteinEDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) μ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (by rw [← hz0]; exact hasFiniteMoment_particleEmpiricalMeasure_two z0)).mp hμ
  have hpt : ∀ x : Fin N → EuclideanSpace ℝ (Fin 2),
      TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ ^ 2 ≤
        2 * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) 0 ^ 2) +
          2 * TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ ^ 2 := fun x ↦ by
    have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin 2))
      measurable_edist one_le_two (particleEmpiricalMeasure x) (Measure.dirac 0) μ
    calc TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ ^ 2
        ≤ (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) (Measure.dirac 0) +
            TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ) ^ 2 :=
          pow_le_pow_left' htri 2
      _ ≤ 2 * TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) (Measure.dirac 0) ^ 2 +
            2 * TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ ^ 2 :=
          ennreal_add_sq_le _ _
      _ ≤ 2 * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) 0 ^ 2) +
            2 * TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ ^ 2 := by
          rw [← hz0]
          gcongr
          exact wassersteinEDist_particleEmpiricalMeasure_sq_le hN x z0
  have hmom_lt : ∫⁻ z : EuclideanSpace ℝ (Fin 2), edist z 0 ^ 2 ∂μ < ∞ := by
    have h0 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top 0 μ).mp hμ
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h0
    simpa [edist_comm] using h0.lt_top
  have hlin_edist : ∀ i : Fin N,
      ∫⁻ x : Fin N → EuclideanSpace ℝ (Fin 2), edist (x i) 0 ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ) = ∫⁻ z, edist z 0 ^ 2 ∂μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μ) i
    have hg : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ edist z 0 ^ 2 :=
      (measurable_edist.comp (measurable_id.prodMk measurable_const)).pow_const 2
    exact hmp.lintegral_comp hg
  have hsum_lt :
      ∫⁻ x : Fin N → EuclideanSpace ℝ (Fin 2),
        (2 * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) 0 ^ 2) +
          2 * TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ μ) < ∞ := by
    have hmeas_ed : ∀ i : Fin N,
        Measurable fun x : Fin N → EuclideanSpace ℝ (Fin 2) ↦ edist (x i) 0 ^ 2 := fun i ↦
      (measurable_edist.comp ((measurable_pi_apply i).prodMk measurable_const)).pow_const 2
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul (2 : ℝ≥0∞) ((Finset.measurable_sum _ fun i _ ↦ hmeas_ed i).const_mul _),
      lintegral_const_mul (N : ℝ≥0∞)⁻¹ (Finset.measurable_sum _ fun i _ ↦ hmeas_ed i),
      lintegral_finset_sum_meas _ fun i _ ↦ hmeas_ed i]
    simp_rw [hlin_edist]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hN))
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ hmom_lt)),
      ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top h0_fin.lt_top)⟩
  exact (lintegral_mono hpt).trans_lt hsum_lt

private lemma lintegral_wassersteinEDist_sq_pi_eq {N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫⁻ x : Fin N → EuclideanSpace ℝ (Fin 2),
      TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ μ) = ENNReal.ofReal (empW2SqError μ N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hlt := lintegral_wassersteinEDist_sq_pi_lt_top hN hμ
  simp_rw [w2Dist_sq_eq_ofReal_wassersteinEDist_sq hμ] at hlt ⊢
  have hint : Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      w2Dist (particleEmpiricalMeasure x) μ ^ 2) (Measure.pi fun _ : Fin N ↦ μ) := by
    refine ⟨((continuous_w2Dist_particleEmpiricalMeasure μ).pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlt
  rw [empW2SqError_def, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private def piSplitEquiv {T : ℕ} {β : Type*} [MeasurableSpace β] (s₀ : Fin T) :
    (Fin T → β) ≃ᵐ β × ({s : Fin T // s ≠ s₀} → β) where
  toFun e := (e s₀, fun s ↦ e s.1)
  invFun p s := if h : s = s₀ then p.1 else p.2 ⟨s, h⟩
  left_inv e := by ext s; dsimp; split_ifs with h <;> [exact h ▸ rfl; rfl]
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext
    · simp
    · rename_i s
      simp [s.2]
  measurable_toFun := (measurable_pi_apply s₀).prodMk
    (Measurable.of_eval fun s : {s : Fin T // s ≠ s₀} ↦ measurable_pi_apply s.1)
  measurable_invFun := Measurable.of_eval fun s ↦ by
    change Measurable fun p : β × ({s : Fin T // s ≠ s₀} → β) ↦
      if h : s = s₀ then p.1 else p.2 ⟨s, h⟩
    by_cases h : s = s₀
    · simp only [h, ↓reduceDIte]; exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨s, h⟩ : {s : Fin T // s ≠ s₀})).comp measurable_snd

private lemma measurePreserving_piSplitEquiv {T : ℕ} {β : Type*} [MeasurableSpace β]
    (μ : Fin T → Measure β) [∀ s, SigmaFinite (μ s)] (s₀ : Fin T) :
    MeasurePreserving (piSplitEquiv (β := β) s₀) (Measure.pi μ)
      ((μ s₀).prod (Measure.pi fun s : {s : Fin T // s ≠ s₀} ↦ μ s.1)) := by
  let _ : Unique {s : Fin T // s = s₀} :=
    { default := ⟨s₀, rfl⟩
      uniq := fun ⟨s, hs⟩ ↦ Subtype.ext hs }
  have h1 := measurePreserving_piEquivPiSubtypeProd μ (fun s : Fin T ↦ s = s₀)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {s : Fin T // s = s₀} ↦ β))
      (@Measure.pi _ _ (Subtype.fintype fun s : Fin T ↦ s = s₀) _
        fun s : {s : Fin T // s = s₀} ↦ μ s.1) (μ s₀) :=
    @measurePreserving_piUnique _ (Subtype.fintype fun s : Fin T ↦ s = s₀) _ _ _
      (fun s : {s : Fin T // s = s₀} ↦ μ s.1)
  have h3 := (h2.prod (MeasurePreserving.id
    (Measure.pi fun s : {s : Fin T // s ≠ s₀} ↦ μ s.1))).comp h1
  convert h3 using 1
  funext e
  rfl

private lemma measurePreserving_flip_pi {T N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Fin T → Measure Ξ) [∀ s, IsProbabilityMeasure (ν s)] :
    MeasurePreserving (fun (e : Fin T → Fin N → Ξ) (i : Fin N) (s : Fin T) ↦ e s i)
      (Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν s)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun s : Fin T ↦ ν s) := by
  induction T with
  | zero =>
    have h0_meas : Measurable fun (e : Fin 0 → Fin N → Ξ) (i : Fin N) (s : Fin 0) ↦ e s i :=
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun s ↦ s.elim0
    refine ⟨h0_meas, ?_⟩
    have hsub : Subsingleton (Fin N → Fin 0 → Ξ) :=
      ⟨fun a b ↦ funext fun i ↦ funext fun s ↦ s.elim0⟩
    have : IsProbabilityMeasure
        ((Measure.pi fun s : Fin 0 ↦ Measure.pi fun _ : Fin N ↦ ν s).map
          fun (e : Fin 0 → Fin N → Ξ) (i : Fin N) (s : Fin 0) ↦ e s i) :=
      (Measure.isProbabilityMeasure_map_iff h0_meas.aemeasurable).mpr inferInstance
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ, measure_univ]
  | succ T ih =>
    have h1 := measurePreserving_piFinSuccAbove
      (fun s : Fin (T + 1) ↦ Measure.pi fun _ : Fin N ↦ ν s) 0
    have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin N ↦ ν 0)).prod
      (ih fun s ↦ ν s.succ)
    have h3 := (measurePreserving_arrowProdEquivProdArrow Ξ (Fin T → Ξ) (Fin N)
      (fun _ ↦ ν 0) (fun _ ↦ Measure.pi fun s : Fin T ↦ ν s.succ)).symm
    have h4 := measurePreserving_pi
      (fun _ : Fin N ↦ (ν 0).prod (Measure.pi fun s : Fin T ↦ ν s.succ))
      (fun _ : Fin N ↦ Measure.pi fun s : Fin (T + 1) ↦ ν s)
      (fun _ ↦ (measurePreserving_piFinSuccAbove ν 0).symm)
    have hcomp := h4.comp (h3.comp (h2.comp h1))
    convert hcomp using 1
    ext e i s
    refine Fin.cases ?_ (fun k ↦ ?_) s
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.arrowProdEquivProdArrow]
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.arrowProdEquivProdArrow, Fin.tail]

private noncomputable def singleTrajDet {Ξ : Type*} {T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    (z₀ : EuclideanSpace ℝ (Fin 2)) (e : Fin T → Ξ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => z₀
  | t + 1 =>
      if h : t < T then
        Φ t (singleTrajDet Φ μ z₀ e t) (μ t) (e ⟨t, h⟩)
      else
        singleTrajDet Φ μ z₀ e t

private lemma measurable_singleTrajDet {Ξ : Type*} [MeasurableSpace Ξ] {T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × (Fin T → Ξ) ↦
      singleTrajDet Φ μ p.1 p.2 t := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    by_cases h : t < T
    · simp only [singleTrajDet, h, ↓reduceDIte]
      exact (hΦ_nl t h).comp (ih.prodMk ((measurable_pi_apply ⟨t, h⟩).comp measurable_snd))
    · simp only [singleTrajDet, h, ↓reduceDIte]
      exact ih

private lemma singleTrajDet_eq_of_eq_lt {Ξ : Type*} {T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    (z₀ : EuclideanSpace ℝ (Fin 2)) {e₁ e₂ : Fin T → Ξ} {t : ℕ}
    (he : ∀ s : Fin T, s.1 < t → e₁ s = e₂ s) :
    singleTrajDet Φ μ z₀ e₁ t = singleTrajDet Φ μ z₀ e₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs ↦ he s (Nat.lt_succ_of_lt hs)
    by_cases h : t < T
    · simp only [singleTrajDet, h, ↓reduceDIte, ih', he ⟨t, h⟩ (Nat.lt_succ_self t)]
    · simp only [singleTrajDet, h, ↓reduceDIte, ih']

private lemma map_singleTrajDet_eq {Ξ : Type*} [MeasurableSpace Ξ] {T : ℕ}
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    {t : ℕ} (ht : t ≤ T) :
    ((μ 0).prod (Measure.pi fun s : Fin T ↦ ν_ε s.1)).map
      (fun p ↦ singleTrajDet Φ μ p.1 p.2 t) = μ t := by
  induction t with
  | zero =>
    simp [singleTrajDet]
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    have hih := ih hlt.le
    let s₀ : Fin T := ⟨t, hlt⟩
    let eqv := piSplitEquiv (β := Ξ) s₀
    have hmp := (MeasurePreserving.id (μ 0)).prod
      (measurePreserving_piSplitEquiv (fun s : Fin T ↦ ν_ε s.1) s₀)
    have hsplit_law :
        ((μ 0).prod (Measure.pi fun s : Fin T ↦ ν_ε s.1)).map
          (fun p ↦ (singleTrajDet Φ μ p.1 p.2 t, p.2 s₀)) = (μ t).prod (ν_ε t) := by
      let ν_rest := Measure.pi fun s : {s : Fin T // s ≠ s₀} ↦ ν_ε s.1.1
      have hξ : ∀ (z : EuclideanSpace ℝ (Fin 2)) (ξ₁ ξ₂ : Ξ)
          (e_rest : {s : Fin T // s ≠ s₀} → Ξ),
          singleTrajDet Φ μ z (eqv.symm (ξ₁, e_rest)) t =
            singleTrajDet Φ μ z (eqv.symm (ξ₂, e_rest)) t := by
        intro z ξ₁ ξ₂ e_rest
        refine singleTrajDet_eq_of_eq_lt Φ μ z fun s hs ↦ ?_
        have hne : s ≠ s₀ := fun h ↦ by
          have : s.1 = t := congrArg Fin.val h
          omega
        simp [eqv, piSplitEquiv, hne]
      have h_nonempty : Nonempty Ξ := by
        by_contra hempty
        have : IsEmpty Ξ := not_nonempty_iff.mp hempty
        have h0 : (ν_ε t) Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
        exact absurd (h0.symm.trans measure_univ) zero_ne_one
      obtain ⟨ξ₀⟩ := h_nonempty
      let g : EuclideanSpace ℝ (Fin 2) × ({s : Fin T // s ≠ s₀} → Ξ) →
          EuclideanSpace ℝ (Fin 2) :=
        fun q ↦ singleTrajDet Φ μ q.1 (eqv.symm (ξ₀, q.2)) t
      have hg_meas : Measurable g := (measurable_singleTrajDet Φ μ hΦ_nl t).comp
        (measurable_fst.prodMk (eqv.symm.measurable.comp (measurable_const.prodMk measurable_snd)))
      let swap1 : EuclideanSpace ℝ (Fin 2) × (Ξ × ({s : Fin T // s ≠ s₀} → Ξ)) →
          (EuclideanSpace ℝ (Fin 2) × ({s : Fin T // s ≠ s₀} → Ξ)) × Ξ :=
        fun q ↦ ((q.1, q.2.2), q.2.1)
      have hswap_mp : MeasurePreserving swap1
          ((μ 0).prod ((ν_ε t).prod ν_rest)) (((μ 0).prod ν_rest).prod (ν_ε t)) := by
        have h_swap := (MeasurePreserving.id (μ 0)).prod
          (Measure.measurePreserving_swap (μ := ν_ε t) (ν := ν_rest))
        have hcomp := (measurePreserving_prodAssoc (μ 0) ν_rest (ν_ε t)).symm.comp h_swap
        convert hcomp using 1
        funext ⟨a, b, c⟩
        rfl
      have hmap_g : ((μ 0).prod ν_rest).map g = μ t := by
        have hproj : MeasurePreserving
            (fun q : EuclideanSpace ℝ (Fin 2) × (Ξ × ({s : Fin T // s ≠ s₀} → Ξ)) ↦ (q.1, q.2.2))
            ((μ 0).prod ((ν_ε t).prod ν_rest)) ((μ 0).prod ν_rest) :=
          (measurePreserving_fst (μ := (μ 0).prod ν_rest) (ν := ν_ε t)).comp hswap_mp
        have hcomb : (fun p : EuclideanSpace ℝ (Fin 2) × (Fin T → Ξ) ↦
            singleTrajDet Φ μ p.1 p.2 t) =
            g ∘ (fun q ↦ (q.1, q.2.2)) ∘ Prod.map id eqv := by
          funext ⟨z, e⟩
          dsimp [g]
          have heq := eqv.symm_apply_apply e
          have h1 := hξ z ξ₀ (e s₀) (fun s ↦ e s.1)
          exact (h1.trans (by
            rw [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl, heq])).symm
        rw [← hih, hcomb, ← Measure.map_map hg_meas (hproj.comp hmp).measurable,
          (hproj.comp hmp).map_eq]
      have hpair : (fun p : EuclideanSpace ℝ (Fin 2) × (Fin T → Ξ) ↦
          (singleTrajDet Φ μ p.1 p.2 t, p.2 s₀)) =
          Prod.map g id ∘ swap1 ∘ Prod.map id eqv := by
        funext ⟨z, e⟩
        refine Prod.ext ?_ rfl
        dsimp [g, swap1]
        have h1 := hξ z ξ₀ (e s₀) (fun s ↦ e s.1)
        exact (h1.trans (by
          rw [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl,
            eqv.symm_apply_apply e])).symm
      rw [hpair, ← Measure.map_map (hg_meas.prodMap measurable_id) (hswap_mp.comp hmp).measurable,
        (hswap_mp.comp hmp).map_eq, ← Measure.map_prod_map _ _ hg_meas measurable_id, hmap_g,
        Measure.map_id]
    have hstep : (fun p : EuclideanSpace ℝ (Fin 2) × (Fin T → Ξ) ↦
        singleTrajDet Φ μ p.1 p.2 (t + 1)) =
        (fun q : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t q.1 (μ t) q.2) ∘
          (fun p ↦ (singleTrajDet Φ μ p.1 p.2 t, p.2 s₀)) := by
      funext ⟨z, e⟩; simp [singleTrajDet, hlt, s₀]
    have hstep_meas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × (Fin T → Ξ) ↦
        (singleTrajDet Φ μ p.1 p.2 t, p.2 s₀) :=
      (measurable_singleTrajDet Φ μ hΦ_nl t).prodMk ((measurable_pi_apply s₀).comp measurable_snd)
    rw [hstep, ← Measure.map_map (hΦ_nl t hlt) hstep_meas, hsplit_law, hμ_rec t hlt]

private noncomputable def coupledTrajDet {Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    (z₀ zbar₀ : Fin N → EuclideanSpace ℝ (Fin 2))
    (e : Fin T → Fin N → Ξ) (t : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  singleTrajDet Φ μ (zbar₀ (MeasureTheory.optimalEmpiricalPerm z₀ zbar₀ i)) (fun s ↦ e s i) t

private lemma measurable_coupledTrajDet {Ξ : Type*} [MeasurableSpace Ξ] {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (t : ℕ) :
    Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
        (Fin T → Fin N → Ξ) ↦ coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have hperm_meas : Measurable fun p : (Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → EuclideanSpace ℝ (Fin 2)) ↦ MeasureTheory.optimalEmpiricalPerm p.1 p.2 :=
    MeasureTheory.measurable_optimalEmpiricalPerm measurable_edist
  refine Measurable.of_eval fun i ↦ ?_
  intro s hs
  have hpre : (fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
      (Fin T → Fin N → Ξ) ↦ coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin N),
        ({q | MeasureTheory.optimalEmpiricalPerm q.1.1 q.1.2 = σ} ∩
          {q | singleTrajDet Φ μ (q.1.2 (σ i)) (fun r ↦ q.2 r i) t ∈ s}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      coupledTrajDet]
    exact ⟨fun hq ↦ ⟨MeasureTheory.optimalEmpiricalPerm q.1.1 q.1.2, rfl, hq⟩,
      fun ⟨σ, hσ, hq⟩ ↦ hσ.symm ▸ hq⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter ?_ ?_
  · exact (hperm_meas.comp measurable_fst) (show MeasurableSet ({σ} : Set (Equiv.Perm (Fin N)))
      from trivial)
  · have harg : Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) ×
        (Fin N → EuclideanSpace ℝ (Fin 2))) × (Fin T → Fin N → Ξ) ↦
        (q.1.2 (σ i), fun r : Fin T ↦ q.2 r i) :=
      ((measurable_pi_apply (σ i)).comp (measurable_snd.comp measurable_fst)).prodMk
        (Measurable.of_eval fun r : Fin T ↦
          (measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_snd))
    have hσ_meas : Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) ×
        (Fin N → EuclideanSpace ℝ (Fin 2))) × (Fin T → Fin N → Ξ) ↦
        singleTrajDet Φ μ (q.1.2 (σ i)) (fun r ↦ q.2 r i) t :=
      (measurable_singleTrajDet Φ μ hΦ_nl t).comp harg
    exact hσ_meas hs

private lemma coupledTrajDet_eq_of_eq_lt {Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    (z₀ zbar₀ : Fin N → EuclideanSpace ℝ (Fin 2)) {e₁ e₂ : Fin T → Fin N → Ξ} {t : ℕ}
    (he : ∀ s : Fin T, s.1 < t → e₁ s = e₂ s) :
    coupledTrajDet Φ μ z₀ zbar₀ e₁ t = coupledTrajDet Φ μ z₀ zbar₀ e₂ t := by
  funext i
  exact singleTrajDet_eq_of_eq_lt Φ μ _ fun s hs ↦ congrFun (he s hs) i

private lemma lintegral_coupledTrajDet_w2_eq {Ξ : Type*} [MeasurableSpace Ξ] {N T : ℕ}
    (hN : 0 < N) (μZ₀ : Measure (Fin N → EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μZ₀]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment 2 (μ t))
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    {t : ℕ} (ht : t ≤ T) :
    let μ₀_pi := Measure.pi fun _ : Fin N ↦ μ 0
    let ν_noise := Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1
    ∫⁻ q : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
        (Fin T → Fin N → Ξ),
      TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t))
        (μ t) ^ 2 ∂((μZ₀.prod μ₀_pi).prod ν_noise) =
      ENNReal.ofReal (empW2SqError (μ t) N) := by
  have : NeZero N := ⟨hN.ne'⟩
  dsimp only
  let μ₀_pi := Measure.pi fun _ : Fin N ↦ μ 0
  let ν_noise := Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1
  let F : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (w2Dist (particleEmpiricalMeasure x) (μ t) ^ 2)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp
      ((continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2).measurable
  simp_rw [w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom t ht)]
  have hFc_meas : Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → EuclideanSpace ℝ (Fin 2))) × (Fin T → Fin N → Ξ) ↦
      F (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t) :=
    hF_meas.comp (measurable_coupledTrajDet Φ μ hΦ_nl t)
  change ∫⁻ q, F (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t) ∂((μZ₀.prod μ₀_pi).prod ν_noise) = _
  rw [lintegral_prod _ hFc_meas.aemeasurable]
  have hinner : ∀ p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)),
      ∫⁻ e, F (coupledTrajDet Φ μ p.1 p.2 e t) ∂ν_noise =
        ∫⁻ e, F (fun i ↦ singleTrajDet Φ μ (p.2 i) (fun s ↦ e s i) t) ∂ν_noise := fun p ↦ by
    let σ := MeasureTheory.optimalEmpiricalPerm p.1 p.2
    have hperm : ∀ e : Fin T → Fin N → Ξ,
        F (coupledTrajDet Φ μ p.1 p.2 e t) =
          F (fun i ↦ singleTrajDet Φ μ (p.2 i) (fun s ↦ e s (σ.symm i)) t) := fun e ↦ by
      dsimp only [F]
      congr 2
      have hcomp : coupledTrajDet Φ μ p.1 p.2 e t =
          fun i ↦ (fun j ↦ singleTrajDet Φ μ (p.2 j) (fun s ↦ e s (σ.symm j)) t) (σ i) := by
        funext i; simp [coupledTrajDet, σ]
      rw [hcomp,
        particleEmpiricalMeasure_comp_perm
          (fun j ↦ singleTrajDet Φ μ (p.2 j) (fun s ↦ e s (σ.symm j)) t) σ]
    simp_rw [hperm]
    have hmp := measurePreserving_perm_noise (T := T) ν_ε σ.symm
    have hg_meas : Measurable fun e : Fin T → Fin N → Ξ ↦
        F (fun i ↦ singleTrajDet Φ μ (p.2 i) (fun s ↦ e s i) t) :=
      hF_meas.comp (Measurable.of_eval fun i ↦ by
        have harg : Measurable fun e : Fin T → Fin N → Ξ ↦ (p.2 i, fun s : Fin T ↦ e s i) :=
          measurable_const.prodMk (Measurable.of_eval fun s : Fin T ↦
            (measurable_pi_apply i).comp (measurable_pi_apply s))
        exact (measurable_singleTrajDet Φ μ hΦ_nl t).comp harg)
    exact hmp.lintegral_comp hg_meas
  simp_rw [hinner]
  have hmeas_unperm : Measurable fun q : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) ↦
      F (fun i ↦ singleTrajDet Φ μ (q.1 i) (fun s ↦ q.2 s i) t) :=
    hF_meas.comp (Measurable.of_eval fun i ↦ by
      have harg : Measurable fun q : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) ↦
          (q.1 i, fun s : Fin T ↦ q.2 s i) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          (Measurable.of_eval fun s : Fin T ↦
            (measurable_pi_apply i).comp ((measurable_pi_apply s).comp measurable_snd))
      exact (measurable_singleTrajDet Φ μ hΦ_nl t).comp harg)
  have hmeas_snd : Measurable fun x : (Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → EuclideanSpace ℝ (Fin 2)) ↦
      ∫⁻ e : Fin T → Fin N → Ξ,
        F (fun i ↦ singleTrajDet Φ μ (x.2 i) (fun s ↦ e s i) t) ∂ν_noise :=
    (hmeas_unperm.lintegral_prod_right').comp measurable_snd
  rw [lintegral_prod _ hmeas_snd.aemeasurable]
  dsimp only
  rw [lintegral_const, measure_univ, mul_one, ← lintegral_prod _ hmeas_unperm.aemeasurable]
  have hmp_flip : MeasurePreserving
      (fun q : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) ↦
        fun i : Fin N ↦ (q.1 i, fun s : Fin T ↦ q.2 s i))
      (μ₀_pi.prod ν_noise)
      (Measure.pi fun _ : Fin N ↦ (μ 0).prod (Measure.pi fun s : Fin T ↦ ν_ε s.1)) := by
    have h1 := (MeasurePreserving.id μ₀_pi).prod
      (measurePreserving_flip_pi (N := N) fun s : Fin T ↦ ν_ε s.1)
    have h2 := (measurePreserving_arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin 2))
      (Fin T → Ξ) (Fin N) (fun _ ↦ μ 0) (fun _ ↦ Measure.pi fun s : Fin T ↦ ν_ε s.1)).symm
    exact h2.comp h1
  have hmp_traj : MeasurePreserving
      (fun r : Fin N → EuclideanSpace ℝ (Fin 2) × (Fin T → Ξ) ↦
        fun i : Fin N ↦ singleTrajDet Φ μ (r i).1 (r i).2 t)
      (Measure.pi fun _ : Fin N ↦ (μ 0).prod (Measure.pi fun s : Fin T ↦ ν_ε s.1))
      (Measure.pi fun _ : Fin N ↦ μ t) :=
    measurePreserving_pi _ _ fun _ ↦
      ⟨measurable_singleTrajDet Φ μ hΦ_nl t, map_singleTrajDet_eq ν_ε Φ μ hΦ_nl hμ_rec ht⟩
  have hmp_all := hmp_traj.comp hmp_flip
  have hlin := hmp_all.lintegral_comp hF_meas
  dsimp only [Function.comp_def] at hlin
  rw [hlin]
  simp_rw [F, ← w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom t ht)]
  exact lintegral_wassersteinEDist_sq_pi_eq hN (hμ_mom t ht)

private lemma lintegral_one_step_lip {Ξ : Type*} [MeasurableSpace Ξ] {N T : ℕ}
    (hN : 0 < N) (μZ₀ : Measure (Fin N → EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μZ₀]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    {C_Φ : ℝ} (hC_Φ : 0 ≤ C_Φ)
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment 2 (μ t))
    (hΦ_emp : ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)))
    {t : ℕ} (ht : t < T) (i : Fin N) :
    let μ₀_pi := Measure.pi fun _ : Fin N ↦ μ 0
    let ν_noise := Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1
    let Q := (μZ₀.prod μ₀_pi).prod ν_noise
    ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 (t + 1) i)
        (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 (t + 1) i) ^ 2 ∂Q ≤
      ENNReal.ofReal C_Φ *
        (∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 t i)
            (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 ∂Q +
          ∫⁻ q, TauCeti.wassersteinEDist 2
            (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t)) (μ t) ^ 2 ∂Q) := by
  have : NeZero N := ⟨hN.ne'⟩
  dsimp only
  let μ₀_pi := Measure.pi fun _ : Fin N ↦ μ 0
  let ν_noise := Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1
  let Q := (μZ₀.prod μ₀_pi).prod ν_noise
  let s₀ : Fin T := ⟨t, ht⟩
  let eqv := piSplitEquiv (β := Fin N → Ξ) s₀
  let ν_t := Measure.pi fun _ : Fin N ↦ ν_ε t
  let ν_rest := Measure.pi fun s : {s : Fin T // s ≠ s₀} ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1.1
  have hmp_split : MeasurePreserving (Prod.map id eqv) Q ((μZ₀.prod μ₀_pi).prod (ν_t.prod ν_rest))
    :=
    (MeasurePreserving.id _).prod
      (measurePreserving_piSplitEquiv (fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1) s₀)
  have h_nonempty : Nonempty (Fin N → Ξ) := by
    by_contra hempty
    have : IsEmpty (Fin N → Ξ) := not_nonempty_iff.mp hempty
    have h0 : ν_t Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
    exact absurd (h0.symm.trans measure_univ) zero_ne_one
  obtain ⟨e₀⟩ := h_nonempty
  have hZ_indep : ∀ (z₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (e_t₁ e_t₂ : Fin N → Ξ)
      (e_rest : {s : Fin T // s ≠ s₀} → Fin N → Ξ),
      particleTrajDet Φ z₀ (eqv.symm (e_t₁, e_rest)) t =
        particleTrajDet Φ z₀ (eqv.symm (e_t₂, e_rest)) t := by
    intro z₀ e_t₁ e_t₂ e_rest
    refine particleTrajDet_eq_of_eq_lt Φ z₀ fun s hs ↦ ?_
    have hne : s ≠ s₀ := fun h ↦ by
      have : s.1 = t := congrArg Fin.val h
      omega
    simp [eqv, piSplitEquiv, hne]
  have hC_indep : ∀ (z₀ zbar₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (e_t₁ e_t₂ : Fin N → Ξ)
      (e_rest : {s : Fin T // s ≠ s₀} → Fin N → Ξ),
      coupledTrajDet Φ μ z₀ zbar₀ (eqv.symm (e_t₁, e_rest)) t =
        coupledTrajDet Φ μ z₀ zbar₀ (eqv.symm (e_t₂, e_rest)) t := by
    intro z₀ zbar₀ e_t₁ e_t₂ e_rest
    refine coupledTrajDet_eq_of_eq_lt Φ μ z₀ zbar₀ fun s hs ↦ ?_
    have hne : s ≠ s₀ := fun h ↦ by
      have : s.1 = t := congrArg Fin.val h
      omega
    simp [eqv, piSplitEquiv, hne]
  let Z_pre : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
      ({s : Fin T // s ≠ s₀} → Fin N → Ξ) → (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    fun r ↦ particleTrajDet Φ r.1.1 (eqv.symm (e₀, r.2)) t
  let C_pre : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
      ({s : Fin T // s ≠ s₀} → Fin N → Ξ) → (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    fun r ↦ coupledTrajDet Φ μ r.1.1 r.1.2 (eqv.symm (e₀, r.2)) t
  let swap1 : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
      ((Fin N → Ξ) × ({s : Fin T // s ≠ s₀} → Fin N → Ξ)) →
      (((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
        ({s : Fin T // s ≠ s₀} → Fin N → Ξ)) × (Fin N → Ξ) :=
    fun q ↦ ((q.1, q.2.2), q.2.1)
  have hswap_mp : MeasurePreserving swap1
      ((μZ₀.prod μ₀_pi).prod (ν_t.prod ν_rest))
      (((μZ₀.prod μ₀_pi).prod ν_rest).prod ν_t) := by
    have h_swap := (MeasurePreserving.id (μZ₀.prod μ₀_pi)).prod
      (Measure.measurePreserving_swap (μ := ν_t) (ν := ν_rest))
    have hcomp := (measurePreserving_prodAssoc (μZ₀.prod μ₀_pi) ν_rest ν_t).symm.comp h_swap
    convert hcomp using 1
    funext ⟨a, b, c⟩
    rfl
  have hmp_all := hswap_mp.comp hmp_split
  let Q_rest := (μZ₀.prod μ₀_pi).prod ν_rest
  have hZ_pre_meas : Measurable Z_pre := (measurable_particleTrajDet Φ hΦ_emp t).comp
    ((measurable_fst.comp measurable_fst).prodMk
      (eqv.symm.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hC_pre_meas : Measurable C_pre := (measurable_coupledTrajDet Φ μ hΦ_nl t).comp
    (measurable_fst.prodMk (eqv.symm.measurable.comp (measurable_const.prodMk measurable_snd)))
  let g_next : ((((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
      ({s : Fin T // s ≠ s₀} → Fin N → Ξ)) × (Fin N → Ξ)) → ℝ≥0∞ :=
    fun w ↦ edist (Φ t (Z_pre w.1 i) (particleEmpiricalMeasure (Z_pre w.1)) (w.2 i))
      (Φ t (C_pre w.1 i) (μ t) (w.2 i)) ^ 2
  have hg_next_meas : Measurable g_next := by
    have h1 : Measurable fun w : ((((Fin N → EuclideanSpace ℝ (Fin 2)) ×
        (Fin N → EuclideanSpace ℝ (Fin 2))) × ({s : Fin T // s ≠ s₀} → Fin N → Ξ)) ×
        (Fin N → Ξ)) ↦ Φ t (Z_pre w.1 i) (particleEmpiricalMeasure (Z_pre w.1)) (w.2 i) :=
      (hΦ_emp t ht).comp (((((measurable_pi_apply i).comp hZ_pre_meas).comp measurable_fst).prodMk
        (hZ_pre_meas.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp measurable_snd))
    have h2 : Measurable fun w : ((((Fin N → EuclideanSpace ℝ (Fin 2)) ×
        (Fin N → EuclideanSpace ℝ (Fin 2))) × ({s : Fin T // s ≠ s₀} → Fin N → Ξ)) ×
        (Fin N → Ξ)) ↦ Φ t (C_pre w.1 i) (μ t) (w.2 i) :=
      (hΦ_nl t ht).comp ((((measurable_pi_apply i).comp hC_pre_meas).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_edist.comp (h1.prodMk h2)).pow_const 2
  have hlhs_eq :
      ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 (t + 1) i)
          (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 (t + 1) i) ^ 2 ∂Q =
        ∫⁻ w, g_next w ∂(Q_rest.prod ν_t) := by
    rw [← hmp_all.lintegral_comp hg_next_meas]
    refine lintegral_congr fun ⟨⟨z₀, zbar₀⟩, e⟩ ↦ ?_
    have hZ_eq : particleTrajDet Φ z₀ e t = Z_pre ((z₀, zbar₀), fun s ↦ e s.1) := by
      dsimp only [Z_pre]
      have h1 := hZ_indep z₀ (e s₀) e₀ (fun s ↦ e s.1)
      rwa [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl,
        eqv.symm_apply_apply e] at h1
    have hC_eq : coupledTrajDet Φ μ z₀ zbar₀ e t = C_pre ((z₀, zbar₀), fun s ↦ e s.1) := by
      dsimp only [C_pre]
      have h1 := hC_indep z₀ zbar₀ (e s₀) e₀ (fun s ↦ e s.1)
      rwa [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl,
        eqv.symm_apply_apply e] at h1
    simp only [Function.comp_def, g_next, swap1, Prod.map_apply, id_eq, particleTrajDet,
      coupledTrajDet, singleTrajDet, ht, ↓reduceDIte]
    have hZi : particleTrajDet Φ z₀ e t i = Z_pre ((z₀, zbar₀), fun s ↦ e s.1) i :=
      congrFun hZ_eq i
    have hCi : singleTrajDet Φ μ (zbar₀ (MeasureTheory.optimalEmpiricalPerm z₀ zbar₀ i))
        (fun s ↦ e s i) t = C_pre ((z₀, zbar₀), fun s ↦ e s.1) i := congrFun hC_eq i
    rw [hZi, hZ_eq, hCi]
    rfl
  rw [hlhs_eq, lintegral_prod _ hg_next_meas.aemeasurable]
  have hinner_le : ∀ r,
      ∫⁻ e_t, g_next (r, e_t) ∂ν_t ≤
        ENNReal.ofReal C_Φ * (edist (Z_pre r i) (C_pre r i) ^ 2 +
          TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2) := fun r ↦ by
    have hmp_eval := measurePreserving_eval (fun _ : Fin N ↦ ν_ε t) i
    let h_ξ : Ξ → ℝ≥0∞ := fun ξ ↦
      edist (Φ t (Z_pre r i) (particleEmpiricalMeasure (Z_pre r)) ξ) (Φ t (C_pre r i) (μ t) ξ) ^ 2
    have hh_meas : Measurable h_ξ := by
      have h1 : Measurable fun ξ ↦ Φ t (Z_pre r i) (particleEmpiricalMeasure (Z_pre r)) ξ :=
        (hΦ_emp t ht).comp ((measurable_const (a := (Z_pre r i, Z_pre r))).prodMk measurable_id)
      have h2 : Measurable fun ξ ↦ Φ t (C_pre r i) (μ t) ξ :=
        (hΦ_nl t ht).comp ((measurable_const (a := C_pre r i)).prodMk measurable_id)
      exact (measurable_edist.comp (h1.prodMk h2)).pow_const 2
    have heval_eq : ∫⁻ e_t, g_next (r, e_t) ∂ν_t = ∫⁻ ξ, h_ξ ξ ∂(ν_ε t) :=
      hmp_eval.lintegral_comp hh_meas
    rw [heval_eq]
    have h_ξ_eq : ∀ ξ, h_ξ ξ =
        ENNReal.ofReal (‖Φ t (Z_pre r i) (particleEmpiricalMeasure (Z_pre r)) ξ -
          Φ t (C_pre r i) (μ t) ξ‖ ^ 2) := fun ξ ↦ by
      simp [h_ξ, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [h_ξ_eq]
    refine (hlip t ht (Z_pre r i) (C_pre r i) (particleEmpiricalMeasure (Z_pre r)) (μ t)
      inferInstance inferInstance (hasFiniteMoment_particleEmpiricalMeasure_two _)
      (hμ_mom t ht.le)).trans_eq ?_
    rw [ENNReal.ofReal_mul hC_Φ, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom t ht.le),
      ENNReal.ofReal_pow (norm_nonneg _), ← dist_eq_norm, ← edist_dist]
  have hF1_meas : Measurable fun r ↦ edist (Z_pre r i) (C_pre r i) ^ 2 :=
    (measurable_edist.comp (((measurable_pi_apply i).comp hZ_pre_meas).prodMk
      ((measurable_pi_apply i).comp hC_pre_meas))).pow_const 2
  have hF2_meas : Measurable fun r ↦
      TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2 := by
    simp_rw [w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom t ht.le)]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2).measurable.comp hZ_pre_meas)
  have hbound : ∫⁻ r, ∫⁻ e_t, g_next (r, e_t) ∂ν_t ∂Q_rest ≤
      ENNReal.ofReal C_Φ *
        ((∫⁻ r, edist (Z_pre r i) (C_pre r i) ^ 2 ∂Q_rest) +
          ∫⁻ r, TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2 ∂Q_rest)
            := by
    calc ∫⁻ r, ∫⁻ e_t, g_next (r, e_t) ∂ν_t ∂Q_rest
        ≤ ∫⁻ r, ENNReal.ofReal C_Φ * (edist (Z_pre r i) (C_pre r i) ^ 2 +
            TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2) ∂Q_rest :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal C_Φ *
            ((∫⁻ r, edist (Z_pre r i) (C_pre r i) ^ 2 ∂Q_rest) +
              ∫⁻ r, TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2
                ∂Q_rest) := by
          have hF12_meas : Measurable fun r ↦ edist (Z_pre r i) (C_pre r i) ^ 2 +
              TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2 :=
            hF1_meas.add hF2_meas
          rw [lintegral_const_mul (ENNReal.ofReal C_Φ) hF12_meas, lintegral_add_left hF1_meas]
  have hproj_mp : MeasurePreserving (Prod.fst ∘ swap1 ∘ Prod.map id eqv) Q Q_rest :=
    (measurePreserving_fst (μ := Q_rest) (ν := ν_t)).comp hmp_all
  have h1_back : ∫⁻ r, edist (Z_pre r i) (C_pre r i) ^ 2 ∂Q_rest =
      ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 t i)
        (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 ∂Q := by
    rw [← hproj_mp.lintegral_comp hF1_meas]
    refine lintegral_congr fun ⟨⟨z₀, zbar₀⟩, e⟩ ↦ ?_
    have hZ_eq := hZ_indep z₀ (e s₀) e₀ (fun s ↦ e s.1)
    rw [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl,
      eqv.symm_apply_apply e] at hZ_eq
    have hC_eq := hC_indep z₀ zbar₀ (e s₀) e₀ (fun s ↦ e s.1)
    rw [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl,
      eqv.symm_apply_apply e] at hC_eq
    simp [Function.comp_def, swap1, Z_pre, C_pre, eqv, piSplitEquiv,
      congrFun hZ_eq i, congrFun hC_eq i]
  have h2_back : ∫⁻ r, TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (Z_pre r)) (μ t) ^ 2
        ∂Q_rest =
      ∫⁻ q, TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t)) (μ t) ^ 2 ∂Q := by
    rw [← hproj_mp.lintegral_comp hF2_meas]
    refine lintegral_congr fun ⟨⟨z₀, zbar₀⟩, e⟩ ↦ ?_
    have hZ_eq := hZ_indep z₀ (e s₀) e₀ (fun s ↦ e s.1)
    rw [show (e s₀, fun s : {s : Fin T // s ≠ s₀} ↦ e s.1) = eqv e from rfl,
      eqv.symm_apply_apply e] at hZ_eq
    simp [Function.comp_def, swap1, Z_pre, eqv, piSplitEquiv, hZ_eq]
  rwa [h1_back, h2_back] at hbound

/-- **Proposition `prop:quant_poc` (`\eqref{eq:quant_poc_bound}`)**:
For every finite horizon `T` and `L²`-Lipschitz constant `C_Φ ≥ 0`, there exists a constant
`C_T ≥ 0` depending **only** on `T` and `C_Φ` (in particular, independent of `N`, the probability
space, the initial configuration, and the noise laws) such that for every `N > 0`, every
interacting `N`-particle trajectory `\eqref{eq:poc_update}` with independent exogenous noises and
finite initial `W₂²` discrepancy, and every nonlinear McKean–Vlasov law sequence
`\eqref{eq:poc_nonlinear}` satisfying Assumption `\ref{ass:poc_checklist}`
(`\eqref{eq:poc_lipschitz}`),
`𝔼[W₂²(μ_t^N, μ_t)] ≤ C_T * (𝔼[W₂²(μ_0^N, μ_0)] + α_N(T))` for all `0 ≤ t ≤ T`. -/
theorem quant_propagation_of_chaos.{u, v} (T : ℕ) {C_Φ : ℝ} (hC_Φ : 0 ≤ C_Φ) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧
      ∀ (N : ℕ) (_hN : 0 < N) {Ω : Type u} {Ξ : Type v} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
        (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
          EuclideanSpace ℝ (Fin 2))
        (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
        (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
        (ε : Ω → Fin T → Fin N → Ξ),
        (∀ t ≤ T, TauCeti.HasFiniteMoment 2 (μ t)) →
        (∀ t < T, Measurable fun
          p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
            Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) →
        (∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2) →
        (∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2) →
        HasLaw (fun ω ↦ (Z₀ ω, ε ω))
          ((P.map Z₀).prod (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε t.1)) P →
        Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2) P →
        (∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
          ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
            IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
            TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
            ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
              ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2))) →
        ∀ t ≤ T,
          Integrable (fun ω ↦
            w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2) P ∧
          ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2 ∂P ≤
            C_T * (∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2 ∂P + alphaN μ T N) := by
  refine ⟨4 * (1 + 3 * C_Φ) ^ T * (1 + C_Φ) + 2, by positivity, ?_⟩
  intro N hN Ω Ξ _ _ P _ ν_ε _ Φ μ _ Z₀ ε hμ_mom hΦ_emp hΦ_nl hμ_rec hLaw hZ0_int hlip
  have : NeZero N := ⟨hN.ne'⟩
  let μZ₀ := P.map Z₀
  have : IsProbabilityMeasure μZ₀ :=
    (Measure.isProbabilityMeasure_map_iff hLaw.aemeasurable.fst).mpr inferInstance
  let μ₀_pi := Measure.pi fun _ : Fin N ↦ μ 0
  let ν_noise := Measure.pi fun s : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε s.1
  let Q := (μZ₀.prod μ₀_pi).prod ν_noise
  let E_l : ℕ → ℝ≥0∞ := fun t ↦
    (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
      ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 t i)
        (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 ∂Q
  let W_l : ℕ → ℝ≥0∞ := fun t ↦
    ∫⁻ q, TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t)) (μ t) ^ 2 ∂Q
  let Wc_l : ℕ → ℝ≥0∞ := fun t ↦
    ∫⁻ q, TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t) ^ 2 ∂Q
  have hQ_to_P : ∀ t ≤ T,
      W_l t = ∫⁻ ω, ENNReal.ofReal
        (w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2) ∂P := by
    intro t ht
    let G : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin T → Fin N → Ξ) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (w2Dist (particleEmpiricalMeasure (particleTrajDet Φ p.1 p.2 t))
        (μ t) ^ 2)
    have hG_meas : Measurable G :=
      ENNReal.measurable_ofReal.comp
        (((continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2).measurable.comp
          (measurable_particleTrajDet Φ hΦ_emp t))
    have hmp_Q : MeasurePreserving
        (fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
          (Fin T → Fin N → Ξ) ↦ (q.1.1, q.2)) Q (μZ₀.prod ν_noise) :=
      (measurePreserving_fst (μ := μZ₀) (ν := μ₀_pi)).prod (MeasurePreserving.id ν_noise)
    have h1 : W_l t = ∫⁻ p, G p ∂(μZ₀.prod ν_noise) := by
      dsimp only [W_l]
      simp_rw [w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom t ht)]
      exact hmp_Q.lintegral_comp hG_meas
    rw [h1, ← hLaw.map_eq, lintegral_map' hG_meas.aemeasurable hLaw.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    have hfun : (fun i ↦ particleTraj Φ Z₀ ε t i ω) = particleTrajDet Φ (Z₀ ω) (ε ω) t :=
      funext fun i ↦ particleTraj_eq_particleTrajDet Φ Z₀ ε t i ω
    simp [G, hfun]
  have hW0_eq : W_l 0 =
      ENNReal.ofReal (∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2 ∂P) := by
    rw [hQ_to_P 0 (Nat.zero_le T)]
    simp only [particleTraj_zero]
    rw [ofReal_integral_eq_lintegral_ofReal hZ0_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hWc_eq : ∀ t ≤ T, Wc_l t = ENNReal.ofReal (empW2SqError (μ t) N) := fun t ht ↦
    lintegral_coupledTrajDet_w2_eq hN μZ₀ ν_ε Φ μ hμ_mom hΦ_nl hμ_rec ht
  have hmeas_d : ∀ t (i : Fin N), Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → EuclideanSpace ℝ (Fin 2))) × (Fin T → Fin N → Ξ) ↦
      edist (particleTrajDet Φ q.1.1 q.2 t i) (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 :=
    fun t i ↦ (measurable_edist.comp
      (((measurable_pi_apply i).comp ((measurable_particleTrajDet Φ hΦ_emp t).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
        ((measurable_pi_apply i).comp (measurable_coupledTrajDet Φ μ hΦ_nl t)))).pow_const 2
  have hWc_meas : ∀ t ≤ T, Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → EuclideanSpace ℝ (Fin 2))) × (Fin T → Fin N → Ξ) ↦
      TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t) ^ 2 :=
    fun t ht ↦ by
      simp_rw [w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom t ht)]
      exact ENNReal.measurable_ofReal.comp
        (((continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2).measurable.comp
          (measurable_coupledTrajDet Φ μ hΦ_nl t))
  have hE0_le : E_l 0 ≤ 2 * W_l 0 + 2 * Wc_l 0 := by
    have hE0_rewrite : E_l 0 = ∫⁻ q, ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        edist (q.1.1 i) (q.1.2 (MeasureTheory.optimalEmpiricalPerm q.1.1 q.1.2 i)) ^ 2) ∂Q := by
      dsimp only [E_l]
      rw [← lintegral_finset_sum_meas _ fun i _ ↦ hmeas_d 0 i,
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hmeas_d 0 i)]
      rfl
    rw [hE0_rewrite]
    have hpt : ∀ q : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
        (Fin T → Fin N → Ξ),
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          edist (q.1.1 i) (q.1.2 (MeasureTheory.optimalEmpiricalPerm q.1.1 q.1.2 i)) ^ 2 ≤
          2 * TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure q.1.1) (μ 0) ^ 2 +
            2 * TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 0)) (μ 0) ^ 2 := by
      intro q
      rw [MeasureTheory.optimalEmpiricalPerm_cost_eq q.1.1 q.1.2,
        ← MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq q.1.1 q.1.2,
        ← particleEmpiricalMeasure_eq_empiricalMeasureOfFintype q.1.1,
        ← particleEmpiricalMeasure_eq_empiricalMeasureOfFintype q.1.2]
      have hperm0 : particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 0) =
          particleEmpiricalMeasure q.1.2 :=
        particleEmpiricalMeasure_comp_perm q.1.2 (MeasureTheory.optimalEmpiricalPerm q.1.1 q.1.2)
      rw [hperm0]
      have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin 2))
        measurable_edist one_le_two (particleEmpiricalMeasure q.1.1) (μ 0)
        (particleEmpiricalMeasure q.1.2)
      rw [TauCeti.wassersteinEDist_comm (X := EuclideanSpace ℝ (Fin 2))
        measurable_edist 2 (μ 0)] at htri
      exact (pow_le_pow_left' htri 2).trans (ennreal_add_sq_le _ _)
    have hW0_meas : Measurable fun q : ((Fin N → EuclideanSpace ℝ (Fin 2)) ×
        (Fin N → EuclideanSpace ℝ (Fin 2))) × (Fin T → Fin N → Ξ) ↦
        TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure q.1.1) (μ 0) ^ 2 := by
      simp_rw [w2Dist_sq_eq_ofReal_wassersteinEDist_sq (hμ_mom 0 (Nat.zero_le T))]
      exact ENNReal.measurable_ofReal.comp
        (((continuous_w2Dist_particleEmpiricalMeasure (μ 0)).pow 2).measurable.comp
          (measurable_fst.comp measurable_fst))
    calc ∫⁻ q, ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            edist (q.1.1 i) (q.1.2 (MeasureTheory.optimalEmpiricalPerm q.1.1 q.1.2 i)) ^ 2) ∂Q
        ≤ ∫⁻ q, (2 * TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure q.1.1) (μ 0) ^ 2 +
            2 * TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 0)) (μ 0) ^ 2) ∂Q :=
          lintegral_mono hpt
      _ = 2 * W_l 0 + 2 * Wc_l 0 := by
          rw [lintegral_add_left (hW0_meas.const_mul 2), lintegral_const_mul _ hW0_meas,
            lintegral_const_mul _ (hWc_meas 0 (Nat.zero_le T))]
          rfl
  have hW_split : ∀ t ≤ T, W_l t ≤ 2 * E_l t + 2 * Wc_l t := fun t ht ↦ by
    have hpt : ∀ q : ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
        (Fin T → Fin N → Ξ),
        TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t))
            (μ t) ^ 2 ≤
          2 * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            edist (particleTrajDet Φ q.1.1 q.2 t i) (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2) +
          2 * TauCeti.wassersteinEDist 2
            (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t) ^ 2 := by
      intro q
      have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin 2))
        measurable_edist one_le_two
        (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t))
        (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t)
      calc TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t))
              (μ t) ^ 2
          ≤ (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t))
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) +
            TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t)) ^ 2 :=
            pow_le_pow_left' htri 2
        _ ≤ 2 * TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (particleTrajDet Φ q.1.1 q.2 t))
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) ^ 2 +
            2 * TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t) ^ 2 :=
            ennreal_add_sq_le _ _
        _ ≤ 2 * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
              edist (particleTrajDet Φ q.1.1 q.2 t i)
                (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2) +
            2 * TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t) ^ 2 := by
            gcongr
            exact wassersteinEDist_particleEmpiricalMeasure_sq_le hN _ _
    calc W_l t
        ≤ ∫⁻ q, (2 * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
              edist (particleTrajDet Φ q.1.1 q.2 t i)
                (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2) +
            2 * TauCeti.wassersteinEDist 2
              (particleEmpiricalMeasure (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t)) (μ t) ^ 2) ∂Q :=
          lintegral_mono hpt
      _ = 2 * E_l t + 2 * Wc_l t := by
          rw [lintegral_add_left
              (((Finset.measurable_sum _ fun i _ ↦ hmeas_d t i).const_mul _).const_mul 2),
            lintegral_const_mul _ ((Finset.measurable_sum _ fun i _ ↦ hmeas_d t i).const_mul _),
            lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hmeas_d t i),
            lintegral_finset_sum_meas _ fun i _ ↦ hmeas_d t i,
            lintegral_const_mul _ (hWc_meas t ht)]
  have hE_step : ∀ t < T, E_l (t + 1) ≤ ENNReal.ofReal C_Φ * (E_l t + W_l t) := fun t ht ↦ by
    dsimp only [E_l]
    calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 (t + 1) i)
              (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 (t + 1) i) ^ 2 ∂Q
        ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ENNReal.ofReal C_Φ *
              (∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 t i)
                  (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 ∂Q + W_l t) := by
          gcongr with i
          exact lintegral_one_step_lip hN μZ₀ ν_ε Φ μ hC_Φ hμ_mom hΦ_emp hΦ_nl hlip ht i
      _ = ENNReal.ofReal C_Φ *
            ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
                ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 t i)
                  (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 ∂Q +
              ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) * W_l t) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_add, mul_add]
          ring
      _ = ENNReal.ofReal C_Φ *
            ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
                ∫⁻ q, edist (particleTrajDet Φ q.1.1 q.2 t i)
                  (coupledTrajDet Φ μ q.1.1 q.1.2 q.2 t i) ^ 2 ∂Q + W_l t) := by
          rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N),
            one_mul]
  have hfin : ∀ t ≤ T, E_l t ≠ ∞ ∧ W_l t ≠ ∞ := by
    intro t ht
    induction t with
    | zero =>
      have hW0_ne : W_l 0 ≠ ∞ := by rw [hW0_eq]; exact ENNReal.ofReal_ne_top
      have hWc0_ne : Wc_l 0 ≠ ∞ := by rw [hWc_eq 0 (Nat.zero_le T)]; exact ENNReal.ofReal_ne_top
      have hE0_ne : E_l 0 ≠ ∞ := ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hW0_ne,
          ENNReal.mul_ne_top (by simp) hWc0_ne⟩) hE0_le
      exact ⟨hE0_ne, hW0_ne⟩
    | succ t ih =>
      have hlt : t < T := Nat.lt_of_succ_le ht
      obtain ⟨hEt, hWt⟩ := ih hlt.le
      have hE_succ : E_l (t + 1) ≠ ∞ := ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hEt, hWt⟩))
        (hE_step t hlt)
      have hWc_succ : Wc_l (t + 1) ≠ ∞ := by rw [hWc_eq (t + 1) ht]; exact ENNReal.ofReal_ne_top
      have hW_succ : W_l (t + 1) ≠ ∞ := ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hE_succ,
          ENNReal.mul_ne_top (by simp) hWc_succ⟩) (hW_split (t + 1) ht)
      exact ⟨hE_succ, hW_succ⟩
  let e : ℕ → ℝ := fun t ↦ (E_l t).toReal
  let W : ℕ → ℝ := fun t ↦ (W_l t).toReal
  let W0 : ℝ := ∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2 ∂P
  let α : ℝ := alphaN μ T N
  have hW0_nonneg : 0 ≤ W0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hα_nonneg : 0 ≤ α := alphaN_nonneg μ T N
  have hW_split_real : ∀ t ≤ T, W t ≤ 2 * e t + 2 * α := fun t ht ↦ by
    obtain ⟨hEt, _⟩ := hfin t ht
    have hWct : Wc_l t ≠ ∞ := by rw [hWc_eq t ht]; exact ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) hEt, ENNReal.mul_ne_top (by simp) hWct⟩) (hW_split t ht)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hEt) (ENNReal.mul_ne_top (by simp) hWct),
      ENNReal.toReal_mul (a := 2), ENNReal.toReal_mul (a := 2), ENNReal.toReal_ofNat, hWc_eq t ht,
      ENNReal.toReal_ofReal (empW2SqError_nonneg (μ t) N)] at hle
    dsimp only [W, e, α]
    linarith [empW2SqError_le_alphaN μ (N := N) ht]
  have he0_le : e 0 ≤ 2 * W0 + 2 * α := by
    have hW0_ne : W_l 0 ≠ ∞ := (hfin 0 (Nat.zero_le T)).2
    have hWc0_ne : Wc_l 0 ≠ ∞ := by rw [hWc_eq 0 (Nat.zero_le T)]; exact ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) hW0_ne, ENNReal.mul_ne_top (by simp) hWc0_ne⟩) hE0_le
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hW0_ne)
        (ENNReal.mul_ne_top (by simp) hWc0_ne),
      ENNReal.toReal_mul (a := 2), ENNReal.toReal_mul (a := 2), ENNReal.toReal_ofNat, hW0_eq,
      ENNReal.toReal_ofReal hW0_nonneg, hWc_eq 0 (Nat.zero_le T),
      ENNReal.toReal_ofReal (empW2SqError_nonneg (μ 0) N)] at hle
    dsimp only [e, W0, α]
    linarith [empW2SqError_le_alphaN μ (N := N) (Nat.zero_le T)]
  have hrec : ∀ t < T, e (t + 1) ≤ (3 * C_Φ) * e t + (2 * C_Φ * α) := fun t ht ↦ by
    obtain ⟨hEt, hWt⟩ := hfin t ht.le
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hEt, hWt⟩))
      (hE_step t ht)
    rw [ENNReal.toReal_mul (a := ENNReal.ofReal C_Φ), ENNReal.toReal_ofReal hC_Φ,
      ENNReal.toReal_add hEt hWt] at hle
    have hsp := hW_split_real t ht.le
    dsimp only [e, W] at hle hsp ⊢
    nlinarith
  intro t ht
  have hint_t : Integrable (fun ω ↦
      w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2) P := by
    have hae_traj : AEMeasurable (fun ω i ↦ particleTraj Φ Z₀ ε t i ω) P := by
      have hfun : (fun ω i ↦ particleTraj Φ Z₀ ε t i ω) =
          (fun p ↦ particleTrajDet Φ p.1 p.2 t) ∘ (fun ω ↦ (Z₀ ω, ε ω)) := by
        funext ω i; exact particleTraj_eq_particleTrajDet Φ Z₀ ε t i ω
      rw [hfun]
      exact (measurable_particleTrajDet Φ hΦ_emp t).comp_aemeasurable hLaw.aemeasurable
    refine ⟨(((continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2).measurable.comp_aemeasurable
      hae_traj).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _), ← hQ_to_P t ht]
    exact (hfin t ht).2.lt_top
  refine ⟨hint_t, ?_⟩
  have hWt_eq : W t =
      ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2 ∂P := by
    dsimp only [W]
    rw [hQ_to_P t ht, ← ofReal_integral_eq_lintegral_ofReal hint_t
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [← hWt_eq]
  have he_t := discrete_gronwall_linear (by positivity : 0 ≤ 3 * C_Φ)
    (by positivity : 0 ≤ 2 * C_Φ * α) ENNReal.toReal_nonneg hrec ht
  have hpow_nonneg : 0 ≤ (1 + 3 * C_Φ) ^ T := by positivity
  have hlin : e 0 + 2 * C_Φ * α ≤ 2 * (1 + C_Φ) * (W0 + α) := by nlinarith
  have he_t' : e t ≤ (1 + 3 * C_Φ) ^ T * (2 * (1 + C_Φ) * (W0 + α)) :=
    he_t.trans (mul_le_mul_of_nonneg_left hlin hpow_nonneg)
  have hsp := hW_split_real t ht
  nlinarith

/-- Non-degenerate non-vacuity witness showing that all hypotheses of `quant_propagation_of_chaos`
are jointly satisfied for `T = 1`, `C_Φ = 2`, `N = 2`, affine contraction
`Φ t z ν e = (1 / 2 : ℝ) • z + e`, and the symmetric two-point distribution
`ν₀ = (1 / 2) • δ_{e₀} + (1 / 2) • δ_{-e₀}` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_quant_propagation_of_chaos_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν_ε : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (_ : ∀ t, IsProbabilityMeasure (ν_ε t))
      (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (_ : ∀ t, IsProbabilityMeasure (μ t))
      (Z₀ : Ω → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ε : Ω → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      μ 0 ≠ Measure.dirac 0 ∧
      (∀ t ≤ 1, TauCeti.HasFiniteMoment 2 (μ t)) ∧
      (∀ t < 1, Measurable fun
        p : (EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) ×
            EuclideanSpace ℝ (Fin 2) ↦
          Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) ∧
      (∀ t < 1, Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Φ t p.1 (μ t) p.2) ∧
      (∀ t < 1, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2) ∧
      HasLaw (fun ω ↦ (Z₀ ω, ε ω))
        ((P.map Z₀).prod (Measure.pi fun t : Fin 1 ↦ Measure.pi fun _ : Fin 2 ↦ ν_ε t.1)) P ∧
      Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2) P ∧
      (∀ t < 1, ∀ z z' : EuclideanSpace ℝ (Fin 2),
        ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
          IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
          TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
          ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
            ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2))) := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by
    have h0 : v₁ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun x ↦ x 0) h
    simp [v₁] at h0
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v₁)
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, ENNReal.inv_two_add_inv_two]⟩
  have hν₀_ae : ∀ᵐ x ∂ν₀, x ∈ ({v₁, -v₁} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_iff]; simp [ν₀]
  have hν₀_mom : TauCeti.HasFiniteMoment 2 ν₀ :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 2)) hν₀_ae
  let step : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (1 / 2 : ℝ) • p.1 + p.2
  have hstep_meas : Measurable step := by fun_prop
  let Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ z _ e ↦ (1 / 2 : ℝ) • z + e
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := Nat.rec ν₀ fun _ m ↦ (m.prod ν₀).map step
  have hμ_prob : ∀ t, IsProbabilityMeasure (μ t) := fun t ↦ by
    induction t with
    | zero => exact hν₀_prob
    | succ _ _ =>
      exact (Measure.isProbabilityMeasure_map_iff hstep_meas.aemeasurable).mpr inferInstance
  let Ω := (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2))
  let P₀ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ : Fin 2 ↦ ν₀
  let P_noise : Measure (Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 2 ↦ ν₀
  let P : Measure Ω := P₀.prod P_noise
  refine ⟨Ω, inferInstance, P, inferInstance, fun _ ↦ ν₀, fun _ ↦ hν₀_prob,
    Φ, μ, hμ_prob, Prod.fst, Prod.snd, ?_, ?_, fun _ _ ↦ by dsimp only [Φ]; fun_prop,
    fun _ _ ↦ hstep_meas, fun _ _ ↦ rfl,
    ⟨aemeasurable_id, by
      rw [Measure.map_id', (measurePreserving_fst (μ := P₀) (ν := P_noise)).map_eq]⟩, ?_, ?_⟩
  · intro h
    have h0 : ν₀ ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) {0} := congrArg (fun m ↦ m {0}) h
    simp [ν₀, hv₁_ne, neg_ne_zero.mpr hv₁_ne] at h0
  · intro t ht
    interval_cases t
    · exact hν₀_mom
    · have hfst := (measurePreserving_fst (μ := ν₀) (ν := ν₀)).quasiMeasurePreserving.ae hν₀_ae
      have hsnd := (measurePreserving_snd (μ := ν₀) (ν := ν₀)).quasiMeasurePreserving.ae hν₀_ae
      let s₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
        (({v₁, -v₁} ×ˢ {v₁, -v₁} :
          Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).image step)
      have hμ1_ae : ∀ᵐ z ∂((ν₀.prod ν₀).map step), z ∈ s₁ := by
        rw [ae_map_iff hstep_meas.aemeasurable
          (show MeasurableSet {z | z ∈ s₁} from s₁.finite_toSet.measurableSet)]
        filter_upwards [hfst, hsnd] with p hp1 hp2
        exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hp1, hp2⟩, rfl⟩
      change TauCeti.HasFiniteMoment 2 ((ν₀.prod ν₀).map step)
      exact TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 2)) hμ1_ae
  · refine ⟨(((continuous_w2Dist_particleEmpiricalMeasure ν₀).pow 2).comp
      continuous_fst).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hG_meas : Measurable fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (w2Dist (particleEmpiricalMeasure x) ν₀ ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_w2Dist_particleEmpiricalMeasure ν₀).pow 2).measurable
    change ∫⁻ ω, ENNReal.ofReal (w2Dist (particleEmpiricalMeasure ω.1) ν₀ ^ 2) ∂P < ∞
    rw [(measurePreserving_fst (μ := P₀) (ν := P_noise)).lintegral_comp hG_meas]
    simp_rw [← w2Dist_sq_eq_ofReal_wassersteinEDist_sq hν₀_mom]
    exact lintegral_wassersteinEDist_sq_pi_lt_top (by norm_num : 0 < 2) hν₀_mom
  · intro t _ z z' ν₁ ν₂ _ _ _ _
    have hpt : ∀ e : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ≤
          ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) := fun e ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : Φ t z ν₁ e - Φ t z' ν₂ e = (1 / 2 : ℝ) • (z - z') := by
        simp only [Φ, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      nlinarith [sq_nonneg ‖z - z'‖, sq_nonneg (w2Dist ν₁ ν₂)]
    calc ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂ν₀
        ≤ ∫⁻ _, ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) ∂ν₀ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]

end Papers.arxiv_2512_22038.MeanFieldRating
