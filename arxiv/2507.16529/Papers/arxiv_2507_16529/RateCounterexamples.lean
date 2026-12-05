module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2507_16529.Counterexamples
public import Papers.arxiv_2507_16529.GeneralCase
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Probabilistic Disproofs for Non-Maximal Rate and Log-Odds Shift (`arXiv:2507.16529v1`)

Standard-Lean-axiom refutations on `CausalDAG 2` under i.i.d. Gaussian SEM observations for
Lemma 5 and Theorem 3:
`disproof_lemma5_unit_shift` and `disproof_thm3_unit_rate_constant`.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators CausalDAG ENNReal Matrix NNReal RealInnerProductSpace Topology

section RateCounterexamples

private lemma prod_infinitePi_gaussianReal_map_eq :
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    (Q.prod Q).map (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i : ℕ ↦ WithLp.toLp 2 ![p.1 i, p.2 i]) =
      Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  intro Q
  have hsem : semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    rw [semLaw_def, semCov_def, sub_zero, inv_one, Matrix.transpose_one, Matrix.mul_one,
      one_pow, one_smul]
    exact multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2))
  let e₁ : (ℕ → ℝ) × (ℕ → ℝ) ≃ᵐ (Fin 2 → ℕ → ℝ) :=
    (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ (ℕ → ℝ)).symm
  let e₂ : (Fin 2 → ℕ → ℝ) ≃ᵐ (Fin 2 × ℕ → ℝ) :=
    (MeasurableEquiv.curry (Fin 2) ℕ ℝ).symm
  let e₃ : (Fin 2 × ℕ → ℝ) ≃ᵐ (ℕ × Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm (Fin 2) ℕ)
  let e₄ : (ℕ × Fin 2 → ℝ) ≃ᵐ (ℕ → Fin 2 → ℝ) :=
    MeasurableEquiv.curry ℕ (Fin 2) ℝ
  let f₅ : (ℕ → Fin 2 → ℝ) → (ℕ → EuclideanSpace ℝ (Fin 2)) :=
    fun x i ↦ WithLp.toLp 2 (x i)
  have hf₅ : Measurable f₅ :=
    Measurable.of_eval fun i ↦
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_apply i)
  have hstep1 : (Q.prod Q).map e₁ =
      Measure.infinitePi fun _ : Fin 2 ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by
    rw [(measurePreserving_piFinTwo (fun _ : Fin 2 ↦ Q)).symm.map_eq, ← Measure.infinitePi_eq_pi]
  have hstep2 : ((Q.prod Q).map e₁).map e₂ =
      Measure.infinitePi fun _ : Fin 2 × ℕ ↦ gaussianReal 0 1 := by
    rw [hstep1]
    exact Measure.infinitePi_map_curry_symm (fun (_ : Fin 2) (_ : ℕ) ↦ gaussianReal 0 1)
  have hstep3 : (((Q.prod Q).map e₁).map e₂).map e₃ =
      Measure.infinitePi fun _ : ℕ × Fin 2 ↦ gaussianReal 0 1 := by
    rw [hstep2]
    exact Measure.infinitePi_map_piCongrLeft
      (fun _ : ℕ × Fin 2 ↦ gaussianReal 0 1) (Equiv.prodComm (Fin 2) ℕ)
  have hstep4 : ((((Q.prod Q).map e₁).map e₂).map e₃).map e₄ =
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    rw [hstep3]
    have hc := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 2) ↦ gaussianReal 0 1)
    simpa only [Measure.infinitePi_eq_pi] using hc
  have hstep5 : (((((Q.prod Q).map e₁).map e₂).map e₃).map e₄).map f₅ =
      Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rw [hstep4, hsem]
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
      (f := fun (_ : ℕ) (x : Fin 2 → ℝ) ↦ WithLp.toLp 2 x)
      (fun _ ↦ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable)
  have hcomp :
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i : ℕ ↦ WithLp.toLp 2 ![p.1 i, p.2 i]) =
        f₅ ∘ e₄ ∘ e₃ ∘ e₂ ∘ e₁ := by
    ext p i j
    rcases j with ⟨j, hj⟩
    interval_cases j <;> rfl
  rw [hcomp,
    ← Measure.map_map hf₅
      (e₄.measurable.comp (e₃.measurable.comp (e₂.measurable.comp e₁.measurable))),
    ← Measure.map_map e₄.measurable (e₃.measurable.comp (e₂.measurable.comp e₁.measurable)),
    ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
    ← Measure.map_map e₂.measurable e₁.measurable]
  exact hstep5

private def goodQuadSet (n : ℕ) : Set (ℕ → ℝ) :=
  {u | (4 / 5 : ℝ) * n ≤ ∑ i ∈ Finset.range n, u i ^ 2 ∧
    ∑ i ∈ Finset.range n, u i ^ 2 ≤ (6 / 5 : ℝ) * n}

private lemma measurableSet_goodQuadSet (n : ℕ) : MeasurableSet (goodQuadSet n) := by
  have hm : Measurable (fun u : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, u i ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma infinitePi_gaussianReal_goodQuadSet {n : ℕ} (hn : 500 ≤ n) :
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    ENNReal.ofReal (9 / 10) ≤ Q (goodQuadSet n) ∧ Q (goodQuadSet n)ᶜ ≤ ENNReal.ofReal (1 / 10) := by
  intro Q
  let _ : NeZero n := ⟨by omega⟩
  let Z : Fin n → (ℕ → ℝ) → ℝ := fun i u ↦ u i.1 ^ 2
  have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
      (by norm_num)
    have hfun : (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖ ^ 4) = fun x : ℝ ↦ x ^ 4 := by
      ext x
      rw [id_eq, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rwa [hfun] at h
  have hsq_mem : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    have hfun : (fun x : ℝ ↦ ‖x ^ 2‖ ^ 2) = fun x : ℝ ↦ x ^ 4 := by
      ext x
      rw [Real.norm_eq_abs, sq_abs, ← pow_mul]
    rwa [hfun]
  have h2_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := hsq_mem.integrable one_le_two
  have hev (k : ℕ) : MeasurePreserving (fun u : ℕ → ℝ ↦ u k) Q (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ k
  have hZ_mem : ∀ i : Fin n, MemLp (Z i) 2 Q := fun i ↦
    hsq_mem.comp_measurePreserving (hev i.1)
  have hZ_mean : ∀ i : Fin n, Q[Z i] = 1 := fun i ↦ by
    have hmap : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = ∫ u, u i.1 ^ 2 ∂Q := by
      rw [← (hev i.1).map_eq, integral_map (measurable_pi_apply i.1).aemeasurable (by fun_prop)]
    change ∫ u, u i.1 ^ 2 ∂Q = 1
    rw [← hmap, integral_sq_gaussianReal 0 1]
    simp
  have hZ_var : ∀ i : Fin n, ∫ u, ‖Z i u - 1‖ ^ 2 ∂Q = 2 := fun i ↦ by
    have hmap : ∫ x : ℝ, ‖x ^ 2 - 1‖ ^ 2 ∂gaussianReal 0 1 = ∫ u, ‖u i.1 ^ 2 - 1‖ ^ 2 ∂Q := by
      rw [← (hev i.1).map_eq, integral_map (measurable_pi_apply i.1).aemeasurable (by fun_prop)]
    change ∫ u, ‖u i.1 ^ 2 - 1‖ ^ 2 ∂Q = 2
    rw [← hmap]
    have hfun : (fun x : ℝ ↦ ‖x ^ 2 - 1‖ ^ 2) = fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2 + 1 := by
      ext x; rw [Real.norm_eq_abs, sq_abs]; ring
    rw [hfun,
      integral_add (f := fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        (h4_int.sub (h2_int.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun x : ℝ ↦ x ^ 4) (g := fun x : ℝ ↦ 2 * x ^ 2)
        h4_int (h2_int.const_mul 2),
      integral_const_mul, integral_const]
    have h4_val : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using integral_sub_pow_four_gaussianReal 0 1
    have h2_val : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using integral_sq_gaussianReal 0 1
    have hmu1 : (gaussianReal 0 1).real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    rw [h4_val, h2_val, hmu1, smul_eq_mul, mul_one]
    norm_num
  have hind_all : iIndepFun (fun k (u : ℕ → ℝ) ↦ u k ^ 2) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun (_ : ℕ) (x : ℝ) ↦ x ^ 2) fun _ ↦ by fun_prop
  have hind_pair : Pairwise fun i j : Fin n ↦ Z i ⟂ᵢ[Q] Z j := fun i j hij ↦
    hind_all.indepFun (Fin.val_injective.ne hij)
  have hmse : ∫ u, ‖finiteMean ℝ (Z · u) - 1‖ ^ 2 ∂Q = 2 / (n : ℝ) := by
    simpa using integral_norm_finiteMean_sub_sq_of_forall_eq hZ_mem hZ_mean hind_pair hZ_var
  have hY_int : Integrable (fun u ↦ ‖finiteMean ℝ (Z · u) - 1‖ ^ 2) Q := by
    have hsum_mem : ∀ s : Finset (Fin n), MemLp (fun u ↦ ∑ i ∈ s, Z i u) 2 Q := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have h_eq : (fun u ↦ ∑ k ∈ insert i s, Z k u) = Z i + fun u ↦ ∑ k ∈ s, Z k u := by
          ext u; simp [Finset.sum_insert hi]
        rw [h_eq]
        exact (hZ_mem i).add ih
    have hfm : MemLp (fun u ↦ finiteMean ℝ (Z · u)) 2 Q := by
      have h_eq : (fun u ↦ finiteMean ℝ (Z · u)) =
          ((n : ℝ)⁻¹) • (fun u ↦ ∑ i : Fin n, Z i u) := by
        ext u
        simp [finiteMean_eq_inv_smul_sum]
      rw [h_eq]
      exact (hsum_mem Finset.univ).const_smul ((n : ℝ)⁻¹)
    exact (memLp_two_iff_integrable_sq_norm (hfm.sub (memLp_const 1)).aestronglyMeasurable).1
      (hfm.sub (memLp_const 1))
  have hcheb := meas_ge_le_integral_norm_sq_div_sq hY_int (by norm_num : (0 : ℝ) < 1 / 5)
  rw [hmse] at hcheb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv_le : (2 / (n : ℝ)) / (1 / 5 : ℝ) ^ 2 ≤ 1 / 10 := by
    rw [div_le_iff₀ (by norm_num)]
    have h1 : 2 / (n : ℝ) ≤ 2 / 500 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn500
    linarith
  have hsub : (goodQuadSet n)ᶜ ⊆ {u | (1 / 5 : ℝ) ≤ ‖finiteMean ℝ (Z · u) - 1‖} := by
    intro u hu
    rw [Set.mem_compl_iff, goodQuadSet, Set.mem_ofPred_eq, not_and_or] at hu
    have hsum_eq : ∑ i ∈ Finset.range n, u i ^ 2 = (n : ℝ) * finiteMean ℝ (Z · u) := by
      simp only [finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, Z,
        ← Fin.sum_univ_eq_sum_range (fun i ↦ u i ^ 2), mul_inv_cancel_left₀ hn_pos.ne']
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
    by_contra hlt
    push Not at hlt
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
    rcases hu with h1 | h2
    · exact h1 (by rw [hsum_eq]; nlinarith)
    · exact h2 (by rw [hsum_eq]; nlinarith)
  have hcompl_le : Q (goodQuadSet n)ᶜ ≤ ENNReal.ofReal (1 / 10) :=
    (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hdiv_le))
  have hprob_Q : IsProbabilityMeasure Q := inferInstance
  have hmain_ge : ENNReal.ofReal (9 / 10) ≤ Q (goodQuadSet n) := by
    have hc := prob_compl_eq_one_sub (μ := Q) (measurableSet_goodQuadSet n)
    have h1 : 1 - Q (goodQuadSet n) ≤ ENNReal.ofReal (1 / 10) := hc ▸ hcompl_le
    have h2 : 1 - ENNReal.ofReal (1 / 10) ≤ Q (goodQuadSet n) :=
      tsub_le_iff_left.mpr (tsub_le_iff_right.mp h1)
    have h910 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 10) = ENNReal.ofReal (9 / 10) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
      norm_num
    rwa [h910] at h2
  exact ⟨hmain_ge, hcompl_le⟩

private lemma infinitePi_gaussianReal_linear_comb_hasLaw {n : ℕ}
    (u : ℕ → ℝ) (hu : 0 < ∑ i ∈ Finset.range n, u i ^ 2) :
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    let s : ℝ := Real.sqrt (∑ i ∈ Finset.range n, u i ^ 2)
    HasLaw (fun v : ℕ → ℝ ↦ s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) (gaussianReal 0 1) Q := by
  intro Q s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu
  let v_fin : (ℕ → ℝ) → (Fin n → ℝ) := fun v i ↦ v i.1
  have hv_fin_meas : Measurable v_fin :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmap_fin : Q.map v_fin = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply hv_fin_meas (MeasurableSet.univ_pi ht)]
    let t' : ℕ → Set ℝ := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else Set.univ
    have hpre : v_fin ⁻¹' (Set.univ.pi t) = (Finset.range n : Set ℕ).pi t' := by
      ext v
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
      refine ⟨fun h k hk ↦ ?_, fun h i _ ↦ ?_⟩
      · split_ifs
        exact h ⟨k, hk⟩ (Set.mem_univ _)
      · have hv := h i.1 i.2
        split_ifs at hv
        · exact hv
        · exact False.elim (by omega)
    rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ by
      by_cases hk' : k < n
      · simp [t', hk', ht]
      · simp [t', hk']]
    rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [t']
  let toEuc : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have htoEuc_meas : Measurable toEuc := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  have hmap_euc : (Q.map v_fin).map toEuc =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hmap_fin]
    exact (multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin n))).symm
  let L : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ (i : Fin n) ↦ s⁻¹ * u i.1
  have hL_cov : L * (1 : Matrix (Fin n) (Fin n) ℝ) * Lᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    fin_cases a
    fin_cases b
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
    have hsum_sq : ∑ i : Fin n, L 0 i * L 0 i =
        (s ^ 2)⁻¹ * ∑ i ∈ Finset.range n, u i ^ 2 := by
      simp only [L, Matrix.of_apply]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ u i ^ 2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact hsum_sq.trans (by rw [Real.sq_sqrt hu.le, inv_mul_cancel₀ hu.ne'])
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    Matrix.PosSemidef.one L 0
  rw [map_zero, add_zero, hL_cov] at haff
  have hL_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin x + 0) := by
    fun_prop
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hmap_scalar : (((Q.map v_fin).map toEuc).map (fun x ↦ L.toEuclideanLin x + 0)).map
      (fun z ↦ z 0) = gaussianReal 0 1 := by
    rw [hmap_euc, haff]
    let e1 : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
    have hmv1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Measure.map e1 (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) :=
      multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 1))
    have hcomp1 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘ e1 = fun x : Fin 1 → ℝ ↦ x 0 := rfl
    rw [hmv1, Measure.map_map hproj_meas e1.measurable, hcomp1]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  rw [Measure.map_map hL_meas htoEuc_meas, Measure.map_map (hL_meas.comp htoEuc_meas) hv_fin_meas,
    Measure.map_map hproj_meas ((hL_meas.comp htoEuc_meas).comp hv_fin_meas)] at hmap_scalar
  have hfun_eq : (fun v : ℕ → ℝ ↦
      ((fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin x + 0) ∘ toEuc ∘ v_fin)) v) =
      fun v : ℕ → ℝ ↦ s⁻¹ * ∑ i ∈ Finset.range n, u i * v i := by
    ext v
    simp only [Function.comp_apply, add_zero]
    have hof := Matrix.ofLp_toLpLin (p := 2) (q := 2) L (toEuc (v_fin v))
    change ((Matrix.toLpLin 2 2 L) (toEuc (v_fin v))).ofLp 0 = _
    rw [hof, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, toEuc, v_fin,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ u i * v i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change Measure.map (fun v : ℕ → ℝ ↦
      ((fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin x + 0) ∘ toEuc ∘ v_fin)) v) Q =
      gaussianReal 0 1 at hmap_scalar
  rw [hfun_eq] at hmap_scalar
  have hmeas : Measurable (fun v : ℕ → ℝ ↦ s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) :=
    measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  exact ⟨hmeas.aemeasurable, hmap_scalar⟩

private lemma infinitePi_gaussianReal_inner_prob_ge {n : ℕ}
    (u : ℕ → ℝ) (hu : 0 < ∑ i ∈ Finset.range n, u i ^ 2) :
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    let s : ℝ := Real.sqrt (∑ i ∈ Finset.range n, u i ^ 2)
    ENNReal.ofReal (7 / 24) ≤ Q {v : ℕ →
      ℝ | |∑ i ∈ Finset.range n, u i * v i| ≤ (1 / 2 : ℝ) * s} := by
  intro Q s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu
  have hlaw := infinitePi_gaussianReal_linear_comb_hasLaw u hu
  have hmeas : Measurable (fun v : ℕ → ℝ ↦ s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) :=
    measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hset : {v : ℕ → ℝ | |∑ i ∈ Finset.range n, u i * v i| ≤ (1 / 2 : ℝ) * s} =
      (fun v : ℕ → ℝ ↦ s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) ⁻¹'
        Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      constructor
      · rw [neg_div, neg_le_iff_add_nonneg]
        have h1 : 0 ≤ (1 / 2 : ℝ) * s + ∑ i ∈ Finset.range n, u i * v i := by linarith
        have h2 : (0 : ℝ) ≤ s⁻¹ * ((1 / 2 : ℝ) * s + ∑ i ∈ Finset.range n, u i * v i) :=
          mul_nonneg (inv_nonneg.mpr hs_pos.le) h1
        have h3 : s⁻¹ * ((1 / 2 : ℝ) * s + ∑ i ∈ Finset.range n, u i * v i) =
            1 / 2 + s⁻¹ * ∑ i ∈ Finset.range n, u i * v i := by
          field_simp [hs_pos.ne']
        linarith
      · have h1 : s⁻¹ * ∑ i ∈ Finset.range n, u i * v i ≤ s⁻¹ * ((1 / 2 : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hs_pos.le)
        have h2 : s⁻¹ * ((1 / 2 : ℝ) * s) = 1 / 2 := by field_simp [hs_pos.ne']
        linarith
    · rintro ⟨hlo, hhi⟩
      constructor
      · have h1 : s * (-1 / 2 : ℝ) ≤ s * (s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) :=
          mul_le_mul_of_nonneg_left hlo hs_pos.le
        have h2 : s * (-1 / 2 : ℝ) = -((1 / 2 : ℝ) * s) := by ring
        have h3 : s * (s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) =
            ∑ i ∈ Finset.range n, u i * v i := by field_simp [hs_pos.ne']
        linarith
      · have h1 : s * (s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) ≤ s * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hhi hs_pos.le
        have h2 : s * (1 / 2 : ℝ) = (1 / 2 : ℝ) * s := by ring
        have h3 : s * (s⁻¹ * ∑ i ∈ Finset.range n, u i * v i) =
            ∑ i ∈ Finset.range n, u i * v i := by field_simp [hs_pos.ne']
        linarith
  rw [hset, ← Measure.map_apply hmeas measurableSet_Icc, hlaw.map_eq,
    gaussianReal_apply_eq_integral 0 one_ne_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsqrt_lt : Real.sqrt (2 * π * ((1 : ℝ≥0) : ℝ)) < 3 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hlt9 : 2 * π * ((1 : ℝ≥0) : ℝ) < 3 ^ 2 := by norm_num; linarith
    calc Real.sqrt (2 * π * ((1 : ℝ≥0) : ℝ)) < Real.sqrt (3 ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hlt9
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt.le
  have hpt : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (7 / 24 : ℝ) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    dsimp only
    rw [sub_zero]
    have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hexp : (7 / 8 : ℝ) ≤ Real.exp (-x ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      have h1 := Real.add_one_le_exp (-x ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      norm_num at h1 ⊢
      linarith
    have hmul := mul_le_mul hinv_ge hexp (by norm_num) (by positivity)
    linarith
  have hint_mono := setIntegral_mono_on (integrableOn_const (C := (7 / 24 : ℝ))
    (hs := measure_Icc_lt_top.ne)) (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Icc hpt
  have hconst_int : ∫ _x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (7 / 24 : ℝ) = 7 / 24 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

private def goodSemEvent (n : ℕ) : Set (ℕ → EuclideanSpace ℝ (Fin 2)) :=
  {ω | (4 / 5 : ℝ) * n ≤ ∑ i ∈ Finset.range n, (ω i 0) ^ 2 ∧
    ∑ i ∈ Finset.range n, (ω i 0) ^ 2 ≤ (6 / 5 : ℝ) * n ∧
    (4 / 5 : ℝ) * n ≤ ∑ i ∈ Finset.range n, (ω i 1) ^ 2 ∧
    ∑ i ∈ Finset.range n, (ω i 1) ^ 2 ≤ (6 / 5 : ℝ) * n ∧
    |∑ i ∈ Finset.range n, ω i 0 * ω i 1| ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, (ω i 0) ^ 2)}

private lemma measurableSet_goodSemEvent (n : ℕ) : MeasurableSet (goodSemEvent n) := by
  have h0 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      ∑ i ∈ Finset.range n, (ω i 0) ^ 2) := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      (measurable_pi_apply i)).pow_const 2
  have h1 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      ∑ i ∈ Finset.range n, (ω i 1) ^ 2) := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      (measurable_pi_apply i)).pow_const 2
  have hc : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      |∑ i ∈ Finset.range n, ω i 0 * ω i 1|) := by
    refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (measurable_pi_apply i)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp (measurable_pi_apply i))
  have hr : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, (ω i 0) ^ 2)) :=
    measurable_const.mul h0.sqrt
  refine (measurableSet_le measurable_const h0).inter
    ((measurableSet_le h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter
        ((measurableSet_le h1 measurable_const).inter (measurableSet_le hc hr))))

private lemma sem_goodSemEvent_measure_ge {n : ℕ} (hn : 500 ≤ n) :
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
      Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1
    ENNReal.ofReal (1 / 8) ≤ P (goodSemEvent n) := by
  intro P
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let Φ : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin 2)) :=
    fun p i ↦ WithLp.toLp 2 ![p.1 i, p.2 i]
  have hΦ_meas : Measurable Φ := by
    refine Measurable.of_eval fun i ↦ ?_
    refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp ?_
    refine Measurable.of_eval fun j ↦ ?_
    fin_cases j
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  have hP_map : P (goodSemEvent n) = (Q.prod Q) (Φ⁻¹' goodSemEvent n) := by
    have hmp := prod_infinitePi_gaussianReal_map_eq
    change (Q.prod Q).map Φ = P at hmp
    rw [← hmp, Measure.map_apply hΦ_meas (measurableSet_goodSemEvent n)]
  let F : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | p.1 ∈ goodQuadSet n ∧ |∑ i ∈ Finset.range n, p.1 i * p.2 i| ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, p.1 i ^ 2)}
  have hF_meas : MeasurableSet F := by
    have hfst : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | p.1 ∈ goodQuadSet n} :=
      (measurableSet_goodQuadSet n).preimage measurable_fst
    have hc : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        |∑ i ∈ Finset.range n, p.1 i * p.2 i|) := by
      refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
      exact ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)
    have hr : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        (1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, p.1 i ^ 2)) := by
      refine measurable_const.mul (Measurable.sqrt (Finset.measurable_sum _ fun i _ ↦ ?_))
      exact ((measurable_pi_apply i).comp measurable_fst).pow_const 2
    exact hfst.inter (measurableSet_le hc hr)
  obtain ⟨hQ_ge, hQ_compl⟩ := infinitePi_gaussianReal_goodQuadSet hn
  have hF_ge : ENNReal.ofReal (9 / 40) ≤ (Q.prod Q) F := by
    rw [Measure.prod_apply hF_meas]
    have hpt : ∀ u ∈ goodQuadSet n, ENNReal.ofReal (1 / 4) ≤ Q (Prod.mk u ⁻¹' F) := by
      intro u hu
      have hu_pos : 0 < ∑ i ∈ Finset.range n, u i ^ 2 := by
        have hn500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have hpre_eq : Prod.mk u ⁻¹' F =
          {v : ℕ → ℝ | |∑ i ∈ Finset.range n, u i * v i| ≤
            (1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, u i ^ 2)} := by
        ext v
        simp [F, hu]
      rw [hpre_eq]
      exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans
        (infinitePi_gaussianReal_inner_prob_ge u hu_pos)
    have hint_ge : ENNReal.ofReal (1 / 4) * Q (goodQuadSet n) ≤
        ∫⁻ u, Q (Prod.mk u ⁻¹' F) ∂Q := by
      calc ENNReal.ofReal (1 / 4) * Q (goodQuadSet n)
          = ∫⁻ _u in goodQuadSet n, ENNReal.ofReal (1 / 4) ∂Q := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ u in goodQuadSet n, Q (Prod.mk u ⁻¹' F) ∂Q :=
              setLIntegral_mono' (measurableSet_goodQuadSet n) hpt
        _ ≤ ∫⁻ u, Q (Prod.mk u ⁻¹' F) ∂Q :=
              setLIntegral_le_lintegral _ _
    have hmul_ge : ENNReal.ofReal (9 / 40) ≤ ENNReal.ofReal (1 / 4) * Q (goodQuadSet n) := by
      calc ENNReal.ofReal (9 / 40)
          = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (9 / 10) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              norm_num
        _ ≤ ENNReal.ofReal (1 / 4) * Q (goodQuadSet n) :=
              mul_le_mul_of_nonneg_left hQ_ge bot_le
    exact hmul_ge.trans hint_ge
  have hsub : F ⊆ (Φ⁻¹' goodSemEvent n) ∪ (Set.univ ×ˢ (goodQuadSet n)ᶜ) := by
    rintro ⟨u, v⟩ ⟨hu, huv⟩
    by_cases hv : v ∈ goodQuadSet n
    · left
      simp only [Set.mem_preimage, goodSemEvent, Set.mem_ofPred_eq, Φ]
      exact ⟨hu.1, hu.2, hv.1, hv.2, huv⟩
    · right
      exact ⟨Set.mem_univ u, hv⟩
  have hunion_le : (Q.prod Q) F ≤
      (Q.prod Q) (Φ⁻¹' goodSemEvent n) + (Q.prod Q) (Set.univ ×ˢ (goodQuadSet n)ᶜ) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hbad_le : (Q.prod Q) (Set.univ ×ˢ (goodQuadSet n)ᶜ) ≤ ENNReal.ofReal (1 / 10) := by
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact hQ_compl
  have h940_le : ENNReal.ofReal (9 / 40) ≤
      (Q.prod Q) (Φ⁻¹' goodSemEvent n) + ENNReal.ofReal (1 / 10) :=
    calc ENNReal.ofReal (9 / 40) ≤ (Q.prod Q) F := hF_ge
      _ ≤ (Q.prod Q) (Φ⁻¹' goodSemEvent n) + (Q.prod Q) (Set.univ ×ˢ (goodQuadSet n)ᶜ) := hunion_le
      _ ≤ (Q.prod Q) (Φ⁻¹' goodSemEvent n) + ENNReal.ofReal (1 / 10) := by gcongr
  rw [hP_map]
  have h18 : ENNReal.ofReal (1 / 8) = ENNReal.ofReal (9 / 40) - ENNReal.ofReal (1 / 10) := by
    rw [← ENNReal.ofReal_sub (9 / 40) (by norm_num)]
    norm_num
  rw [h18]
  exact tsub_le_iff_right.mpr h940_le

private lemma not_ae_eventually_not_mem_goodSemEvent {P : Measure (ℕ → EuclideanSpace ℝ (Fin 2))}
    (hP : P = Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1) :
    ¬ (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ goodSemEvent n) := by
  subst hP
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
    Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1
  have hprob_marg : IsProbabilityMeasure (semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1) := by
    rw [semLaw_def]
    infer_instance
  have hprob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  intro hae
  let F : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin 2)) := fun N ↦ ⋂ n ∈ Set.Ici N, (goodSemEvent n)ᶜ
  have hmono : Monotone F := fun N M hNM ω hω ↦ by
    simp only [F, Set.mem_iInter, Set.mem_Ici] at hω ⊢
    exact fun n hn ↦ hω n (hNM.trans hn)
  have hunion : (⋃ N : ℕ, F N) = {ω | ∀ᶠ n : ℕ in atTop, ω ∉ goodSemEvent n} := by
    ext ω
    simp [F, Filter.eventually_atTop]
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hmono
  have huniv : P (⋃ N : ℕ, F N) = 1 := by
    rw [hunion]
    have hcompl : P {ω | ∀ᶠ n : ℕ in atTop, ω ∉ goodSemEvent n}ᶜ = 0 := ae_iff.mp hae
    have hm : MeasurableSet {ω | ∀ᶠ n : ℕ in atTop, ω ∉ goodSemEvent n} := by
      rw [← hunion]
      exact MeasurableSet.iUnion fun N ↦
        MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ (measurableSet_goodSemEvent n).compl
    have hadd := measure_add_measure_compl hm (μ := P)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [huniv] at hlim
  have hbound : ∀ᶠ N : ℕ in atTop, P (F N) ≤ ENNReal.ofReal (7 / 8) := by
    filter_upwards [eventually_ge_atTop 500] with N hN
    have hsub : F N ⊆ (goodSemEvent N)ᶜ := Set.biInter_subset_of_mem (Set.mem_Ici.mpr (le_refl N))
    have hc := prob_compl_eq_one_sub (μ := P) (measurableSet_goodSemEvent N)
    have hge := sem_goodSemEvent_measure_ge hN
    have hle_compl : P (goodSemEvent N)ᶜ ≤ ENNReal.ofReal (7 / 8) := by
      rw [hc]
      have h78 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 8) = ENNReal.ofReal (7 / 8) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      rw [← h78]
      exact tsub_le_tsub_left hge 1
    exact (measure_mono hsub).trans hle_compl
  have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (7 / 8) := le_of_tendsto hlim hbound
  have hlt1 : ENNReal.ofReal (7 / 8) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact absurd hle1 (not_le_of_gt hlt1)

private lemma goodSemEvent_singleEdge_log_odds_le {n : ℕ} (hn : 500 ≤ n)
    {ω : ℕ → EuclideanSpace ℝ (Fin 2)} (hω : ω ∈ goodSemEvent n)
    (D_plus : CausalDAG 2) (hne : (⊥ : CausalDAG 2) ≠ D_plus) :
    let xs : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ ω i
    Real.log (semPosterior D_plus 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs) +
      Real.log (n : ℝ) / 2 ≤ 5 / 16 - Real.log 4 := by
  intro xs
  obtain ⟨hS0_lo, hS0_hi, hS1_lo, hS1_hi, hC_abs⟩ := hω
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS0_pos : 0 < ∑ i ∈ Finset.range n, (ω i 0) ^ 2 := by linarith
  have hC_sq : (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ i ∈ Finset.range n, (ω i 0) ^ 2 := by
    have hsq : (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 ≤
        ((1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, (ω i 0) ^ 2)) ^ 2 :=
      sq_le_sq.mpr (hC_abs.trans (le_abs_self _))
    rw [mul_pow, Real.sq_sqrt hS0_pos.le] at hsq
    linarith
  obtain ⟨hbot_edge, hbot_T, hbot_det⟩ := bot_fin2_blocks xs
  have hsingle_bound : ∀ (u v : Fin 2), u ≠ v → (∀ a b, D_plus.1.Adj a b ↔ a = u ∧ b = v) →
      Real.log (semPosterior D_plus 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs) +
        Real.log (n : ℝ) / 2 ≤ 5 / 16 - Real.log 4 := by
    intro u v huv hadj
    obtain ⟨hDp_edge, hDp_Tu, hDp_Tv, hDp_detu, hDp_detv⟩ :=
      singleEdge_fin2_blocks D_plus u v huv hadj xs
    have hSu_lo : (4 / 5 : ℝ) * n ≤ ∑ i : Fin n, xs i u ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ω i u ^ 2)]
      fin_cases u <;> assumption
    have hSu_pos : 0 < (1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2 := by positivity
    have hT_le : (1 / 2 : ℝ) * semPosteriorTBlock D_plus 1 4 xs v ≤ 3 / 16 := by
      rw [hDp_Tv]
      have hcross_eq : (∑ i : Fin n, xs i v * xs i u) ^ 2 =
          (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ ω i v * ω i u)]
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        interval_cases u <;> interval_cases v
        · exact absurd rfl huv
        · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        · rfl
        · exact absurd rfl huv
      rw [hcross_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
      have hnum_le : (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 ≤
        (3 / 20 : ℝ) * n := by
        linarith
      have hden_ge : (4 / 5 : ℝ) * n ≤ (1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2 := by linarith
      calc (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2
          ≤ (3 / 20 : ℝ) * n := hnum_le
        _ = (3 / 16 : ℝ) * ((4 / 5 : ℝ) * n) := by ring
        _ ≤ (3 / 16 : ℝ) * ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by norm_num)
    have hdet_le : -(1 / 2 : ℝ) * Real.log ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) +
        Real.log (n : ℝ) / 2 ≤ 1 / 8 := by
      have hratio_ge : (4 / 5 : ℝ) ≤ ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        linarith
      have hlog_ge : -Real.log (5 / 4 : ℝ) ≤
          Real.log (((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) / (n : ℝ)) := by
        rw [← Real.log_inv (5 / 4 : ℝ)]
        norm_num
        exact Real.log_le_log (by norm_num) hratio_ge
      have hlog_ub : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      have hrew : -(1 / 2 : ℝ) * Real.log ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) +
          Real.log (n : ℝ) / 2 =
          -(1 / 2 : ℝ) * Real.log (((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) / (n : ℝ)) := by
        rw [Real.log_div hSu_pos.ne' hn_pos.ne']
        ring
      rw [hrew]
      linarith
    rw [log_semPosterior_div_eq D_plus (⊥ : CausalDAG 2) zero_lt_one (by norm_num) xs,
      hDp_edge, hbot_edge, Nat.cast_one, Nat.cast_zero]
    have hsum_split : ∑ j : Fin 2, ((1 / 2 : ℝ) *
          (semPosteriorTBlock D_plus 1 4 xs j - semPosteriorTBlock (⊥ : CausalDAG 2) 1 4 xs j) +
          (1 / 2 : ℝ) * (Real.log (semPosteriorSigmaBlock D_plus 1 4 xs j).det -
            Real.log (semPosteriorSigmaBlock (⊥ : CausalDAG 2) 1 4 xs j).det)) =
        (1 / 2 : ℝ) * semPosteriorTBlock D_plus 1 4 xs v -
          (1 / 2 : ℝ) * Real.log ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) := by
      rw [Fintype.sum_eq_add u v huv (fun x ⟨hx1, hx2⟩ ↦ by omega),
        hbot_T u, hbot_T v, hbot_det u, hbot_det v, Real.log_one,
        hDp_Tu, hDp_detu, Real.log_one, hDp_detv, Real.log_inv]
      ring
    rw [hsum_split]
    linarith
  rcases causalDAG_fin2_cases D_plus with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact hsingle_bound 0 1 (by decide) (fun _ _ ↦ dagTwoSingleArc_adj_iff _ _)
  · exact hsingle_bound 1 0 (by decide) (fun _ _ ↦ dagTwoRevArc_adj_iff _ _)

private lemma goodSemEvent_bot_one_sub_posterior_lt {n : ℕ} (hn : 500 ≤ n)
    {ω : ℕ → EuclideanSpace ℝ (Fin 2)} (hω : ω ∈ goodSemEvent n) :
    let xs : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ ω i
    1 - semPosterior (⊥ : CausalDAG 2) 1 4 xs < (3 / 4 : ℝ) / Real.sqrt (n : ℝ) := by
  intro xs
  obtain ⟨hS0_lo, _, hS1_lo, _, hC_abs⟩ := hω
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hS0_pos : 0 < ∑ i ∈ Finset.range n, (ω i 0) ^ 2 := by linarith
  have hC_sq : (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ i ∈ Finset.range n, (ω i 0) ^ 2 := by
    have hsq : (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 ≤
        ((1 / 2 : ℝ) * Real.sqrt (∑ i ∈ Finset.range n, (ω i 0) ^ 2)) ^ 2 :=
      sq_le_sq.mpr (hC_abs.trans (le_abs_self _))
    rw [mul_pow, Real.sq_sqrt hS0_pos.le] at hsq
    linarith
  have hsqrt_inv_le : ∀ (u : Fin 2),
      Real.sqrt (((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹) ≤
        (6 / 5 : ℝ) / Real.sqrt (n : ℝ) := by
    intro u
    have hSu_lo : (4 / 5 : ℝ) * n ≤ ∑ i : Fin n, xs i u ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ω i u ^ 2)]
      fin_cases u <;> assumption
    have hden_pos : 0 < (1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2 := by positivity
    have hle_ratio : ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹ ≤ (36 / 25 : ℝ) / (n : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hden_pos hn_pos]
      nlinarith
    calc Real.sqrt (((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹)
        ≤ Real.sqrt ((36 / 25 : ℝ) / (n : ℝ)) := Real.sqrt_le_sqrt hle_ratio
      _ = Real.sqrt ((6 / 5 : ℝ) ^ 2) / Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_div (by norm_num)]
          norm_num
      _ = (6 / 5 : ℝ) / Real.sqrt (n : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  have hexp_inv_le : ∀ {x : ℝ}, x < 1 → Real.exp x ≤ (1 - x)⁻¹ := fun {x} hx ↦ by
    have h2 : 1 - x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-x)]
    have h3 := inv_anti₀ (sub_pos.mpr hx) h2
    rwa [inv_inv] at h3
  obtain ⟨_, _, hD₁_Tv, _, _⟩ :=
    singleEdge_fin2_blocks dagTwoSingleArc 0 1 (by decide)
      (fun _ _ ↦ dagTwoSingleArc_adj_iff _ _) xs
  obtain ⟨_, _, hD₂_Tv, _, _⟩ :=
    singleEdge_fin2_blocks dagTwoRevArc 1 0 (by decide) (fun _ _ ↦ dagTwoRevArc_adj_iff _ _) xs
  have hT₁_le : (1 / 2 : ℝ) * semPosteriorTBlock dagTwoSingleArc 1 4 xs 1 ≤ 1 / 8 := by
    rw [hD₁_Tv]
    have hcross_eq : (∑ i : Fin n, xs i 1 * xs i 0) ^ 2 =
        (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 := by
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ω i 1 * ω i 0) n]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hS0_eq : ∑ i : Fin n, xs i 0 ^ 2 = ∑ i ∈ Finset.range n, (ω i 0) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i ↦ (ω i 0) ^ 2) n
    rw [hcross_eq, hS0_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2
        ≤ (1 / 8 : ℝ) * ∑ i ∈ Finset.range n, (ω i 0) ^ 2 := by linarith
      _ ≤ (1 / 8 : ℝ) * ((1 / 16 : ℝ) + ∑ i ∈ Finset.range n, (ω i 0) ^ 2) := by linarith
  have hT₂_le : (1 / 2 : ℝ) * semPosteriorTBlock dagTwoRevArc 1 4 xs 0 ≤ 3 / 16 := by
    rw [hD₂_Tv]
    have hcross_eq : (∑ i : Fin n, xs i 0 * xs i 1) ^ 2 =
        (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 := by
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun i ↦ ω i 0 * ω i 1) n
    have hS1_eq : ∑ i : Fin n, xs i 1 ^ 2 = ∑ i ∈ Finset.range n, (ω i 1) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i ↦ (ω i 1) ^ 2) n
    rw [hcross_eq, hS1_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hnum_le : (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2 ≤ (3 / 20 : ℝ) * n := by
      linarith
    have hden_ge : (4 / 5 : ℝ) * n ≤ (1 / 16 : ℝ) + ∑ i ∈ Finset.range n, (ω i 1) ^ 2 := by
      linarith
    calc (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, ω i 0 * ω i 1) ^ 2
        ≤ (3 / 20 : ℝ) * n := hnum_le
      _ = (3 / 16 : ℝ) * ((4 / 5 : ℝ) * n) := by ring
      _ ≤ (3 / 16 : ℝ) * ((1 / 16 : ℝ) + ∑ i ∈ Finset.range n, (ω i 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by norm_num)
  have hR₁_le : semPosterior dagTwoSingleArc 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs ≤
      (1 / 4 : ℝ) * (8 / 7 : ℝ) * ((6 / 5 : ℝ) / Real.sqrt (n : ℝ)) := by
    rw [singleEdge_posterior_ratio_eq dagTwoSingleArc 0 1 (by decide)
      (fun _ _ ↦ dagTwoSingleArc_adj_iff _ _) xs]
    have hexp1 : Real.exp ((1 / 2 : ℝ) * semPosteriorTBlock dagTwoSingleArc 1 4 xs 1) ≤ 8 / 7 := by
      have h1 : Real.exp ((1 / 2 : ℝ) * semPosteriorTBlock dagTwoSingleArc 1 4 xs 1) ≤
          (1 - (1 / 2 : ℝ) * semPosteriorTBlock dagTwoSingleArc 1 4 xs 1)⁻¹ :=
        hexp_inv_le (by linarith)
      have h2 : (1 - (1 / 2 : ℝ) * semPosteriorTBlock dagTwoSingleArc 1 4 xs 1)⁻¹ ≤
          (1 - (1 / 8 : ℝ))⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      norm_num at h2
      exact h1.trans h2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by norm_num)) (hsqrt_inv_le 0)
      (Real.sqrt_nonneg _) (by norm_num)
  have hR₂_le : semPosterior dagTwoRevArc 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs ≤
      (1 / 4 : ℝ) * (16 / 13 : ℝ) * ((6 / 5 : ℝ) / Real.sqrt (n : ℝ)) := by
    rw [singleEdge_posterior_ratio_eq dagTwoRevArc 1 0 (by decide)
      (fun _ _ ↦ dagTwoRevArc_adj_iff _ _) xs]
    have hexp2 : Real.exp ((1 / 2 : ℝ) * semPosteriorTBlock dagTwoRevArc 1 4 xs 0) ≤ 16 / 13 := by
      have h1 : Real.exp ((1 / 2 : ℝ) * semPosteriorTBlock dagTwoRevArc 1 4 xs 0) ≤
          (1 - (1 / 2 : ℝ) * semPosteriorTBlock dagTwoRevArc 1 4 xs 0)⁻¹ :=
        hexp_inv_le (by linarith)
      have h2 : (1 - (1 / 2 : ℝ) * semPosteriorTBlock dagTwoRevArc 1 4 xs 0)⁻¹ ≤
          (1 - (3 / 16 : ℝ))⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      norm_num at h2
      exact h1.trans h2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) (hsqrt_inv_le 1)
      (Real.sqrt_nonneg _) (by norm_num)
  have h_univ : (Finset.univ : Finset (CausalDAG 2)) =
      {⊥, dagTwoSingleArc, dagTwoRevArc} := by
    ext D; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact causalDAG_fin2_cases D
  have hne01 : (⊥ : CausalDAG 2) ≠ dagTwoSingleArc := by
    intro h
    have hadj : dagTwoSingleArc.1.Adj 0 1 := (dagTwoSingleArc_adj_iff 0 1).mpr ⟨rfl, rfl⟩
    rw [← h] at hadj
    exact hadj
  have hne02 : (⊥ : CausalDAG 2) ≠ dagTwoRevArc := by
    intro h
    have hadj : dagTwoRevArc.1.Adj 1 0 := (dagTwoRevArc_adj_iff 1 0).mpr ⟨rfl, rfl⟩
    rw [← h] at hadj
    exact hadj
  have hne12 : dagTwoSingleArc ≠ dagTwoRevArc := by
    intro h
    have hadj : dagTwoSingleArc.1.Adj 0 1 := (dagTwoSingleArc_adj_iff 0 1).mpr ⟨rfl, rfl⟩
    rw [h] at hadj
    exact (by decide : (0 : Fin 2) ≠ 1) ((dagTwoRevArc_adj_iff 0 1).mp hadj).1
  have hsum_post : semPosterior (⊥ : CausalDAG 2) 1 4 xs +
      semPosterior dagTwoSingleArc 1 4 xs + semPosterior dagTwoRevArc 1 4 xs = 1 := by
    have h := sum_semPosterior_eq_one (d := 2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 4) xs
    rw [h_univ, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at h
    linarith
  have hsub_eq : 1 - semPosterior (⊥ : CausalDAG 2) 1 4 xs =
      semPosterior dagTwoSingleArc 1 4 xs + semPosterior dagTwoRevArc 1 4 xs := by
    linarith
  have hp1 := semPosterior_pos (σ := (1 : ℝ)) (σw := (4 : ℝ)) dagTwoSingleArc
    zero_lt_one (by norm_num) xs
  have hp2 := semPosterior_pos (σ := (1 : ℝ)) (σw := (4 : ℝ)) dagTwoRevArc
    zero_lt_one (by norm_num) xs
  have hbot_pos := semPosterior_pos (σ := (1 : ℝ)) (σw := (4 : ℝ)) (⊥ : CausalDAG 2)
    zero_lt_one (by norm_num) xs
  have hbot_le1 : semPosterior (⊥ : CausalDAG 2) 1 4 xs ≤ 1 := by linarith
  have hle_ratios : semPosterior dagTwoSingleArc 1 4 xs + semPosterior dagTwoRevArc 1 4 xs ≤
      semPosterior dagTwoSingleArc 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs +
        semPosterior dagTwoRevArc 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs := by
    have h1 : semPosterior dagTwoSingleArc 1 4 xs ≤
        semPosterior dagTwoSingleArc 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs := by
      rw [le_div_iff₀ hbot_pos]
      exact mul_le_of_le_one_right hp1.le hbot_le1
    have h2 : semPosterior dagTwoRevArc 1 4 xs ≤
        semPosterior dagTwoRevArc 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs := by
      rw [le_div_iff₀ hbot_pos]
      exact mul_le_of_le_one_right hp2.le hbot_le1
    linarith
  have hsum_ub :
      (1 / 4 : ℝ) * (8 / 7 : ℝ) * ((6 / 5 : ℝ) / Real.sqrt (n : ℝ)) +
        (1 / 4 : ℝ) * (16 / 13 : ℝ) * ((6 / 5 : ℝ) / Real.sqrt (n : ℝ)) =
      (324 / 455 : ℝ) / Real.sqrt (n : ℝ) := by
    ring
  have hstrict : (324 / 455 : ℝ) / Real.sqrt (n : ℝ) < (3 / 4 : ℝ) / Real.sqrt (n : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hsqrt_pos
  linarith

private lemma bot_semProcess_standing_hyps :
    let D_star : CausalDAG 2 := ⊥
    let w_star : ∀ j, D_star.ParentIdx j → ℝ := fun _ _ ↦ 0
    let σ : ℝ := 1
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ semLaw (D_star.semMatrix w_star) σ
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    ¬ D_star.IsMaximal ∧ IsCausallyMinimal D_star w_star σ ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) ∧
      P = Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  intro D_star w_star σ Ω P X
  have hnmax : ¬ D_star.IsMaximal := bot_fin2_not_isMaximal
  have hmin : IsCausallyMinimal D_star w_star σ :=
    (isCausallyMinimal_iff_forall_ne_zero zero_lt_one).mpr fun _ p ↦ False.elim p.2
  have hprob_marg : IsProbabilityMeasure (semLaw (D_star.semMatrix w_star) σ) := by
    rw [semLaw_def]
    infer_instance
  have hprob : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  have hind : iIndepFun X P := by
    dsimp only [P, X]
    exact @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _
      (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _ (fun _ ↦ semLaw (D_star.semMatrix w_star) σ)
      (fun _ ↦ hprob_marg) (fun _ ↦ id) fun _ ↦ measurable_id
  have hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ semLaw (D_star.semMatrix w_star) σ)
      (hμ := fun _ ↦ hprob_marg) i).hasLaw
  have hmat0 : D_star.semMatrix w_star = 0 := by
    ext j i
    exact CausalDAG.semMatrix_apply_of_not_adj w_star (fun h ↦ h)
  have hP0 : P = Measure.infinitePi fun _ : ℕ ↦ semLaw (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    simp only [P, σ, hmat0]
  exact ⟨hnmax, hmin, hprob, hind, hX, hP0⟩

/-- **Refutation of zero shift in Lemma 5**: on `CausalDAG 2`
with `D_star = ⊥`, `w_star = 0`, `σ = 1`, `σw = 4`, and i.i.d. Gaussian SEM observations
`X_i ~ semLaw`, all standing and local hypotheses of Lemma 5 hold, yet for every single-edge
supergraph `D_plus` and every a.e. eventually nonnegative sequence `δ n ω`,
`log (π(D_plus | X^n) / π(D_star | X^n)) + (log n) / 2 - δ n ω` fails almost-sure convergence
to `0`. -/
theorem disproof_lemma5_unit_shift :
    let D_star : CausalDAG 2 := ⊥
    let w_star : ∀ j, D_star.ParentIdx j → ℝ := fun _ _ ↦ 0
    let σ : ℝ := 1
    let σw : ℝ := 4
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ semLaw (D_star.semMatrix w_star) σ
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    ¬ D_star.IsMaximal ∧ IsCausallyMinimal D_star w_star σ ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) ∧
      ∀ (D_plus : CausalDAG 2), D_star ≤ D_plus → D_star ≠ D_plus →
        D_plus.edgeCount = D_star.edgeCount + 1 → ∀ (δ : ℕ → Ω → ℝ),
        (∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 ≤ δ n ω) →
        ¬ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            Real.log (semPosterior D_plus σ σw (fun i : Fin n ↦ X i ω) /
              semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) +
            Real.log (n : ℝ) / 2 - δ n ω) atTop (𝓝 0)) := by
  intro D_star w_star σ σw Ω P X
  obtain ⟨hnmax, hmin, hprob, hind, hX, hP0⟩ := bot_semProcess_standing_hyps
  refine ⟨hnmax, hmin, hprob, hind, hX, ?_⟩
  intro D_plus _ hne _ δ hδ_nn hlim
  have hlt_neg1 : 5 / 16 - Real.log 4 < -1 := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hae_not_mem : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ goodSemEvent n := by
    filter_upwards [hδ_nn, hlim] with ω hω_nn hω_lim
    have hgt : ∀ᶠ n : ℕ in atTop,
        -1 < Real.log (semPosterior D_plus σ σw (fun i : Fin n ↦ X i ω) /
          semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) +
          Real.log (n : ℝ) / 2 - δ n ω :=
      hω_lim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [eventually_ge_atTop 500, hω_nn, hgt] with n hn500 hδn hval hn_mem
    have hle := goodSemEvent_singleEdge_log_odds_le hn500 hn_mem D_plus hne
    change Real.log (semPosterior D_plus 1 4 (fun i : Fin n ↦ ω i) /
        semPosterior (⊥ : CausalDAG 2) 1 4 (fun i : Fin n ↦ ω i)) +
      Real.log (n : ℝ) / 2 ≤ 5 / 16 - Real.log 4 at hle
    change -1 < Real.log (semPosterior D_plus 1 4 (fun i : Fin n ↦ ω i) /
        semPosterior (⊥ : CausalDAG 2) 1 4 (fun i : Fin n ↦ ω i)) +
      Real.log (n : ℝ) / 2 - δ n ω at hval
    linarith
  exact not_ae_eventually_not_mem_goodSemEvent hP0 hae_not_mem

/-- **Refutation of universal unit rate constant in Theorem 3**: on
`CausalDAG 2` with `D_star = ⊥`, `w_star = 0`, `σ = 1`, `σw = 4`, and i.i.d. Gaussian SEM
observations `X_i ~ semLaw`, all standing and local hypotheses of Theorem 3 hold, yet
`(3 / 4) / √n ≤ 1 - π(D_star | X^n)` fails almost surely eventually. -/
theorem disproof_thm3_unit_rate_constant :
    let D_star : CausalDAG 2 := ⊥
    let w_star : ∀ j, D_star.ParentIdx j → ℝ := fun _ _ ↦ 0
    let σ : ℝ := 1
    let σw : ℝ := 4
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ semLaw (D_star.semMatrix w_star) σ
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    2 ≤ 2 ∧ ¬ D_star.IsMaximal ∧ IsCausallyMinimal D_star w_star σ ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) ∧
      ¬ (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤
          1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) := by
  intro D_star w_star σ σw Ω P X
  obtain ⟨hnmax, hmin, hprob, hind, hX, hP0⟩ := bot_semProcess_standing_hyps
  refine ⟨le_rfl, hnmax, hmin, hprob, hind, hX, ?_⟩
  intro hrate
  have hae_not_mem : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ goodSemEvent n := by
    filter_upwards [hrate] with ω hω
    filter_upwards [eventually_ge_atTop 500, hω] with n hn500 hge hn_mem
    have hlt := goodSemEvent_bot_one_sub_posterior_lt hn500 hn_mem
    change 1 - semPosterior (⊥ : CausalDAG 2) 1 4 (fun i : Fin n ↦ ω i) <
      (3 / 4 : ℝ) / Real.sqrt (n : ℝ) at hlt
    change (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤
      1 - semPosterior (⊥ : CausalDAG 2) 1 4 (fun i : Fin n ↦ ω i) at hge
    linarith
  exact not_ae_eventually_not_mem_goodSemEvent hP0 hae_not_mem

end RateCounterexamples

end

end Papers.arxiv_2507_16529
