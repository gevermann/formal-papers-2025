module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.Defs
public import Papers.arxiv_2511_04905.FactorizedMSE
public import Papers.arxiv_2511_04905.MinimaxCore
public import Papers.arxiv_2511_04905.OperatorFactorization
public import Papers.arxiv_2511_04905.SpectralTheory

/-!
# Factorized Minimax Lemmas and Linearized MSE Functionals

Formalizes the factorized minimax optimization lemmas and linearized MSE representations of
Section 4 of Luz and Moklyachuk (`arXiv:2511.04905`, lines 2053--2305):
- Section 1: Lemmas 4.2--4.4 (`lemma_simple_minimax1`, `lemma_simple_minimax2`,
  `factorizedMSEFPart`, `factorizedMSE_eq_noise_add_fPart`, `lemma_simple_minimax3`), using the
  repaired exact `factorizedMSE` from `FactorizedMSE.lean`.
- Section 2: Linearized MSE functionals $\Delta(h_{\overline{\mu}}(f^0, g^0); f, g)$ in
  non-factorized form (L2145--2186), factorized form (L2188--2206), and seasonally cointegrated
  form (L2224--2290, with exact $1/\alpha^2$ scaling, recovering the printed display at
  $\alpha = 1$), together with their trace-integral identities.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Factorized Minimax Optimization Lemmas 4.2--4.4 -/

section FactorizedMinimaxLemmas
variable {r T q q' : ℕ}

private lemma summable_vec_entry_of_admissible' {v : ℕ → Fin T → ℂ}
    (hv : IsAdmissibleForecastCoeff v) (p : Fin T) : Summable fun k ↦ ‖v k p‖ :=
  (isAdmissibleForecastCoeff_iff.mp hv).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ norm_le_pi_norm (v k) p

private lemma gmFilteredCoeff_eq_sum_L (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) (p : Fin T) :
    gmFilteredCoeff d s μ a m p = ∑ k ∈ Finset.range (gmLagDegree d s μ + 1),
      if k ≤ m then (gmCoeff d s μ k : ℂ) * a (m - k) p else 0 := by
  rw [gmFilteredCoeff_eq_sum_range,
    ← Finset.sum_range_reflect (fun k ↦ (gmCoeff d s μ (m - k) : ℂ) * a k p) (m + 1),
    ← Finset.sum_filter]
  have h1 : (∑ k ∈ Finset.range (m + 1),
      (gmCoeff d s μ (m - (m + 1 - 1 - k)) : ℂ) * a (m + 1 - 1 - k) p) =
      ∑ k ∈ Finset.range (m + 1), (gmCoeff d s μ k : ℂ) * a (m - k) p :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self (by omega)]
  rw [h1]
  have hsub : (Finset.range (gmLagDegree d s μ + 1)).filter (· ≤ m) ⊆ Finset.range (m + 1) := by
    intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
  exact (Finset.sum_subset hsub fun k hk hn ↦ by
    rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp).symm

private lemma summable_gmFilteredCoeff_local (d s μ : Fin r → ℕ) {a : ℕ → Fin T → ℂ}
    (ha1 : ∀ p, Summable fun k ↦ ‖a k p‖) (p : Fin T) :
    Summable fun m ↦ ‖gmFilteredCoeff d s μ a m p‖ := by
  refine (summable_sum (s := Finset.range (gmLagDegree d s μ + 1))
    (f := fun k m ↦ if k ≤ m then ‖(gmCoeff d s μ k : ℂ)‖ * ‖a (m - k) p‖ else 0) fun k _ ↦
      (summable_nat_add_iff k).mp <| ((ha1 p).mul_left ‖(gmCoeff d s μ k : ℂ)‖).congr fun n ↦ by
        simp).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [gmFilteredCoeff_eq_sum_L]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)

private lemma antiCausalVecSeries_gmFilteredCoeff_eq (d s μ : Fin r → ℕ) {a : ℕ → Fin T → ℂ}
    (ha : IsAdmissibleForecastCoeff a) (lam : ℝ) :
    antiCausalVecSeries (gmFilteredCoeff d s μ a) lam =
      star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) • antiCausalVecSeries a lam := by
  let L := gmLagDegree d s μ
  have ha1 := summable_vec_entry_of_admissible' ha
  have haμ_s := summable_gmFilteredCoeff_local d s μ ha1
  have hnorm_e : ∀ k : ℕ, ‖Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := fun k ↦ by
    rw [Complex.norm_exp, show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero]
  have hstar_χ : star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) =
      ∑ j ∈ Finset.range (L + 1),
        (gmCoeff d s μ j : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (j : ℂ)) := by
    rw [gmFreqChar_eq_sum, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', RCLike.star_def, map_intCast, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast, neg_neg]
  ext p
  have hentry : ∀ {v : ℕ → Fin T → ℂ}, (∀ q, Summable fun k ↦ ‖v k q‖) →
      antiCausalVecSeries v lam p =
        ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k p := fun hv ↦ by
    rw [antiCausalVecSeries_def]
    exact vec_tsum_entry (fun q ↦ Summable.of_norm <| (hv q).congr fun k ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_e k, one_mul]) p
  rw [Pi.smul_apply, smul_eq_mul, hentry haμ_s, hentry ha1, hstar_χ, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range (L + 1),
      (gmCoeff d s μ j : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (j : ℂ)) *
        (∑' l : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (l : ℂ)) * a l p) =
      ∑' m : ℕ, if j ≤ m then Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ)) *
        ((gmCoeff d s μ j : ℂ) * a (m - j) p) else 0 := fun j _ ↦ by
    rw [← tsum_mul_left]
    have hsh := tsum_ite_le j (fun l ↦ Complex.exp (Complex.I * (lam : ℂ) * ((l + j : ℕ) : ℂ)) *
      ((gmCoeff d s μ j : ℂ) * a l p))
    have hcongr : (∑' m : ℕ, if j ≤ m then Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ)) *
        ((gmCoeff d s μ j : ℂ) * a (m - j) p) else 0) =
        ∑' m : ℕ, if j ≤ m then Complex.exp (Complex.I * (lam : ℂ) * ((m - j + j : ℕ) : ℂ)) *
          ((gmCoeff d s μ j : ℂ) * a (m - j) p) else 0 :=
      tsum_congr fun m ↦ by by_cases hjm : j ≤ m <;> simp [hjm, Nat.sub_add_cancel]
    rw [hcongr, hsh]
    refine tsum_congr fun l ↦ ?_
    rw [show Complex.exp (Complex.I * (lam : ℂ) * ((l + j : ℕ) : ℂ)) =
      Complex.exp (Complex.I * (lam : ℂ) * (j : ℂ)) *
        Complex.exp (Complex.I * (lam : ℂ) * (l : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum (fun j _ ↦ Summable.of_norm <|
    (summable_nat_add_iff j).mp <| ((ha1 p).mul_left ‖(gmCoeff d s μ j : ℂ)‖).congr fun l ↦ by
      have he := hnorm_e (l + j)
      simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, norm_mul, he, one_mul])]
  refine tsum_congr fun m ↦ ?_
  rw [gmFilteredCoeff_eq_sum_L, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma continuous_antiCausalVecSeries' {m : ℕ} {v : ℕ → Fin m → ℂ}
    (hv : ∀ p, Summable fun k ↦ ‖v k p‖) : Continuous (antiCausalVecSeries v) :=
  continuous_pi fun p ↦ by
    have heq : (fun lam : ℝ ↦ antiCausalVecSeries v lam p) =
        fun lam : ℝ ↦ ∑' k : ℕ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k p :=
      funext fun lam ↦ by
        rw [antiCausalVecSeries_def]
        exact vec_tsum_entry (fun q ↦ Summable.of_norm <| (hv q).congr fun k ↦ by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp,
            show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]) p
    rw [heq]; exact continuous_tsum (fun _ ↦ by fun_prop) (hv p) fun k lam ↦ by
      rw [norm_mul, Complex.norm_exp,
        show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

private lemma continuous_strictCausalVecSeries' {m : ℕ} {v : ℕ → Fin m → ℂ}
    (hv : ∀ p, Summable fun k ↦ ‖v k p‖) : Continuous (strictCausalVecSeries v) :=
  continuous_pi fun p ↦ by
    have heq : (fun lam : ℝ ↦ strictCausalVecSeries v lam p) = fun lam : ℝ ↦
        ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) * v (k + 1) p :=
      funext fun lam ↦ by
        rw [strictCausalVecSeries_def]
        exact vec_tsum_entry (fun q ↦ Summable.of_norm <|
          ((summable_nat_add_iff 1).mpr (hv q)).congr fun k ↦ by
            rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp,
              show (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)).re = 0 by simp,
              Real.exp_zero, one_mul]) p
    rw [heq]; exact continuous_tsum (fun _ ↦ by fun_prop) ((summable_nat_add_iff 1).mpr (hv p))
      fun k lam ↦ by
        rw [norm_mul, Complex.norm_exp,
          show (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul]

private lemma continuous_causalMatrixSeries' {m n : ℕ} {c : ℕ → Matrix (Fin m) (Fin n) ℂ}
    (hc : IsSummableMatrixSeq c) : Continuous (causalMatrixSeries c) :=
  continuous_matrix fun i j ↦ by
    rw [show (fun lam : ℝ ↦ causalMatrixSeries c lam i j) = fun lam : ℝ ↦
        ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) * c k i j from
      funext fun lam ↦ causalMatrixSeries_entry hc lam i j]
    exact continuous_tsum (fun _ ↦ by fun_prop) (hc.summable_entry_norm i j) fun k lam ↦ by
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

private lemma summable_rMuCoeff_local {d s μ : Fin r → ℕ}
    {θ : ℕ → Matrix (Fin T) (Fin q) ℂ} {a : ℕ → Fin T → ℂ}
    (hθ1 : IsSummableMatrixSeq θ) (hb1 : ∀ p, Summable fun k ↦ ‖gmCoeffTransform d s μ a k p‖)
    (p : Fin q) : Summable fun k ↦ ‖rMuCoeff θ d s μ a k p‖ := by
  have h1 := twoSidedMat_mulVec (A := fun l ↦ (causalNegCoeff θ l)ᵀ)
    (v := fun k ↦ if 0 ≤ k then gmCoeffTransform d s μ a k.toNat else 0)
    (fun a' u ↦ summable_causalNegCoeff hθ1 u a')
    (fun u ↦ (summable_int_ite_nonneg (hb1 u)).congr fun k ↦ by by_cases hk : 0 ≤ k <;> simp [hk])
  refine ((h1.1 p).comp_injective Int.ofNat_injective).congr fun m ↦ by
    dsimp only [Function.comp_apply]; congr 1
    rw [twoSidedVecConv_apply, rMuCoeff_def,
      vec_tsum_mulVec_entry (F := fun k ↦ (θ k)ᵀ) (v := fun k ↦ gmCoeffTransform d s μ a (k + m))
        (fun a' u ↦ summable_norm_mul_right (hθ1.summable_entry_norm u a') fun k ↦
          Summable.le_tsum (hb1 u) (k + m) fun _ _ ↦ norm_nonneg _) p]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [Matrix.transpose_apply]; rw [causalNegCoeff_tsum_mul]
    exact tsum_congr fun k ↦ by
      simp [sub_neg_eq_add, show (0 : ℤ) ≤ (m : ℤ) + (k : ℤ) by omega,
        show ((m : ℤ) + (k : ℤ)).toNat = k + m by omega]

private lemma summable_cMuGCoeff_local {d s μ : Fin r → ℕ}
    {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {φ : ℕ → Matrix (Fin T) (Fin q') ℂ}
    {a : ℕ → Fin T → ℂ} (hψ : IsSummableMatrixSeq ψ) (hφ1 : IsSummableMatrixSeq φ)
    (haμ_s : ∀ p, Summable fun m ↦ ‖gmFilteredCoeff d s μ a m p‖) (p : Fin q) :
    Summable fun m ↦ ‖cMuGCoeff ψ φ d s μ a m p‖ := by
  let aμ := gmFilteredCoeff d s μ a
  have ⟨hg_sum, _⟩ := causalMatrixSeries_mul_conjTranspose_eq_noiseAutocov hφ1
  have hbd : ∀ (v u : Fin T),
      Summable fun m : ℕ ↦ ∑' k : ℕ, ‖ψ k p v‖ * ∑' l : ℕ,
        ‖noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ) v u‖ * ‖aμ l u‖ := fun v u ↦ by
    have htri : Summable fun t : ℕ × ℕ × ℕ ↦
        ‖ψ t.1 p v‖ * ‖noiseAutocovCoeff φ ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) v u‖ *
          ‖aμ t.2.2 u‖ := by
      have hG_nat : Summable fun n : ℕ ↦ ‖noiseAutocovCoeff φ (n : ℤ) v u‖ :=
        (hg_sum v u).comp_injective Int.ofNat_injective
      have hprod := ((hψ.summable_entry_norm p v).mul_of_nonneg hG_nat
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_of_nonneg (haμ_s u)
        (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ ↦ norm_nonneg _)
      have hinj : Function.Injective
          (fun t : ℕ × ℕ × ℕ ↦ ((t.1, t.1 + t.2.1 + t.2.2), t.2.2)) := fun x y hxy ↦ by
        simp only [Prod.mk.injEq] at hxy; ext <;> omega
      exact hprod.comp_injective hinj
    have hswap : Summable fun t : ℕ × ℕ × ℕ ↦
        ‖ψ t.2.1 p v‖ * (‖noiseAutocovCoeff φ ((t.2.1 + t.1 + t.2.2 : ℕ) : ℤ) v u‖ *
          ‖aμ t.2.2 u‖) := by
      have hinj : Function.Injective (fun t : ℕ × ℕ × ℕ ↦ (t.2.1, t.1, t.2.2)) :=
        fun x y hxy ↦ by simp only [Prod.mk.injEq] at hxy; ext <;> omega
      exact (htri.comp_injective hinj).congr fun t ↦ by dsimp only [Function.comp_apply]; ring
    have hnn : ∀ t : ℕ × ℕ × ℕ,
        0 ≤ ‖ψ t.2.1 p v‖ * (‖noiseAutocovCoeff φ ((t.2.1 + t.1 + t.2.2 : ℕ) : ℤ) v u‖ *
          ‖aμ t.2.2 u‖) := fun _ ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
            (norm_nonneg _))
    have hm_sum := ((summable_prod_of_nonneg hnn).mp hswap).2
    refine hm_sum.congr fun m ↦ ?_
    have hsub : Summable fun kl : ℕ × ℕ ↦
        ‖ψ kl.1 p v‖ * (‖noiseAutocovCoeff φ ((kl.1 + m + kl.2 : ℕ) : ℤ) v u‖ * ‖aμ kl.2 u‖) :=
      ((summable_prod_of_nonneg hnn).mp hswap).1 m
    exact (hsub.tsum_prod' hsub.prod_factor).trans
      (tsum_congr fun k ↦ by dsimp only; exact tsum_mul_left)
  refine (summable_sum (s := Finset.univ) fun v _ ↦
    summable_sum (s := Finset.univ) fun u _ ↦ hbd v u).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  let G : ℕ → ℕ → Matrix (Fin T) (Fin T) ℂ :=
    fun k l ↦ (noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ)).map star
  let C : Fin T → Fin T → ℝ := fun v u ↦ ∑' n : ℤ, ‖noiseAutocovCoeff φ n v u‖
  have hGbd : ∀ k l v u, ‖G k l v u‖ ≤ C v u := fun _ _ v u ↦ by
    simpa [G, C] using Summable.le_tsum (hg_sum v u) _ fun _ _ ↦ norm_nonneg _
  have hGx : ∀ k v u, Summable fun l ↦ ‖G k l v u‖ * ‖aμ l u‖ :=
    fun k v u ↦ summable_norm_mul_left (haμ_s u) fun l ↦ hGbd k l v u
  have hinner_le : ∀ k v u,
      (∑' l : ℕ, ‖noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ) v u‖ * ‖aμ l u‖) ≤
        C v u * ∑' l : ℕ, ‖aμ l u‖ := fun k v u ↦
    (Summable.tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_right (by simpa [G] using hGbd k l v u)
      (norm_nonneg _)) ((hGx k v u).congr fun _ ↦ by simp [G, aμ])
      ((haμ_s u).mul_left _)).trans (le_of_eq tsum_mul_left)
  have hk_sum_u : ∀ v u, Summable fun k : ℕ ↦
      ‖ψ k p v‖ * ∑' l : ℕ, ‖noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ) v u‖ * ‖aμ l u‖ :=
    fun v u ↦ ((hψ.summable_entry_norm p v).mul_right (C v u * ∑' l : ℕ, ‖aμ l u‖)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (fun k ↦ mul_le_mul_of_nonneg_left (hinner_le k v u) (norm_nonneg _))
  have houter : ∀ a' v, Summable fun k ↦ ‖(ψ k).map star a' v‖ * ‖(∑' l, G k l *ᵥ aμ l) v‖ :=
    fun a' v ↦ summable_norm_mul_right (by simpa using hψ.summable_entry_norm a' v) fun k ↦ by
      rw [vec_tsum_mulVec_entry (hGx k) v]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun u _ ↦
        (norm_tsum_le_tsum_norm ((hGx k v u).congr fun _ ↦ (norm_mul _ _).symm)).trans <|
          (le_of_eq (tsum_congr fun _ ↦ by simp [G])).trans (hinner_le k v u)
  rw [cMuGCoeff_def, vec_tsum_mulVec_entry houter p]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  have hstep : ‖∑' k : ℕ, (ψ k).map star p v * (∑' l : ℕ, G k l *ᵥ aμ l) v‖ ≤
      ∑' k : ℕ, ‖ψ k p v‖ * ∑ u : Fin T,
        ∑' l : ℕ, ‖noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ) v u‖ * ‖aμ l u‖ := by
    refine (norm_tsum_le_tsum_norm ((houter p v).congr fun _ ↦ (norm_mul _ _).symm)).trans ?_
    have hrhs : Summable fun k : ℕ ↦ ‖ψ k p v‖ * ∑ u : Fin T,
        ∑' l : ℕ, ‖noiseAutocovCoeff φ ((k + m + l : ℕ) : ℤ) v u‖ * ‖aμ l u‖ := by
      simp_rw [Finset.mul_sum]; exact summable_sum (s := Finset.univ) fun u _ ↦ hk_sum_u v u
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((houter p v).congr fun _ ↦ (norm_mul _ _).symm) hrhs
    rw [norm_mul, Matrix.map_apply, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [vec_tsum_mulVec_entry (hGx k) v]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦
      (norm_tsum_le_tsum_norm ((hGx k v u).congr fun _ ↦ (norm_mul _ _).symm)).trans
        (le_of_eq (tsum_congr fun l ↦ by simp [G])))
  refine hstep.trans (le_of_eq ?_)
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun u _ ↦ hk_sum_u v u

private lemma minimaxMSE_factorizedSpectralChar_eq {d s μ : Fin r → ℕ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ : ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a : ℕ → Fin T → ℂ}
    (hθ : IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g θ)
    (hψ : IsSummableMatrixSeq ψ) (hφ : IsCanonicalFactorNoise g φ)
    (htwo : IsTwoSidedInverseFactor ψ θ) (ha : IsAdmissibleForecastCoeff a)
    (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    minimaxMSE d s μ a (factorizedSpectralChar d s μ ψ θ φ a) f g =
      factorizedMSE d s μ ψ θ φ a := by
  have ⟨hθ1, hθ2⟩ := isCanonicalFactorCombined_iff.mp hθ
  have ⟨hφ1, hφ2⟩ := isCanonicalFactorNoise_iff.mp hφ
  have ⟨htwo1, _⟩ := isTwoSidedInverseFactor_iff.mp htwo
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  let h := factorizedSpectralChar d s μ ψ θ φ a
  let ht := factorizedResidualSpectralChar d s μ ψ θ φ a
  let aμ := gmFilteredCoeff d s μ a
  have hb1 := summable_vec_entry_of_admissible' hb
  have ha1 := summable_vec_entry_of_admissible' ha
  have haμ_s := summable_gmFilteredCoeff_local d s μ ha1
  have hrf_eq : ∀ lam, vecResidF d s μ a h lam = ht lam := fun lam ↦ by
    dsimp only [h, ht]
    rw [vecResidF_apply, factorizedSpectralChar_eq_sub_residual hθ1 htwo hb1 lam, sub_sub_cancel]
  have hpt : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((minimaxMSEIntegrand d s μ a h f g lam : ℝ) : ℂ) =
        antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam)) +
          ht lam ⬝ᵥ (combinedSpectralDensity d s f g lam *ᵥ star (ht lam)) -
          (gmBeta d s lam / gmFreqChar d s μz lam) *
            (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries aμ lam))) -
          (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
            (antiCausalVecSeries aμ lam ⬝ᵥ (g lam *ᵥ star (ht lam))) := by
    filter_upwards [hθ2, hφ2, hw] with lam hfac hfg ⟨hchi, hbeta⟩
    have hchiμ : gmFreqChar d s μz lam ≠ 0 := hchi
    have hgH : (g lam).IsHermitian := hfg ▸ Matrix.isHermitian_mul_conjTranspose_self _
    have hpH : (combinedSpectralDensity d s f g lam).IsHermitian := by
      have hw_pos : 0 < gmSpectralWeight d s μz lam := by
        rw [gmSpectralWeight_def]
        exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hchiμ))
          (sq_pos_of_pos (norm_pos_iff.mpr hbeta))
      have hp_eq : combinedSpectralDensity d s f g lam =
          (((gmSpectralWeight d s μz lam)⁻¹ : ℝ) : ℂ) •
            (causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ) := by
        rw [← hfac, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw_pos.ne',
          Complex.ofReal_one, one_smul]
      rw [hp_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        (Matrix.isHermitian_mul_conjTranspose_self _).eq]; simp
    have hfH : (f lam).IsHermitian := by
      rw [show f lam = combinedSpectralDensity d s f g lam -
        ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam by simp [combinedSpectralDensity_apply],
        Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hpH.eq, hgH.eq]
      simp
    have hre_eq : ∀ {M : Matrix (Fin T) (Fin T) ℂ}, M.IsHermitian → ∀ v : Fin T → ℂ,
        ((v ⬝ᵥ (M *ᵥ star v)).re : ℂ) = v ⬝ᵥ (M *ᵥ star v) := fun {M} hMH v ↦ by
      have hconj : star (v ⬝ᵥ (M *ᵥ star v)) = v ⬝ᵥ (M *ᵥ star v) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
          star_star]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [show star (M i j) = M j i by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hMH j) i]; ring
      exact Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)
    rw [minimaxMSEIntegrand_def, Complex.ofReal_add, hre_eq hfH, hre_eq hgH, hrf_eq lam,
      vecResidG_apply, hrf_eq lam]
    have hAμ : antiCausalVecSeries aμ lam =
        star (gmFreqChar d s μz lam) • antiCausalVecSeries a lam :=
      antiCausalVecSeries_gmFilteredCoeff_eq d s μ ha lam
    have hsqβ : gmBeta d s lam * star (gmBeta d s lam) = ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hchi' : starRingEnd ℂ (gmFreqChar d s μz lam) ≠ 0 := (map_ne_zero _).mpr hchiμ
    simp only [combinedSpectralDensity_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, smul_eq_mul, hAμ, star_star]
    rw [show gmBeta d s lam / gmFreqChar d s μz lam * (gmFreqChar d s μz lam *
        (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam)))) =
        gmBeta d s lam * (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam))) by
      field_simp [hchiμ],
      show starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam) *
        (star (gmFreqChar d s μz lam) * (antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (ht lam)))) =
        star (gmBeta d s lam) * (antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (ht lam))) by
      rw [RCLike.star_def]; field_simp [hchi'], ← hsqβ]
    ring
  have hcont_dot : ∀ {m : ℕ} {u v : ℝ → Fin m → ℂ}, Continuous u → Continuous v →
      IntervalIntegrable (fun lam ↦ u lam ⬝ᵥ star (v lam)) volume (-Real.pi) Real.pi :=
    fun hu hv ↦ (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp hu).mul
        (continuous_star.comp ((continuous_apply i).comp hv))).intervalIntegrable _ _
  have hae_ii : ∀ {u v : ℝ → ℂ}, IntervalIntegrable v volume (-Real.pi) Real.pi →
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), u lam = v lam) →
      IntervalIntegrable u volume (-Real.pi) Real.pi := fun hv hae ↦
    hv.congr_ae <| by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
      exact (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae).mono fun _ h ↦ h.symm
  have hI1_int : IntervalIntegrable (fun lam ↦
      antiCausalVecSeries a lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries a lam)))
      volume (-Real.pi) Real.pi := by
    have hΦA : Continuous (fun lam ↦ (causalMatrixSeries φ lam)ᵀ *ᵥ antiCausalVecSeries a lam) :=
      continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply i).comp ((continuous_apply j).comp
          (continuous_causalMatrixSeries' hφ1))).mul
            ((continuous_apply j).comp (continuous_antiCausalVecSeries' ha1))
    refine hae_ii (hcont_dot hΦA hΦA) (hφ2.mono fun lam hfg ↦ ?_)
    rw [hfg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    congr 1; ext i; simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  have hrμ_s : ∀ p, Summable fun k ↦ ‖rMuCoeff θ d s μ a k p‖ :=
    summable_rMuCoeff_local hθ1 hb1
  have hcG_s : ∀ p : Fin q, Summable fun m ↦ ‖cMuGCoeff ψ φ d s μ a m p‖ :=
    summable_cMuGCoeff_local hψ hφ1 haμ_s
  have hu_cont : Continuous (fun lam ↦
      antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
        strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam) :=
    (continuous_antiCausalVecSeries' hrμ_s).add (continuous_strictCausalVecSeries' hcG_s)
  have hI2_int : IntervalIntegrable (fun lam ↦
      ht lam ⬝ᵥ (combinedSpectralDensity d s f g lam *ᵥ star (ht lam)))
      volume (-Real.pi) Real.pi := by
    refine hae_ii (hcont_dot hu_cont hu_cont) ((hθ2.and hw).mono fun lam ⟨hfac, _⟩ ↦ ?_)
    dsimp only [ht]; rw [factorizedResidualSpectralChar_def, Pi.star_def]
    set sl := gmFreqChar d s μz lam / gmBeta d s lam
    set u := antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
      strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam
    rw [show (fun x ↦ star ((sl • ((causalMatrixSeries ψ lam)ᵀ *ᵥ u)) x)) =
        star sl • star ((causalMatrixSeries ψ lam)ᵀ *ᵥ u) by ext; simp,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (star sl) sl, show sl * star sl = (gmSpectralWeight d s μz lam : ℂ) by
        rw [gmSpectralWeight_def, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_div, div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow],
      ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hfac, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, isLeftInverseFactor_iff.mp htwo1 lam, Matrix.transpose_one,
      Matrix.one_mulVec]
    congr 1
    have hst : star ((causalMatrixSeries ψ lam)ᵀ *ᵥ u) =
        (causalMatrixSeries ψ lam)ᴴ *ᵥ star u := by
      ext i; simp [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul']
    rw [hst, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
      isLeftInverseFactor_iff.mp htwo1 lam, Matrix.conjTranspose_one, Matrix.one_mulVec]
  have hZ_cont : Continuous (fun lam ↦
      twoSidedMat (zSeq ψ φ) lam *ᵥ antiCausalVecSeries aμ lam) := by
    have ⟨hz_sum, _, _⟩ := psi_conj_mul_g_conj_eq_zSeq_series hψ hφ1
    have hZm : Continuous (twoSidedMat (zSeq ψ φ)) := continuous_matrix fun i j ↦ by
      simp_rw [twoSidedMat_apply]
      exact continuous_tsum (fun _ ↦ by fun_prop) (hz_sum i j) fun k (lam : ℝ) ↦ by
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul]
    exact continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hZm)).mul
        ((continuous_apply j).comp (continuous_antiCausalVecSeries' haμ_s))
  have hI3_ae : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmBeta d s lam / gmFreqChar d s μz lam) *
        (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries aμ lam))) =
      (antiCausalVecSeries (rMuCoeff θ d s μ a) lam +
        strictCausalVecSeries (cMuGCoeff ψ φ d s μ a) lam) ⬝ᵥ
          star (twoSidedMat (zSeq ψ φ) lam *ᵥ antiCausalVecSeries aμ lam) :=
    (hφ2.and hw).mono fun lam ⟨hfg, hchi, hbeta⟩ ↦ by
      have hchiμ : gmFreqChar d s μz lam ≠ 0 := hchi
      dsimp only [ht]; rw [factorizedResidualSpectralChar_def, ← smul_eq_mul, ← smul_dotProduct,
        smul_smul, show (gmBeta d s lam / gmFreqChar d s μz lam) *
          (gmFreqChar d s μz lam / gmBeta d s lam) = 1 by field_simp [hchiμ, hbeta], one_smul,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hfg,
        ← (psi_conj_mul_g_conj_eq_zSeq_series hψ hφ1).2.2 lam]
      congr 1; ext i
      simp [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply]
  have hI3_int := hae_ii (hcont_dot hu_cont hZ_cont) hI3_ae
  have hI4_int : IntervalIntegrable (fun lam ↦
      (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
        (antiCausalVecSeries aμ lam ⬝ᵥ (g lam *ᵥ star (ht lam)))) volume (-Real.pi) Real.pi := by
    refine hae_ii (hcont_dot hZ_cont hu_cont) ((hφ2.and hI3_ae).mono fun lam ⟨hfg, hstep⟩ ↦ ?_)
    have hgH : (g lam).IsHermitian := hfg ▸ Matrix.isHermitian_mul_conjTranspose_self _
    have hst : star ((gmBeta d s lam / gmFreqChar d s μz lam) *
        (ht lam ⬝ᵥ (g lam *ᵥ star (antiCausalVecSeries aμ lam)))) =
        (starRingEnd ℂ (gmBeta d s lam) / starRingEnd ℂ (gmFreqChar d s μz lam)) *
          (antiCausalVecSeries aμ lam ⬝ᵥ (g lam *ᵥ star (ht lam))) := by
      rw [RCLike.star_def, map_mul, map_div₀]; congr 1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, map_sum, map_mul,
        ← RCLike.star_def, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [show star (g lam i j) = g lam j i by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hgH j) i]; ring
    rw [← hst, hstep]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomplex : ((minimaxMSE d s μ a h f g : ℝ) : ℂ) = (factorizedMSE d s μ ψ θ φ a : ℂ) := by
    rw [← factorizedMSE_eq_integral hθ hψ hφ htwo1 ha hb hw,
      minimaxMSE_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal, intervalIntegral_congr_ae_Icc hpt,
      intervalIntegral.integral_sub ((hI1_int.add hI2_int).sub hI3_int) hI4_int,
      intervalIntegral.integral_sub (hI1_int.add hI2_int) hI3_int,
      intervalIntegral.integral_add hI1_int hI2_int, factorizedMSEIntegral_def]
    dsimp only [μz, ht, aμ]; push_cast; ring
  exact Complex.ofReal_injective hcomplex

/-- **Lemma 4.2 (`simple_minimax1_e_st.n_d`, L2053--2076)**: least favorable spectral densities
$(f^0, g^0)$ via the exact factorized MSE optimization problem. -/
theorem lemma_simple_minimax1 {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {ψ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) →
      ℕ → Matrix (Fin q) (Fin T) ℂ}
    {θ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) →
      ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → ℕ → Matrix (Fin T) (Fin q') ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hfac : ∀ f ∈ Df, ∀ g ∈ Dg,
      IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g (θ f g) ∧
      IsSummableMatrixSeq (ψ f g) ∧ IsCanonicalFactorNoise g (φ g) ∧
      IsTwoSidedInverseFactor (ψ f g) (θ f g))
    (hmax : ∀ f ∈ Df, ∀ g ∈ Dg,
      factorizedMSE d s μ (ψ f g) (θ f g) (φ g) a ≤
        factorizedMSE d s μ (ψ f₀ g₀) (θ f₀ g₀) (φ g₀) a) :
    IsLeastFavorable d s μ a Df Dg
      (fun f g ↦ factorizedSpectralChar d s μ (ψ f g) (θ f g) (φ g) a) f₀ g₀ := by
  rw [isLeastFavorable_iff]
  refine ⟨hf₀, hg₀, fun f hf g hg ↦ ?_⟩
  obtain ⟨hθ1, hψ1, hφ1, htwo1⟩ := hfac f hf g hg
  obtain ⟨hθ0, hψ0, hφ0, htwo0⟩ := hfac f₀ hf₀ g₀ hg₀
  rw [minimaxMSE_factorizedSpectralChar_eq hθ1 hψ1 hφ1 htwo1 ha hb hw,
    minimaxMSE_factorizedSpectralChar_eq hθ0 hψ0 hφ0 htwo0 ha hb hw]
  exact hmax f hf g hg

/-- **Lemma 4.3 (`simple_minimax2_e_st.n_d`, L2079--2101)**: least favorable noise spectral density
$g^0 \in \mathcal{D}_g$ when the signal spectral density $f$ is known. -/
theorem lemma_simple_minimax2 {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {f : ℝ → Matrix (Fin T) (Fin T) ℂ} {Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {ψ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → ℕ → Matrix (Fin q) (Fin T) ℂ}
    {θ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → ℕ → Matrix (Fin T) (Fin q') ℂ}
    {g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₀ : g₀ ∈ Dg)
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hfac : ∀ g ∈ Dg,
      IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g (θ g) ∧
      IsSummableMatrixSeq (ψ g) ∧ IsCanonicalFactorNoise g (φ g) ∧
      IsTwoSidedInverseFactor (ψ g) (θ g))
    (hmax : ∀ g ∈ Dg,
      factorizedMSE d s μ (ψ g) (θ g) (φ g) a ≤ factorizedMSE d s μ (ψ g₀) (θ g₀) (φ g₀) a) :
    IsLeastFavorable d s μ a {f} Dg
      (fun _ g ↦ factorizedSpectralChar d s μ (ψ g) (θ g) (φ g) a) f g₀ :=
  lemma_simple_minimax1 (ψ := fun _ g ↦ ψ g) (θ := fun _ g ↦ θ g) (φ := φ)
    (Set.mem_singleton f) hg₀ ha hb hw (fun _ hf' g hg ↦ by subst hf'; exact hfac g hg)
    (fun _ _ g hg ↦ hmax g hg)

/-- Signal-dependent part of `factorizedMSE` when $g$ (and $\varphi$) is known (L2111--2115). -/
noncomputable def factorizedMSEFPart (d s μ : Fin r → ℕ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) : ℝ :=
  seqL2NormSq (rMuCoeff θ d s μ a) - seqL2NormSqOne (cMuGCoeff ψ φ d s μ a) -
    2 * (seqInner (rMuCoeff θ d s μ a)
      (blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a))).re
/-- Definitional unfolding of `factorizedMSEFPart`. -/
lemma factorizedMSEFPart_def (d s μ : Fin r → ℕ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) :
    factorizedMSEFPart d s μ ψ θ φ a =
      seqL2NormSq (rMuCoeff θ d s μ a) - seqL2NormSqOne (cMuGCoeff ψ φ d s μ a) -
        2 * (seqInner (rMuCoeff θ d s μ a)
          (blockMulVec (blockZ ψ φ) (gmFilteredCoeff d s μ a))).re := by rfl

/-- Additive decomposition of `factorizedMSE` into noise-only terms and `factorizedMSEFPart`. -/
theorem factorizedMSE_eq_noise_add_fPart (d s μ : Fin r → ℕ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ) :
    factorizedMSE d s μ ψ θ φ a =
      (seqL2NormSq (blockMulVec (blockTranspose (lowerBlockToeplitz φ)) a) +
        seqL2NormSqOne (phiTildeCoeff φ a)) +
      factorizedMSEFPart d s μ ψ θ φ a := by
  rw [factorizedMSE_def, factorizedMSEFPart_def]; ring

/-- **Lemma 4.4 (`simple_minimax3_e_st.n_d`, L2103--2122)**: least favorable signal spectral density
$f^0 \in \mathcal{D}_f$ when the noise density $g$ (and $\varphi$) is known. -/
theorem lemma_simple_minimax3 {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)} {g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {ψ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → ℕ → Matrix (Fin q) (Fin T) ℂ}
    {θ : (ℝ → Matrix (Fin T) (Fin T) ℂ) → ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df)
    (ha : IsAdmissibleForecastCoeff a) (hb : IsAdmissibleForecastCoeff (gmCoeffTransform d s μ a))
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hφ : IsCanonicalFactorNoise g φ)
    (hfac : ∀ f ∈ Df,
      IsCanonicalFactorCombined d s (fun j ↦ (μ j : ℤ)) f g (θ f) ∧
      IsSummableMatrixSeq (ψ f) ∧ IsTwoSidedInverseFactor (ψ f) (θ f))
    (hmax : ∀ f ∈ Df,
      factorizedMSEFPart d s μ (ψ f) (θ f) φ a ≤ factorizedMSEFPart d s μ (ψ f₀) (θ f₀) φ a) :
    IsLeastFavorable d s μ a Df {g}
      (fun f _ ↦ factorizedSpectralChar d s μ (ψ f) (θ f) φ a) f₀ g :=
  lemma_simple_minimax1 (ψ := fun f _ ↦ ψ f) (θ := fun f _ ↦ θ f) (φ := fun _ ↦ φ)
    hf₀ (Set.mem_singleton g) ha hb hw
    (fun f hf _ hg' ↦ by
      subst hg'; obtain ⟨h1, h2, h3⟩ := hfac f hf; exact ⟨h1, h2, hφ, h3⟩)
    (fun f hf _ _ ↦ by
      rw [factorizedMSE_eq_noise_add_fPart, factorizedMSE_eq_noise_add_fPart]; linarith [hmax f hf])

end FactorizedMinimaxLemmas

/-! ### Section 2: Linearized MSE Functionals (Non-Factorized, Factorized, Cointegrated) -/

section LinearizedMSE
variable {r T q q' : ℕ}

private lemma quad_eq_trace_vecMulVec' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    v ⬝ᵥ (M *ᵥ star v) = (Matrix.vecMulVec (star v) v * M).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_transpose_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (v : Fin m → ℂ) :
    (Mᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ star (Mᵀ *ᵥ v)) = v ⬝ᵥ ((M * Q * Mᴴ) *ᵥ star v) := by
  have hst : star (Mᵀ *ᵥ v) = Mᴴ *ᵥ star v := by
    ext i; simp [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [hst, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma trace_sandwich_vecMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) (v : Fin m → ℂ) :
    ((B * Matrix.vecMulVec (star v) v * A) * Q).trace = v ⬝ᵥ ((A * Q * B) *ᵥ star v) := by
  rw [Matrix.mul_assoc B, Matrix.mul_assoc B, Matrix.trace_mul_comm B,
    Matrix.mul_assoc (Matrix.vecMulVec (star v) v),
    Matrix.mul_assoc (Matrix.vecMulVec (star v) v), ← quad_eq_trace_vecMulVec']

/-- Signal-channel coefficient vector $(g^0)^\top\vec{A}_{\overline{\mu}} + \vec{C}^0$ (L2149). -/
noncomputable def vecCf0 (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  (g₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam + C₀ lam
/-- Definitional unfolding of `vecCf0`. -/
lemma vecCf0_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    vecCf0 d s μ a g₀ C₀ lam =
      (g₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam + C₀ lam := by rfl
/-- When $g^0(\lambda)$ is symmetric, `vecCf0` reduces to $g^0\vec{A}_{\overline{\mu}} + C^0$. -/
theorem vecCf0_eq_of_isSymm (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    {g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} (C₀ : ℝ → Fin T → ℂ) {lam : ℝ} (hsym : (g₀ lam)ᵀ = g₀ lam) :
    vecCf0 d s μ a g₀ C₀ lam =
      g₀ lam *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam + C₀ lam := by
  rw [vecCf0_def, hsym]

/-- Noise-channel coefficient vector $\mathbf{C}_{\overline{\mu}}^{g0}$ (L2166--2169). -/
noncomputable def vecCg0 (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  let χ := gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam
  (χ / ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)) •
      ((f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - χ • C₀ lam
/-- Definitional unfolding of `vecCg0`. -/
lemma vecCg0_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    vecCg0 d s μ a f₀ C₀ lam =
      let χ := gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam
      (χ / ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)) •
          ((f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - χ • C₀ lam := by rfl
/-- When $f^0(\lambda)$ is symmetric, `vecCg0` reduces verbatim to L2365--2372. -/
theorem vecCg0_eq_of_isSymm (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    {f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} (C₀ : ℝ → Fin T → ℂ) {lam : ℝ} (hsym : (f₀ lam)ᵀ = f₀ lam) :
    vecCg0 d s μ a f₀ C₀ lam =
      let χ := gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam
      (χ / ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)) •
          (f₀ lam *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - χ • C₀ lam := by
  rw [vecCg0_def, hsym]

/-- Signal-channel rank-one Hermitian weight matrix for `linearizedMSE`. -/
noncomputable def weightMatF (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    Matrix (Fin T) (Fin T) ℂ :=
  let p₀ := combinedSpectralDensity d s f₀ g₀ lam; let c := vecCf0 d s μ a g₀ C₀ lam
  ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
    (p₀⁻¹ * Matrix.vecMulVec (star c) c * p₀⁻¹)
/-- Definitional unfolding of `weightMatF`. -/
lemma weightMatF_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    weightMatF d s μ a f₀ g₀ C₀ lam =
      let p₀ := combinedSpectralDensity d s f₀ g₀ lam; let c := vecCf0 d s μ a g₀ C₀ lam
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
        (p₀⁻¹ * Matrix.vecMulVec (star c) c * p₀⁻¹) := by rfl

/-- Noise-channel rank-one Hermitian weight matrix for `linearizedMSE`. -/
noncomputable def weightMatG (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    Matrix (Fin T) (Fin T) ℂ :=
  let p₀ := combinedSpectralDensity d s f₀ g₀ lam; let c := vecCg0 d s μ a f₀ C₀ lam
  (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) ^ 2 : ℝ) : ℂ) •
    (p₀⁻¹ * Matrix.vecMulVec (star c) c * p₀⁻¹)
/-- Definitional unfolding of `weightMatG`. -/
lemma weightMatG_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    weightMatG d s μ a f₀ g₀ C₀ lam =
      let p₀ := combinedSpectralDensity d s f₀ g₀ lam; let c := vecCg0 d s μ a f₀ C₀ lam
      (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) ^ 2 : ℝ) : ℂ) •
        (p₀⁻¹ * Matrix.vecMulVec (star c) c * p₀⁻¹) := by rfl

/-- Non-factorized linearized MSE functional $\Delta(h_{\overline{\mu}}(f^0, g^0); f, g)$
(Section 4, L2145--2182). -/
noncomputable def linearizedMSE (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) : ℝ :=
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) *
      (vecCf0 d s μ a g₀ C₀ lam ⬝ᵥ (((combinedSpectralDensity d s f₀ g₀ lam)⁻¹ * f lam *
        (combinedSpectralDensity d s f₀ g₀ lam)⁻¹) *ᵥ star (vecCf0 d s μ a g₀ C₀ lam))).re +
     (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) ^ 2 *
      (vecCg0 d s μ a f₀ C₀ lam ⬝ᵥ (((combinedSpectralDensity d s f₀ g₀ lam)⁻¹ * g lam *
        (combinedSpectralDensity d s f₀ g₀ lam)⁻¹) *ᵥ star (vecCg0 d s μ a f₀ C₀ lam))).re)
/-- Definitional unfolding of `linearizedMSE`. -/
lemma linearizedMSE_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    linearizedMSE d s μ a f₀ g₀ C₀ f g =
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) *
          (vecCf0 d s μ a g₀ C₀ lam ⬝ᵥ (((combinedSpectralDensity d s f₀ g₀ lam)⁻¹ * f lam *
            (combinedSpectralDensity d s f₀ g₀ lam)⁻¹) *ᵥ star (vecCf0 d s μ a g₀ C₀ lam))).re +
         (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) ^ 2 *
          (vecCg0 d s μ a f₀ C₀ lam ⬝ᵥ (((combinedSpectralDensity d s f₀ g₀ lam)⁻¹ * g lam *
            (combinedSpectralDensity d s f₀ g₀ lam)⁻¹) *ᵥ star (vecCg0 d s μ a f₀ C₀ lam))).re) :=
  by rfl

/-- Exact equivalence between `minimaxMSE` at `classicalSpectralChar` and `linearizedMSE`
(Section 4, L2145--2186). -/
theorem minimaxMSE_classical_eq_linearized (d s μ : Fin r → ℕ) {a : ℕ → Fin T → ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (ha : IsAdmissibleForecastCoeff a)
    (hf₀H : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f₀ lam).IsHermitian)
    (hg₀H : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g₀ lam).IsHermitian)
    (hp₀U : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
    let Q₀ := blockMatMul (blockConj (lowerBlockToeplitz θ₀))
      (blockTranspose (lowerBlockToeplitz θ₀))
    let C₀ := antiCausalVecSeries (fun k ↦ blockMulVec Q₀ (gmCoeffTransform d s μ a) k -
      blockMulVec (blockMatMul Q₀ (fourierT d s μz f₀ g₀)) (gmFilteredCoeff d s μ a) k)
    minimaxMSE d s μ a (classicalSpectralChar d s μ f₀ g₀ θ₀ a) f g =
      linearizedMSE d s μ a f₀ g₀ C₀ f g := by
  intro μz Q₀ C₀
  rw [minimaxMSE_def, linearizedMSE_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr_ae ?_)
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
  refine (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
    (hf₀H.and (hg₀H.and (hp₀U.and hw))))).mono fun lam hlam hmem ↦ ?_
  obtain ⟨hfH, hgH, hpU, hchi, hbeta⟩ := hlam hmem
  set p₀ := combinedSpectralDensity d s f₀ g₀ lam
  set χ := gmFreqChar d s μz lam; set β := gmBeta d s lam
  have hpinvH : p₀⁻¹ᴴ = p₀⁻¹ := by
    have hpH : p₀.IsHermitian := by
      dsimp only [p₀]
      rw [combinedSpectralDensity_apply, Matrix.IsHermitian, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, hfH.eq, hgH.eq]; simp
    exact hpH.inv.eq
  have hrf : vecResidF d s μ a (classicalSpectralChar d s μ f₀ g₀ θ₀ a) lam =
      (starRingEnd ℂ β / starRingEnd ℂ χ) • (p₀⁻¹ᵀ *ᵥ vecCf0 d s μ a g₀ C₀ lam) := by
    rw [vecResidF_apply, classicalSpectralChar_def, vecCf0_def]; exact sub_sub_cancel _ _
  have hrg : vecResidG d s μ a (classicalSpectralChar d s μ f₀ g₀ θ₀ a) lam =
      (-((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ)) • (p₀⁻¹ᵀ *ᵥ vecCg0 d s μ a f₀ C₀ lam) := by
    have hA_eq : antiCausalVecSeries a lam = (star χ)⁻¹ •
        antiCausalVecSeries (gmFilteredCoeff d s μ a) lam := by
      rw [antiCausalVecSeries_gmFilteredCoeff_eq d s μ ha lam, smul_smul,
        inv_mul_cancel₀ (star_ne_zero.mpr hchi), one_smul]
    have hβ_sq : β * starRingEnd ℂ β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hχ_sq : χ * starRingEnd ℂ χ = ((‖χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hβ2_ne : ((‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hbeta))
    have hstχ_ne : starRingEnd ℂ χ ≠ 0 := (map_ne_zero _).mpr hchi
    have hsub_mat : ((‖β‖ ^ 2 : ℝ) : ℂ) • (p₀⁻¹ᵀ * (g₀ lam)ᵀ) - 1 = -(p₀⁻¹ᵀ * (f₀ lam)ᵀ) := by
      have h1 : p₀⁻¹ᵀ * (f₀ lam)ᵀ + ((‖β‖ ^ 2 : ℝ) : ℂ) • (p₀⁻¹ᵀ * (g₀ lam)ᵀ) = 1 := by
        rw [← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.transpose_smul, ← Matrix.transpose_add,
          ← Matrix.transpose_mul, show f₀ lam + ((‖β‖ ^ 2 : ℝ) : ℂ) • g₀ lam = p₀ from
            (combinedSpectralDensity_apply d s f₀ g₀ lam).symm,
          Matrix.mul_nonsing_inv p₀ hpU, Matrix.transpose_one]
      have h2 : p₀⁻¹ᵀ * (f₀ lam)ᵀ + (((‖β‖ ^ 2 : ℝ) : ℂ) • (p₀⁻¹ᵀ * (g₀ lam)ᵀ) - 1) = 0 := by
        rw [← add_sub_assoc, h1, sub_self]
      exact eq_neg_of_add_eq_zero_right h2
    rw [vecResidG_apply, hrf, vecCf0_def, vecCg0_def, smul_smul, hA_eq]
    dsimp only [χ, β]
    rw [show β * (starRingEnd ℂ β / starRingEnd ℂ χ) = ((‖β‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ χ by
        rw [mul_div_assoc', hβ_sq],
      Matrix.mulVec_add, smul_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      smul_sub, smul_smul, smul_smul, RCLike.star_def, ← sub_add_eq_add_sub,
      show (((‖β‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ χ) • (p₀⁻¹ᵀ *ᵥ ((g₀ lam)ᵀ *ᵥ
          antiCausalVecSeries (gmFilteredCoeff d s μ a) lam)) -
        (starRingEnd ℂ χ)⁻¹ • antiCausalVecSeries (gmFilteredCoeff d s μ a) lam =
        (starRingEnd ℂ χ)⁻¹ • ((((‖β‖ ^ 2 : ℝ) : ℂ) • (p₀⁻¹ᵀ * (g₀ lam)ᵀ) - 1) *ᵥ
          antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          smul_sub, smul_smul, div_eq_inv_mul],
      hsub_mat, Matrix.neg_mulVec, Matrix.mulVec_mulVec, smul_neg,
      show -((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ) * (χ / ((‖β‖ ^ 2 : ℝ) : ℂ)) = -(starRingEnd ℂ χ)⁻¹ by
        rw [Complex.ofReal_div, ← hχ_sq]; field_simp [hchi, hstχ_ne, hβ2_ne],
      show -((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ) * χ = -(((‖β‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ χ) by
        rw [Complex.ofReal_div, ← hχ_sq]; field_simp [hchi, hstχ_ne],
      neg_smul, neg_smul, sub_neg_eq_add]
  rw [minimaxMSEIntegrand_def, hrf, hrg]
  congr 1
  · rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, quad_transpose_mulVec, hpinvH,
      show starRingEnd ℂ β / starRingEnd ℂ χ * star (starRingEnd ℂ β / starRingEnd ℂ χ) =
        ((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ) by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div,
          RCLike.norm_conj, RCLike.norm_conj, div_pow, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_pow], Complex.re_ofReal_mul]
  · rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, quad_transpose_mulVec, hpinvH,
      show -((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ) * star (-((‖β‖ ^ 2 / ‖χ‖ ^ 2 : ℝ) : ℂ)) =
        (((‖β‖ ^ 2 / ‖χ‖ ^ 2) ^ 2 : ℝ) : ℂ) by
        rw [star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul_neg, ← sq, Complex.ofReal_pow],
      Complex.re_ofReal_mul]

/-- Trace-integral identity for `linearizedMSE`. -/
theorem linearizedMSE_eq_trace_integral (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    linearizedMSE d s μ a f₀ g₀ C₀ f g = (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ((weightMatF d s μ a f₀ g₀ C₀ lam * f lam).trace.re +
        (weightMatG d s μ a f₀ g₀ C₀ lam * g lam).trace.re) := by
  rw [linearizedMSE_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun lam _ ↦ ?_)
  rw [weightMatF_def, weightMatG_def, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    trace_sandwich_vecMulVec, trace_sandwich_vecMulVec]

/-- Factorized signal-channel vector $\vec{r}_{f,0}$ (Section 4, L2188--2206). -/
noncomputable def vecRf0 (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin q → ℂ :=
  antiCausalVecSeries (rMuCoeff θ₀ d s μ a) lam +
    strictCausalVecSeries (cMuGCoeff ψ₀ φ₀ d s μ a) lam
/-- Definitional unfolding of `vecRf0`. -/
lemma vecRf0_def (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    vecRf0 d s μ ψ₀ θ₀ φ₀ a lam = antiCausalVecSeries (rMuCoeff θ₀ d s μ a) lam +
      strictCausalVecSeries (cMuGCoeff ψ₀ φ₀ d s μ a) lam := by rfl

/-- Factorized noise-channel vector $\vec{r}_{g,0}$ (Section 4, L2188--2206). -/
noncomputable def vecRg0 (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin q → ℂ :=
  gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam • vecRf0 d s μ ψ₀ θ₀ φ₀ a lam -
    (causalMatrixSeries θ₀ lam)ᵀ *ᵥ antiCausalVecSeries a lam
/-- Definitional unfolding of `vecRg0`. -/
lemma vecRg0_def (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    vecRg0 d s μ ψ₀ θ₀ φ₀ a lam =
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam • vecRf0 d s μ ψ₀ θ₀ φ₀ a lam -
        (causalMatrixSeries θ₀ lam)ᵀ *ᵥ antiCausalVecSeries a lam := by rfl

/-- Signal-channel rank-one Hermitian weight matrix for `linearizedMSEFact`. -/
noncomputable def weightMatFFact (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  let v := vecRf0 d s μ ψ₀ θ₀ φ₀ a lam
  (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
    ((causalMatrixSeries ψ₀ lam)ᴴ * Matrix.vecMulVec (star v) v * causalMatrixSeries ψ₀ lam)
/-- Definitional unfolding of `weightMatFFact`. -/
lemma weightMatFFact_def (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam =
      let v := vecRf0 d s μ ψ₀ θ₀ φ₀ a lam
      (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        ((causalMatrixSeries ψ₀ lam)ᴴ * Matrix.vecMulVec (star v) v *
          causalMatrixSeries ψ₀ lam) := by rfl

/-- Noise-channel rank-one Hermitian weight matrix for `linearizedMSEFact`. -/
noncomputable def weightMatGFact (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  let v := vecRg0 d s μ ψ₀ θ₀ φ₀ a lam
  (causalMatrixSeries ψ₀ lam)ᴴ * Matrix.vecMulVec (star v) v * causalMatrixSeries ψ₀ lam
/-- Definitional unfolding of `weightMatGFact`. -/
lemma weightMatGFact_def (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam =
      let v := vecRg0 d s μ ψ₀ θ₀ φ₀ a lam
      (causalMatrixSeries ψ₀ lam)ᴴ * Matrix.vecMulVec (star v) v *
        causalMatrixSeries ψ₀ lam := by rfl

/-- Factorized linearized MSE functional $\Delta(h_{\overline{\mu}}^{\mathrm{fact}}; f, g)$
(Section 4, L2188--2206). -/
noncomputable def linearizedMSEFact (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      (vecRf0 d s μ ψ₀ θ₀ φ₀ a lam ⬝ᵥ ((causalMatrixSeries ψ₀ lam * f lam *
        (causalMatrixSeries ψ₀ lam)ᴴ) *ᵥ star (vecRf0 d s μ ψ₀ θ₀ φ₀ a lam))).re +
     (vecRg0 d s μ ψ₀ θ₀ φ₀ a lam ⬝ᵥ ((causalMatrixSeries ψ₀ lam * g lam *
        (causalMatrixSeries ψ₀ lam)ᴴ) *ᵥ star (vecRg0 d s μ ψ₀ θ₀ φ₀ a lam))).re)
/-- Definitional unfolding of `linearizedMSEFact`. -/
lemma linearizedMSEFact_def (d s μ : Fin r → ℕ) (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (a : ℕ → Fin T → ℂ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    linearizedMSEFact d s μ ψ₀ θ₀ φ₀ a f g =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (vecRf0 d s μ ψ₀ θ₀ φ₀ a lam ⬝ᵥ ((causalMatrixSeries ψ₀ lam * f lam *
            (causalMatrixSeries ψ₀ lam)ᴴ) *ᵥ star (vecRf0 d s μ ψ₀ θ₀ φ₀ a lam))).re +
         (vecRg0 d s μ ψ₀ θ₀ φ₀ a lam ⬝ᵥ ((causalMatrixSeries ψ₀ lam * g lam *
            (causalMatrixSeries ψ₀ lam)ᴴ) *ᵥ star (vecRg0 d s μ ψ₀ θ₀ φ₀ a lam))).re) := by rfl

/-- Exact equivalence between `minimaxMSE` at `factorizedSpectralChar` and `linearizedMSEFact`. -/
theorem minimaxMSE_factorized_eq_linearizedFact (d s μ : Fin r → ℕ)
    (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ) {a : ℕ → Fin T → ℂ}
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (hθ : IsSummableMatrixSeq θ₀) (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖)
    (hβ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0) :
    minimaxMSE d s μ a (factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a) f g =
      linearizedMSEFact d s μ ψ₀ θ₀ φ₀ a f g := by
  have ⟨_, htwo2⟩ := isTwoSidedInverseFactor_iff.mp htwo
  rw [minimaxMSE_def, linearizedMSEFact_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr_ae ?_)
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
  refine (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    Set.Ioc_subset_Icc_self hβ)).mono fun lam hlam hmem ↦ ?_
  have hbeta := hlam hmem
  have hrf : vecResidF d s μ a (factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a) lam =
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) •
        ((causalMatrixSeries ψ₀ lam)ᵀ *ᵥ vecRf0 d s μ ψ₀ θ₀ φ₀ a lam) := by
    rw [vecResidF_apply, factorizedSpectralChar_eq_sub_residual hθ htwo hb lam, sub_sub_cancel,
      factorizedResidualSpectralChar_def, vecRf0_def]
  have hrg : vecResidG d s μ a (factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a) lam =
      (causalMatrixSeries ψ₀ lam)ᵀ *ᵥ vecRg0 d s μ ψ₀ θ₀ φ₀ a lam := by
    rw [vecResidG_apply, hrf, smul_smul, mul_div_cancel₀ _ hbeta, vecRg0_def, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, htwo2 lam,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [minimaxMSEIntegrand_def, hrf, hrg, star_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, quad_transpose_mulVec,
    quad_transpose_mulVec, show (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) *
      star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) =
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) by
      rw [gmSpectralWeight_def, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_div, div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow],
    Complex.re_ofReal_mul]

/-- Trace-integral identity for `linearizedMSEFact`. -/
theorem linearizedMSEFact_eq_trace_integral (d s μ : Fin r → ℕ)
    (ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ) (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ) (a : ℕ → Fin T → ℂ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    linearizedMSEFact d s μ ψ₀ θ₀ φ₀ a f g = (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ((weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re +
        (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) := by
  rw [linearizedMSEFact_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun lam _ ↦ ?_)
  rw [weightMatFFact_def, weightMatGFact_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, trace_sandwich_vecMulVec, trace_sandwich_vecMulVec]

/-- Cointegrated signal-channel vector $\mathbf{C}_{\overline{\mu}, \alpha}^{f0}$ (L2237--2241). -/
noncomputable def vecCf0Alpha (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      ((p₀ lam - ((α ^ 2 : ℝ) : ℂ) • f₀ lam)ᵀ *ᵥ
        antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) + Cα₀ lam
/-- Definitional unfolding of `vecCf0Alpha`. -/
lemma vecCf0Alpha_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam = ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      ((p₀ lam - ((α ^ 2 : ℝ) : ℂ) • f₀ lam)ᵀ *ᵥ
        antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) + Cα₀ lam := by rfl

/-- Cointegrated observation-channel vector $\mathbf{C}_{\overline{\mu}, \alpha}^{p0}$
with exact $\alpha^2$ scaling (recovering L2259--2262 verbatim at $\alpha = 1$). -/
noncomputable def vecCp0Alpha (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  ((α ^ 2 / ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) •
      ((f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - Cα₀ lam
/-- Definitional unfolding of `vecCp0Alpha`. -/
lemma vecCp0Alpha_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    vecCp0Alpha d s μ a α f₀ Cα₀ lam = ((α ^ 2 / ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) •
      ((f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - Cα₀ lam := by rfl

/-- Signal-density Hermitian weight matrix for `cointLinearizedMSE`. -/
noncomputable def weightMatFCoint (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    Matrix (Fin T) (Fin T) ℂ :=
  let cf := vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam; let cp := vecCp0Alpha d s μ a α f₀ Cα₀ lam
  ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
    ((p₀ lam)⁻¹ * (Matrix.vecMulVec (star cf) cf - Matrix.vecMulVec (star cp) cp) * (p₀ lam)⁻¹)
/-- Definitional unfolding of `weightMatFCoint`. -/
lemma weightMatFCoint_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    weightMatFCoint d s μ a α f₀ p₀ Cα₀ lam =
      let cf := vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam; let cp := vecCp0Alpha d s μ a α f₀ Cα₀ lam
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
        ((p₀ lam)⁻¹ * (Matrix.vecMulVec (star cf) cf - Matrix.vecMulVec (star cp) cp) *
          (p₀ lam)⁻¹) := by rfl

/-- Observation-density Hermitian weight matrix for `cointLinearizedMSE` ($1/\alpha^2$ scaled). -/
noncomputable def weightMatPCoint (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    Matrix (Fin T) (Fin T) ℂ :=
  let cp := vecCp0Alpha d s μ a α f₀ Cα₀ lam
  (((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) : ℝ) : ℂ) •
    ((p₀ lam)⁻¹ * Matrix.vecMulVec (star cp) cp * (p₀ lam)⁻¹)
/-- Definitional unfolding of `weightMatPCoint`. -/
lemma weightMatPCoint_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ) (lam : ℝ) :
    weightMatPCoint d s μ a α f₀ p₀ Cα₀ lam =
      let cp := vecCp0Alpha d s μ a α f₀ Cα₀ lam
      (((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2 /
        ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) : ℝ) : ℂ) •
          ((p₀ lam)⁻¹ * Matrix.vecMulVec (star cp) cp * (p₀ lam)⁻¹) := by rfl

/-- Cointegrated linearized MSE functional $\Delta(h^{\alpha}_{\overline{\mu}}(f^0, p^0); f, p)$
with exact $1/\alpha^2$ scaling (Section 4, L2232--2282). -/
noncomputable def cointLinearizedMSE (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) : ℝ :=
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) *
      (vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam ⬝ᵥ
        (((p₀ lam)⁻¹ * f lam * (p₀ lam)⁻¹) *ᵥ star (vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam))).re +
     ((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2)) *
      (vecCp0Alpha d s μ a α f₀ Cα₀ lam ⬝ᵥ
        (((p₀ lam)⁻¹ * (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p₀ lam)⁻¹) *ᵥ
          star (vecCp0Alpha d s μ a α f₀ Cα₀ lam))).re)
/-- Definitional unfolding of `cointLinearizedMSE`. -/
lemma cointLinearizedMSE_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ f p =
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) *
          (vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam ⬝ᵥ
            (((p₀ lam)⁻¹ * f lam * (p₀ lam)⁻¹) *ᵥ star (vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam))).re +
         ((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2)) *
          (vecCp0Alpha d s μ a α f₀ Cα₀ lam ⬝ᵥ
            (((p₀ lam)⁻¹ * (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p₀ lam)⁻¹) *ᵥ
              star (vecCp0Alpha d s μ a α f₀ Cα₀ lam))).re) := by rfl

/-- Exact reduction of `cointLinearizedMSE` from `linearizedMSE` via rescaled observation
$\alpha^{-1}\vec{\zeta} = \vec{\xi} + \alpha^{-1}\vec{\eta}$ for every $\alpha \neq 0$. -/
theorem linearizedMSE_coint_reduction (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) {α : ℝ} (hα : α ≠ 0)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0) :
    let g0' := fun lam ↦ ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      (p₀ lam - ((α ^ 2 : ℝ) : ℂ) • f₀ lam)
    let g' := fun lam ↦ ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam)
    linearizedMSE d s μ a f₀ g0' (fun lam ↦ ((α ^ 2 : ℝ) : ℂ)⁻¹ • Cα₀ lam) f g' =
      cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ f p := by
  intro g0' g'
  rw [linearizedMSE_def, cointLinearizedMSE_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr_ae ?_)
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
  refine (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    Set.Ioc_subset_Icc_self hw)).mono fun lam hlam hmem ↦ ?_
  obtain ⟨hchi, hbeta⟩ := hlam hmem
  have hα2 : (α ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hα
  have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hbeta)
  have hχ2 : ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hchi)
  have hα2C : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα2
  have hβ2C : ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ2
  have hp_eq : combinedSpectralDensity d s f₀ g0' lam = ((α ^ 2 : ℝ) : ℂ)⁻¹ • p₀ lam := by
    rw [combinedSpectralDensity_apply]; dsimp only [g0']
    rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv,
      show ‖gmBeta d s lam‖ ^ 2 * ((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2)⁻¹) = (α ^ 2)⁻¹ by
        field_simp [hα2, hβ2], Complex.ofReal_inv, smul_sub, smul_smul, inv_mul_cancel₀ hα2C,
      one_smul, add_sub_cancel]
  have hpinv : (combinedSpectralDensity d s f₀ g0' lam)⁻¹ = ((α ^ 2 : ℝ) : ℂ) • (p₀ lam)⁻¹ := by
    rw [hp_eq]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · exact Subsingleton.elim _ _
    · rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Fintype.card_fin,
        Matrix.adjugate_smul, Fintype.card_fin, smul_smul, smul_smul]
      congr 1
      have hpow : (((α ^ 2 : ℝ) : ℂ) ^ T) =
          ((α ^ 2 : ℝ) : ℂ) ^ (T - 1) * ((α ^ 2 : ℝ) : ℂ) := by
        rw [← pow_succ, Nat.sub_add_cancel hT]
      rw [Ring.inverse_eq_inv', mul_inv, inv_pow, inv_inv, hpow, inv_pow]
      have hc : (((α ^ 2 : ℝ) : ℂ) ^ (T - 1)) ≠ 0 := pow_ne_zero _ hα2C
      field_simp [hα2C, hc]
  have hcf : vecCf0 d s μ a g0' (fun l ↦ ((α ^ 2 : ℝ) : ℂ)⁻¹ • Cα₀ l) lam =
      ((α ^ 2 : ℝ) : ℂ)⁻¹ • vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam := by
    rw [vecCf0_def, vecCf0Alpha_def]; dsimp only [g0']
    rw [Matrix.transpose_smul, Matrix.smul_mulVec, smul_add, smul_smul, ← Complex.ofReal_inv,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv]
  have hcg : vecCg0 d s μ a f₀ (fun l ↦ ((α ^ 2 : ℝ) : ℂ)⁻¹ • Cα₀ l) lam =
      (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((α ^ 2 : ℝ) : ℂ)) •
        vecCp0Alpha d s μ a α f₀ Cα₀ lam := by
    rw [vecCg0_def, vecCp0Alpha_def]; dsimp only
    rw [smul_sub, smul_smul, smul_smul,
      show gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((α ^ 2 : ℝ) : ℂ) *
          ((α ^ 2 / ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) =
        gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.ofReal_div]; field_simp [hα2C, hβ2C],
      show gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam * ((α ^ 2 : ℝ) : ℂ)⁻¹ =
        gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((α ^ 2 : ℝ) : ℂ) by rw [div_eq_mul_inv]]
  congr 1
  · rw [hcf, hpinv, star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      ← mul_assoc, ← mul_assoc,
      show ((α ^ 2 : ℝ) : ℂ)⁻¹ * (((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ)) * ((α ^ 2 : ℝ) : ℂ)⁻¹ =
        1 by field_simp [hα2C], one_mul]
  · rw [hcg, hpinv]; dsimp only [g']
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc]
    have hχ_sq : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam *
        starRingEnd ℂ (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) =
        ((‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsc : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((α ^ 2 : ℝ) : ℂ) *
        (((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
        star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((α ^ 2 : ℝ) : ℂ)) =
        (((α ^ 2)⁻¹ * (‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 /
          ‖gmBeta d s lam‖ ^ 2) : ℝ) : ℂ) := by
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal,
        show gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / ((α ^ 2 : ℝ) : ℂ) *
          (((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
          (starRingEnd ℂ (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) / ((α ^ 2 : ℝ) : ℂ)) =
          (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam *
            starRingEnd ℂ (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) *
          ((((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ)) *
            (((α ^ 2 : ℝ) : ℂ) * ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ))⁻¹ /
            (((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ))) by rw [Complex.ofReal_mul]; ring, hχ_sq,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
      field_simp [hα2C, hβ2C]
    rw [hsc, Complex.re_ofReal_mul, ← mul_assoc]
    congr 1; field_simp [hα2, hβ2, hχ2]

/-- Trace-integral identity for `cointLinearizedMSE` for every $\alpha \neq 0$. -/
theorem cointLinearizedMSE_eq_trace_integral (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) {α : ℝ}
    (hα : α ≠ 0) (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (Cα₀ : ℝ → Fin T → ℂ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ f p = (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ((weightMatFCoint d s μ a α f₀ p₀ Cα₀ lam * f lam).trace.re +
        (weightMatPCoint d s μ a α f₀ p₀ Cα₀ lam * p lam).trace.re) := by
  have hα2 : (α ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hα
  rw [cointLinearizedMSE_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun lam _ ↦ ?_)
  rw [weightMatFCoint_def, weightMatPCoint_def]; dsimp only
  simp only [Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re, trace_sandwich_vecMulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  field_simp [hα2]; ring

/-- At $\alpha = 1$, `cointLinearizedMSE` recovers the printed cointegrated linearized MSE display
(Section 4, L2236--2277) verbatim. -/
theorem cointLinearizedMSE_one_eq_paper (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (C₀ : ℝ → Fin T → ℂ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
    cointLinearizedMSE d s μ a 1 f₀ p₀ C₀ f p = (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) *
        ((((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
            ((p₀ lam - f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) + C₀ lam) ⬝ᵥ
          (((p₀ lam)⁻¹ * f lam * (p₀ lam)⁻¹) *ᵥ star
            (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
              ((p₀ lam - f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) +
                C₀ lam))).re +
       (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μz lam‖ ^ 2) *
        ((((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
            ((f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - C₀ lam) ⬝ᵥ
          (((p₀ lam)⁻¹ * (p lam - f lam) * (p₀ lam)⁻¹) *ᵥ star
            (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ •
              ((f₀ lam)ᵀ *ᵥ antiCausalVecSeries (gmFilteredCoeff d s μ a) lam) - C₀ lam))).re) := by
  intro μz
  rw [cointLinearizedMSE_def]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun lam _ ↦ ?_)
  simp [vecCf0Alpha_def, vecCp0Alpha_def, μz]

end LinearizedMSE

end Papers.arxiv_2511_04905
