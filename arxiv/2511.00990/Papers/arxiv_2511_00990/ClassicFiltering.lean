module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00990.SpectralParseval
public import Papers.arxiv_2511_00990.WhiteNoiseFiltering
public import Papers.arxiv_2511_00990.L2Filtering

/-!
# Classic Optimal Linear Filtering of Periodically Correlated Processes

Completing-the-square decompositions of the mean-square filtering error, optimal linear filters
(`\label{thm1}` in both the `ℓ¹` Wiener-algebra and general `L₂⁻(f + g)` Hilbert-space regimes,
plus the stochastic `L₂(P)` isometry from `\label{eq10}`), non-vacuous positive-dispersion
white-noise specializations, and single-lag estimation formulas
for Section 3 of Iryna Dubovets'ka and Mykhailo Moklyachuk, *Filtering of periodically correlated
processes* (`arXiv:2511.00990`).

## Source correspondence

- Completing-the-square MSE decompositions (`Section 3`, lines 234–267):
  `mse_complete_square_noise`, `mse_complete_square_signal`.
- `\label{thm1}` (`\label{eq10}`–`\label{eq16}`): `theorem_3_1_noise`, `theorem_3_1_signal`,
  `theorem_3_1_l2_signal`, `theorem_3_1_l2_noise`, `theorem_3_1_stochastic_signal`,
  `theorem_3_1_stochastic_noise`, `optMSESignal_eq_optMSENoise`.
- `\label{corr1}`: `corollary_3_1_signal`, `corollary_3_1_noise`,
  `corollary_3_1_signal_finiteRank`, `corollary_3_1_noise_finiteRank`.
- `\label{corr2}`: `corollary_3_2`, `corollary_3_2_seq`, `corollary_3_2_signal`,
  `corollary_3_2_noise`.
-/

@[expose] public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Completing the Square and Theorem 3.1 -/

private lemma innovSpace_basis_expansion {M : ℕ} (v : InnovSpace M) :
    v = ∑ j : Fin M, v j • EuclideanSpace.single j 1 := by
  ext r
  simp [Pi.single_apply]

private lemma invFilter_causal_coeff {M : ℕ}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)} {d : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)} {DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hb : IsInverseCausalFilter b BLam DLam)
    (hd_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • d u) (DLam lam))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (q : ℕ) :
    (∑ u ∈ Finset.range (q + 1), (b u).comp (d (q - u))) =
      if q = 0 then ContinuousLinearMap.id ℂ (InnovSpace M) else 0 := by
  let conv : ℕ → (InnovSpace M →L[ℂ] InnovSpace M) :=
    fun k ↦ ∑ u ∈ Finset.range (k + 1), (b u).comp (d (k - u))
  have hconv_l1 : Summable (fun k : ℕ ↦ ‖conv k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hb_l1 hd_l1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦ ‖b u‖ * ‖d v‖)]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun u _ ↦ ContinuousLinearMap.opNorm_comp_le _ _)
  let idSeq : ℕ → (InnovSpace M →L[ℂ] InnovSpace M) :=
    fun k ↦ if k = 0 then ContinuousLinearMap.id ℂ (InnovSpace M) else 0
  have hid_l1 : Summable (fun k : ℕ ↦ ‖idSeq k‖) := by
    refine (hasSum_single 0 (fun k hk ↦ ?_)).summable
    dsimp only [idSeq]
    simp [hk]
  have heq_freq : ∀ lam : ℝ,
      (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) • conv k) =
        (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) • idSeq k) := by
    intro lam
    have hp :=
      hasSum_antidiagonal_clm (ContinuousLinearMap.compL ℂ (InnovSpace M) SeqL2 (InnovSpace M))
        (hb.hasSum_freq lam) (hd_sum lam)
        (by simpa only [norm_exp_neg_I_smul] using hb_l1)
        (by simpa only [norm_exp_neg_I_smul] using hd_l1)
    have hp' : HasSum (fun k : ℕ ↦ Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) • conv k)
        ((BLam lam).comp (DLam lam)) := by
      refine hp.congr_fun fun k ↦ ?_
      dsimp only [conv]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦
        ((ContinuousLinearMap.compL ℂ (InnovSpace M) SeqL2 (InnovSpace M))
          (Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b u))
          (Complex.exp (-Complex.I * (v : ℂ) * (lam : ℂ)) • d v)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, smul_smul]
      have huk : (u : ℂ) + ((k - u : ℕ) : ℂ) = (k : ℂ) := by
        exact_mod_cast Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hu))
      have hexp :
          Complex.exp (-Complex.I * ((k - u : ℕ) : ℂ) * (lam : ℂ)) *
            Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        linear_combination -Complex.I * (lam : ℂ) * huk
      rw [hexp]
    rw [hp'.tsum_eq, hb.left_inv_eq lam, tsum_eq_single 0]
    · simp [idSeq]
    · intro k hk
      simp [idSeq, hk]
  have hcoord : ∀ (i j : Fin M),
      (conv q (EuclideanSpace.single j 1)) i = (idSeq q (EuclideanSpace.single j 1)) i := by
    intro i j
    let evalCLM : (InnovSpace M →L[ℂ] InnovSpace M) →L[ℂ] ℂ :=
      (EuclideanSpace.proj i).comp
        (ContinuousLinearMap.apply ℂ (InnovSpace M) (EuclideanSpace.single j 1))
    have h1 : Summable (fun r : ℕ ↦ ‖evalCLM (conv r)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun r ↦ evalCLM.le_opNorm (conv r)) (hconv_l1.mul_left ‖evalCLM‖)
    have h2 : Summable (fun r : ℕ ↦ ‖evalCLM (idSeq r)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun r ↦ evalCLM.le_opNorm (idSeq r)) (hid_l1.mul_left ‖evalCLM‖)
    have hfreq_ij : ∀ lam : ℝ,
        (∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (conv r)) =
          ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (idSeq r) := by
      intro lam
      have hs1 := evalCLM.map_tsum (summable_exp_neg_I_smul hconv_l1 lam)
      have hs2 := evalCLM.map_tsum (summable_exp_neg_I_smul hid_l1 lam)
      rw [heq_freq lam] at hs1
      have hcongr1 :
          (∑' r : ℕ, evalCLM (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • conv r)) =
            ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (conv r) :=
        tsum_congr fun r ↦ by simp [smul_eq_mul]
      have hcongr2 :
          (∑' r : ℕ, evalCLM (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • idSeq r)) =
            ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (idSeq r) :=
        tsum_congr fun r ↦ by simp [smul_eq_mul]
      rw [← hcongr1, ← hcongr2, ← hs1, ← hs2]
    exact congrFun (scalar_causal_fourier_coeff_unique h1 h2 hfreq_ij) q
  ext x : 1
  rw [innovSpace_basis_expansion x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  exact PiLp.ext fun i ↦ hcoord i j

/-- Action of `causalConv d` on the optimal causal inverse-filter kernel
`j ↦ ∑_{l=0}^j b(j - l)ᵀ z_l` recovers `z` identically (`Section 3`, lines 254–267). -/
lemma causalConv_invOptFilter {M : ℕ}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)} {d : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)} {DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hb : IsInverseCausalFilter b BLam DLam)
    (hd_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • d u) (DLam lam))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (z : ℕ → InnovSpace M) (q : ℕ) :
    causalConv d
      (fun j ↦ ∑ l ∈ Finset.range (j + 1), invOpTranspose (b (j - l)) (z l)) q = z q := by
  rw [causalConv_apply]
  have hswap :
      (∑ j ∈ Finset.range (q + 1),
        opTranspose (d (q - j))
          (∑ l ∈ Finset.range (j + 1), invOpTranspose (b (j - l)) (z l))) =
        ∑ l ∈ Finset.range (q + 1),
          (∑ u ∈ Finset.range (q - l + 1),
            opTranspose (d ((q - l) - u)) (invOpTranspose (b u) (z l))) := by
    simp_rw [map_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
      (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, l⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨l, u⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨j, l⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hjl : l + (j - l) = j := by omega
      exact Sigma.ext hjl (heq_of_eq rfl)
    · rintro ⟨l, u⟩ _
      have hlu : l + u - l = u := by omega
      exact Sigma.ext rfl (heq_of_eq hlu)
    · rintro ⟨j, l⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hidx : q - j = q - l - (j - l) := by omega
      rw [hidx]
  rw [hswap]
  have hinner : ∀ l ∈ Finset.range (q + 1),
      (∑ u ∈ Finset.range (q - l + 1),
        opTranspose (d ((q - l) - u)) (invOpTranspose (b u) (z l))) =
        if l = q then z q else 0 := by
    intro l hl
    have hlq : l ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hcoeff := invFilter_causal_coeff hb hd_sum hb_l1 hd_l1 (q - l)
    have htr :
        (∑ u ∈ Finset.range (q - l + 1),
          opTranspose (d ((q - l) - u)) (invOpTranspose (b u) (z l))) =
          conjInnov (ContinuousLinearMap.adjoint
            (∑ u ∈ Finset.range (q - l + 1), (b u).comp (d ((q - l) - u))) (conjInnov (z l))) := by
      have hterm : ∀ u : ℕ,
          opTranspose (d ((q - l) - u)) (invOpTranspose (b u) (z l)) =
            conjInnov ((ContinuousLinearMap.adjoint ((b u).comp (d ((q - l) - u))))
              (conjInnov (z l))) := fun u ↦ by
        simp [opTranspose_apply, invOpTranspose_apply, ContinuousLinearMap.comp_apply,
          conjSeqL2_conjSeqL2, ContinuousLinearMap.adjoint_comp]
      have hconj_sum : ∀ (s : Finset ℕ) (f : ℕ → InnovSpace M),
          conjInnov (∑ i ∈ s, f i) = ∑ i ∈ s, conjInnov (f i) := by
        intro s f
        ext m
        simp [conjInnov_apply]
      simp_rw [hterm]
      rw [← hconj_sum (Finset.range (q - l + 1)), map_sum, sum_apply]
    rw [htr, hcoeff]
    by_cases h : l = q
    · subst h
      simp only [Nat.sub_self, ↓reduceIte]
      have hadj_id : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (InnovSpace M)) =
          ContinuousLinearMap.id ℂ (InnovSpace M) := by
        ext v : 1
        refine ext_inner_left ℂ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right]
        simp
      rw [hadj_id, ContinuousLinearMap.id_apply, conjInnov_conjInnov]
    · have hql0 : q - l ≠ 0 := by omega
      simp [hql0, h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

private lemma seqInner_causalConv_left {M : ℕ}
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (x : ℕ → SeqL2) (y : ℕ → InnovSpace M)
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hx_l1 : Summable (fun l : ℕ ↦ ‖x l‖))
    (hy_l1 : Summable (fun q : ℕ ↦ ‖y q‖)) :
    seqInner (causalConv phi x) y = seqInner x (adjCausalConv phi y) := by
  have hy_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ‖y q‖ ≤ C :=
    ⟨∑' q : ℕ, ‖y q‖, tsum_nonneg fun _ ↦ norm_nonneg _,
      fun q ↦ hy_l1.le_tsum q fun _ _ ↦ norm_nonneg _⟩
  rcases hy_bdd with ⟨Cy, hCy0, hCy⟩
  have hprod_summable :
      Summable (fun p : ℕ × ℕ ↦ inner ℂ (opConj (phi p.2) (y (p.2 + p.1))) (x p.1)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hx_l1.mul_of_nonneg (hphi_l1.mul_right Cy) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ mul_nonneg (norm_nonneg _) hCy0)))
    calc ‖inner ℂ (opConj (phi p.2) (y (p.2 + p.1))) (x p.1)‖
        ≤ ‖opConj (phi p.2) (y (p.2 + p.1))‖ * ‖x p.1‖ := norm_inner_le_norm _ _
      _ ≤ (‖phi p.2‖ * Cy) * ‖x p.1‖ :=
          mul_le_mul_of_nonneg_right ((norm_opConj_apply _ _).trans
            (mul_le_mul_of_nonneg_left (hCy _) (norm_nonneg _))) (norm_nonneg _)
      _ = ‖x p.1‖ * (‖phi p.2‖ * Cy) := by ring
  let e : (Σ q : ℕ, Finset.range (q + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.2 + p.1, ⟨p.1, Finset.mem_range.mpr (by omega)⟩⟩
      left_inv := by
        rintro ⟨q, ⟨l, hl⟩⟩
        have hlq : l ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        refine Sigma.ext ?_ ?_
        · dsimp
          omega
        · apply (Subtype.heq_iff_coe_eq (fun z ↦ by
            simp only [Finset.mem_range]
            omega)).mpr
          rfl
      right_inv := by
        rintro ⟨l, u⟩
        refine Prod.ext ?_ ?_
        · dsimp
        · dsimp
          omega }
  have hsig :
      Summable (fun s : Σ q : ℕ, Finset.range (q + 1) ↦
        inner ℂ (opConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1)) := by
    have hcomp :
        (fun s : Σ q : ℕ, Finset.range (q + 1) ↦
          inner ℂ (opConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1)) =
          (fun p : ℕ × ℕ ↦ inner ℂ (opConj (phi p.2) (y (p.2 + p.1))) (x p.1)) ∘ e := by
      ext s
      have hls : s.2.1 ≤ s.1 := Nat.le_of_lt_succ (Finset.mem_range.mp s.2.2)
      have hadd : (s.1 - s.2.1) + s.2.1 = s.1 := Nat.sub_add_cancel hls
      simp only [Function.comp_apply, Equiv.coe_fn_mk, e]
      rw [hadd]
    rw [hcomp]
    exact (e.summable_iff).mpr hprod_summable
  rw [seqInner_def, seqInner_def]
  have h1 :
      (∑' q : ℕ, inner ℂ (y q) (causalConv phi x q)) =
        ∑' p : ℕ × ℕ, inner ℂ (opConj (phi p.2) (y (p.2 + p.1))) (x p.1) := by
    have h1a :
        (∑' q : ℕ, inner ℂ (y q) (causalConv phi x q)) =
          ∑' s : Σ q : ℕ, Finset.range (q + 1),
            inner ℂ (opConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1) := by
      rw [hsig.tsum_sigma]
      refine tsum_congr fun q ↦ ?_
      refine Eq.trans ?_ (Finset.tsum_subtype' (Finset.range (q + 1))
        (fun l ↦ inner ℂ (opConj (phi (q - l)) (y q)) (x l))).symm
      rw [causalConv_apply, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← adjoint_opTranspose, ContinuousLinearMap.adjoint_inner_left]
    rw [h1a, ← e.tsum_eq]
    refine tsum_congr fun s ↦ ?_
    have hlq : s.2.1 ≤ s.1 := Nat.le_of_lt_succ (Finset.mem_range.mp s.2.2)
    have hsub : (s.1 - s.2.1) + s.2.1 = s.1 := Nat.sub_add_cancel hlq
    change inner ℂ (opConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1) =
      inner ℂ (opConj (phi (s.1 - s.2.1)) (y ((s.1 - s.2.1) + s.2.1))) (x s.2.1)
    rw [hsub]
  rw [h1, hprod_summable.tsum_prod]
  refine tsum_congr fun l ↦ ?_
  rw [adjCausalConv_apply]
  have hinner_sum : Summable (fun u : ℕ ↦ opConj (phi u) (y (u + l))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun u ↦ (norm_opConj_apply _ _).trans (mul_le_mul_of_nonneg_left (hCy _) (norm_nonneg _)))
      (hphi_l1.mul_right Cy))
  let innerConjCLM : SeqL2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ starRingEnd ℂ (inner ℂ v (x l))
        map_add' := fun u v ↦ by simp [inner_add_left]
        map_smul' := fun c u ↦ by simp [inner_smul_left] }
      ‖x l‖ fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
        rw [mul_comm]
        exact norm_inner_le_norm v (x l)
  have hcongr :
      (∑' u : ℕ, inner ℂ (opConj (phi u) (y (u + l))) (x l)) =
        starRingEnd ℂ (innerConjCLM (∑' u : ℕ, opConj (phi u) (y (u + l)))) := by
    rw [innerConjCLM.map_tsum hinner_sum, Complex.conj_tsum]
    exact tsum_congr fun _ ↦ by simp [innerConjCLM]
  rw [hcongr]
  simp [innerConjCLM]

/-- Range-factorization invariance `D(λ) b(λ) Φ(λ) = Φ(λ)` whenever `b(λ) d(λ) = I_M` and
`Φ(λ) = D(λ) C(λ)` (`Section 3`). -/
lemma comp_inv_comp_eq_of_factor_through {M : ℕ}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hBD : ∀ lam : ℝ, (BLam lam).comp (DLam lam) = ContinuousLinearMap.id ℂ (InnovSpace M))
    (hfac : ∃ C : ℝ → (InnovSpace M →L[ℂ] InnovSpace M),
      ∀ lam : ℝ, PhiLam lam = (DLam lam).comp (C lam)) :
    ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam := by
  rcases hfac with ⟨C, hC⟩
  intro lam
  ext x : 1
  simp only [hC lam, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (BLam lam),
    hBD lam, ContinuousLinearMap.id_apply]

private lemma adjCausalConv_invFilterAdjConv_of_dom {M : ℕ}
    {d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hd_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • d u) (DLam lam))
    (hb_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b u) (BLam lam))
    (hphi_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi u) (PhiLam lam))
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (w : ℕ → InnovSpace M) (hw_l1 : Summable (fun q : ℕ ↦ ‖w q‖)) (k : ℕ) :
    adjCausalConv d (invFilterAdjConv b (adjCausalConv phi w)) k = adjCausalConv phi w k := by
  let bp : ℕ → (InnovSpace M →L[ℂ] InnovSpace M) :=
    fun r ↦ ∑ p ∈ Finset.antidiagonal r, (b p.1).comp (phi p.2)
  have hbp_l1 : Summable (fun r : ℕ ↦ ‖bp r‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hb_l1 hphi_l1)
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ ↦ ContinuousLinearMap.opNorm_comp_le _ _)
  let dbp : ℕ → (InnovSpace M →L[ℂ] SeqL2) :=
    fun m ↦ ∑ q ∈ Finset.antidiagonal m, (d q.1).comp (bp q.2)
  have hdbp_l1 : Summable (fun m : ℕ ↦ ‖dbp m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hd_l1 hbp_l1)
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun q _ ↦ ContinuousLinearMap.opNorm_comp_le _ _)
  have hbp_sum : ∀ lam : ℝ,
      HasSum (fun r : ℕ ↦ Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • bp r)
        ((BLam lam).comp (PhiLam lam)) := by
    intro lam
    have hp :=
      hasSum_antidiagonal_clm (ContinuousLinearMap.compL ℂ (InnovSpace M) SeqL2 (InnovSpace M))
        (hb_sum lam) (hphi_sum lam)
        (by simpa only [norm_exp_neg_I_smul] using hb_l1)
        (by simpa only [norm_exp_neg_I_smul] using hphi_l1)
    refine hp.congr_fun fun r ↦ ?_
    dsimp only [bp]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul]
    have hp_eq : (p.1 : ℂ) + (p.2 : ℂ) = (r : ℂ) := by
      exact_mod_cast Finset.mem_antidiagonal.mp hp_mem
    have hexp :
        Complex.exp (-Complex.I * (p.2 : ℂ) * (lam : ℂ)) *
          Complex.exp (-Complex.I * (p.1 : ℂ) * (lam : ℂ)) =
        Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -Complex.I * (lam : ℂ) * hp_eq
    rw [hexp]
  have hdbp_sum : ∀ lam : ℝ,
      HasSum (fun m : ℕ ↦ Complex.exp (-Complex.I * (m : ℂ) * (lam : ℂ)) • dbp m) (PhiLam lam) := by
    intro lam
    have hp :=
      hasSum_antidiagonal_clm (ContinuousLinearMap.compL ℂ (InnovSpace M) (InnovSpace M) SeqL2)
        (hd_sum lam) (hbp_sum lam)
        (by simpa only [norm_exp_neg_I_smul] using hd_l1)
        (by simpa only [norm_exp_neg_I_smul] using hbp_l1)
    rw [← hdom lam]
    refine hp.congr_fun fun m ↦ ?_
    dsimp only [dbp]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq_mem ↦ ?_
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul]
    have hq_eq : (q.1 : ℂ) + (q.2 : ℂ) = (m : ℂ) := by
      exact_mod_cast Finset.mem_antidiagonal.mp hq_mem
    have hexp :
        Complex.exp (-Complex.I * (q.2 : ℂ) * (lam : ℂ)) *
          Complex.exp (-Complex.I * (q.1 : ℂ) * (lam : ℂ)) =
        Complex.exp (-Complex.I * (m : ℂ) * (lam : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -Complex.I * (lam : ℂ) * hq_eq
    rw [hexp]
  have hcoeff_eq : dbp = phi := by
    funext m
    have hcoord : ∀ (j : Fin M) (n : ℕ),
        (dbp m (EuclideanSpace.single j 1)) n = (phi m (EuclideanSpace.single j 1)) n := by
      intro j n
      let evalCLM : (InnovSpace M →L[ℂ] SeqL2) →L[ℂ] ℂ :=
        (innerSL ℂ (seqBasis n)).comp
          (ContinuousLinearMap.apply ℂ SeqL2 (EuclideanSpace.single j 1))
      have h1 : Summable (fun r : ℕ ↦ ‖evalCLM (dbp r)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun r ↦ evalCLM.le_opNorm (dbp r)) (hdbp_l1.mul_left ‖evalCLM‖)
      have h2 : Summable (fun r : ℕ ↦ ‖evalCLM (phi r)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun r ↦ evalCLM.le_opNorm (phi r)) (hphi_l1.mul_left ‖evalCLM‖)
      have hfreq_jn : ∀ lam : ℝ,
          (∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (dbp r)) =
            ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (phi r) := by
        intro lam
        have hs1 := evalCLM.map_tsum (summable_exp_neg_I_smul hdbp_l1 lam)
        have hs2 := evalCLM.map_tsum (summable_exp_neg_I_smul hphi_l1 lam)
        rw [(hdbp_sum lam).tsum_eq] at hs1
        rw [(hphi_sum lam).tsum_eq] at hs2
        have hcongr1 :
            (∑' r : ℕ, evalCLM (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • dbp r)) =
              ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (dbp r) :=
          tsum_congr fun r ↦ by simp [smul_eq_mul]
        have hcongr2 :
            (∑' r : ℕ, evalCLM (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • phi r)) =
              ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * evalCLM (phi r) :=
          tsum_congr fun r ↦ by simp [smul_eq_mul]
        rw [← hcongr1, ← hcongr2]
        exact hs1.symm.trans hs2
      have hval := congrFun (scalar_causal_fourier_coeff_unique h1 h2 hfreq_jn) m
      simpa [evalCLM, innerSL_apply_apply] using hval
    ext x : 1
    rw [innovSpace_basis_expansion x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    exact lp.ext (funext fun n ↦ hcoord j n)
  rcases (⟨∑' n : ℕ, ‖w n‖, tsum_nonneg fun _ ↦ norm_nonneg _,
    fun n ↦ hw_l1.le_tsum n fun _ _ ↦ norm_nonneg _⟩ : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ n : ℕ, ‖w n‖ ≤ Cw)
    with ⟨Cw, hCw0, hCw⟩
  let opConjCLM : ℕ → (InnovSpace M →L[ℂ] SeqL2) := fun r ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦ opConj (d r) v
        map_add' := fun u v ↦ by simp [opConj_apply]
        map_smul' := fun c v ↦ by simp [opConj_apply] }
      ‖d r‖ fun v ↦ norm_opConj_apply (d r) v
  let term : ℕ × ℕ × ℕ → SeqL2 :=
    fun t ↦ opConj (d t.1) (invOpConj (b t.2.1) (opConj (phi t.2.2) (w (t.2.2 + t.2.1 + t.1 + k))))
  have hterm_le : ∀ t : ℕ × ℕ × ℕ, ‖term t‖ ≤ ‖d t.1‖ * (‖b t.2.1‖ * (‖phi t.2.2‖ * Cw)) := by
    intro t
    change ‖opConj (d t.1) (invOpConj (b t.2.1) (opConj (phi t.2.2)
      (w (t.2.2 + t.2.1 + t.1 + k))))‖ ≤ _
    refine (norm_opConj_apply _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_invOpConj_apply _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_opConj_apply _ _).trans (mul_le_mul_of_nonneg_left (hCw _) (norm_nonneg _))
  have hterm_sum : Summable term :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      (hd_l1.mul_of_nonneg
        (hb_l1.mul_of_nonneg (hphi_l1.mul_right Cw) (fun _ ↦ norm_nonneg _)
          (fun _ ↦ mul_nonneg (norm_nonneg _) hCw0))
        (fun _ ↦ norm_nonneg _)
        (fun p ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hCw0))))
  have htriple :
      adjCausalConv d (invFilterAdjConv b (adjCausalConv phi w)) k = ∑' t : ℕ × ℕ × ℕ, term t := by
    rw [hterm_sum.tsum_prod, adjCausalConv_apply]
    refine tsum_congr fun r ↦ ?_
    have hinner_sum : Summable (fun p : ℕ × ℕ ↦
        invOpConj (b p.1) (opConj (phi p.2) (w (p.2 + p.1 + r + k)))) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ (norm_invOpConj_apply _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_opConj_apply _ _).trans
            (mul_le_mul_of_nonneg_left (hCw _) (norm_nonneg _))) (norm_nonneg _)))
        (hb_l1.mul_of_nonneg (hphi_l1.mul_right Cw) (fun _ ↦ norm_nonneg _)
          (fun _ ↦ mul_nonneg (norm_nonneg _) hCw0)))
    have hswap_r :
        opConj (d r) (invFilterAdjConv b (adjCausalConv phi w) (r + k)) =
          opConjCLM r
            (∑' p : ℕ × ℕ, invOpConj (b p.1) (opConj (phi p.2) (w (p.2 + p.1 + r + k)))) := by
      rw [hinner_sum.tsum_prod, invFilterAdjConv_apply]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [adjCausalConv_apply]
      have hphi_u_sum : Summable (fun u : ℕ ↦ opConj (phi u) (w (u + (r + k + j)))) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun u ↦ (norm_opConj_apply _ _).trans
            (mul_le_mul_of_nonneg_left (hCw _) (norm_nonneg _)))
          (hphi_l1.mul_right Cw))
      rw [(invOpConj (b j)).map_tsum hphi_u_sum]
      refine tsum_congr fun u ↦ ?_
      have hidx : u + (r + k + j) = u + j + r + k := by omega
      rw [hidx]
    rw [hswap_r, (opConjCLM r).map_tsum hinner_sum]
    rfl
  rw [htriple]
  let e : (Σ m : ℕ, Σ q : Finset.antidiagonal m, Finset.antidiagonal q.1.2) ≃ ℕ × ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1.1.1, s.2.2.1.1, s.2.2.1.2)
      invFun := fun t ↦
        ⟨t.1 + (t.2.1 + t.2.2),
          ⟨⟨(t.1, t.2.1 + t.2.2), Finset.mem_antidiagonal.mpr rfl⟩,
           ⟨(t.2.1, t.2.2), Finset.mem_antidiagonal.mpr rfl⟩⟩⟩
      left_inv := by
        rintro ⟨m, ⟨⟨⟨r, s⟩, hq⟩, ⟨⟨j, u⟩, hp⟩⟩⟩
        rw [Finset.mem_antidiagonal] at hq hp
        subst hq hp
        rfl
      right_inv := by
        rintro ⟨r, j, u⟩
        rfl }
  have hfib : Summable (fun s : Σ m : ℕ, Σ q : Finset.antidiagonal m, Finset.antidiagonal q.1.2 ↦
      term (e s)) := e.summable_iff.mpr hterm_sum
  rw [← e.tsum_eq, hfib.tsum_sigma, adjCausalConv_apply]
  refine tsum_congr fun m ↦ ?_
  rw [(hfib.sigma_factor m).tsum_sigma]
  have houter_sub :
      (∑' q : Finset.antidiagonal m,
          ∑' c : Finset.antidiagonal q.1.2, term (e ⟨m, ⟨q, c⟩⟩)) =
        ∑ q ∈ Finset.antidiagonal m,
          ∑ p ∈ Finset.antidiagonal q.2, term (q.1, p.1, p.2) := by
    have h1 :
        (∑' q : Finset.antidiagonal m,
            ∑' c : Finset.antidiagonal q.1.2, term (e ⟨m, ⟨q, c⟩⟩)) =
          ∑ q ∈ Finset.antidiagonal m,
            ∑' c : Finset.antidiagonal q.2, term (q.1, c.1.1, c.1.2) :=
      Finset.tsum_subtype' (Finset.antidiagonal m)
        (fun q : ℕ × ℕ ↦ ∑' c : Finset.antidiagonal q.2, term (q.1, c.1.1, c.1.2))
    rw [h1]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact Finset.tsum_subtype' (Finset.antidiagonal q.2) (fun p ↦ term (q.1, p.1, p.2))
  have hfiber_eq :
      (∑ q ∈ Finset.antidiagonal m, ∑ p ∈ Finset.antidiagonal q.2,
        term (q.1, p.1, p.2)) = opConj (dbp m) (w (m + k)) := by
    have hconj_s2 : ∀ {ι : Type} (s : Finset ι) (f : ι → SeqL2),
        conjSeqL2 (∑ i ∈ s, f i) = ∑ i ∈ s, conjSeqL2 (f i) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, conjSeqL2_add, ih]
    dsimp only [dbp, bp, term]
    rw [opConj_apply, sum_apply, hconj_s2]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [ContinuousLinearMap.comp_apply, sum_apply, map_sum, hconj_s2]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hq hp
    have hidx : p.2 + p.1 + q.1 + k = m + k := by omega
    simp [opConj_apply, invOpConj_apply, conjInnov_conjInnov, conjSeqL2_conjSeqL2, hidx]
  rw [houter_sub, hfiber_eq, congrFun hcoeff_eq m]

private lemma summable_norm_shift_conv {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable (fun j : ℕ ↦ ∑' u : ℕ, f u * g (u + j)) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) := hf.mul_of_nonneg hg hf0 hg0
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2)) := by
    rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h
    injection h with h1 h2
    exact Prod.ext h1 (by omega)
  have hshift : Summable (fun p : ℕ × ℕ ↦ f p.1 * g (p.1 + p.2)) := hprod.comp_injective hinj
  have hsig : Summable (fun s : Σ j : ℕ, ℕ ↦ f s.2 * g (s.2 + s.1)) :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hshift.prod_symm
  exact hsig.sigma

lemma summable_norm_adjCausalConv {M : ℕ}
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)) (y : ℕ → InnovSpace M)
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖)) (hy_l1 : Summable (fun q : ℕ ↦ ‖y q‖)) :
    Summable (fun j : ℕ ↦ ‖adjCausalConv phi y j‖) := by
  rcases (⟨∑' q : ℕ, ‖y q‖, tsum_nonneg fun _ ↦ norm_nonneg _,
    fun q ↦ hy_l1.le_tsum q fun _ _ ↦ norm_nonneg _⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ‖y q‖ ≤ C)
    with ⟨C, _, hC⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_norm_shift_conv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hphi_l1 hy_l1)
  rw [adjCausalConv_apply]
  have hsum_u : Summable (fun u : ℕ ↦ ‖phi u‖ * ‖y (u + j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun u ↦ mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (hphi_l1.mul_right C)
  have hsum_op : Summable (fun u : ℕ ↦ ‖opConj (phi u) (y (u + j))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ norm_opConj_apply _ _) hsum_u
  exact (norm_tsum_le_tsum_norm hsum_op).trans
    (hsum_op.tsum_le_tsum (fun u ↦ norm_opConj_apply _ _) hsum_u)

lemma summable_norm_invFilterAdjConv {M : ℕ}
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)) (w : ℕ → SeqL2)
    (hb_l1 : Summable (fun j : ℕ ↦ ‖b j‖)) (hw_l1 : Summable (fun k : ℕ ↦ ‖w k‖)) :
    Summable (fun l : ℕ ↦ ‖invFilterAdjConv b w l‖) := by
  rcases (⟨∑' k : ℕ, ‖w k‖, tsum_nonneg fun _ ↦ norm_nonneg _,
    fun k ↦ hw_l1.le_tsum k fun _ _ ↦ norm_nonneg _⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖w k‖ ≤ C)
    with ⟨C, _, hC⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    (summable_norm_shift_conv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hb_l1 hw_l1)
  rw [invFilterAdjConv_apply]
  simp_rw [add_comm l]
  have hsum_j : Summable (fun j : ℕ ↦ ‖b j‖ * ‖w (j + l)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (hb_l1.mul_right C)
  have hsum_op : Summable (fun j : ℕ ↦ ‖invOpConj (b j) (w (j + l))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ norm_invOpConj_apply _ _) hsum_j
  exact (norm_tsum_le_tsum_norm hsum_op).trans
    (hsum_op.tsum_le_tsum (fun j ↦ norm_invOpConj_apply _ _) hsum_j)

private lemma seqNormSq_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w z : ℕ → E) (hw : Summable (fun q : ℕ ↦ ‖w q‖))
    (hz : Summable (fun q : ℕ ↦ ‖z q‖)) :
    seqNormSq (fun q ↦ w q - z q) = seqNormSq w - 2 * (seqInner w z).re + seqNormSq z := by
  have hprod : Summable (fun q : ℕ ↦ ‖z q‖ * ‖w q‖) :=
    summable_mul_ptwise (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hz hw
  have hinner_sum : Summable (fun q : ℕ ↦ inner ℂ (z q) (w q)) :=
    Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ norm_inner_le_norm _ _) hprod)
  have hw_hs : HasSum (fun q : ℕ ↦ ‖w q‖ ^ 2) (seqNormSq w) :=
    (summable_sq_norm hw).hasSum
  have hz_hs : HasSum (fun q : ℕ ↦ ‖z q‖ ^ 2) (seqNormSq z) :=
    (summable_sq_norm hz).hasSum
  have hre_hs : HasSum (fun q : ℕ ↦ (inner ℂ (z q) (w q)).re) (seqInner w z).re :=
    Complex.reCLM.hasSum hinner_sum.hasSum
  have hcomb :
      HasSum (fun q : ℕ ↦ ‖w q - z q‖ ^ 2)
        (seqNormSq w - 2 * (seqInner w z).re + seqNormSq z) := by
    refine ((hw_hs.sub (hre_hs.mul_left 2)).add hz_hs).congr_fun fun q ↦ ?_
    have hnsq := norm_sub_sq (𝕜 := ℂ) (w q) (z q)
    rw [RCLike.re_to_complex, ← inner_conj_symm (w q) (z q), Complex.conj_re] at hnsq
    exact hnsq
  exact hcomb.tsum_eq

/-- Completing-the-square decomposition of the mean-square error under noise factorization
`g = ψ ψ^*` and total factorization `f + g = d d^*` (`Section 3`, lines 234–252). -/
theorem mse_complete_square_noise {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a h : ℕ → SeqL2}
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖))
    (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    meanSquareError f g a h =
      optMSENoise a b psi +
        seqNormSq (fun q ↦
          causalConv d (fun j ↦ a j - h j) q -
            invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) q) := by
  have hah_l1 : Summable (fun j : ℕ ↦ ‖a j - h j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ norm_sub_le _ _) (ha_l1.add hh_l1)
  have ha_spec := hasCausalConvSpec_of_summable_norm hg hpsi_l1 ha_l1
  have hah_psi_spec := hasCausalConvSpec_of_summable_norm hg hpsi_l1 hah_l1
  have hah_d_spec := hasCausalConvSpec_of_summable_norm hfg hd_l1 hah_l1
  have hsub : ∀ lam : ℝ, causalSpecEval (fun j ↦ a j - h j) lam =
      causalSpecEval a lam - causalSpecEval h lam := fun lam ↦ by
    rw [causalSpecEval_def, causalSpecEval_def, causalSpecEval_def]
    simp_rw [smul_sub]
    exact (summable_exp_neg_I_smul ha_l1 lam).tsum_sub (summable_exp_neg_I_smul hh_l1 lam)
  rw [mse_factorized_noise hfg hg ha_spec hah_psi_spec hah_d_spec hsub, optMSENoise_def]
  have hz_l1 : Summable (fun l : ℕ ↦
      ‖invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l‖) :=
    summable_norm_invFilterAdjConv b _ hb_l1
      (summable_norm_adjCausalConv psi _ hpsi_l1 ha_spec.summable)
  have hinner_eq :
      seqInner (causalConv psi (fun j ↦ a j - h j)) (causalConv psi a) =
        seqInner (causalConv d (fun j ↦ a j - h j))
          (invFilterAdjConv b (adjCausalConv psi (causalConv psi a))) := by
    have h1 := seqInner_causalConv_left psi (fun j ↦ a j - h j) (causalConv psi a)
      hpsi_l1 hah_l1 ha_spec.summable
    have h2 := seqInner_causalConv_left d (fun j ↦ a j - h j)
      (invFilterAdjConv b (adjCausalConv psi (causalConv psi a))) hd_l1 hah_l1 hz_l1
    have hadj : adjCausalConv d (invFilterAdjConv b (adjCausalConv psi (causalConv psi a))) =
        adjCausalConv psi (causalConv psi a) :=
      funext fun k ↦ adjCausalConv_invFilterAdjConv_of_dom hfg.hasSum_freq hb.hasSum_freq
        hg.hasSum_freq hd_l1 hb_l1 hpsi_l1 hdom (causalConv psi a) ha_spec.summable k
    rw [h1, h2, hadj]
  rw [hinner_eq, seqNormSq_sub_eq _ _ hah_d_spec.summable hz_l1]
  ring

/-- Completing-the-square decomposition of the mean-square error under signal factorization
`f = φ φ^*` and total factorization `f + g = d d^*` (`Section 3`, lines 261–273). -/
theorem mse_complete_square_signal {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a h : ℕ → SeqL2}
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖))
    (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    meanSquareError f g a h =
      optMSESignal a b phi +
        seqNormSq (fun q ↦
          causalConv d h q -
            invFilterAdjConv b (adjCausalConv phi (causalConv phi a)) q) := by
  have ha_spec := hasCausalConvSpec_of_summable_norm hf hphi_l1 ha_l1
  have hh_phi_spec := hasCausalConvSpec_of_summable_norm hf hphi_l1 hh_l1
  have hh_d_spec := hasCausalConvSpec_of_summable_norm hfg hd_l1 hh_l1
  rw [mse_factorized_signal hfg hf ha_spec hh_phi_spec hh_d_spec, optMSESignal_def]
  have hz_l1 : Summable (fun l : ℕ ↦
      ‖invFilterAdjConv b (adjCausalConv phi (causalConv phi a)) l‖) :=
    summable_norm_invFilterAdjConv b _ hb_l1
      (summable_norm_adjCausalConv phi _ hphi_l1 ha_spec.summable)
  have hinner_eq :
      seqInner (causalConv phi h) (causalConv phi a) =
        seqInner (causalConv d h)
          (invFilterAdjConv b (adjCausalConv phi (causalConv phi a))) := by
    have h1 := seqInner_causalConv_left phi h (causalConv phi a) hphi_l1 hh_l1 ha_spec.summable
    have h2 := seqInner_causalConv_left d h
      (invFilterAdjConv b (adjCausalConv phi (causalConv phi a))) hd_l1 hh_l1 hz_l1
    have hadj : adjCausalConv d (invFilterAdjConv b (adjCausalConv phi (causalConv phi a))) =
        adjCausalConv phi (causalConv phi a) :=
      funext fun k ↦ adjCausalConv_invFilterAdjConv_of_dom hfg.hasSum_freq hb.hasSum_freq
        hf.hasSum_freq hd_l1 hb_l1 hphi_l1 hdom (causalConv phi a) ha_spec.summable k
    rw [h1, h2, hadj]
  rw [hinner_eq, seqNormSq_sub_eq _ _ hh_d_spec.summable hz_l1]
  ring

lemma summable_norm_optSpecCharSignal {M : ℕ}
    (a : ℕ → SeqL2) (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M))
    (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖)) :
    Summable (fun j : ℕ ↦ ‖optSpecCharSignal a b phi j‖) := by
  have ha_spec_l1 : Summable (fun q : ℕ ↦ ‖causalConv phi a q‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hphi_l1 ha_l1)
    rw [causalConv_apply, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u w ↦ ‖phi w‖ * ‖a u‖)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (opTranspose_norm_le _) (norm_nonneg _)))
  have hz_l1 := summable_norm_invFilterAdjConv b _ hb_l1
    (summable_norm_adjCausalConv phi _ hphi_l1 ha_spec_l1)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hb_l1 hz_l1)
  rw [optSpecCharSignal_def, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u w ↦ ‖b w‖ * ‖invFilterAdjConv b (adjCausalConv phi (causalConv phi a)) u‖)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [invOpTranspose_apply, norm_conjSeqL2]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp)

private lemma optimality_of_complete_square {M : ℕ}
    {F : (ℕ → SeqL2) → ℝ} {opt : ℝ}
    {L : (ℕ → SeqL2) → (ℕ → InnovSpace M)} {z : ℕ → InnovSpace M} {hOpt : ℕ → SeqL2}
    (hcs : ∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      F h = opt + seqNormSq (fun q ↦ L h q - z q))
    (hL_l1 : ∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      Summable (fun q : ℕ ↦ ‖L h q‖))
    (hz_l1 : Summable (fun q : ℕ ↦ ‖z q‖))
    (hOpt_l1 : Summable (fun j : ℕ ↦ ‖hOpt j‖))
    (hOpt_eq : L hOpt = z) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) → opt ≤ F h) ∧
    F hOpt = opt ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) → (F h = opt ↔ L h = L hOpt)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    rw [hcs h hh]
    linarith [show 0 ≤ seqNormSq (fun q ↦ L h q - z q) from tsum_nonneg fun _ ↦ sq_nonneg _]
  · rw [hcs hOpt hOpt_l1, hOpt_eq]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      seqNormSq_def, tsum_zero, add_zero]
  · intro h hh
    rw [hcs h hh, add_eq_left, seqNormSq_def]
    have h12 : Summable (fun q : ℕ ↦ ‖L h q - z q‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ norm_sub_le _ _)
        ((hL_l1 h hh).add hz_l1)
    have hiff : (∑' q : ℕ, ‖L h q - z q‖ ^ 2) = 0 ↔ ∀ q : ℕ, L h q - z q = 0 := by
      refine ⟨fun h0 q ↦ ?_, fun hall ↦ by simp [hall]⟩
      have hle := (summable_sq_norm h12).le_tsum q fun _ _ ↦ sq_nonneg _
      rw [h0] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [hiff, hOpt_eq, funext_iff]
    simp [sub_eq_zero]

/-- **Theorem 3.1 (Noise-factorized form, `\label{eq12}`–`\label{eq13}`)**:
`optSpecCharNoise a b psi` achieves the minimum mean-square filtering error `optMSENoise a b psi`
uniquely up to the kernel of `causalConv d`. -/
theorem theorem_3_1_noise {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      optMSENoise a b psi ≤ meanSquareError f g a h) ∧
    meanSquareError f g a (optSpecCharNoise a b psi) = optMSENoise a b psi ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError f g a h = optMSENoise a b psi ↔
        causalConv d h = causalConv d (optSpecCharNoise a b psi))) := by
  have ha_l1 := ha.1
  have hopt_l1 : Summable (fun j : ℕ ↦ ‖optSpecCharNoise a b psi j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      (ha_l1.add (summable_norm_optSpecCharSignal a b psi hb_l1 hpsi_l1 ha_l1))
  have hdiff_opt : causalConv d (fun j ↦ a j - optSpecCharNoise a b psi j) =
      invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) := by
    have hsub_eq : (fun j ↦ a j - optSpecCharNoise a b psi j) =
        fun j ↦ ∑ l ∈ Finset.range (j + 1),
          invOpTranspose (b (j - l))
            (invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l) := by
      ext j
      rw [optSpecCharNoise_def]
      simp [sub_sub_cancel]
    rw [hsub_eq]
    exact funext fun q ↦ causalConv_invOptFilter hb hfg.hasSum_freq hb_l1 hd_l1 _ q
  have hres := optimality_of_complete_square
    (fun h hh ↦ mse_complete_square_noise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha_l1 hh)
    (fun h hh ↦ (hasCausalConvSpec_of_summable_norm hfg hd_l1
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
        (ha_l1.add hh))).summable)
    (summable_norm_invFilterAdjConv b _ hb_l1
      (summable_norm_adjCausalConv psi _ hpsi_l1
        (hasCausalConvSpec_of_summable_norm hg hpsi_l1 ha_l1).summable))
    hopt_l1 hdiff_opt
  refine ⟨hres.1, hres.2.1, fun h hh ↦ (hres.2.2 h hh).trans ?_⟩
  have hlin : ∀ u : ℕ → SeqL2, ∀ q : ℕ,
      causalConv d (fun j ↦ a j - u j) q = causalConv d a q - causalConv d u q := fun u q ↦ by
    simp [causalConv_apply, map_sub, Finset.sum_sub_distrib]
  simp only [funext_iff, hlin]
  exact ⟨fun heq q ↦ sub_right_inj.mp (heq q), fun heq q ↦ by rw [heq q]⟩

/-- **Theorem 3.1 (Signal-factorized form, `\label{eq15}`–`\label{eq16}`)**:
`optSpecCharSignal a b phi` achieves the minimum mean-square filtering error `optMSESignal a b phi`
uniquely up to the kernel of `causalConv d`. -/
theorem theorem_3_1_signal {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      optMSESignal a b phi ≤ meanSquareError f g a h) ∧
    meanSquareError f g a (optSpecCharSignal a b phi) = optMSESignal a b phi ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError f g a h = optMSESignal a b phi ↔
        causalConv d h = causalConv d (optSpecCharSignal a b phi))) := by
  have ha_l1 := ha.1
  exact optimality_of_complete_square
    (fun h hh ↦ mse_complete_square_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha_l1 hh)
    (fun h hh ↦ (hasCausalConvSpec_of_summable_norm hfg hd_l1 hh).summable)
    (summable_norm_invFilterAdjConv b _ hb_l1
      (summable_norm_adjCausalConv phi _ hphi_l1
        (hasCausalConvSpec_of_summable_norm hf hphi_l1 ha_l1).summable))
    (summable_norm_optSpecCharSignal a b phi hb_l1 hphi_l1 ha_l1)
    (funext fun q ↦ by
      rw [optSpecCharSignal_def]
      exact causalConv_invOptFilter hb hfg.hasSum_freq hb_l1 hd_l1 _ q)

/-- Agreement of the signal-factorized and noise-factorized optimal mean-square errors
`optMSESignal a b phi = optMSENoise a b psi` when both canonical factorizations hold. -/
theorem optMSESignal_eq_optMSENoise {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d phi psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom_phi : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hdom_psi : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    optMSESignal a b phi = optMSENoise a b psi := by
  have ht_sig := theorem_3_1_signal hfg hf hb hdom_phi hd_l1 hphi_l1 hb_l1 ha
  have ht_noi := theorem_3_1_noise hfg hg hb hdom_psi hd_l1 hpsi_l1 hb_l1 ha
  have hopt_sig_l1 := summable_norm_optSpecCharSignal a b phi hb_l1 hphi_l1 ha.1
  have hopt_noi_l1 : Summable (fun j : ℕ ↦ ‖optSpecCharNoise a b psi j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      (ha.1.add (summable_norm_optSpecCharSignal a b psi hb_l1 hpsi_l1 ha.1))
  linarith [ht_noi.2.1 ▸ ht_sig.1 (optSpecCharNoise a b psi) hopt_noi_l1,
    ht_sig.2.1 ▸ ht_noi.1 (optSpecCharSignal a b phi) hopt_sig_l1]

/-! ### 4. White-Noise and Single-Lag Corollaries -/

/-- **Corollary 3.1 (White-noise signal case)**:
When the signal `{ζ_j}` is white noise on `ℓ₂(ℂ)` with dispersion `σ² ≥ 0`
(`whiteNoiseDensity σSq`), `optSpecCharWhiteSignal a b σSq` achieves
`optimalMSE = σ² ‖a‖² - σ⁴ ‖B^* a‖²` uniquely up to `seqCausalConv d`. -/
theorem corollary_3_1_signal
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity σSq lam + g lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ≤
        meanSquareError (whiteNoiseDensity σSq) g a h) ∧
    meanSquareError (whiteNoiseDensity σSq) g a (optSpecCharWhiteSignal a b σSq) =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    optimalMSE (whiteNoiseDensity σSq) g a =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError (whiteNoiseDensity σSq) g a h = optimalMSE (whiteNoiseDensity σSq) g a ↔
        seqCausalConv d h = seqCausalConv d (optSpecCharWhiteSignal a b σSq))) :=
  corollary_3_1_signal_full hσ hfg hb hdom hd_l1 hb_l1 ha

/-- **Corollary 3.1 (White-noise noise case)**:
When the noise `{θ_j}` is white noise on `ℓ₂(ℂ)` with dispersion `σ² ≥ 0`
(`whiteNoiseDensity σSq`), `optSpecCharWhiteNoise a b σSq` achieves
`optimalMSE = σ² ‖a‖² - σ⁴ ‖B^* a‖²` uniquely up to `seqCausalConv d`. -/
theorem corollary_3_1_noise
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + whiteNoiseDensity σSq lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ≤
        meanSquareError f (whiteNoiseDensity σSq) a h) ∧
    meanSquareError f (whiteNoiseDensity σSq) a (optSpecCharWhiteNoise a b σSq) =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    optimalMSE f (whiteNoiseDensity σSq) a =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError f (whiteNoiseDensity σSq) a h = optimalMSE f (whiteNoiseDensity σSq) a ↔
        seqCausalConv d h = seqCausalConv d (optSpecCharWhiteNoise a b σSq))) :=
  corollary_3_1_noise_full hσ hfg hb hdom hd_l1 hb_l1 ha

/-- **Corollary 3.2 (Single-lag white-noise algebraic identity)**:
Specializing to `a = Pi.single N aN` (the single-lag target `a_Nᵀ ζ_{-N}`) yields
`Δ(f, g) = σ² ‖a_N‖² - σ⁴ ∑_{q=0}^N ‖conj(b(q)) a_N‖²`. -/
theorem corollary_3_2 {M : ℕ} (N : ℕ) (aN : SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)) (σSq : ℝ) :
    σSq * seqNormSq (Pi.single N aN) -
        σSq ^ 2 * seqNormSq (invFilterAdjConv b (Pi.single N aN)) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖invOpConj (b q) aN‖ ^ 2 := by
  have hnorm_a : seqNormSq (Pi.single N aN) = ‖aN‖ ^ 2 := by
    rw [seqNormSq_def, tsum_eq_single N]
    · simp
    · intro q hq
      simp [hq]
  have hinv_l : ∀ l : ℕ,
      invFilterAdjConv b (Pi.single N aN) l =
        if l ≤ N then invOpConj (b (N - l)) aN else 0 := by
    intro l
    rw [invFilterAdjConv_apply]
    by_cases hl : l ≤ N
    · simp only [hl, ↓reduceIte]
      refine (tsum_eq_single (N - l) fun j hj ↦ ?_).trans ?_
      · have hne : l + j ≠ N := by omega
        simp [Pi.single_eq_of_ne hne]
      · have hidx : l + (N - l) = N := Nat.add_sub_cancel' hl
        simp [hidx]
    · simp only [hl, ↓reduceIte]
      refine (tsum_eq_single 0 fun j _ ↦ ?_).trans ?_
      · have hne : l + j ≠ N := by omega
        simp [Pi.single_eq_of_ne hne]
      · have hne0 : l + 0 ≠ N := by omega
        rw [Pi.single_eq_of_ne hne0]
        ext m
        simp [invOpConj_apply]
  have hnorm_inv :
      seqNormSq (invFilterAdjConv b (Pi.single N aN)) =
        ∑ q ∈ Finset.range (N + 1), ‖invOpConj (b q) aN‖ ^ 2 := by
    rw [seqNormSq_def, tsum_eq_sum (s := Finset.range (N + 1))]
    · refine (Finset.sum_congr (g := fun l ↦ ‖invOpConj (b (N - l)) aN‖ ^ 2) rfl
        fun l hl ↦ ?_).trans ?_
      · rw [hinv_l l]
        simp [Nat.le_of_lt_succ (Finset.mem_range.mp hl)]
      · simpa using Finset.sum_range_reflect (fun q : ℕ ↦ ‖invOpConj (b q) aN‖ ^ 2) (N + 1)
    · intro l hl
      have hnot : ¬ l ≤ N := fun hle ↦ hl (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [hinv_l l]
      simp [hnot]
  rw [hnorm_a, hnorm_inv]

/-- Exact evaluation `optimalMSE f g a = optMSENoise a b psi`. -/
theorem optimalMSE_eq_optMSENoise {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    optimalMSE f g a = optMSENoise a b psi := by
  have ht := theorem_3_1_noise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
  have hopt_l1 : Summable (fun j : ℕ ↦ ‖optSpecCharNoise a b psi j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      (ha.1.add (summable_norm_optSpecCharSignal a b psi hb_l1 hpsi_l1 ha.1))
  rw [optimalMSE_def]
  refine IsLeast.csInf_eq ⟨⟨optSpecCharNoise a b psi,
    isCausalAdmissible_of_canonicalFactorization hfg hd_l1 hopt_l1, ht.2.1⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact ht.1 h hh.1

/-- Exact evaluation `optimalMSE f g a = optMSESignal a b phi`. -/
theorem optimalMSE_eq_optMSESignal {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    optimalMSE f g a = optMSESignal a b phi := by
  have ht := theorem_3_1_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
  have hopt_l1 := summable_norm_optSpecCharSignal a b phi hb_l1 hphi_l1 ha.1
  rw [optimalMSE_def]
  refine IsLeast.csInf_eq ⟨⟨optSpecCharSignal a b phi,
    isCausalAdmissible_of_canonicalFactorization hfg hd_l1 hopt_l1, ht.2.1⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact ht.1 h hh.1

/-- Every single-lag coefficient sequence `Pi.single N aN` satisfies `CoeffDecayCond`. -/
theorem coeffDecayCond_single (N : ℕ) (aN : SeqL2) : CoeffDecayCond (Pi.single N aN) := by
  refine ⟨?_, ?_⟩
  · refine (hasSum_single N fun j hj ↦ ?_).summable
    simp [hj]
  · refine (hasSum_single N fun j hj ↦ ?_).summable
    simp [hj]

/-- **Corollary 3.2 (Signal white-noise form)**:
For `a = Pi.single N aN` (`a_Nᵀ ζ_{-N}`) when `{ζ_j}` is white noise on `ℓ₂(ℂ)` with dispersion
`σ² ≥ 0`, both `optimalMSE` and `meanSquareError` at `optSpecCharWhiteSignal` equal
`σ² ‖a_N‖² - σ⁴ ∑_{q=0}^N ‖conj(b(q)) a_N‖²`. -/
theorem corollary_3_2_signal
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity σSq lam + g lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (N : ℕ) (aN : SeqL2) :
    optimalMSE (whiteNoiseDensity σSq) g (Pi.single N aN) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 ∧
    meanSquareError (whiteNoiseDensity σSq) g (Pi.single N aN)
        (optSpecCharWhiteSignal (Pi.single N aN) b σSq) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 :=
  corollary_3_2_signal_full hσ hfg hb hdom hd_l1 hb_l1 N aN

/-- **Corollary 3.2 (Noise white-noise form)**:
For `a = Pi.single N aN` (`a_Nᵀ ζ_{-N}`) when `{θ_j}` is white noise on `ℓ₂(ℂ)` with dispersion
`σ² ≥ 0`, both `optimalMSE` and `meanSquareError` at `optSpecCharWhiteNoise` equal
`σ² ‖a_N‖² - σ⁴ ∑_{q=0}^N ‖conj(b(q)) a_N‖²`. -/
theorem corollary_3_2_noise
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + whiteNoiseDensity σSq lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (N : ℕ) (aN : SeqL2) :
    optimalMSE f (whiteNoiseDensity σSq) (Pi.single N aN) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 ∧
    meanSquareError f (whiteNoiseDensity σSq) (Pi.single N aN)
        (optSpecCharWhiteNoise (Pi.single N aN) b σSq) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 :=
  corollary_3_2_noise_full hσ hfg hb hdom hd_l1 hb_l1 N aN

/-! ### 5. Stochastic `L₂(P)` Linear Estimate and Theorem 3.1 Isometry -/

/-- Causal linear estimate `Â(Z + Θ; h) = ∑_{j=0}^∞ ∑_{k=0}^∞ h_{jk} (Z_{k,-j} + Θ_{k,-j})`
in `L₂(Ω, ℱ, P; ℂ)` from past observations at `t ≤ 0`. -/
noncomputable def causalLinearEstimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (h : ℕ → SeqL2) : MeasureTheory.Lp ℂ 2 P :=
  ∑' j : ℕ, ∑' k : ℕ, (h j k) • Y k (-(j : ℤ))

private lemma tsum_mem_of_isClosed {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (S : Submodule ℂ E) (hclosed : IsClosed (S : Set E))
    {f : ℕ → E} (hf : ∀ n : ℕ, f n ∈ S) :
    (∑' n : ℕ, f n) ∈ S := by
  by_cases hsum : Summable f
  · exact hclosed.mem_of_tendsto hsum.hasSum
      (Filter.Eventually.of_forall fun s ↦ S.sum_mem fun n _ ↦ hf n)
  · rw [tsum_eq_zero_of_not_summable hsum]
    exact S.zero_mem

/-- Every causal linear estimate `causalLinearEstimate Y h` belongs to the past observation
subspace `pastSubspace Y 0`. -/
theorem causalLinearEstimate_mem_pastSubspace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (h : ℕ → SeqL2) :
    causalLinearEstimate Y h ∈ pastSubspace Y 0 := by
  have hclosed : IsClosed (pastSubspace Y 0 : Set (MeasureTheory.Lp ℂ 2 P)) := by
    rw [pastSubspace_def]
    exact Submodule.isClosed_topologicalClosure _
  have hrow : ∀ j : ℕ, (∑' k : ℕ, (h j k) • Y k (-(j : ℤ))) ∈ pastSubspace Y 0 := by
    intro j
    refine tsum_mem_of_isClosed (pastSubspace Y 0) hclosed fun k ↦ ?_
    refine Submodule.smul_mem _ _ ?_
    rw [pastSubspace_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨k, -(j : ℤ), by omega, rfl⟩)
  exact tsum_mem_of_isClosed (pastSubspace Y 0) hclosed hrow

/-- Definitional identification of `causalLinearEstimate` with `stochasticCausalEstimate`. -/
lemma causalLinearEstimate_eq_stochasticCausalEstimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Y : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (h : ℕ → SeqL2) :
    causalLinearEstimate Y h = stochasticCausalEstimate Y h := rfl

/-- Exact `L₂(P)` mean-square error isometry for Equation (10):
`‖Aζ - Âζ‖_{L₂(P)}² = meanSquareError f g a h`. -/
theorem causalLinearEstimate_mse_eq_meanSquareError
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ θ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P)
    (R_ζ R_θ : ℤ → (SeqL2 →L[ℂ] SeqL2))
    (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (huncorr : ∀ (l j : ℤ) (k n : ℕ), inner ℂ (θ n j) (ζ k l) = 0)
    (hcorr_ζ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R_ζ (l - j) (seqBasis n)))
    (hcorr_θ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (θ n j) (θ k l) = inner ℂ (seqBasis k) (R_θ (l - j) (seqBasis n)))
    (hspec_ζ : HasSpectralDensity R_ζ f) (hspec_θ : HasSpectralDensity R_θ g)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C) (hg_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖g lam‖ ≤ C)
    {a h : ℕ → SeqL2} (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖))
    (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    ‖causalLinearEstimate ζ a - causalLinearEstimate (fun k j ↦ ζ k j + θ k j) h‖ ^ 2 =
      meanSquareError f g a h :=
  stochastic_mse_eq_meanSquareError ζ θ R_ζ R_θ f g huncorr hcorr_ζ hcorr_θ
    hspec_ζ hspec_θ hf_bdd hg_bdd ha_l1 hh_l1

/-- **Theorem 3.1 (Stochastic `L₂(P)` signal-factorized form)**:
`optSpecCharSignal a b phi` minimizes the `L₂(P)` squared filtering error
`‖causalLinearEstimate ζ a - causalLinearEstimate (ζ + θ) h‖²` with minimum `optMSESignal a b phi`.
-/
theorem theorem_3_1_stochastic_signal {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ θ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P)
    (R_ζ R_θ : ℤ → (SeqL2 →L[ℂ] SeqL2))
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (huncorr : ∀ (l j : ℤ) (k n : ℕ), inner ℂ (θ n j) (ζ k l) = 0)
    (hcorr_ζ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R_ζ (l - j) (seqBasis n)))
    (hcorr_θ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (θ n j) (θ k l) = inner ℂ (seqBasis k) (R_θ (l - j) (seqBasis n)))
    (hspec_ζ : HasSpectralDensity R_ζ f) (hspec_θ : HasSpectralDensity R_θ g)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C) (hg_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖g lam‖ ≤ C)
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      optMSESignal a b phi ≤
        ‖causalLinearEstimate ζ a - causalLinearEstimate (fun k j ↦ ζ k j + θ k j) h‖ ^ 2) ∧
    ‖causalLinearEstimate ζ a -
        causalLinearEstimate (fun k j ↦ ζ k j + θ k j) (optSpecCharSignal a b phi)‖ ^ 2 =
      optMSESignal a b phi := by
  have ht := theorem_3_1_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
  have hopt_l1 := summable_norm_optSpecCharSignal a b phi hb_l1 hphi_l1 ha.1
  refine ⟨fun h hh ↦ ?_, ?_⟩
  · rw [causalLinearEstimate_mse_eq_meanSquareError ζ θ R_ζ R_θ f g huncorr hcorr_ζ hcorr_θ
      hspec_ζ hspec_θ hf_bdd hg_bdd ha.1 hh]
    exact ht.1 h hh
  · rw [causalLinearEstimate_mse_eq_meanSquareError ζ θ R_ζ R_θ f g huncorr hcorr_ζ hcorr_θ
      hspec_ζ hspec_θ hf_bdd hg_bdd ha.1 hopt_l1]
    exact ht.2.1

/-- **Theorem 3.1 (Stochastic `L₂(P)` noise-factorized form)**:
`optSpecCharNoise a b psi` minimizes the `L₂(P)` squared filtering error
`‖causalLinearEstimate ζ a - causalLinearEstimate (ζ + θ) h‖²` with minimum `optMSENoise a b psi`.
-/
theorem theorem_3_1_stochastic_noise {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ θ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P)
    (R_ζ R_θ : ℤ → (SeqL2 →L[ℂ] SeqL2))
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (huncorr : ∀ (l j : ℤ) (k n : ℕ), inner ℂ (θ n j) (ζ k l) = 0)
    (hcorr_ζ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R_ζ (l - j) (seqBasis n)))
    (hcorr_θ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (θ n j) (θ k l) = inner ℂ (seqBasis k) (R_θ (l - j) (seqBasis n)))
    (hspec_ζ : HasSpectralDensity R_ζ f) (hspec_θ : HasSpectralDensity R_θ g)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C) (hg_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖g lam‖ ≤ C)
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      optMSENoise a b psi ≤
        ‖causalLinearEstimate ζ a - causalLinearEstimate (fun k j ↦ ζ k j + θ k j) h‖ ^ 2) ∧
    ‖causalLinearEstimate ζ a -
        causalLinearEstimate (fun k j ↦ ζ k j + θ k j) (optSpecCharNoise a b psi)‖ ^ 2 =
      optMSENoise a b psi := by
  have ht := theorem_3_1_noise hfg hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
  have hopt_l1 : Summable (fun j : ℕ ↦ ‖optSpecCharNoise a b psi j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      (ha.1.add (summable_norm_optSpecCharSignal a b psi hb_l1 hpsi_l1 ha.1))
  refine ⟨fun h hh ↦ ?_, ?_⟩
  · rw [causalLinearEstimate_mse_eq_meanSquareError ζ θ R_ζ R_θ f g huncorr hcorr_ζ hcorr_θ
      hspec_ζ hspec_θ hf_bdd hg_bdd ha.1 hh]
    exact ht.1 h hh
  · rw [causalLinearEstimate_mse_eq_meanSquareError ζ θ R_ζ R_θ f g huncorr hcorr_ζ hcorr_θ
      hspec_ζ hspec_θ hf_bdd hg_bdd ha.1 hopt_l1]
    exact ht.2.1

end Papers.arxiv_2511_00990
