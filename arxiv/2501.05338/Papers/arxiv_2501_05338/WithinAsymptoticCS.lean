module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Wei Zhao, "Comparing
   latent inequality with ordinal data", arXiv:2501.05338 (v1),
   https://arxiv.org/abs/2501.05338, DOI: https://doi.org/10.1093/ectj/utac030. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05338.AsymptoticCS

/-!
# Asymptotic Coverage of Within-Group Inner Confidence Sets (Theorems 3.2 and 3.3)

This module formalizes the continuous-mapping asymptotic distributions (`\label{eqn:Thatjk-asy}`
and `\label{eqn:That-abs-asy}`) and the asymptotic validity theorems for Methods 3.2 and 3.3:

- **Theorem 3.2 (`\label{res:CS-within-fixed}`)**: $\liminf_{k \to \infty}
  P(\hat{\mathcal{T}}_{Xj} \times \hat{\mathcal{T}}_{Yk} \subseteq \mathcal{T}_{Xj} \times
  \mathcal{T}_{Yk}) \ge 1 - \alpha$ for within-group interquantile range comparisons at a fixed
  category pair $j < k$.
- **Theorem 3.3 (`\label{res:CS-within-all}`)**: $\liminf_{k \to \infty} P(\hat{\mathcal{T}}
  \subseteq \mathcal{T}) \ge 1 - \alpha$ for uniform within-group interquantile range comparisons
  across all category pairs $j < k$.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp

namespace Papers.arxiv_2501_05338

@[expose] public section

section Helpers

/-- Sandwich helper: if $P(B_k) \to l$, $P(G_k^c) \to 0$, $G_k$ is measurable, and
$G_k \cap A_k = G_k \cap B_k$ for all $k$, then $P(A_k) \to l$. -/
lemma tendsto_measureReal_of_good_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B G : ℕ → Set Ω} {l : ℝ}
    (hB : Tendsto (fun k ↦ P.real (B k)) atTop (𝓝 l))
    (hGc : Tendsto (fun k ↦ P.real (G k)ᶜ) atTop (𝓝 0))
    (hGm : ∀ k, MeasurableSet (G k))
    (hAB : ∀ k, G k ∩ A k = G k ∩ B k) :
    Tendsto (fun k ↦ P.real (A k)) atTop (𝓝 l) := by
  have hdiff : Tendsto (fun k ↦ P.real (A k) - P.real (B k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hGc.neg) hGc (fun k ↦ ?_) (fun k ↦ ?_)
    · have hAsplit : P.real (A k) = P.real (A k ∩ G k) + P.real (A k \ G k) :=
        (measureReal_inter_add_sdiff (hGm k)).symm
      have hBsplit : P.real (B k) = P.real (B k ∩ G k) + P.real (B k \ G k) :=
        (measureReal_inter_add_sdiff (hGm k)).symm
      have hAG_eq : P.real (A k ∩ G k) = P.real (B k ∩ G k) := by
        congr 1
        simpa only [Set.inter_comm] using hAB k
      have hBGc : P.real (B k \ G k) ≤ P.real (G k)ᶜ :=
        measureReal_mono (Set.sdiff_subset_compl (B k) (G k))
      have h0A : 0 ≤ P.real (A k \ G k) := measureReal_nonneg
      linarith
    · have hAsplit : P.real (A k) = P.real (A k ∩ G k) + P.real (A k \ G k) :=
        (measureReal_inter_add_sdiff (hGm k)).symm
      have hBsplit : P.real (B k) = P.real (B k ∩ G k) + P.real (B k \ G k) :=
        (measureReal_inter_add_sdiff (hGm k)).symm
      have hAG_eq : P.real (A k ∩ G k) = P.real (B k ∩ G k) := by
        congr 1
        simpa only [Set.inter_comm] using hAB k
      have hAGc : P.real (A k \ G k) ≤ P.real (G k)ᶜ :=
        measureReal_mono (Set.sdiff_subset_compl (A k) (G k))
      have h0B : 0 ≤ P.real (B k \ G k) := measureReal_nonneg
      linarith
  simpa using hdiff.add hB

/-- Helper: $\hat{\mathbf{\Sigma}}_{X, aa} > \Sigma_{X, aa} / 2$ holds simultaneously for all
$a \in \{0, \dots, J - 2\}$ with probability tending to $1$. -/
lemma tendsto_bad_diagX (M : OrdinalAsymptoticModel) :
    Tendsto (fun k ↦ M.P.real {ω | ¬ ∀ a : Fin (M.J - 1),
      M.SigmaX a a / 2 < M.SigmahatX k ω a a}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
      (tendstoInMeasure_iff_measureReal_norm.mp (M.hcovX a a)) (M.SigmaX a a / 2)
        (half_pos (M.hSigmaX_pos a)))
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
  have hsub : {ω | ¬ ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a} ⊆
      ⋃ a : Fin (M.J - 1), {ω | M.SigmaX a a / 2 ≤ ‖M.SigmahatX k ω a a - M.SigmaX a a‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, not_forall] at hω
    rcases hω with ⟨a, ha⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_comm]
    exact (le_abs_self _).trans' (by linarith [not_lt.mp ha])
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

/-- Helper: $\hat{\mathbf{\Sigma}}_{Y, aa} > \Sigma_{Y, aa} / 2$ holds simultaneously for all
$a \in \{0, \dots, J - 2\}$ with probability tending to $1$. -/
lemma tendsto_bad_diagY (M : OrdinalAsymptoticModel) :
    Tendsto (fun k ↦ M.P.real {ω | ¬ ∀ a : Fin (M.J - 1),
      M.SigmaY a a / 2 < M.SigmahatY k ω a a}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
      (tendstoInMeasure_iff_measureReal_norm.mp (M.hcovY a a)) (M.SigmaY a a / 2)
        (half_pos (M.hSigmaY_pos a)))
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
  have hsub : {ω | ¬ ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a} ⊆
      ⋃ a : Fin (M.J - 1), {ω | M.SigmaY a a / 2 ≤ ‖M.SigmahatY k ω a a - M.SigmaY a a‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, not_forall] at hω
    rcases hω with ⟨a, ha⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_comm]
    exact (le_abs_self _).trans' (by linarith [not_lt.mp ha])
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

end Helpers

/-! ### Continuous-Mapping Limits for Within-Group Extreme $t$-Statistics -/

section WithinTStatLimits

variable (M : OrdinalAsymptoticModel)

/-- Continuous-mapping + Slutsky limit (`\label{eqn:Thatjk-asy}`):
$\Phi(\max\{-g_{X, a}, g_{X, b}\}) \xrightarrow{d} \Phi(\max\{(-\mathbf{D}_X \mathbf{W})_a,
(\mathbf{D}_X \mathbf{W})_b\})$. -/
theorem phiPairMaxRegStudentX_tendstoInDistribution (a b : Fin (M.J - 1)) :
    TendstoInDistribution
      (fun k ω ↦ stdNormalCdf (max
        (-(regStudentX M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (c.1 + 1) ω - M.FX (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatX k ω c c) a))
        (regStudentX M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (c.1 + 1) ω - M.FX (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatX k ω c c) b)))
      atTop (limitPhiPairMaxX M a b) (fun _ ↦ M.P) (multivariateGaussian 0 M.SigmaX) := by
  let g : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) → ℝ :=
    fun p ↦ stdNormalCdf (max (-(regStudentX M p.1 (toLp 2 p.2) a))
      (regStudentX M p.1 (toLp 2 p.2) b))
  have hlift : Continuous (fun p : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) ↦
      (p.1, (EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm p.2)) :=
    continuous_fst.prodMk
      ((EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm.continuous.comp continuous_snd)
  have hg_cont : Continuous g :=
    stdNormalCdf_continuous.comp
      (((continuous_regStudentX M a).comp hlift).neg.max
        ((continuous_regStudentX M b).comp hlift))
  have hlim_eq : g ∘ (fun w : EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      (w, fun c : Fin (M.J - 1) ↦ M.SigmaX c c)) = limitPhiPairMaxX M a b := by
    ext w
    dsimp only [Function.comp_apply, g]
    rw [limitPhiPairMaxX_def, regStudentX_def, regStudentX_def]
    have ha : M.SigmaX a a / 2 ≤ M.SigmaX a a := half_le_self (M.hSigmaX_pos a).le
    have hb : M.SigmaX b b / 2 ≤ M.SigmaX b b := half_le_self (M.hSigmaX_pos b).le
    rw [max_eq_left ha, max_eq_left hb]
  rw [← hlim_eq]
  refine M.hnormX.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    (diagSigmahatX_tendstoInMeasure M) fun k ↦ ?_
  exact (measurable_pi_iff.mpr fun c ↦ M.hSigmahatX_meas k c c).aemeasurable

/-- Continuous-mapping + Slutsky limit (`\label{eqn:Thatjk-asy}`):
$\Phi(\max\{g_{Y, a}, -g_{Y, b}\}) \xrightarrow{d} \Phi(\max\{(\mathbf{D}_Y \mathbf{M})_a,
(-\mathbf{D}_Y \mathbf{M})_b\})$. -/
theorem phiPairMaxRegStudentY_tendstoInDistribution (a b : Fin (M.J - 1)) :
    TendstoInDistribution
      (fun k ω ↦ stdNormalCdf (max
        (regStudentY M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (c.1 + 1) ω - M.FY (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatY k ω c c) a)
        (-(regStudentY M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (c.1 + 1) ω - M.FY (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatY k ω c c) b))))
      atTop (limitPhiPairMaxY M a b) (fun _ ↦ M.P) (multivariateGaussian 0 M.SigmaY) := by
  let g : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) → ℝ :=
    fun p ↦ stdNormalCdf (max (regStudentY M p.1 (toLp 2 p.2) a)
      (-(regStudentY M p.1 (toLp 2 p.2) b)))
  have hlift : Continuous (fun p : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) ↦
      (p.1, (EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm p.2)) :=
    continuous_fst.prodMk
      ((EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm.continuous.comp continuous_snd)
  have hg_cont : Continuous g :=
    stdNormalCdf_continuous.comp
      (((continuous_regStudentY M a).comp hlift).max
        ((continuous_regStudentY M b).comp hlift).neg)
  have hlim_eq : g ∘ (fun m : EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      (m, fun c : Fin (M.J - 1) ↦ M.SigmaY c c)) = limitPhiPairMaxY M a b := by
    ext m
    dsimp only [Function.comp_apply, g]
    rw [limitPhiPairMaxY_def, regStudentY_def, regStudentY_def]
    have ha : M.SigmaY a a / 2 ≤ M.SigmaY a a := half_le_self (M.hSigmaY_pos a).le
    have hb : M.SigmaY b b / 2 ≤ M.SigmaY b b := half_le_self (M.hSigmaY_pos b).le
    rw [max_eq_left ha, max_eq_left hb]
  rw [← hlim_eq]
  refine M.hnormY.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    (diagSigmahatY_tendstoInMeasure M) fun k ↦ ?_
  exact (measurable_pi_iff.mpr fun c ↦ M.hSigmahatY_meas k c c).aemeasurable

/-- Continuous-mapping + Slutsky limit (`\label{eqn:That-abs-asy}`):
$\Phi(\max_a |g_{X, a}|) \xrightarrow{d} \Phi(\max(|\mathbf{D}_X \mathbf{W}|))$. -/
theorem phiAbsMaxRegStudentX_tendstoInDistribution :
    TendstoInDistribution
      (fun k ω ↦ stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        fun a ↦ |regStudentX M
          (toLp 2 fun b : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)))
          (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatX k ω b b) a|))
      atTop (limitPhiAbsMaxX M) (fun _ ↦ M.P) (multivariateGaussian 0 M.SigmaX) := by
  let g : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) → ℝ :=
    fun p ↦ stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
      fun a ↦ |regStudentX M p.1 (toLp 2 p.2) a|)
  have hg_cont : Continuous g :=
    stdNormalCdf_continuous.comp
      (continuous_finset_sup' _ _ fun a _ ↦
        ((continuous_regStudentX M a).comp
          (continuous_fst.prodMk
            ((EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm.continuous.comp
              continuous_snd))).abs)
  have hlim_eq : g ∘ (fun w : EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      (w, fun a : Fin (M.J - 1) ↦ M.SigmaX a a)) = limitPhiAbsMaxX M := by
    ext w
    dsimp only [Function.comp_apply, g]
    rw [limitPhiAbsMaxX_def]
    simp_rw [regStudentX_def]
    congr 2
    ext a
    have hle : M.SigmaX a a / 2 ≤ M.SigmaX a a := half_le_self (M.hSigmaX_pos a).le
    rw [max_eq_left hle]
  rw [← hlim_eq]
  refine M.hnormX.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    (diagSigmahatX_tendstoInMeasure M) fun k ↦ ?_
  exact (measurable_pi_iff.mpr fun a ↦ M.hSigmahatX_meas k a a).aemeasurable

/-- Continuous-mapping + Slutsky limit (`\label{eqn:That-abs-asy}`):
$\Phi(\max_a |g_{Y, a}|) \xrightarrow{d} \Phi(\max(|\mathbf{D}_Y \mathbf{M}|))$. -/
theorem phiAbsMaxRegStudentY_tendstoInDistribution :
    TendstoInDistribution
      (fun k ω ↦ stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        fun a ↦ |regStudentY M
          (toLp 2 fun b : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)))
          (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatY k ω b b) a|))
      atTop (limitPhiAbsMaxY M) (fun _ ↦ M.P) (multivariateGaussian 0 M.SigmaY) := by
  let g : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) → ℝ :=
    fun p ↦ stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
      fun a ↦ |regStudentY M p.1 (toLp 2 p.2) a|)
  have hg_cont : Continuous g :=
    stdNormalCdf_continuous.comp
      (continuous_finset_sup' _ _ fun a _ ↦
        ((continuous_regStudentY M a).comp
          (continuous_fst.prodMk
            ((EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm.continuous.comp
              continuous_snd))).abs)
  have hlim_eq : g ∘ (fun m : EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      (m, fun a : Fin (M.J - 1) ↦ M.SigmaY a a)) = limitPhiAbsMaxY M := by
    ext m
    dsimp only [Function.comp_apply, g]
    rw [limitPhiAbsMaxY_def]
    simp_rw [regStudentY_def]
    congr 2
    ext a
    have hle : M.SigmaY a a / 2 ≤ M.SigmaY a a := half_le_self (M.hSigmaY_pos a).le
    rw [max_eq_left hle]
  rw [← hlim_eq]
  refine M.hnormY.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    (diagSigmahatY_tendstoInMeasure M) fun k ↦ ?_
  exact (measurable_pi_iff.mpr fun a ↦ M.hSigmahatY_meas k a a).aemeasurable

end WithinTStatLimits

/-! ### Theorem 3.2: Fixed-Pair Within-Group Inner CS -/

section Theorem32

variable (M : OrdinalAsymptoticModel)

/-- Joint asymptotic coverage of the four confidence limits in Method 3.2
(`\label{meth:CS-within-fixed}`): under Assumptions 3.1 and 3.2, for a fixed pair $a < b$
($j = a + 1 < k = b + 1$),
$$P(\hat{C}_{X(j)}^U \ge F_X(j),\, \hat{C}_{X(k)}^L \le F_X(k),\,
\hat{C}_{Y(j)}^L \le F_Y(j),\, \hat{C}_{Y(k)}^U \ge F_Y(k)) \to (\sqrt{1-\alpha})^2.$$ -/
theorem asymptotic_coverage_innerCSWithinFixed (a b : Fin (M.J - 1))
    {α tildeα tildeβ : ℝ}
    (htildeα0 : 0 < tildeα) (htildeα1 : tildeα < 1)
    (htildeβ0 : 0 < tildeβ) (htildeβ1 : tildeβ < 1)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | limitPhiPairMaxX M a b w ≤ 1 - tildeα} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiPairMaxY M a b m ≤ 1 - tildeβ} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiPairMaxX M a b)) {1 - tildeα} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiPairMaxY M a b)) {1 - tildeβ} = 0) :
    Tendsto
      (fun k ↦ M.P.real {ω |
        (M.FX (a.1 + 1) ≤
          M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
            Real.sqrt (M.SigmahatX k ω a a / M.nX k) ∧
         M.FhatX k (b.1 + 1) ω - stdNormalQuantile (1 - tildeα) *
            Real.sqrt (M.SigmahatX k ω b b / M.nX k) ≤ M.FX (b.1 + 1)) ∧
        (M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
            Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
         M.FY (b.1 + 1) ≤
          M.FhatY k (b.1 + 1) ω + stdNormalQuantile (1 - tildeβ) *
            Real.sqrt (M.SigmahatY k ω b b / M.nY k))})
      atTop (𝓝 (Real.sqrt (1 - α) * Real.sqrt (1 - α))) := by
  let SX_reg : ℕ → M.Ω → ℝ := fun k ω ↦ stdNormalCdf (max
    (-(regStudentX M
      (toLp 2 fun c : Fin (M.J - 1) ↦
        Real.sqrt (M.nX k) * (M.FhatX k (c.1 + 1) ω - M.FX (c.1 + 1)))
      (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatX k ω c c) a))
    (regStudentX M
      (toLp 2 fun c : Fin (M.J - 1) ↦
        Real.sqrt (M.nX k) * (M.FhatX k (c.1 + 1) ω - M.FX (c.1 + 1)))
      (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatX k ω c c) b))
  let SY_reg : ℕ → M.Ω → ℝ := fun k ω ↦ stdNormalCdf (max
    (regStudentY M
      (toLp 2 fun c : Fin (M.J - 1) ↦
        Real.sqrt (M.nY k) * (M.FhatY k (c.1 + 1) ω - M.FY (c.1 + 1)))
      (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatY k ω c c) a)
    (-(regStudentY M
      (toLp 2 fun c : Fin (M.J - 1) ↦
        Real.sqrt (M.nY k) * (M.FhatY k (c.1 + 1) ω - M.FY (c.1 + 1)))
      (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatY k ω c c) b)))
  have hSX_lim : Tendsto (fun k ↦ M.P.real {ω | SX_reg k ω ≤ 1 - tildeα}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    rw [← hqX]
    exact tendsto_measureReal_Iic_of_tendstoInDistribution
      (phiPairMaxRegStudentX_tendstoInDistribution M a b) hcontX
  have hSY_lim : Tendsto (fun k ↦ M.P.real {ω | SY_reg k ω ≤ 1 - tildeβ}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    rw [← hqY]
    exact tendsto_measureReal_Iic_of_tendstoInDistribution
      (phiPairMaxRegStudentY_tendstoInDistribution M a b) hcontY
  have hPX_lim : Tendsto (fun k ↦ M.P.real {ω |
      M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
        Real.sqrt (M.SigmahatX k ω a a / M.nX k) ∧
      M.FhatX k (b.1 + 1) ω - stdNormalQuantile (1 - tildeα) *
        Real.sqrt (M.SigmahatX k ω b b / M.nX k) ≤ M.FX (b.1 + 1)}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    refine tendsto_measureReal_of_good_event
      (G := fun k ↦ {ω | ∀ c : Fin (M.J - 1), M.SigmaX c c / 2 < M.SigmahatX k ω c c})
      hSX_lim (tendsto_bad_diagX M) (fun k ↦ ?_) (fun k ↦ ?_)
    · have heqG : {ω | ∀ c : Fin (M.J - 1), M.SigmaX c c / 2 < M.SigmahatX k ω c c} =
          ⋂ c : Fin (M.J - 1), {ω | M.SigmaX c c / 2 < M.SigmahatX k ω c c} := by
        ext ω
        simp
      rw [heqG]
      exact MeasurableSet.iInter fun c ↦
        measurableSet_lt measurable_const (M.hSigmahatX_meas k c c)
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hgood
      have hn_pos : (0 : ℝ) < M.nX k := Nat.cast_pos.mpr (M.hnX_pos k)
      have hreg_a : regStudentX M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (c.1 + 1) ω - M.FX (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatX k ω c c) a = tStatX M k a ω := by
        rw [regStudentX_def, tStatX_def]
        dsimp only
        rw [max_eq_left (hgood a).le]
      have hreg_b : regStudentX M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (c.1 + 1) ω - M.FX (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatX k ω c c) b = tStatX M k b ω := by
        rw [regStudentX_def, tStatX_def]
        dsimp only
        rw [max_eq_left (hgood b).le]
      have hSX_eq : SX_reg k ω = stdNormalCdf (pairMaxTStatX M a b k ω) := by
        dsimp only [SX_reg]
        rw [pairMaxTStatX_def, hreg_a, hreg_b]
      rw [hSX_eq, stdNormalCdf_le_iff (sub_pos.mpr htildeα1) (sub_lt_self 1 htildeα0),
        pairMaxTStatX_def, max_le_iff, neg_le]
      have hsa : 0 < Real.sqrt (M.SigmahatX k ω a a) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaX_pos a)) (hgood a))
      have hsb : 0 < Real.sqrt (M.SigmahatX k ω b b) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaX_pos b)) (hgood b))
      rw [tStatX_def, tStatX_def, le_div_iff₀ hsa, div_le_iff₀ hsb,
        Real.sqrt_div (lt_trans (half_pos (M.hSigmaX_pos a)) (hgood a)).le,
        Real.sqrt_div (lt_trans (half_pos (M.hSigmaX_pos b)) (hgood b)).le]
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · have hmul := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg (M.nX k))
          have hcancel : Real.sqrt (M.nX k) *
              (M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
                (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k))) =
              Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) +
                Real.sqrt (M.nX k) * M.FX (a.1 + 1) +
                stdNormalQuantile (1 - tildeα) * Real.sqrt (M.SigmahatX k ω a a) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
        · have hmul := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (M.nX k))
          have hcancel : Real.sqrt (M.nX k) *
              (M.FhatX k (b.1 + 1) ω - stdNormalQuantile (1 - tildeα) *
                (Real.sqrt (M.SigmahatX k ω b b) / Real.sqrt (M.nX k))) =
              Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)) +
                Real.sqrt (M.nX k) * M.FX (b.1 + 1) -
                stdNormalQuantile (1 - tildeα) * Real.sqrt (M.SigmahatX k ω b b) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · have hdiv := div_le_div_of_nonneg_right ha (Real.sqrt_nonneg (M.nX k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : (-stdNormalQuantile (1 - tildeα)) * Real.sqrt (M.SigmahatX k ω a a) /
              Real.sqrt (M.nX k) =
              -(stdNormalQuantile (1 - tildeα) *
                (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k))) := by ring
          linarith
        · have hdiv := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (M.nX k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : stdNormalQuantile (1 - tildeα) * Real.sqrt (M.SigmahatX k ω b b) /
              Real.sqrt (M.nX k) =
              stdNormalQuantile (1 - tildeα) *
                (Real.sqrt (M.SigmahatX k ω b b) / Real.sqrt (M.nX k)) := by ring
          linarith
  have hPY_lim : Tendsto (fun k ↦ M.P.real {ω |
      M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
        Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
      M.FY (b.1 + 1) ≤ M.FhatY k (b.1 + 1) ω + stdNormalQuantile (1 - tildeβ) *
        Real.sqrt (M.SigmahatY k ω b b / M.nY k)}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    refine tendsto_measureReal_of_good_event
      (G := fun k ↦ {ω | ∀ c : Fin (M.J - 1), M.SigmaY c c / 2 < M.SigmahatY k ω c c})
      hSY_lim (tendsto_bad_diagY M) (fun k ↦ ?_) (fun k ↦ ?_)
    · have heqG : {ω | ∀ c : Fin (M.J - 1), M.SigmaY c c / 2 < M.SigmahatY k ω c c} =
          ⋂ c : Fin (M.J - 1), {ω | M.SigmaY c c / 2 < M.SigmahatY k ω c c} := by
        ext ω
        simp
      rw [heqG]
      exact MeasurableSet.iInter fun c ↦
        measurableSet_lt measurable_const (M.hSigmahatY_meas k c c)
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hgood
      have hn_pos : (0 : ℝ) < M.nY k := Nat.cast_pos.mpr (M.hnY_pos k)
      have hreg_a : regStudentY M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (c.1 + 1) ω - M.FY (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatY k ω c c) a = tStatY M k a ω := by
        rw [regStudentY_def, tStatY_def]
        dsimp only
        rw [max_eq_left (hgood a).le]
      have hreg_b : regStudentY M
          (toLp 2 fun c : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (c.1 + 1) ω - M.FY (c.1 + 1)))
          (toLp 2 fun c : Fin (M.J - 1) ↦ M.SigmahatY k ω c c) b = tStatY M k b ω := by
        rw [regStudentY_def, tStatY_def]
        dsimp only
        rw [max_eq_left (hgood b).le]
      have hSY_eq : SY_reg k ω = stdNormalCdf (pairMaxTStatY M a b k ω) := by
        dsimp only [SY_reg]
        rw [pairMaxTStatY_def, hreg_a, hreg_b]
      rw [hSY_eq, stdNormalCdf_le_iff (sub_pos.mpr htildeβ1) (sub_lt_self 1 htildeβ0),
        pairMaxTStatY_def, max_le_iff, neg_le]
      have hsa : 0 < Real.sqrt (M.SigmahatY k ω a a) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaY_pos a)) (hgood a))
      have hsb : 0 < Real.sqrt (M.SigmahatY k ω b b) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaY_pos b)) (hgood b))
      rw [tStatY_def, tStatY_def, div_le_iff₀ hsa, le_div_iff₀ hsb,
        Real.sqrt_div (lt_trans (half_pos (M.hSigmaY_pos a)) (hgood a)).le,
        Real.sqrt_div (lt_trans (half_pos (M.hSigmaY_pos b)) (hgood b)).le]
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · have hmul := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg (M.nY k))
          have hcancel : Real.sqrt (M.nY k) *
              (M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
                (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k))) =
              Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1)) +
                Real.sqrt (M.nY k) * M.FY (a.1 + 1) -
                stdNormalQuantile (1 - tildeβ) * Real.sqrt (M.SigmahatY k ω a a) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
        · have hmul := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (M.nY k))
          have hcancel : Real.sqrt (M.nY k) *
              (M.FhatY k (b.1 + 1) ω + stdNormalQuantile (1 - tildeβ) *
                (Real.sqrt (M.SigmahatY k ω b b) / Real.sqrt (M.nY k))) =
              Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)) +
                Real.sqrt (M.nY k) * M.FY (b.1 + 1) +
                stdNormalQuantile (1 - tildeβ) * Real.sqrt (M.SigmahatY k ω b b) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · have hdiv := div_le_div_of_nonneg_right ha (Real.sqrt_nonneg (M.nY k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : stdNormalQuantile (1 - tildeβ) * Real.sqrt (M.SigmahatY k ω a a) /
              Real.sqrt (M.nY k) =
              stdNormalQuantile (1 - tildeβ) *
                (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k)) := by ring
          linarith
        · have hdiv := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (M.nY k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : (-stdNormalQuantile (1 - tildeβ)) * Real.sqrt (M.SigmahatY k ω b b) /
              Real.sqrt (M.nY k) =
              -(stdNormalQuantile (1 - tildeβ) *
                (Real.sqrt (M.SigmahatY k ω b b) / Real.sqrt (M.nY k))) := by ring
          linarith
  have hprod : ∀ k, M.P.real {ω |
      (M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
        Real.sqrt (M.SigmahatX k ω a a / M.nX k) ∧
       M.FhatX k (b.1 + 1) ω - stdNormalQuantile (1 - tildeα) *
        Real.sqrt (M.SigmahatX k ω b b / M.nX k) ≤ M.FX (b.1 + 1)) ∧
      (M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
        Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
       M.FY (b.1 + 1) ≤ M.FhatY k (b.1 + 1) ω + stdNormalQuantile (1 - tildeβ) *
        Real.sqrt (M.SigmahatY k ω b b / M.nY k))} =
      M.P.real {ω |
        M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k) ∧
        M.FhatX k (b.1 + 1) ω - stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω b b / M.nX k) ≤ M.FX (b.1 + 1)} *
      M.P.real {ω |
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
        M.FY (b.1 + 1) ≤ M.FhatY k (b.1 + 1) ω + stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω b b / M.nY k)} := by
    intro k
    let SX_set : Set ((Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ)) :=
      {p | M.FX (a.1 + 1) ≤ p.1 a + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (p.2 a / M.nX k) ∧
        p.1 b - stdNormalQuantile (1 - tildeα) *
          Real.sqrt (p.2 b / M.nX k) ≤ M.FX (b.1 + 1)}
    let SY_set : Set ((Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ)) :=
      {p | p.1 a - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (p.2 a / M.nY k) ≤ M.FY (a.1 + 1) ∧
        M.FY (b.1 + 1) ≤ p.1 b + stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (p.2 b / M.nY k)}
    have hSX_m : MeasurableSet SX_set :=
      (measurableSet_le measurable_const
        (((measurable_pi_apply a).comp measurable_fst).add (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_pi_apply a).comp measurable_snd).div_const _))))).inter
      (measurableSet_le
        (((measurable_pi_apply b).comp measurable_fst).sub (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_pi_apply b).comp measurable_snd).div_const _))))
        measurable_const)
    have hSY_m : MeasurableSet SY_set :=
      (measurableSet_le
        (((measurable_pi_apply a).comp measurable_fst).sub (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_pi_apply a).comp measurable_snd).div_const _))))
        measurable_const).inter
      (measurableSet_le measurable_const
        (((measurable_pi_apply b).comp measurable_fst).add (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_pi_apply b).comp measurable_snd).div_const _)))))
    have hind := M.hindep_XY k _ _ ⟨SX_set, hSX_m, rfl⟩ ⟨SY_set, hSY_m, rfl⟩
    have hind' : M.P
        ((fun ω ↦ (fun c ↦ M.FhatX k (c.1 + 1) ω, fun c ↦ M.SigmahatX k ω c c)) ⁻¹' SX_set ∩
         (fun ω ↦ (fun c ↦ M.FhatY k (c.1 + 1) ω, fun c ↦ M.SigmahatY k ω c c)) ⁻¹' SY_set) =
        M.P ((fun ω ↦ (fun c ↦ M.FhatX k (c.1 + 1) ω,
          fun c ↦ M.SigmahatX k ω c c)) ⁻¹' SX_set) *
        M.P ((fun ω ↦ (fun c ↦ M.FhatY k (c.1 + 1) ω,
          fun c ↦ M.SigmahatY k ω c c)) ⁻¹' SY_set) := by
      simpa [Kernel.const_apply] using hind
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    congr 1
  simpa only [hprod] using hPX_lim.mul hPY_lim

/-- **Theorem 3.2 (`\label{res:CS-within-fixed}`, final lower bound)**: under Assumptions 3.1
and 3.2, for $\alpha \le 1$ and any fixed pair $a < b$ ($j = a + 1 < k = b + 1$), the inner CS
from Method 3.2 satisfies
$$\liminf_{n \to \infty} P(\hat{\mathcal{T}}_{Xj} \times \hat{\mathcal{T}}_{Yk} \subseteq
\mathcal{T}_{Xj} \times \mathcal{T}_{Yk}) \ge 1 - \alpha.$$ -/
theorem liminf_innerCSWithinFixed_subset (M₀ : OrdinalThresholdModel)
    (hFX : ∀ c : Fin (M.J - 1), M₀.ordinalCdfX (c.1 + 1) = M.FX (c.1 + 1))
    (hFY : ∀ c : Fin (M.J - 1), M₀.ordinalCdfY (c.1 + 1) = M.FY (c.1 + 1))
    (a b : Fin (M.J - 1))
    {α tildeα tildeβ : ℝ} (hα : α ≤ 1)
    (htildeα0 : 0 < tildeα) (htildeα1 : tildeα < 1)
    (htildeβ0 : 0 < tildeβ) (htildeβ1 : tildeβ < 1)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | limitPhiPairMaxX M a b w ≤ 1 - tildeα} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiPairMaxY M a b m ≤ 1 - tildeβ} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiPairMaxX M a b)) {1 - tildeα} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiPairMaxY M a b)) {1 - tildeβ} = 0) :
    1 - α ≤ Filter.liminf (fun k ↦ M.P.real {ω |
      innerCSWithinFixed
        (M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k))
        (M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k))
        (M.FhatY k (b.1 + 1) ω + stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω b b / M.nY k))
        (M.FhatX k (b.1 + 1) ω - stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω b b / M.nX k)) ⊆
      Set.Ioc (M₀.ordinalCdfX (a.1 + 1)) (M₀.ordinalCdfY (a.1 + 1)) ×ˢ
        Set.Ioc (M₀.ordinalCdfY (b.1 + 1)) (M₀.ordinalCdfX (b.1 + 1))})
      atTop := by
  have hjoint := asymptotic_coverage_innerCSWithinFixed M a b
    htildeα0 htildeα1 htildeβ0 htildeβ1 hqX hqY hcontX hcontY
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hα)] at hjoint
  rw [← hjoint.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
    (Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg))
    (Filter.isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun _ ↦ measureReal_le_one)).isCoboundedUnder_ge
  refine measureReal_mono fun ω hω ↦ ?_
  exact innerCSWithinFixed_subset M₀ (a.1 + 1) (b.1 + 1)
    ((hFX a).symm ▸ hω.1.1) ((hFY a).symm ▸ hω.2.1)
    ((hFY b).symm ▸ hω.2.2) ((hFX b).symm ▸ hω.1.2)

end Theorem32

/-! ### Theorem 3.3: Uniform Within-Group Inner CS Across All Categories -/

section Theorem33

variable (M : OrdinalAsymptoticModel)

/-- Joint asymptotic coverage of the two-sided simultaneous confidence bands in Method 3.3
(`\label{meth:CS-within-all}`): under Assumptions 3.1 and 3.2,
$$P\bigl((\forall j,\, \hat{C}_{X(j)}^L \le F_X(j) \le \hat{C}_{X(j)}^U) \wedge
(\forall j,\, \hat{C}_{Y(j)}^L \le F_Y(j) \le \hat{C}_{Y(j)}^U)\bigr) \to (\sqrt{1-\alpha})^2.$$ -/
theorem asymptotic_coverage_innerCSWithinAll {α tildeα tildeβ : ℝ}
    (htildeα0 : 0 < tildeα) (htildeα2 : tildeα < 2)
    (htildeβ0 : 0 < tildeβ) (htildeβ2 : tildeβ < 2)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | limitPhiAbsMaxX M w ≤ 1 - tildeα / 2} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiAbsMaxY M m ≤ 1 - tildeβ / 2} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiAbsMaxX M)) {1 - tildeα / 2} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiAbsMaxY M)) {1 - tildeβ / 2} = 0) :
    Tendsto
      (fun k ↦ M.P.real {ω |
        (∀ a : Fin (M.J - 1),
          M.FhatX k (a.1 + 1) ω - stdNormalQuantile (1 - tildeα / 2) *
            Real.sqrt (M.SigmahatX k ω a a / M.nX k) ≤ M.FX (a.1 + 1) ∧
          M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα / 2) *
            Real.sqrt (M.SigmahatX k ω a a / M.nX k)) ∧
        (∀ a : Fin (M.J - 1),
          M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ / 2) *
            Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
          M.FY (a.1 + 1) ≤ M.FhatY k (a.1 + 1) ω + stdNormalQuantile (1 - tildeβ / 2) *
            Real.sqrt (M.SigmahatY k ω a a / M.nY k))})
      atTop (𝓝 (Real.sqrt (1 - α) * Real.sqrt (1 - α))) := by
  let idx0 : Fin (M.J - 1) := ⟨0, by have := M.hJ; omega⟩
  let SX_reg : ℕ → M.Ω → ℝ := fun k ω ↦
    stdNormalCdf (Finset.univ.sup' ⟨idx0, Finset.mem_univ _⟩ fun a ↦
      |regStudentX M
        (toLp 2 fun b : Fin (M.J - 1) ↦
          Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)))
        (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatX k ω b b) a|)
  let SY_reg : ℕ → M.Ω → ℝ := fun k ω ↦
    stdNormalCdf (Finset.univ.sup' ⟨idx0, Finset.mem_univ _⟩ fun a ↦
      |regStudentY M
        (toLp 2 fun b : Fin (M.J - 1) ↦
          Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)))
        (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatY k ω b b) a|)
  have hSX_lim : Tendsto (fun k ↦ M.P.real {ω | SX_reg k ω ≤ 1 - tildeα / 2}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    rw [← hqX]
    exact tendsto_measureReal_Iic_of_tendstoInDistribution
      (phiAbsMaxRegStudentX_tendstoInDistribution M) hcontX
  have hSY_lim : Tendsto (fun k ↦ M.P.real {ω | SY_reg k ω ≤ 1 - tildeβ / 2}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    rw [← hqY]
    exact tendsto_measureReal_Iic_of_tendstoInDistribution
      (phiAbsMaxRegStudentY_tendstoInDistribution M) hcontY
  have hPX_lim : Tendsto (fun k ↦ M.P.real {ω | ∀ a : Fin (M.J - 1),
      M.FhatX k (a.1 + 1) ω - stdNormalQuantile (1 - tildeα / 2) *
        Real.sqrt (M.SigmahatX k ω a a / M.nX k) ≤ M.FX (a.1 + 1) ∧
      M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα / 2) *
        Real.sqrt (M.SigmahatX k ω a a / M.nX k)}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    refine tendsto_measureReal_of_good_event
      (G := fun k ↦ {ω | ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a})
      hSX_lim (tendsto_bad_diagX M) (fun k ↦ ?_) (fun k ↦ ?_)
    · have heqG : {ω | ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a} =
          ⋂ a : Fin (M.J - 1), {ω | M.SigmaX a a / 2 < M.SigmahatX k ω a a} := by
        ext ω
        simp
      rw [heqG]
      exact MeasurableSet.iInter fun a ↦
        measurableSet_lt measurable_const (M.hSigmahatX_meas k a a)
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hgood
      have hn_pos : (0 : ℝ) < M.nX k := Nat.cast_pos.mpr (M.hnX_pos k)
      have hreg_eq : ∀ a : Fin (M.J - 1),
          |regStudentX M
            (toLp 2 fun b : Fin (M.J - 1) ↦
              Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)))
            (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatX k ω b b) a| =
          |tStatX M k a ω| := by
        intro a
        rw [regStudentX_def, tStatX_def]
        dsimp only
        rw [max_eq_left (hgood a).le]
      have hSX_eq : SX_reg k ω = stdNormalCdf (absMaxTStatX M k ω) := by
        dsimp only [SX_reg]
        rw [absMaxTStatX_def]
        congr 1
        exact Finset.sup'_congr (s := Finset.univ) (t := Finset.univ) _ rfl fun a _ ↦ hreg_eq a
      rw [hSX_eq, stdNormalCdf_le_iff (by linarith) (by linarith), absMaxTStatX_def,
        Finset.sup'_le_iff ⟨idx0, Finset.mem_univ _⟩]
      simp only [Finset.mem_univ, forall_true_left, abs_le]
      refine forall_congr' fun a ↦ ?_
      have hsa : 0 < Real.sqrt (M.SigmahatX k ω a a) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaX_pos a)) (hgood a))
      rw [tStatX_def, le_div_iff₀ hsa, div_le_iff₀ hsa,
        Real.sqrt_div (lt_trans (half_pos (M.hSigmaX_pos a)) (hgood a)).le]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨?_, ?_⟩
        · have hmul := mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg (M.nX k))
          have hcancel : Real.sqrt (M.nX k) *
              (M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα / 2) *
                (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k))) =
              Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) +
                Real.sqrt (M.nX k) * M.FX (a.1 + 1) +
                stdNormalQuantile (1 - tildeα / 2) * Real.sqrt (M.SigmahatX k ω a a) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
        · have hmul := mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg (M.nX k))
          have hcancel : Real.sqrt (M.nX k) *
              (M.FhatX k (a.1 + 1) ω - stdNormalQuantile (1 - tildeα / 2) *
                (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k))) =
              Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) +
                Real.sqrt (M.nX k) * M.FX (a.1 + 1) -
                stdNormalQuantile (1 - tildeα / 2) * Real.sqrt (M.SigmahatX k ω a a) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
      · rintro ⟨hlo, hhi⟩
        refine ⟨?_, ?_⟩
        · have hdiv := div_le_div_of_nonneg_right hhi (Real.sqrt_nonneg (M.nX k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : stdNormalQuantile (1 - tildeα / 2) * Real.sqrt (M.SigmahatX k ω a a) /
              Real.sqrt (M.nX k) =
              stdNormalQuantile (1 - tildeα / 2) *
                (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k)) := by ring
          linarith
        · have hdiv := div_le_div_of_nonneg_right hlo (Real.sqrt_nonneg (M.nX k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : (-stdNormalQuantile (1 - tildeα / 2)) * Real.sqrt (M.SigmahatX k ω a a) /
              Real.sqrt (M.nX k) =
              -(stdNormalQuantile (1 - tildeα / 2) *
                (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k))) := by ring
          linarith
  have hPY_lim : Tendsto (fun k ↦ M.P.real {ω | ∀ a : Fin (M.J - 1),
      M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ / 2) *
        Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
      M.FY (a.1 + 1) ≤ M.FhatY k (a.1 + 1) ω + stdNormalQuantile (1 - tildeβ / 2) *
        Real.sqrt (M.SigmahatY k ω a a / M.nY k)}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    refine tendsto_measureReal_of_good_event
      (G := fun k ↦ {ω | ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a})
      hSY_lim (tendsto_bad_diagY M) (fun k ↦ ?_) (fun k ↦ ?_)
    · have heqG : {ω | ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a} =
          ⋂ a : Fin (M.J - 1), {ω | M.SigmaY a a / 2 < M.SigmahatY k ω a a} := by
        ext ω
        simp
      rw [heqG]
      exact MeasurableSet.iInter fun a ↦
        measurableSet_lt measurable_const (M.hSigmahatY_meas k a a)
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hgood
      have hn_pos : (0 : ℝ) < M.nY k := Nat.cast_pos.mpr (M.hnY_pos k)
      have hreg_eq : ∀ a : Fin (M.J - 1),
          |regStudentY M
            (toLp 2 fun b : Fin (M.J - 1) ↦
              Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)))
            (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatY k ω b b) a| =
          |tStatY M k a ω| := by
        intro a
        rw [regStudentY_def, tStatY_def]
        dsimp only
        rw [max_eq_left (hgood a).le]
      have hSY_eq : SY_reg k ω = stdNormalCdf (absMaxTStatY M k ω) := by
        dsimp only [SY_reg]
        rw [absMaxTStatY_def]
        congr 1
        exact Finset.sup'_congr (s := Finset.univ) (t := Finset.univ) _ rfl fun a _ ↦ hreg_eq a
      rw [hSY_eq, stdNormalCdf_le_iff (by linarith) (by linarith), absMaxTStatY_def,
        Finset.sup'_le_iff ⟨idx0, Finset.mem_univ _⟩]
      simp only [Finset.mem_univ, forall_true_left, abs_le]
      refine forall_congr' fun a ↦ ?_
      have hsa : 0 < Real.sqrt (M.SigmahatY k ω a a) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaY_pos a)) (hgood a))
      rw [tStatY_def, le_div_iff₀ hsa, div_le_iff₀ hsa,
        Real.sqrt_div (lt_trans (half_pos (M.hSigmaY_pos a)) (hgood a)).le]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨?_, ?_⟩
        · have hmul := mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg (M.nY k))
          have hcancel : Real.sqrt (M.nY k) *
              (M.FhatY k (a.1 + 1) ω + stdNormalQuantile (1 - tildeβ / 2) *
                (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k))) =
              Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1)) +
                Real.sqrt (M.nY k) * M.FY (a.1 + 1) +
                stdNormalQuantile (1 - tildeβ / 2) * Real.sqrt (M.SigmahatY k ω a a) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
        · have hmul := mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg (M.nY k))
          have hcancel : Real.sqrt (M.nY k) *
              (M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ / 2) *
                (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k))) =
              Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1)) +
                Real.sqrt (M.nY k) * M.FY (a.1 + 1) -
                stdNormalQuantile (1 - tildeβ / 2) * Real.sqrt (M.SigmahatY k ω a a) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
            ring
          linarith
      · rintro ⟨hlo, hhi⟩
        refine ⟨?_, ?_⟩
        · have hdiv := div_le_div_of_nonneg_right hhi (Real.sqrt_nonneg (M.nY k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : stdNormalQuantile (1 - tildeβ / 2) * Real.sqrt (M.SigmahatY k ω a a) /
              Real.sqrt (M.nY k) =
              stdNormalQuantile (1 - tildeβ / 2) *
                (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k)) := by ring
          linarith
        · have hdiv := div_le_div_of_nonneg_right hlo (Real.sqrt_nonneg (M.nY k))
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
          have hring : (-stdNormalQuantile (1 - tildeβ / 2)) * Real.sqrt (M.SigmahatY k ω a a) /
              Real.sqrt (M.nY k) =
              -(stdNormalQuantile (1 - tildeβ / 2) *
                (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k))) := by ring
          linarith
  have hprod : ∀ k, M.P.real {ω |
      (∀ a : Fin (M.J - 1),
        M.FhatX k (a.1 + 1) ω - stdNormalQuantile (1 - tildeα / 2) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k) ≤ M.FX (a.1 + 1) ∧
        M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα / 2) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)) ∧
      (∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ / 2) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
        M.FY (a.1 + 1) ≤ M.FhatY k (a.1 + 1) ω + stdNormalQuantile (1 - tildeβ / 2) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k))} =
      M.P.real {ω | ∀ a : Fin (M.J - 1),
        M.FhatX k (a.1 + 1) ω - stdNormalQuantile (1 - tildeα / 2) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k) ≤ M.FX (a.1 + 1) ∧
        M.FX (a.1 + 1) ≤ M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα / 2) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)} *
      M.P.real {ω | ∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ / 2) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1) ∧
        M.FY (a.1 + 1) ≤ M.FhatY k (a.1 + 1) ω + stdNormalQuantile (1 - tildeβ / 2) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k)} := by
    intro k
    let SX_set : Set ((Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ)) :=
      {p | ∀ a : Fin (M.J - 1),
        p.1 a - stdNormalQuantile (1 - tildeα / 2) *
          Real.sqrt (p.2 a / M.nX k) ≤ M.FX (a.1 + 1) ∧
        M.FX (a.1 + 1) ≤ p.1 a + stdNormalQuantile (1 - tildeα / 2) *
          Real.sqrt (p.2 a / M.nX k)}
    let SY_set : Set ((Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ)) :=
      {p | ∀ a : Fin (M.J - 1),
        p.1 a - stdNormalQuantile (1 - tildeβ / 2) *
          Real.sqrt (p.2 a / M.nY k) ≤ M.FY (a.1 + 1) ∧
        M.FY (a.1 + 1) ≤ p.1 a + stdNormalQuantile (1 - tildeβ / 2) *
          Real.sqrt (p.2 a / M.nY k)}
    have hSX_m : MeasurableSet SX_set := by
      have heqS : SX_set = ⋂ a : Fin (M.J - 1), {p : (Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ) |
          p.1 a - stdNormalQuantile (1 - tildeα / 2) *
            Real.sqrt (p.2 a / M.nX k) ≤ M.FX (a.1 + 1) ∧
          M.FX (a.1 + 1) ≤ p.1 a + stdNormalQuantile (1 - tildeα / 2) *
            Real.sqrt (p.2 a / M.nX k)} := by
        ext p
        simp [SX_set]
      rw [heqS]
      exact MeasurableSet.iInter fun a ↦
        (measurableSet_le
          (((measurable_pi_apply a).comp measurable_fst).sub (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp
              (((measurable_pi_apply a).comp measurable_snd).div_const _))))
          measurable_const).inter
        (measurableSet_le measurable_const
          (((measurable_pi_apply a).comp measurable_fst).add (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp
              (((measurable_pi_apply a).comp measurable_snd).div_const _)))))
    have hSY_m : MeasurableSet SY_set := by
      have heqS : SY_set = ⋂ a : Fin (M.J - 1), {p : (Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ) |
          p.1 a - stdNormalQuantile (1 - tildeβ / 2) *
            Real.sqrt (p.2 a / M.nY k) ≤ M.FY (a.1 + 1) ∧
          M.FY (a.1 + 1) ≤ p.1 a + stdNormalQuantile (1 - tildeβ / 2) *
            Real.sqrt (p.2 a / M.nY k)} := by
        ext p
        simp [SY_set]
      rw [heqS]
      exact MeasurableSet.iInter fun a ↦
        (measurableSet_le
          (((measurable_pi_apply a).comp measurable_fst).sub (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp
              (((measurable_pi_apply a).comp measurable_snd).div_const _))))
          measurable_const).inter
        (measurableSet_le measurable_const
          (((measurable_pi_apply a).comp measurable_fst).add (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp
              (((measurable_pi_apply a).comp measurable_snd).div_const _)))))
    have hind := M.hindep_XY k _ _ ⟨SX_set, hSX_m, rfl⟩ ⟨SY_set, hSY_m, rfl⟩
    have hind' : M.P
        ((fun ω ↦ (fun a ↦ M.FhatX k (a.1 + 1) ω, fun a ↦ M.SigmahatX k ω a a)) ⁻¹' SX_set ∩
         (fun ω ↦ (fun a ↦ M.FhatY k (a.1 + 1) ω, fun a ↦ M.SigmahatY k ω a a)) ⁻¹' SY_set) =
        M.P ((fun ω ↦ (fun a ↦ M.FhatX k (a.1 + 1) ω,
          fun a ↦ M.SigmahatX k ω a a)) ⁻¹' SX_set) *
        M.P ((fun ω ↦ (fun a ↦ M.FhatY k (a.1 + 1) ω,
          fun a ↦ M.SigmahatY k ω a a)) ⁻¹' SY_set) := by
      simpa [Kernel.const_apply] using hind
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    congr 1
  simpa only [hprod] using hPX_lim.mul hPY_lim

/-- **Theorem 3.3 (`\label{res:CS-within-all}`, final lower bound)**: under Assumptions 3.1
and 3.2, for $\alpha \le 1$, the uniform within-group inner confidence set $\hat{\mathcal{T}}$
from Method 3.3 satisfies
$$\liminf_{k \to \infty} P(\hat{\mathcal{T}} \subseteq \mathcal{T}) \ge 1 - \alpha.$$ -/
theorem liminf_innerCSWithinAll_subset (M₀ : OrdinalThresholdModel)
    (hJ_eq : M₀.J = M.J)
    (hFX : ∀ c : Fin (M.J - 1), M₀.ordinalCdfX (c.1 + 1) = M.FX (c.1 + 1))
    (hFY : ∀ c : Fin (M.J - 1), M₀.ordinalCdfY (c.1 + 1) = M.FY (c.1 + 1))
    {α tildeα tildeβ : ℝ} (hα : α ≤ 1)
    (htildeα0 : 0 < tildeα) (htildeα2 : tildeα < 2)
    (htildeβ0 : 0 < tildeβ) (htildeβ2 : tildeβ < 2)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | limitPhiAbsMaxX M w ≤ 1 - tildeα / 2} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiAbsMaxY M m ≤ 1 - tildeβ / 2} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiAbsMaxX M)) {1 - tildeα / 2} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiAbsMaxY M)) {1 - tildeβ / 2} = 0) :
    1 - α ≤ Filter.liminf (fun k ↦ M.P.real {ω |
      innerCSWithinAll M₀.J
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ M.J - 1 then
          M.FhatX k j ω - stdNormalQuantile (1 - tildeα / 2) *
            Real.sqrt (M.SigmahatX k ω ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ / M.nX k) else 0)
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ M.J - 1 then
          M.FhatX k j ω + stdNormalQuantile (1 - tildeα / 2) *
            Real.sqrt (M.SigmahatX k ω ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ / M.nX k) else 0)
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ M.J - 1 then
          M.FhatY k j ω - stdNormalQuantile (1 - tildeβ / 2) *
            Real.sqrt (M.SigmahatY k ω ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ / M.nY k) else 0)
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ M.J - 1 then
          M.FhatY k j ω + stdNormalQuantile (1 - tildeβ / 2) *
            Real.sqrt (M.SigmahatY k ω ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ / M.nY k) else 0) ⊆
      withinTargetAllSet M₀}) atTop := by
  have hjoint := asymptotic_coverage_innerCSWithinAll M
    htildeα0 htildeα2 htildeβ0 htildeβ2 hqX hqY hcontX hcontY
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hα)] at hjoint
  rw [← hjoint.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
    (Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg))
    (Filter.isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun _ ↦ measureReal_le_one)).isCoboundedUnder_ge
  refine measureReal_mono fun ω hω ↦ ?_
  have hJ1 : M₀.J - 1 = M.J - 1 := by omega
  refine innerCSWithinAll_subset M₀
    (fun j hj1 hjJ ↦ ?_) (fun j hj1 hjJ ↦ ?_)
    (fun j hj1 hjJ ↦ ?_) (fun j hj1 hjJ ↦ ?_)
  · have hidx : (⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1 = j := by simp; omega
    have h1 := (hω.1 ⟨j - 1, by omega⟩).1
    rw [hidx] at h1
    have heq : M₀.ordinalCdfX j = M.FX j := by
      calc M₀.ordinalCdfX j = M₀.ordinalCdfX ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := by
            rw [hidx]
        _ = M.FX ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := hFX _
        _ = M.FX j := by rw [hidx]
    rw [dite_eq_left, heq]
    · exact h1
    · exact ⟨hj1, by omega⟩
  · have hidx : (⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1 = j := by simp; omega
    have h1 := (hω.1 ⟨j - 1, by omega⟩).2
    rw [hidx] at h1
    have heq : M₀.ordinalCdfX j = M.FX j := by
      calc M₀.ordinalCdfX j = M₀.ordinalCdfX ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := by
            rw [hidx]
        _ = M.FX ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := hFX _
        _ = M.FX j := by rw [hidx]
    rw [dite_eq_left, heq]
    · exact h1
    · exact ⟨hj1, by omega⟩
  · have hidx : (⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1 = j := by simp; omega
    have h1 := (hω.2 ⟨j - 1, by omega⟩).1
    rw [hidx] at h1
    have heq : M₀.ordinalCdfY j = M.FY j := by
      calc M₀.ordinalCdfY j = M₀.ordinalCdfY ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := by
            rw [hidx]
        _ = M.FY ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := hFY _
        _ = M.FY j := by rw [hidx]
    rw [dite_eq_left, heq]
    · exact h1
    · exact ⟨hj1, by omega⟩
  · have hidx : (⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1 = j := by simp; omega
    have h1 := (hω.2 ⟨j - 1, by omega⟩).2
    rw [hidx] at h1
    have heq : M₀.ordinalCdfY j = M.FY j := by
      calc M₀.ordinalCdfY j = M₀.ordinalCdfY ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := by
            rw [hidx]
        _ = M.FY ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := hFY _
        _ = M.FY j := by rw [hidx]
    rw [dite_eq_left, heq]
    · exact h1
    · exact ⟨hj1, by omega⟩

end Theorem33

end

end Papers.arxiv_2501_05338
