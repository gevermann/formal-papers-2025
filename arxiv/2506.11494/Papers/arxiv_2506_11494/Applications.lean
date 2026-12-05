module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf and Humberto Rafeiro,
   "Integral Operators on Generalized Weighted Central Morrey Spaces over Local Fields",
   arXiv:2506.11494 (v1), https://arxiv.org/abs/2506.11494. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11494.OperatorBounds

/-!
# Applications, Particular Operators, and $\mathbb{Q}_2$ Counterexample (`arXiv:2506.11494v1`)

This module formalizes Section 6 and the quantitative sharpness/counterexample analysis for
Section 5 of Salman Ashraf and Humberto Rafeiro, *"Integral Operators on Generalized Weighted
Central Morrey Spaces over Local Fields"* (`arXiv:2506.11494v1`):

1. **Counterexample to omitting the dilation factor $C$ in Theorem 5.1**:
   On $K = \mathbb{Q}_2$ ($q = 2$) with $r = 4$, $\alpha = 1$,
   `hlpKernel` ($K_{\mathrm{HLP}}(s, t) = \max(s, t)^{-1}$),
   $$\phi(k) = \begin{cases} 64, & k \ge 0, \\ 2^{-k/4}, & k < 0, \end{cases}$$
   and $f = \chi_{S^{-1}} \in M_{4,\phi}(\omega_1)$, the theorem
   `counterexample_main_thm_without_dilation_const` verifies
   `IsHardyHilbertKernel hlpKernel`, `IsSubmultiplicativeMorreyWeight 4 2 φ` (with
   constants $C_\phi = C_{\mathrm{sm}} = 64$), `SummableKernelSeries 2 4 1 hlpKernel`,
   `MemCentralMorrey ℚ_[2] 4 φ 1 f`, and the strict inequality
   $$C_{4,2}(\mathrm{HLP})\,\lVert f \rVert_{M_{4,\phi}(\omega_1)}
     < \lVert \mathscr{P}f \rVert_{M_{4,\phi}(\omega_1)},$$
   while `counterexample_main_thm_without_dilation_const_normalized_sm` establishes the same strict
   violation with submultiplicativity constant $C_{\mathrm{sm}} = 1$
   ($\forall s, t \in \mathbb{Z},\ \phi(s + t) \le \phi(s)\phi(t)$) and $f \in C_c(\mathbb{Q}_2)$.
2. **Boundedness of the Hardy--Littlewood--P\'olya, Hardy, and Hilbert operators (Section 6,
   Theorem 6.1)**:
   For $1 < r < \infty$, $\alpha > 0$, $\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $\alpha + 1 < r$,
   `exists_localHLPOp_bounded_on_centralMorrey`, `localHLPOp_bounded_on_centralMorrey`,
   `localHardyOp_bounded_on_centralMorrey`, and `localHilbertOp_bounded_on_centralMorrey` establish
   boundedness of $\mathscr{P}$, $\mathcal{H}$, and $\mathscr{H}$ on $M_{r,\phi}(\omega_\alpha)$,
   along with concrete $\mathbb{Q}_2$ non-vacuity witnesses for Proposition 4.1, Theorem 5.1
   (both normalized and non-normalized weights), and Theorem 6.1.

## Main declarations

* `Papers.arxiv_2506_11494.counterexample_main_thm_without_dilation_const`,
  `Papers.arxiv_2506_11494.counterexample_main_thm_without_dilation_const_normalized_sm`:
  explicit $\mathbb{Q}_2$ counterexamples showing why the dilation factor $C > 0$ from Lemma 3.2
  cannot be dropped from Theorem 5.1 (`\label{Main_Thm}`).
* `Papers.arxiv_2506_11494.exists_localHLPOp_bounded_on_centralMorrey`,
  `Papers.arxiv_2506_11494.localHLPOp_bounded_on_centralMorrey`,
  `Papers.arxiv_2506_11494.localHardyOp_bounded_on_centralMorrey`,
  `Papers.arxiv_2506_11494.localHilbertOp_bounded_on_centralMorrey`: boundedness of $\mathscr{P}$,
  $\mathcal{H}$, and $\mathscr{H}$ on $M_{r,\phi}(\omega_\alpha)$ for $\alpha + 1 < r$
  (Section 6, Theorem 6.1).
* `Papers.arxiv_2506_11494.proposition_radial_reduction_padic_two_witness`,
  `Papers.arxiv_2506_11494.main_thm_normalized_padic_two_witness`,
  `Papers.arxiv_2506_11494.localHLPOp_centralMorrey_padic_two`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_eCentralMorreyNorm_sphericalAvg_eq_of_summable`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_centralMorreyNorm_sphericalAvg_eq_of_summable`,
  `Papers.arxiv_2506_11494.sSup_hardyHilbertOp_centralMorreyNorm_eq_radial_of_summable`,
  `Papers.arxiv_2506_11494.sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial_of_summable`,
  `Papers.arxiv_2506_11494.exists_hardyHilbertOp_centralMorreyNorm_le_of_eKernelConst_lt_top`:
  concrete non-vacuity witnesses on $\mathbb{Q}_2$ and unconditional radial-reduction and
  extended-constant corollaries.

## Source correspondence

* `Central_Morrey_spaces_with_power_weights.tex`
  (`arXiv:2506.11494v1`):
  - Section 5 (`\label{sec:5}`, `\label{Main_Thm}`, lines 506–543): counterexample to omitting
    the dilation constant $C$.
  - Section 6 (lines 547–562): boundedness of the Hardy--Littlewood--P\'olya operator $\mathscr{P}$
    (and Hardy/Hilbert specializations $\mathcal{H}$, $\mathscr{H}$) on $M_{r,\phi}(\omega_\alpha)$
    for $\alpha + 1 < r$.

## Formalization notes

In Section 5, Theorem 5.1 (`\label{Main_Thm}`, lines 506–543 of
`Central_Morrey_spaces_with_power_weights.tex`, `arXiv:2506.11494v1`), applying Lemma 3.2
(`\label{Dilation}`) introduces the dilation factor $C > 0$ depending on $\phi$ on line 541, which
is omitted when rewriting to $C_{r,q} \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}$ on line 542.
The counterexamples `counterexample_main_thm_without_dilation_const` and
`counterexample_main_thm_without_dilation_const_normalized_sm` verify on $\mathbb{Q}_2$ that this
factor $C$ is genuinely required whenever $C_{\mathrm{sm}} C_\phi > 1$; see `README.md`.
-/

public section

namespace Papers.arxiv_2506_11494

open MeasureTheory Set Filter Function ValuativeRel
open scoped ENNReal NNReal Pointwise Topology Papers.arxiv_2506_11494

section Applications

namespace PadicTwoInstances
/-- Primality of `2` for `ℚ_[2]` nonarchimedean local-field instances. -/
scoped instance instFactNatPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
/-- Borel measurable space on `ℚ_[2]`. -/
noncomputable scoped instance instMeasurableSpacePadicTwo : MeasurableSpace ℚ_[2] := borel ℚ_[2]
/-- Borel space witness for `ℚ_[2]`. -/
scoped instance instBorelSpacePadicTwo : BorelSpace ℚ_[2] := ⟨rfl⟩
end PadicTwoInstances

open scoped PadicTwoInstances

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-! ### 1. Counterexamples to Omitting the Dilation Factor $C$ in Theorem 5.1 -/

private lemma padic_two_hlpKernel_const_lt_five :
    kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel < 5 := by
  have hq : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  rw [hq, kernelConst_hlpKernel_eq one_lt_two (by norm_num) one_pos (by norm_num)]
  have ha_gt : (7 / 6 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    have hp : ((7 / 6 : ℝ) ^ (4 : ℝ)) < ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity)
      (by norm_num [Real.rpow_natCast] at hp ⊢; linarith)
  have hb_gt : (7 / 5 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    have hp : ((7 / 5 : ℝ) ^ (2 : ℝ)) < ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by norm_num [Real.rpow_natCast] at hp ⊢; linarith)
  have hexp2 : (1 - (1 + 1) / 4 : ℝ) = 1 / 2 := by norm_num
  have hhalf : (1 - (2 : ℝ)⁻¹) = 1 / 2 := by norm_num
  rw [Nat.cast_ofNat, hexp2, hhalf]
  have ha1 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) - 1 := by linarith
  have hb1 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) - 1 := by linarith
  have hq1_lt : ((2 : ℝ) ^ ((1 : ℝ) / 4) - 1)⁻¹ < 6 :=
    (inv_lt_comm₀ ha1 (by norm_num)).mpr (by norm_num; linarith)
  have hq2_lt : ((2 : ℝ) ^ ((1 : ℝ) / 2) - 1)⁻¹ < 5 / 2 :=
    (inv_lt_comm₀ hb1 (by norm_num)).mpr (by norm_num; linarith)
  have hsum_lt : 1 + ((2 : ℝ) ^ ((1 : ℝ) / 4) - 1)⁻¹ + ((2 : ℝ) ^ ((1 : ℝ) / 2) - 1)⁻¹ < 10 := by
    linarith
  calc (1 / 2 : ℝ) * (1 + ((2 : ℝ) ^ ((1 : ℝ) / 4) - 1)⁻¹ + ((2 : ℝ) ^ ((1 : ℝ) / 2) - 1)⁻¹)
      < (1 / 2 : ℝ) * 10 := mul_lt_mul_of_pos_left hsum_lt (by norm_num)
    _ = 5 := by norm_num

private lemma padic_two_sphere_neg_one_continuous_and_compactSupport :
    Continuous ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ))) ∧
    HasCompactSupport ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ))) := by
  have hclopen : IsClopen (TauCeti.valuationSphere ℚ_[2] (-1)) :=
    ⟨isClosed_valuationSphere (-1), isOpen_valuationSphere (-1)⟩
  have hcont : Continuous ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ TauCeti.valuationSphere ℚ_[2] (-1)
    · have hev : ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ))) =ᶠ[𝓝 x]
          (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hclopen.isOpen.mem_nhds hx] with y hy
        exact indicator_of_mem hy _
      exact continuousAt_const.congr hev.symm
    · have hev : ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ))) =ᶠ[𝓝 x]
          (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hclopen.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact indicator_of_notMem hy _
      exact continuousAt_const.congr hev.symm
  refine ⟨hcont, HasCompactSupport.of_support_subset_isCompact (isCompact_valuationSphere (-1)) ?_⟩
  intro x hx
  by_contra hxS
  exact hx (indicator_of_notMem hxS _)

private lemma padic_two_sphere_neg_one_hlp_lower (φ : ℤ → ℝ) (hφ_pos : ∀ k : ℤ, 0 < φ k)
    (hφ0 : φ 0 = 64)
    (hf_mem : MemCentralMorrey ℚ_[2] 4 φ 1
      (hardyHilbertOp ℚ_[2] hlpKernel
        ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ))))) :
    (16 : ℝ) < centralMorreyNorm ℚ_[2] 4 φ 1
      (localHLPOp ℚ_[2] ((TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 : ℝ)))) := by
  set f : ℚ_[2] → ℝ := (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ 1)
  have hq : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  have hae_ne0 : ∀ᵐ y ∂(TauCeti.localAddHaar ℚ_[2]), y ≠ 0 := by
    rw [ae_iff, show {a : ℚ_[2] | ¬ a ≠ 0} = {0} by ext; simp]
    exact TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
      (TauCeti.localAddHaar ℚ_[2]) 0
  have hTf_eq : ∀ s ∈ TauCeti.valuationBall ℚ_[2] 0 \ ({0} : Set ℚ_[2]),
      localHLPOp ℚ_[2] f s = 1 / 2 := by
    intro s ⟨hs0, hs_ne⟩
    rw [localHLPOp_eq_integral_univ ℚ_[2] f hs_ne]
    have hs_le1 : (TauCeti.normalizedAbsoluteValue ℚ_[2] s : ℝ) ≤ 1 := by
      simpa using mem_valuationBall_iff_coe_normalizedAbsoluteValue_le.mp hs0
    have hcongr : (fun t : ℚ_[2] ↦ f t / max (TauCeti.normalizedAbsoluteValue ℚ_[2] s : ℝ)
        (TauCeti.normalizedAbsoluteValue ℚ_[2] t : ℝ)) =
        (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext t; dsimp only [f]
      by_cases ht : t ∈ TauCeti.valuationSphere ℚ_[2] (-1)
      · have ht_eq : (TauCeti.normalizedAbsoluteValue ℚ_[2] t : ℝ) = 2 := by
          rw [mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp ht, hq]; norm_num
        rw [indicator_of_mem ht, indicator_of_mem ht, ht_eq, max_eq_right (by linarith)]
      · simp [ht]
    rw [hcongr, integral_indicator (measurableSet_valuationSphere (-1)),
      setIntegral_const, localAddHaar_real_valuationSphere, hq, smul_eq_mul]
    norm_num
  have hTf_mem : MemCentralMorrey ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) := by
    rwa [← hardyHilbertOp_hlpKernel_eq]
  have hball0_Tf := ball_term_le_centralMorreyNorm (K := ℚ_[2]) (r := 4) (by norm_num)
    hTf_mem (k := 0) (hφ_pos 0)
  have hball0_val : φ 0 * (((TauCeti.localAddHaar ℚ_[2]).real (TauCeti.valuationBall ℚ_[2] 0))⁻¹ *
      ∫ y in TauCeti.valuationBall ℚ_[2] 0, |localHLPOp ℚ_[2] f y| ^ (4 : ℝ) * powerWeight ℚ_[2] 1 y
        ∂(TauCeti.localAddHaar ℚ_[2])) ^ (1 / (4 : ℝ)) = 32 * (2 / 3 : ℝ) ^ (1 / (4 : ℝ)) := by
    have hae_ball0 : ∀ᵐ y ∂(TauCeti.localAddHaar ℚ_[2]),
        y ∈ TauCeti.valuationBall ℚ_[2] 0 →
        |localHLPOp ℚ_[2] f y| ^ (4 : ℝ) * powerWeight ℚ_[2] 1 y =
          (1 / 16 : ℝ) * powerWeight ℚ_[2] 1 y := by
      filter_upwards [hae_ne0] with y hy0 hyB
      rw [hTf_eq y ⟨hyB, hy0⟩]; norm_num
    rw [hφ0, localAddHaar_real_valuationBall_zero, inv_one, one_mul,
      setIntegral_congr_ae (measurableSet_valuationBall 0) hae_ball0,
      integral_const_mul, setIntegral_valuationBall_zero_powerWeight_padic_two.2,
      Real.mul_rpow (by norm_num) (by norm_num)]
    have h16 : ((1 / 16 : ℝ)) ^ (1 / (4 : ℝ)) = 1 / 2 := by
      have : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h16]; ring
  have hrpow_gt : (1 / 2 : ℝ) < (2 / 3 : ℝ) ^ (1 / (4 : ℝ)) := by
    have hp : ((1 / 2 : ℝ) ^ (4 : ℝ)) < ((2 / 3 : ℝ) ^ (1 / (4 : ℝ))) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity)
      (by norm_num [Real.rpow_natCast] at hp ⊢; linarith)
  linarith [hball0_Tf, hball0_val]

private lemma padic_two_piecewise_weight_props :
    let φ : ℤ → ℝ := fun k ↦ if 0 ≤ k then 64 else (2 : ℝ) ^ (-(k : ℝ) / 4)
    (∀ k : ℤ, 0 < φ k) ∧
    (∀ k : ℤ, 0 ≤ k → φ k ≤ 64) ∧
    (∀ k : ℤ, k < 0 → φ k ≤ 64 * (Nat.card 𝓀[ℚ_[2]] : ℝ) ^ (-(k : ℝ) / 4)) ∧
    (∀ s t : ℤ, φ (s + t) ≤ φ s * φ t) := by
  intro φ
  have hq : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  have hφ_pos : ∀ k : ℤ, 0 < φ k := fun k ↦ by dsimp only [φ]; split_ifs <;> positivity
  have hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ 64 := fun k hk ↦ by dsimp only [φ]; simp [hk]
  have hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ 64 * (Nat.card 𝓀[ℚ_[2]] : ℝ) ^ (-(k : ℝ) / 4) := by
    intro k hk; dsimp only [φ]
    rw [hq, Nat.cast_ofNat, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hsm : ∀ s t : ℤ, φ (s + t) ≤ φ s * φ t := by
    intro s t; dsimp only [φ]
    by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
    · have hst : 0 ≤ s + t := by omega
      simp only [hs, ht, hst, ↓reduceIte]; norm_num
    · have ht' : ¬(0 ≤ t) := ht
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℝ) / 4) := by
        refine Real.one_le_rpow (by norm_num) ?_
        have : (t : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ht')
        linarith
      simp only [hs, ht', ↓reduceIte]
      by_cases hst : 0 ≤ s + t
      · simp only [hst, ↓reduceIte]; nlinarith
      · simp only [hst, ↓reduceIte]
        have hexp : -((s + t : ℤ) : ℝ) / 4 ≤ -(t : ℝ) / 4 := by
          have hs' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; linarith
        have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        nlinarith
    · have hs' : ¬(0 ≤ s) := hs
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (-(s : ℝ) / 4) := by
        refine Real.one_le_rpow (by norm_num) ?_
        have : (s : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hs')
        linarith
      simp only [hs', ht, ↓reduceIte]
      by_cases hst : 0 ≤ s + t
      · simp only [hst, ↓reduceIte]; nlinarith
      · simp only [hst, ↓reduceIte]
        have hexp : -((s + t : ℤ) : ℝ) / 4 ≤ -(s : ℝ) / 4 := by
          have ht' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          push_cast; linarith
        have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        nlinarith
    · have hs' : ¬(0 ≤ s) := hs
      have ht' : ¬(0 ≤ t) := ht
      have hst : ¬(0 ≤ s + t) := by omega
      simp only [hs', ht', hst, ↓reduceIte]
      have hadd : (2 : ℝ) ^ (-((s + t : ℤ) : ℝ) / 4) =
          (2 : ℝ) ^ (-(s : ℝ) / 4) * (2 : ℝ) ^ (-(t : ℝ) / 4) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      exact hadd.le
  exact ⟨hφ_pos, hC₁, hC₂, hsm⟩

/-- Counterexample on $\mathbb{Q}_2$ showing that the dilation constant $C > 0$ from Lemma 3.2
cannot be dropped from the stated bound in Theorem 5.1 (`\label{Main_Thm}`): with $K = \mathbb{Q}_2$
($q = 2$), $r = 4$, $\alpha = 1$, $\mathscr{K} = \mathrm{hlpKernel}$,
$\phi(k) = \text{if } 0 \le k \text{ then } 64 \text{ else } 2^{-k/4} \in \Phi_{4,2}^{\mathrm{sm}}$,
and $f = \chi_{S^{-1}} \in M_{4,\phi}(\omega_1)$, we have `IsHardyHilbertKernel hlpKernel`,
`IsSubmultiplicativeMorreyWeight 4 2 φ`, `SummableKernelSeries 2 4 1 hlpKernel`,
`MemCentralMorrey ℚ_[2] 4 φ 1 f`, and
$$C_{4,2}(\mathrm{HLP})\,\lVert f \rVert_{M_{4,\phi}(\omega_1)}
  < \lVert \mathscr{P}f \rVert_{M_{4,\phi}(\omega_1)}.$$ -/
theorem counterexample_main_thm_without_dilation_const :
    let φ : ℤ → ℝ := fun k ↦ if 0 ≤ k then 64 else (2 : ℝ) ^ (-(k : ℝ) / 4)
    let f : ℚ_[2] → ℝ := (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ 1)
    IsHardyHilbertKernel hlpKernel ∧
    IsSubmultiplicativeMorreyWeight 4 (Nat.card 𝓀[ℚ_[2]]) φ ∧
    SummableKernelSeries (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel ∧
    MemCentralMorrey ℚ_[2] 4 φ 1 f ∧
    kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel * centralMorreyNorm ℚ_[2] 4 φ 1 f <
      centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) := by
  intro φ f
  have hq : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  obtain ⟨hφ_pos, hC₁, hC₂, hsm1⟩ := padic_two_piecewise_weight_props
  have hsm : ∀ s t : ℤ, φ (s + t) ≤ 64 * φ s * φ t := by
    intro s t
    have hnn : 0 ≤ φ s * φ t := mul_nonneg (hφ_pos s).le (hφ_pos t).le
    calc φ (s + t) ≤ φ s * φ t := hsm1 s t
      _ ≤ 64 * (φ s * φ t) := le_mul_of_one_le_left hnn (by norm_num)
      _ = 64 * φ s * φ t := by ring
  have hφ_sub : IsSubmultiplicativeMorreyWeight 4 (Nat.card 𝓀[ℚ_[2]]) φ :=
    ⟨⟨hφ_pos, 64, by norm_num, hC₁, hC₂⟩, 64, by norm_num, hsm⟩
  have hsum : SummableKernelSeries (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel := by
    rw [hq]; exact summableKernelSeries_hlpKernel one_lt_two (by norm_num) one_pos (by norm_num)
  have hf_mem : MemCentralMorrey ℚ_[2] 4 φ 1 f := by
    have hball_mem := memCentralMorrey_indicator_valuationBall
      (K := ℚ_[2]) (by norm_num) one_pos hφ_sub.1 (-1)
    refine hball_mem.mono (by norm_num)
      (aestronglyMeasurable_const.indicator (measurableSet_valuationSphere (-1)))
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [f]
    by_cases hy : y ∈ TauCeti.valuationSphere ℚ_[2] (-1)
    · have hyb := valuationSphere_subset_valuationBall (-1) hy; simp [hy, hyb]
    · simp [hy]
  have hnorm_f_le : centralMorreyNorm ℚ_[2] 4 φ 1 f ≤ 2 := by
    have hint_f : ∀ k : ℤ, IntegrableOn (fun y ↦ |f y| ^ (4 : ℝ) * powerWeight ℚ_[2] 1 y)
        (TauCeti.valuationBall ℚ_[2] k) (TauCeti.localAddHaar ℚ_[2]) := by
      intro k
      refine ((integrableOn_valuationBall_powerWeight (K := ℚ_[2]) zero_lt_one k).indicator
        (measurableSet_valuationSphere (-1))).congr_fun_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [f]; by_cases hy : y ∈ TauCeti.valuationSphere ℚ_[2] (-1) <;> simp [hy]
    refine centralMorreyNorm_le_of_forall (by norm_num) hφ_pos hint_f (by norm_num) fun k ↦ ?_
    have hcongr : (fun y ↦ |f y| ^ (4 : ℝ) * powerWeight ℚ_[2] 1 y) =
        (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (powerWeight ℚ_[2] 1) := by
      ext y; dsimp only [f]; by_cases hy : y ∈ TauCeti.valuationSphere ℚ_[2] (-1) <;> simp [hy]
    rw [hcongr, integral_indicator (measurableSet_valuationSphere (-1)),
      Measure.restrict_restrict (measurableSet_valuationSphere (-1))]
    by_cases hk : 0 ≤ k
    · have hdisj :
          Disjoint (TauCeti.valuationSphere ℚ_[2] (-1)) (TauCeti.valuationBall ℚ_[2] k) := by
        rw [Set.disjoint_left]; intro y hyS hyB
        rw [TauCeti.valuationSphere_eq_sdiff] at hyS
        exact hyS.2 (valuationBall_antitone hk hyB)
      rw [hdisj.inter_eq]; simp
    · have hsub : TauCeti.valuationSphere ℚ_[2] (-1) ⊆ TauCeti.valuationBall ℚ_[2] k :=
        (valuationSphere_subset_valuationBall (-1)).trans (valuationBall_antitone (by omega))
      rw [inter_eq_left.mpr hsub]
      have hsph_int : ∫ y in TauCeti.valuationSphere ℚ_[2] (-1), powerWeight ℚ_[2] 1 y
          ∂(TauCeti.localAddHaar ℚ_[2]) = 2 := by
        have hconst : EqOn (powerWeight ℚ_[2] 1) (fun _ ↦ (2 : ℝ))
            (TauCeti.valuationSphere ℚ_[2] (-1)) := by
          intro y hy; rw [powerWeight_eq_on_valuationSphere 1 hy, hq]; norm_num
        rw [setIntegral_congr_fun (measurableSet_valuationSphere (-1)) hconst,
          setIntegral_const, localAddHaar_real_valuationSphere, hq, smul_eq_mul]; norm_num
      have hball_meas : (TauCeti.localAddHaar ℚ_[2]).real (TauCeti.valuationBall ℚ_[2] k) =
          (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [localAddHaar_real_valuationBall, hq, ← Real.rpow_intCast, Int.cast_neg]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hsph_int, hball_meas]
      have hprod : (2 : ℝ) ^ (-(k : ℝ) / 4) * (((2 : ℝ) ^ (-(k : ℝ)))⁻¹ * 2) ^ (1 / (4 : ℝ)) =
          (2 : ℝ) ^ (1 / (4 : ℝ)) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
        nth_rw 3 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hprod]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  have hkc_lt : kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel < 5 :=
    padic_two_hlpKernel_const_lt_five
  have hTf_mem : MemCentralMorrey ℚ_[2] 4 φ 1 (hardyHilbertOp ℚ_[2] hlpKernel f) :=
    hardyHilbertOp_memCentralMorrey isHardyHilbertKernel_hlpKernel (by norm_num) 1
      hφ_sub hsum hf_mem
  have hTf_gt : (16 : ℝ) < centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) :=
    padic_two_sphere_neg_one_hlp_lower φ hφ_pos (by dsimp only [φ]; simp) hTf_mem
  have hkc_nn : 0 ≤ kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel :=
    kernelConst_nonneg (hq.symm ▸ by norm_num) 4 1 isHardyHilbertKernel_hlpKernel
  have hprod_lt : kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel *
      centralMorreyNorm ℚ_[2] 4 φ 1 f < 10 := by
    nlinarith [centralMorreyNorm_nonneg (K := ℚ_[2]) 4 φ 1 f]
  exact ⟨isHardyHilbertKernel_hlpKernel, hφ_sub, hsum, hf_mem, hprod_lt.trans (by linarith)⟩

/-- Strict-submultiplicative ($C_{\mathrm{sm}} = 1$) and $C_c(\mathbb{Q}_2)$ counterexample
showing that even when $\phi(s + t) \le \phi(s)\phi(t)$ holds with constant $C_{\mathrm{sm}} = 1$
and $f \in C_c(\mathbb{Q}_2)$ is continuous and compactly supported, the $\Phi_{r,q}$ constant
$C_\phi > 1$ from Lemma 3.2 cannot be omitted from Theorem 5.1: taking
$\phi(k) = \text{if } 0 \le k \text{ then } 64 \text{ else } 2^{-k/4}$ and
$f = \chi_{S^{-1}} \in C_c(\mathbb{Q}_2)$ gives
$C_{4,2}(\mathrm{HLP})\,\lVert f \rVert_{M_{4,\phi}(\omega_1)}
  < \lVert \mathscr{P}f \rVert_{M_{4,\phi}(\omega_1)}$. -/
theorem counterexample_main_thm_without_dilation_const_normalized_sm :
    let φ : ℤ → ℝ := fun k ↦ if 0 ≤ k then 64 else (2 : ℝ) ^ (-(k : ℝ) / 4)
    let f : ℚ_[2] → ℝ := (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ 1)
    IsHardyHilbertKernel hlpKernel ∧
    (∀ k : ℤ, 0 < φ k) ∧
    (∀ k : ℤ, 0 ≤ k → φ k ≤ 64) ∧
    (∀ k : ℤ, k < 0 → φ k ≤ 64 * (Nat.card 𝓀[ℚ_[2]] : ℝ) ^ (-(k : ℝ) / 4)) ∧
    (∀ s t : ℤ, φ (s + t) ≤ φ s * φ t) ∧
    SummableKernelSeries (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel ∧
    Continuous f ∧
    HasCompactSupport f ∧
    MemCentralMorrey ℚ_[2] 4 φ 1 f ∧
    kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel * centralMorreyNorm ℚ_[2] 4 φ 1 f <
      centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) := by
  obtain ⟨hK, _, hsum, hf_mem, hlt⟩ := counterexample_main_thm_without_dilation_const
  obtain ⟨hφ_pos, hC₁, hC₂, hsm⟩ := padic_two_piecewise_weight_props
  obtain ⟨hf_cont, hf_supp⟩ := padic_two_sphere_neg_one_continuous_and_compactSupport
  exact ⟨hK, hφ_pos, hC₁, hC₂, hsm, hsum, hf_cont, hf_supp, hf_mem, hlt⟩

/-! ### 2. Boundedness of Hardy--Littlewood--P\'olya, Hardy, and Hilbert Operators (Section 6) -/

/-- Boundedness of the local-field Hardy--Littlewood--P\'olya operator $\mathscr{P}$ on
$M_{r,\phi}(\omega_\alpha)$ (Section 6, Theorem 6.1, bundled weight predicate): for
$1 < r < \infty$, $\alpha > 0$, $\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $\alpha + 1 < r$,
there exists $C > 0$ (depending only on $\phi$) such that for every
$f \in M_{r,\phi}(\omega_\alpha)$, $\mathscr{P}f \in M_{r,\phi}(\omega_\alpha)$ and
$$\lVert \mathscr{P}f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C\, C_{r, q}(\mathrm{HLP}) \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}.$$ -/
theorem exists_localHLPOp_bounded_on_centralMorrey {r : ℝ} (hr : 1 < r) {α : ℝ} (hα : 0 < α)
    (hαr : α + 1 < r) {φ : ℤ → ℝ}
    (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ) :
    ∃ C > 0, ∀ {f : K → ℝ}, MemCentralMorrey K r φ α f →
      MemCentralMorrey K r φ α (localHLPOp K f) ∧
      centralMorreyNorm K r φ α (localHLPOp K f) ≤
        C * kernelConst (Nat.card 𝓀[K]) r α hlpKernel * centralMorreyNorm K r φ α f := by
  simp_rw [← hardyHilbertOp_hlpKernel_eq]
  exact exists_hardyHilbertOp_centralMorreyNorm_le isHardyHilbertKernel_hlpKernel hr α hφ
    (summableKernelSeries_hlpKernel (one_lt_residueCard (K := K)) hr hα hαr)

/-- Boundedness of the local-field Hardy--Littlewood--P\'olya operator $\mathscr{P}$ on
$M_{r,\phi}(\omega_\alpha)$ (Section 6, Theorem 6.1): for $1 < r < \infty$, $\alpha > 0$,
$\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $\alpha + 1 < r$, $\mathscr{P}$ maps
$M_{r,\phi}(\omega_\alpha)$ boundedly into itself with
$$\lVert \mathscr{P}f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C_{\mathrm{sm}} C_\phi C_{r, q}(\mathrm{HLP}) \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}.$$
-/
theorem localHLPOp_bounded_on_centralMorrey {r : ℝ} (hr : 1 < r) {α : ℝ} (hα : 0 < α)
    (hαr : α + 1 < r) {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ}
    (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    MemCentralMorrey K r φ α (localHLPOp K f) ∧
    centralMorreyNorm K r φ α (localHLPOp K f) ≤
      C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α hlpKernel * centralMorreyNorm K r φ α f := by
  rw [← hardyHilbertOp_hlpKernel_eq]
  exact ⟨hardyHilbertOp_memCentralMorrey isHardyHilbertKernel_hlpKernel hr.le α
      ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
      (summableKernelSeries_hlpKernel (one_lt_residueCard (K := K)) hr hα hαr) hf,
    hardyHilbertOp_centralMorreyNorm_le isHardyHilbertKernel_hlpKernel hr.le α hφ_pos
      hC_φ hC_sm hC₁ hC₂ hsm
      (summableKernelSeries_hlpKernel (one_lt_residueCard (K := K)) hr hα hαr) hf⟩

/-- Boundedness of the local-field Hardy operator $\mathcal{H}$ on $M_{r,\phi}(\omega_\alpha)$:
for $1 < r < \infty$, $\alpha > 0$, $\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $\alpha + 1 < r$,
$\mathcal{H}$ maps $M_{r,\phi}(\omega_\alpha)$ boundedly into itself. -/
theorem localHardyOp_bounded_on_centralMorrey {r : ℝ} (hr : 1 < r) {α : ℝ} (hα : 0 < α)
    (hαr : α + 1 < r) {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ}
    (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    MemCentralMorrey K r φ α (localHardyOp K f) ∧
    centralMorreyNorm K r φ α (localHardyOp K f) ≤
      C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α hardyKernel * centralMorreyNorm K r φ α f := by
  rw [← hardyHilbertOp_hardyKernel_eq]
  exact ⟨hardyHilbertOp_memCentralMorrey isHardyHilbertKernel_hardyKernel hr.le α
      ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
      (summableKernelSeries_hardyKernel (one_lt_residueCard (K := K)) hr hα hαr) hf,
    hardyHilbertOp_centralMorreyNorm_le isHardyHilbertKernel_hardyKernel hr.le α hφ_pos
      hC_φ hC_sm hC₁ hC₂ hsm
      (summableKernelSeries_hardyKernel (one_lt_residueCard (K := K)) hr hα hαr) hf⟩

/-- Boundedness of the local-field Hilbert operator $\mathscr{H}$ on $M_{r,\phi}(\omega_\alpha)$:
for $1 < r < \infty$, $\alpha > 0$, $\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $\alpha + 1 < r$,
$\mathscr{H}$ maps $M_{r,\phi}(\omega_\alpha)$ boundedly into itself. -/
theorem localHilbertOp_bounded_on_centralMorrey {r : ℝ} (hr : 1 < r) {α : ℝ} (hα : 0 < α)
    (hαr : α + 1 < r) {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ}
    (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    MemCentralMorrey K r φ α (localHilbertOp K f) ∧
    centralMorreyNorm K r φ α (localHilbertOp K f) ≤
      C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α hilbertKernel *
        centralMorreyNorm K r φ α f := by
  rw [← hardyHilbertOp_hilbertKernel_eq]
  exact ⟨hardyHilbertOp_memCentralMorrey isHardyHilbertKernel_hilbertKernel hr.le α
      ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
      (summableKernelSeries_hilbertKernel (one_lt_residueCard (K := K)) hr hα hαr) hf,
    hardyHilbertOp_centralMorreyNorm_le isHardyHilbertKernel_hilbertKernel hr.le α hφ_pos
      hC_φ hC_sm hC₁ hC₂ hsm
      (summableKernelSeries_hilbertKernel (one_lt_residueCard (K := K)) hr hα hαr) hf⟩

/-! ### 3. Unconditional Radial-Reduction and Extended-Constant Corollaries -/

/-- Unconditional invariance of `eCentralMorreyNorm` of $\mathscr{T}f$ under spherical averaging
when $\phi \in \Phi_{r, q}^{\mathrm{sm}}$ and $C_{r, q} < \infty$. -/
theorem hardyHilbertOp_eCentralMorreyNorm_sphericalAvg_eq_of_summable {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) =
      eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) := by
  rw [hardyHilbertOp_sphericalAvg_eq_of_summable hK hr α hφ hsum hf]

/-- Unconditional invariance of `centralMorreyNorm` of $\mathscr{T}f$ under spherical averaging
when $\phi \in \Phi_{r, q}^{\mathrm{sm}}$ and $C_{r, q} < \infty$. -/
theorem hardyHilbertOp_centralMorreyNorm_sphericalAvg_eq_of_summable {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) =
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) := by
  rw [hardyHilbertOp_sphericalAvg_eq_of_summable hK hr α hφ hsum hf]

/-- Unconditional unit-ball radial operator-norm equivalence when
$\phi \in \Phi_{r, q}^{\mathrm{sm}}$ and $C_{r, q} < \infty$. -/
theorem sSup_hardyHilbertOp_centralMorreyNorm_eq_radial_of_summable {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker) :
    sSup {c : ℝ | ∃ f : K → ℝ,
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} =
    sSup {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} := by
  rcases hφ with ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
  have hφ_sub : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ :=
    ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
  refine sSup_hardyHilbertOp_centralMorreyNorm_eq_radial hK hr hφ_pos α
    (fun f _ hf ↦ hardyHilbertOp_memCentralMorrey hK hr α hφ_sub hsum hf) ?_
  refine ⟨C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α K_ker, ?_⟩
  rintro _ ⟨f, _, hf, hnorm, rfl⟩
  have hle := hardyHilbertOp_centralMorreyNorm_le hK hr α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hsum hf
  have hkc_nn : 0 ≤ C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α K_ker :=
    mul_nonneg (mul_nonneg hC_sm.le hC_φ.le)
      (kernelConst_nonneg (one_lt_residueCard (K := K)) r α hK)
  exact hle.trans (mul_le_of_le_one_right hkc_nn hnorm)

/-- Unconditional quotient-supremum radial operator-norm equivalence when $\alpha > 0$,
$\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $C_{r, q} < \infty$. -/
theorem sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial_of_summable {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker) :
    sSup {c : ℝ | ∃ f : K → ℝ,
      MemCentralMorrey K r φ α f ∧
      0 < centralMorreyNorm K r φ α f ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) /
        centralMorreyNorm K r φ α f} =
    sSup {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      0 < centralMorreyNorm K r φ α f ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) /
        centralMorreyNorm K r φ α f} := by
  rcases hφ with ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
  have hφ_sub : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ :=
    ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩
  refine sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial hK hr hα hφ_sub.1
    (fun f _ hf ↦ hardyHilbertOp_memCentralMorrey hK hr α hφ_sub hsum hf) ?_
  refine ⟨C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α K_ker, ?_⟩
  rintro _ ⟨f, _, hf, hf_pos, rfl⟩
  have hle := hardyHilbertOp_centralMorreyNorm_le hK hr α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hsum hf
  have hkc_nn : 0 ≤ C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α K_ker :=
    mul_nonneg (mul_nonneg hC_sm.le hC_φ.le)
      (kernelConst_nonneg (one_lt_residueCard (K := K)) r α hK)
  exact div_le_of_le_mul₀ hf_pos.le hkc_nn hle

/-- Existential-constant quantitative boundedness theorem (Section 5, Theorem 5.1,
`\label{Main_Thm}`) conditioned directly on `eKernelConst q r α K_ker < ∞`. -/
theorem exists_hardyHilbertOp_centralMorreyNorm_le_of_eKernelConst_lt_top {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hC_lt : eKernelConst (Nat.card 𝓀[K]) r α K_ker < ∞) :
    ∃ C > 0, ∀ {f : K → ℝ}, MemCentralMorrey K r φ α f →
      MemCentralMorrey K r φ α (hardyHilbertOp K K_ker f) ∧
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
        C * kernelConst (Nat.card 𝓀[K]) r α K_ker * centralMorreyNorm K r φ α f :=
  exists_hardyHilbertOp_centralMorreyNorm_le hK hr α hφ
    ((eKernelConst_lt_top_iff_summable (one_lt_residueCard (K := K)) hK).mp hC_lt)

/-! ### 4. Concrete Non-Vacuity Witnesses on $\mathbb{Q}_2$ for Proposition 4.1, Theorem 5.1,
  and Theorem 6.1 -/

/-- Concrete non-vacuity witness on $\mathbb{Q}_2$ for Proposition 4.1 (`\label{sec:4}`): with
$r = 4$, $\alpha = 1$, classical Morrey weight $\phi(k) = \mu_{\mathbb{Q}_2}(B^k)^{1/4}$, and
$\mathscr{K} = \mathrm{hlpKernel}$, the spherical average $\overline{\chi_{S^{-1}}}$ contracts the
norm and preserves $\mathscr{P}$, and the global and radial operator-norm suprema over
$M_{4,\phi}(\omega_1)$ agree and are finite. -/
theorem proposition_radial_reduction_padic_two_witness :
    let φ : ℤ → ℝ := centralMorreyWeight ℚ_[2] 4
    let f : ℚ_[2] → ℝ := (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ 1)
    MemCentralMorrey ℚ_[2] 4 φ 1 f ∧
    centralMorreyNorm ℚ_[2] 4 φ 1 (sphericalAvg ℚ_[2] f) ≤ centralMorreyNorm ℚ_[2] 4 φ 1 f ∧
    localHLPOp ℚ_[2] (sphericalAvg ℚ_[2] f) = localHLPOp ℚ_[2] f ∧
    sSup {c : ℝ | ∃ g : ℚ_[2] → ℝ,
      MemCentralMorrey ℚ_[2] 4 φ 1 g ∧
      0 < centralMorreyNorm ℚ_[2] 4 φ 1 g ∧
      c = centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] g) /
        centralMorreyNorm ℚ_[2] 4 φ 1 g} =
    sSup {c : ℝ | ∃ g : ℚ_[2] → ℝ,
      IsRadial ℚ_[2] g ∧
      MemCentralMorrey ℚ_[2] 4 φ 1 g ∧
      0 < centralMorreyNorm ℚ_[2] 4 φ 1 g ∧
      c = centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] g) /
        centralMorreyNorm ℚ_[2] 4 φ 1 g} := by
  intro φ f
  have hφ_sub : IsSubmultiplicativeMorreyWeight 4 (Nat.card 𝓀[ℚ_[2]]) φ :=
    isSubmultiplicativeMorreyWeight_centralMorreyWeight (K := ℚ_[2]) (by norm_num) le_rfl
  have hsum : SummableKernelSeries (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel := by
    rw [Padic.natCard_residueField 2]
    exact summableKernelSeries_hlpKernel one_lt_two (by norm_num) one_pos (by norm_num)
  obtain ⟨hf_cont, hf_supp⟩ := padic_two_sphere_neg_one_continuous_and_compactSupport
  have hf_mem : MemCentralMorrey ℚ_[2] 4 φ 1 f :=
    memCentralMorrey_of_continuous_hasCompactSupport (by norm_num) one_pos hφ_sub.1 hf_cont hf_supp
  refine ⟨hf_mem, centralMorreyNorm_sphericalAvg_le (by norm_num) hf_mem, ?_, ?_⟩
  · simp_rw [← hardyHilbertOp_hlpKernel_eq]
    exact hardyHilbertOp_sphericalAvg_eq_of_summable isHardyHilbertKernel_hlpKernel
      (by norm_num) 1 hφ_sub hsum hf_mem
  · simp_rw [← hardyHilbertOp_hlpKernel_eq]
    exact sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial_of_summable
      isHardyHilbertKernel_hlpKernel (by norm_num) one_pos hφ_sub hsum

/-- Concrete non-vacuity witness on $\mathbb{Q}_2$ for Theorem 5.1 (`\label{Main_Thm}`) in the
normalized case $C_{\mathrm{sm}} = C_\phi = 1$: with $r = 4$, $\alpha = 1$, classical Morrey
weight $\phi(k) = \mu_{\mathbb{Q}_2}(B^k)^{1/4} \in \Phi_{4,2}^{\mathrm{sm}}$, and
$f = \chi_{B^0} \in M_{4,\phi}(\omega_1)$, $\mathscr{P}f \in M_{4,\phi}(\omega_1)$,
$\lVert f \rVert_{M_{4,\phi}(\omega_1)} > 0$, and the sharp unscaled bound
$\lVert \mathscr{P}f \rVert_{M_{4,\phi}(\omega_1)} \le
C_{4,2}(\mathrm{HLP}) \lVert f \rVert_{M_{4,\phi}(\omega_1)}$ holds. -/
theorem main_thm_normalized_padic_two_witness :
    let φ : ℤ → ℝ := centralMorreyWeight ℚ_[2] 4
    let f : ℚ_[2] → ℝ := (TauCeti.valuationBall ℚ_[2] 0).indicator (fun _ ↦ 1)
    IsSubmultiplicativeMorreyWeight 4 (Nat.card 𝓀[ℚ_[2]]) φ ∧
    SummableKernelSeries (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel ∧
    MemCentralMorrey ℚ_[2] 4 φ 1 f ∧
    0 < centralMorreyNorm ℚ_[2] 4 φ 1 f ∧
    MemCentralMorrey ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) ∧
    centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) ≤
      kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel * centralMorreyNorm ℚ_[2] 4 φ 1 f := by
  intro φ f
  have hφ_sub : IsSubmultiplicativeMorreyWeight 4 (Nat.card 𝓀[ℚ_[2]]) φ :=
    isSubmultiplicativeMorreyWeight_centralMorreyWeight (K := ℚ_[2]) (by norm_num) le_rfl
  have hsum : SummableKernelSeries (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel := by
    rw [Padic.natCard_residueField 2]
    exact summableKernelSeries_hlpKernel one_lt_two (by norm_num) one_pos (by norm_num)
  have hf_mem : MemCentralMorrey ℚ_[2] 4 φ 1 f :=
    memCentralMorrey_indicator_valuationBall (by norm_num) one_pos hφ_sub.1 0
  have hf_pos : 0 < centralMorreyNorm ℚ_[2] 4 φ 1 f := by
    have hterm := ball_term_le_centralMorreyNorm (K := ℚ_[2]) (r := 4) (by norm_num)
      hf_mem (k := 0) (centralMorreyWeight_pos 4 0)
    have hint_eq : ∫ y in TauCeti.valuationBall ℚ_[2] 0, |f y| ^ (4 : ℝ) * powerWeight ℚ_[2] 1 y
        ∂(TauCeti.localAddHaar ℚ_[2]) = 2 / 3 := by
      have hcongr : EqOn (fun y ↦ |f y| ^ (4 : ℝ) * powerWeight ℚ_[2] 1 y)
          (powerWeight ℚ_[2] 1) (TauCeti.valuationBall ℚ_[2] 0) := by
        intro y hy; dsimp only [f]; rw [indicator_of_mem hy]; norm_num
      rw [setIntegral_congr_fun (measurableSet_valuationBall 0) hcongr,
        setIntegral_valuationBall_zero_powerWeight_padic_two.2]
    have hφ0 : φ 0 = 1 := by
      dsimp only [φ]
      rw [centralMorreyWeight_eq_rpow]
      norm_num
    rw [hint_eq, hφ0, localAddHaar_real_valuationBall_zero] at hterm
    have hpos : (0 : ℝ) < 1 * ((1 : ℝ)⁻¹ * (2 / 3)) ^ (1 / (4 : ℝ)) := by positivity
    exact hpos.trans_le hterm
  refine ⟨hφ_sub, hsum, hf_mem, hf_pos, ?_, ?_⟩
  · rw [← hardyHilbertOp_hlpKernel_eq]
    exact hardyHilbertOp_memCentralMorrey isHardyHilbertKernel_hlpKernel (by norm_num) 1
      hφ_sub hsum hf_mem
  · rw [← hardyHilbertOp_hlpKernel_eq]
    exact hardyHilbertOp_centralMorreyNorm_le_of_normalized isHardyHilbertKernel_hlpKernel
      (by norm_num) 1 (centralMorreyWeight_pos 4)
      (fun _ hk ↦ centralMorreyWeight_le_one (by norm_num) hk)
      (fun _ hk ↦ centralMorreyWeight_le_rpow (by norm_num) le_rfl hk)
      (fun s u ↦ (centralMorreyWeight_add 4 s u).le) hsum hf_mem

/-- Concrete non-vacuity and quantitative bound on $\mathbb{Q}_2$ for Theorem 6.1: with $r = 4$,
$\alpha = 1$, $\phi(k) = \text{if } 0 \le k \text{ then } 64 \text{ else } 2^{-k/4}$
(which satisfies $\phi \in \Phi_{4,2}^{\mathrm{sm}}$ with $C_{\mathrm{sm}} = 1$,
$C_\phi = 64$), and $f = \chi_{S^{-1}} \in M_{4,\phi}(\omega_1)$,
`localHLPOp_bounded_on_centralMorrey` yields $\mathscr{P}f \in M_{4,\phi}(\omega_1)$ with an
explicit quantitative norm bound. -/
theorem localHLPOp_centralMorrey_padic_two :
    let φ : ℤ → ℝ := fun k ↦ if 0 ≤ k then 64 else (2 : ℝ) ^ (-(k : ℝ) / 4)
    let f : ℚ_[2] → ℝ := (TauCeti.valuationSphere ℚ_[2] (-1)).indicator (fun _ ↦ 1)
    ∃ C > 0, MemCentralMorrey ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) ∧
    centralMorreyNorm ℚ_[2] 4 φ 1 (localHLPOp ℚ_[2] f) ≤
      C * kernelConst (Nat.card 𝓀[ℚ_[2]]) 4 1 hlpKernel * centralMorreyNorm ℚ_[2] 4 φ 1 f := by
  intro φ f
  obtain ⟨_, hφ_pos, hC₁, hC₂, hsm, _, _, _, hf_mem, _⟩ :=
    counterexample_main_thm_without_dilation_const_normalized_sm
  refine ⟨64, by norm_num, ?_⟩
  have hres := localHLPOp_bounded_on_centralMorrey
    (K := ℚ_[2]) (by norm_num) zero_lt_one (by norm_num) hφ_pos (by norm_num) zero_lt_one
    hC₁ hC₂ (fun s t ↦ by rw [one_mul]; exact hsm s t) hf_mem
  simpa only [one_mul] using hres

end Applications
end Papers.arxiv_2506_11494

