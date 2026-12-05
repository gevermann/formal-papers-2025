module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.GrowthComparisons
public import Papers.arxiv_2507_21940.ContSpectrum


/-!
# Spectral Duality Between $\mu$-Dichotomy and $\mu$-Bounded Growth

Weighted discrete difference equation bridge, classification of slower-rate spectra under
faster-rate $\mu$-dichotomy, concentration to $\{0\}$ of faster-rate spectra under slower-rate
$\mu$-bounded growth, and the resulting spectral duality obstructions in both discrete and
continuous time on arbitrary real normed spaces.

## Main declarations

- `discreteZWeightedStep`, `discreteZWeightedStep_def`, `discreteZWeightedStep_apply`,
  `discreteZWeightedStep_symm_apply`, `discreteZEvol_weightedStep`: step automorphism and
  evolution-operator correspondence for the $(\mu, \gamma)$-weighted discrete difference equation.
- `HasDiscreteZMuDichotomyWith.weighted_of_faster`,
  `discreteZSpectrum_subset_bot_top_of_faster_of_dichotomy`,
  `discreteZSpectrum_eq_top_of_faster_of_dichotomy_zero`,
  `discreteZSpectrum_eq_bot_of_faster_of_dichotomy_id`,
  `discreteZSpectrum_eq_pair_of_faster_of_dichotomy`, `discreteZSpectrum_of_faster_of_dichotomy`,
  `not_hasDiscreteZMuGrowth_of_faster_of_dichotomy`: discrete-time slower-rate spectral collapse to
  $\{+\infty\}$, $\{-\infty\}$, or $\{-\infty, +\infty\}$ and incompatibility with slower-rate
  bounded growth.
- `discreteZSpectrum_eq_singleton_zero_of_faster_of_growth`,
  `not_hasDiscreteZMuDichotomy_of_faster_of_growth`: discrete-time faster-rate spectral collapse to
  $\{0\}$ under slower-rate bounded growth and incompatibility with faster-rate dichotomy.
- `HasContUniformZMuDichotomyWith.shifted_of_faster`,
  `contExtendedSpectrum_subset_bot_top_of_faster_of_dichotomy`,
  `contExtendedSpectrum_eq_top_of_faster_of_dichotomy_zero`,
  `contExtendedSpectrum_eq_bot_of_faster_of_dichotomy_id`,
  `contExtendedSpectrum_eq_pair_of_faster_of_dichotomy`,
  `contExtendedSpectrum_of_faster_of_dichotomy`,
  `not_hasContUniformMuGrowth_of_faster_of_dichotomy`,
  `contExtendedSpectrum_eq_singleton_zero_of_faster_of_growth`,
  `not_hasContUniformZMuDichotomy_of_faster_of_growth`: continuous-time counterparts of all duality
  theorems on arbitrary real normed spaces.

## Source correspondence

Corresponds to the weighted/shifted system bridge (Section 2.2) and the spectral duality theorems
(Section 3) of `arXiv:2507.21940` (`manuscript.tex`):

- Eqs. `\eqref{701}` and `\eqref{761}` (`manuscript.tex:345-356`): `discreteZWeightedStep`,
  `discreteZEvol_weightedStep`.
- Eq. `\eqref{shift}` (`manuscript.tex:358-364`): continuous shifted ODE propagator bridge already
  formalized as `Dynamics.IsLinearODEEvol.shifted_mu` in
  `PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedNonuniform`.
- Thm. `\ref{805}` (`manuscript.tex:615-639`): `HasDiscreteZMuDichotomyWith.weighted_of_faster`,
  `discreteZSpectrum_subset_bot_top_of_faster_of_dichotomy`,
  `discreteZSpectrum_eq_top_of_faster_of_dichotomy_zero`,
  `discreteZSpectrum_eq_bot_of_faster_of_dichotomy_id`,
  `discreteZSpectrum_eq_pair_of_faster_of_dichotomy`, `discreteZSpectrum_of_faster_of_dichotomy`,
  and continuous counterparts `HasContUniformZMuDichotomyWith.shifted_of_faster`,
  `contExtendedSpectrum_subset_bot_top_of_faster_of_dichotomy`,
  `contExtendedSpectrum_eq_top_of_faster_of_dichotomy_zero`,
  `contExtendedSpectrum_eq_bot_of_faster_of_dichotomy_id`,
  `contExtendedSpectrum_eq_pair_of_faster_of_dichotomy`,
  `contExtendedSpectrum_of_faster_of_dichotomy`.
- Cor. `\ref{721}` (`manuscript.tex:650-655`): `not_hasDiscreteZMuGrowth_of_faster_of_dichotomy` and
  `not_hasContUniformMuGrowth_of_faster_of_dichotomy`.
- Thm. `\ref{806}` (`manuscript.tex:703-726`):
  `discreteZSpectrum_eq_singleton_zero_of_faster_of_growth` and
  `contExtendedSpectrum_eq_singleton_zero_of_faster_of_growth`.
- Cor. `\ref{722}` (`manuscript.tex:730-732`): `not_hasDiscreteZMuDichotomy_of_faster_of_growth` and
  `not_hasContUniformZMuDichotomy_of_faster_of_growth`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Weighted discrete difference equation bridge -/

section WeightedDiscreteBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step automorphism `x ↦ (μ (k + 1) / μ k) ^ (-γ) • A k x` defining the `(μ, γ)`-weighted
discrete linear system `x(k + 1) = (μ (k + 1) / μ k) ^ (-γ) A(k) x(k)`. -/
noncomputable def discreteZWeightedStep (A : ℤ → E ≃L[ℝ] E) (μ : ℤ → ℝ)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ : ℝ) (k : ℤ) : E ≃L[ℝ] E where
  toFun x := (μ (k + 1) / μ k) ^ (-γ) • A k x
  invFun x := (μ (k + 1) / μ k) ^ γ • (A k).symm x
  map_add' x y := by simp [smul_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply, smul_comm c]
  left_inv x := by
    have hpos : 0 < μ (k + 1) / μ k := hμ.div_pos (k + 1) k
    simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul, ← Real.rpow_add hpos,
      add_neg_cancel, Real.rpow_zero, one_smul]
  right_inv x := by
    have hpos : 0 < μ (k + 1) / μ k := hμ.div_pos (k + 1) k
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, ← Real.rpow_add hpos,
      neg_add_cancel, Real.rpow_zero, one_smul]
  continuous_toFun := continuous_const.smul (A k).continuous
  continuous_invFun := continuous_const.smul (A k).symm.continuous

lemma discreteZWeightedStep_def (A : ℤ → E ≃L[ℝ] E) (μ : ℤ → ℝ)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ : ℝ) (k : ℤ) :
    (discreteZWeightedStep A μ hμ γ k : E →L[ℝ] E) =
      (μ (k + 1) / μ k) ^ (-γ) • (A k : E →L[ℝ] E) := by
  ext x; rfl

@[simp, grind =]
lemma discreteZWeightedStep_apply (A : ℤ → E ≃L[ℝ] E) (μ : ℤ → ℝ)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ : ℝ) (k : ℤ) (x : E) :
    discreteZWeightedStep A μ hμ γ k x = (μ (k + 1) / μ k) ^ (-γ) • A k x := rfl

@[simp, grind =]
lemma discreteZWeightedStep_symm_apply (A : ℤ → E ≃L[ℝ] E) (μ : ℤ → ℝ)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ : ℝ) (k : ℤ) (x : E) :
    (discreteZWeightedStep A μ hμ γ k).symm x = (μ (k + 1) / μ k) ^ γ • (A k).symm x := rfl

/-- The evolution operator of the `(μ, γ)`-weighted discrete difference equation equals
`discreteZWeightedEvol` of the unweighted evolution operator. -/
theorem discreteZEvol_weightedStep (A : ℤ → E ≃L[ℝ] E) (μ : ℤ → ℝ)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ : ℝ) (k n : ℤ) :
    (discreteZEvol (discreteZWeightedStep A μ hμ γ) k n : E →L[ℝ] E) =
      discreteZWeightedEvol (fun k n ↦ (discreteZEvol A k n : E →L[ℝ] E)) μ γ k n := by
  set B := discreteZWeightedStep A μ hμ γ
  have haux : ∀ (m : ℤ) (d : ℕ) (x : E),
      discreteZEvolAux B m d x = (μ (m + d) / μ m) ^ (-γ) • discreteZEvolAux A m d x := by
    intro m d x
    induction d with
    | zero =>
      simp [discreteZEvolAux_zero, hμ.ne_zero m]
    | succ d ih =>
      rw [discreteZEvolAux_succ, ContinuousLinearEquiv.trans_apply, ih,
        discreteZWeightedStep_apply, map_smul, smul_smul]
      have hpos₁ : 0 < μ (m + d + 1) / μ (m + d) := hμ.div_pos (m + d + 1) (m + d)
      have hpos₂ : 0 < μ (m + d) / μ m := hμ.div_pos (m + d) m
      rw [← Real.mul_rpow hpos₁.le hpos₂.le]
      have hidx : m + (d : ℤ) + 1 = m + ↑(d + 1) := by push_cast; ring
      have hratio :
          (μ (m + d + 1) / μ (m + d)) * (μ (m + d) / μ m) = μ (m + ↑(d + 1)) / μ m := by
        rw [← hidx]
        field_simp [hμ.ne_zero (m + d), hμ.ne_zero m]
      rw [hratio, discreteZEvolAux_succ, ContinuousLinearEquiv.trans_apply]
  ext x
  simp only [ContinuousLinearEquiv.coe_coe, discreteZWeightedEvol_apply]
  by_cases hnk : n ≤ k
  · rw [discreteZEvol_def, discreteZEvol_def]
    simp only [hnk, ↓reduceIte]
    have hidx : n + ↑(k - n).toNat = k := by omega
    rw [haux n (k - n).toNat x, hidx]
  · rw [discreteZEvol_def, discreteZEvol_def]
    simp only [hnk, ↓reduceIte]
    set d := (n - k).toNat
    have hidx : k + (d : ℤ) = n := by omega
    apply (discreteZEvolAux B k d).injective
    rw [(discreteZEvolAux B k d).apply_symm_apply, map_smul,
      haux k d ((discreteZEvolAux A k d).symm x),
      (discreteZEvolAux A k d).apply_symm_apply, hidx, smul_smul]
    have hpos₁ : 0 < μ k / μ n := hμ.div_pos k n
    have hpos₂ : 0 < μ n / μ k := hμ.div_pos n k
    have hratio : (μ k / μ n) * (μ n / μ k) = 1 := by
      field_simp [hμ.ne_zero k, hμ.ne_zero n]
    rw [← Real.mul_rpow hpos₁.le hpos₂.le, hratio, Real.one_rpow, one_smul]

end WeightedDiscreteBridge

/-! ### 2. Shared helper lemmas -/

section PrivateHelpers

private lemma id_fun_ne_zero {ι : Type*} [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (fun _ : ι ↦ ContinuousLinearMap.id ℝ E) ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (by simpa using DFunLike.congr_fun (congrFun h i) v)

private lemma rpow_neg_mul_rpow_le_of_le {a b M K γ α α' : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) (h : a ^ α ≤ M * b ^ α') :
    b ^ (-γ) * (K * a ^ α) ≤ (K * M) * b ^ (α' - γ) := by
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hK)
    (Real.rpow_nonneg hb.le (-γ))
  refine hmul.trans_eq ?_
  rw [show b ^ (-γ) * (K * (M * b ^ α')) = (K * M) * (b ^ α' * b ^ (-γ)) by ring,
    ← Real.rpow_add hb, ← sub_eq_add_neg]

private lemma rpow_neg_mul_le_of_rpow_le {a b M K γ α p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (h : a ^ α ≤ M * b ^ (-p)) :
    a ^ (-γ) * (K * b ^ p) ≤ (K * M) * a ^ (-γ - α) := by
  have ha_nn : 0 ≤ a ^ (-α) := Real.rpow_nonneg ha.le (-α)
  have hb_nn : 0 ≤ b ^ p := Real.rpow_nonneg hb.le p
  have hbp : b ^ p ≤ M * a ^ (-α) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha_nn) hb_nn
    have ha1 : a ^ (-α) * a ^ α = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have hb1 : b ^ (-p) * b ^ p = 1 := by
      rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
    calc
      b ^ p = (a ^ (-α) * a ^ α) * b ^ p := by rw [ha1, one_mul]
      _ ≤ a ^ (-α) * (M * b ^ (-p)) * b ^ p := h1
      _ = M * a ^ (-α) * (b ^ (-p) * b ^ p) := by ring
      _ = M * a ^ (-α) := by rw [hb1, mul_one]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbp hK)
    (Real.rpow_nonneg ha.le (-γ))
  refine hmul.trans_eq ?_
  rw [show a ^ (-γ) * (K * (M * a ^ (-α))) = (K * M) * (a ^ (-γ) * a ^ (-α)) by ring,
    ← Real.rpow_add ha, sub_eq_add_neg]

end PrivateHelpers

/-! ### 3. Discrete-time duality theorems -/

section DiscreteDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `Φ` admits a discrete `μ`-dichotomy with projector `P` and `μ` is faster than `ω`, then
every `(ω, γ)`-weighted evolution family admits an `ω`-dichotomy with the same projector `P`. -/
theorem HasDiscreteZMuDichotomyWith.weighted_of_faster
    {Φ : ℤ → ℤ → E →L[ℝ] E} {P : ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ} {K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith Φ P μ K α β)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) (γ : ℝ) :
    ∃ K' α' β' : ℝ, HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ ω γ) P ω K' α' β' := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  set α' : ℝ := min γ 0 - 1
  set β' : ℝ := max γ 0 + 1
  have hα' : α' < 0 := by linarith [min_le_right γ 0]
  have hβ' : 0 < β' := by linarith [le_max_right γ 0]
  obtain ⟨M₁, hM₁, hbd₁⟩ := hfast α α' hα hα'
  obtain ⟨M₂, hM₂, hbd₂⟩ := (isDiscreteFaster_iff_pos hμ hω).mp hfast β β' hβ hβ'
  set M : ℝ := max M₁ M₂
  have hM : 1 ≤ M := hM₁.trans (le_max_left _ _)
  refine ⟨K * M, α' - γ, β' - γ, hasDiscreteZMuDichotomyWith_iff.mpr
    ⟨one_le_mul_of_one_le_of_one_le hK hM, by linarith [min_le_left γ 0],
     by linarith [le_max_left γ 0], hidem, fun k n ↦ ?_, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩⟩
  · rw [discreteZWeightedEvol_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      hcomm k n]
  · have hdiv_ω := hω.div_pos k n
    rw [discreteZWeightedEvol_def, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv_ω.le _)]
    have hM₁_le : (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α' :=
      (hbd₁ k n hnk).trans
        (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (Real.rpow_nonneg hdiv_ω.le α'))
    exact (mul_le_mul_of_nonneg_left (hfwd k n hnk) (Real.rpow_nonneg hdiv_ω.le (-γ))).trans
      (rpow_neg_mul_rpow_le_of_le hdiv_ω (by linarith) hM₁_le)
  · have hdiv_ω := hω.div_pos k n
    rw [discreteZWeightedEvol_def, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv_ω.le _)]
    have hM₂_le : (μ k / μ n) ^ β ≤ M * (ω k / ω n) ^ β' :=
      (hbd₂ k n hkn).trans
        (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (Real.rpow_nonneg hdiv_ω.le β'))
    exact (mul_le_mul_of_nonneg_left (hbwd k n hkn) (Real.rpow_nonneg hdiv_ω.le (-γ))).trans
      (rpow_neg_mul_rpow_le_of_le hdiv_ω (by linarith) hM₂_le)

/-- Under a discrete `μ`-dichotomy with `μ` faster than `ω`, the `ω`-dichotomy spectrum is
contained in `{⊥, ⊤}`. -/
theorem discreteZSpectrum_subset_bot_top_of_faster_of_dichotomy
    {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) (hd : HasDiscreteZMuDichotomy Φ μ) :
    discreteZSpectrum Φ ω ⊆ {(⊥ : EReal), (⊤ : EReal)} := by
  obtain ⟨P, K, α, β, hdP⟩ := hd
  intro γ hγ
  cases γ with
  | bot => exact mem_insert _ _
  | top => exact mem_insert_of_mem _ (mem_singleton _)
  | coe r =>
    exfalso; apply hγ
    rw [mem_discreteZResolvent_iff, hasDiscreteZExtendedDichotomy_coe_iff]
    obtain ⟨K', α', β', hdr⟩ :=
      HasDiscreteZMuDichotomyWith.weighted_of_faster hdP hμ hω hfast r
    exact ⟨P, K', α', β', hdr⟩

/-- If `Φ` has discrete `μ`-dichotomy with projector `0` and `μ` is faster than `ω`, then
`discreteZSpectrum Φ ω = {⊤}` on any nontrivial real normed space. -/
theorem discreteZSpectrum_eq_top_of_faster_of_dichotomy_zero [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) {K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith Φ 0 μ K α β) :
    discreteZSpectrum Φ ω = {(⊤ : EReal)} := by
  have hw := HasDiscreteZMuDichotomyWith.weighted_of_faster hd hμ hω hfast
  ext γ
  rw [mem_discreteZSpectrum_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      rw [hasDiscreteZExtendedDichotomy_bot_iff]
      obtain ⟨K', α', β', hd0⟩ := hw 0
      exact ⟨0, K', α', β', hd0⟩
    | top => rfl
    | coe r =>
      exfalso; apply hγ
      rw [hasDiscreteZExtendedDichotomy_coe_iff]
      obtain ⟨K', α', β', hdr⟩ := hw r
      exact ⟨0, K', α', β', hdr⟩
  · rintro rfl hr
    rw [hasDiscreteZExtendedDichotomy_top_iff] at hr
    obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
    obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
    exact id_fun_ne_zero (discreteZDichotomyProj_eq_of_dichotomy hΦ hω hd₁ hd₂)

/-- If `Φ` has discrete `μ`-dichotomy with projector `id` and `μ` is faster than `ω`, then
`discreteZSpectrum Φ ω = {⊥}` on any nontrivial real normed space. -/
theorem discreteZSpectrum_eq_bot_of_faster_of_dichotomy_id [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) {K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    discreteZSpectrum Φ ω = {(⊥ : EReal)} := by
  have hw := HasDiscreteZMuDichotomyWith.weighted_of_faster hd hμ hω hfast
  ext γ
  rw [mem_discreteZSpectrum_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot => rfl
    | top =>
      exfalso; apply hγ
      rw [hasDiscreteZExtendedDichotomy_top_iff]
      obtain ⟨K', α', β', hd0⟩ := hw 0
      exact ⟨0, K', α', β', hd0⟩
    | coe r =>
      exfalso; apply hγ
      rw [hasDiscreteZExtendedDichotomy_coe_iff]
      obtain ⟨K', α', β', hdr⟩ := hw r
      exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, K', α', β', hdr⟩
  · rintro rfl hr
    rw [hasDiscreteZExtendedDichotomy_bot_iff] at hr
    obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
    obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
    exact id_fun_ne_zero (discreteZDichotomyProj_eq_of_dichotomy hΦ hω hd₂ hd₁)

/-- If `Φ` has discrete `μ`-dichotomy with nontrivial projector `P` (`0 ≠ P ≠ id`) and `μ` is
faster than `ω`, then `discreteZSpectrum Φ ω = {⊥, ⊤}`. -/
theorem discreteZSpectrum_eq_pair_of_faster_of_dichotomy
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {P : ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) {K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith Φ P μ K α β)
    (hP0 : P ≠ 0) (hPid : P ≠ fun _ ↦ ContinuousLinearMap.id ℝ E) :
    discreteZSpectrum Φ ω = {(⊥ : EReal), (⊤ : EReal)} := by
  have hw := HasDiscreteZMuDichotomyWith.weighted_of_faster hd hμ hω hfast
  ext γ
  rw [mem_discreteZSpectrum_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot => exact Or.inl rfl
    | top => exact Or.inr rfl
    | coe r =>
      exfalso; apply hγ
      rw [hasDiscreteZExtendedDichotomy_coe_iff]
      obtain ⟨K', α', β', hdr⟩ := hw r
      exact ⟨P, K', α', β', hdr⟩
  · rintro (rfl | rfl) hr
    · rw [hasDiscreteZExtendedDichotomy_bot_iff] at hr
      obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
      obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
      exact hP0 (discreteZDichotomyProj_eq_of_dichotomy hΦ hω hd₂ hd₁)
    · rw [hasDiscreteZExtendedDichotomy_top_iff] at hr
      obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
      obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
      exact hPid (discreteZDichotomyProj_eq_of_dichotomy hΦ hω hd₂ hd₁)

/-- Discrete slower-rate spectrum trichotomy: if `Φ` has `μ`-dichotomy and `μ` is faster than `ω`,
then `discreteZSpectrum Φ ω` equals `{⊤}`, `{⊥}`, or `{⊥, ⊤}`. -/
theorem discreteZSpectrum_of_faster_of_dichotomy [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) (hd : HasDiscreteZMuDichotomy Φ μ) :
    discreteZSpectrum Φ ω = {(⊤ : EReal)} ∨
      discreteZSpectrum Φ ω = {(⊥ : EReal)} ∨
      discreteZSpectrum Φ ω = {(⊥ : EReal), (⊤ : EReal)} := by
  rcases hd with ⟨P, K, α, β, hdP⟩
  by_cases hP0 : P = 0
  · subst hP0
    exact Or.inl (discreteZSpectrum_eq_top_of_faster_of_dichotomy_zero hΦ hμ hω hfast hdP)
  · by_cases hPid : P = fun _ ↦ ContinuousLinearMap.id ℝ E
    · subst hPid
      exact Or.inr (Or.inl (discreteZSpectrum_eq_bot_of_faster_of_dichotomy_id hΦ hμ hω hfast hdP))
    · exact Or.inr (Or.inr
        (discreteZSpectrum_eq_pair_of_faster_of_dichotomy hΦ hμ hω hfast hdP hP0 hPid))

/-- Discrete duality obstruction: if `Φ` admits `μ`-dichotomy and `μ` is faster than `ω`, then `Φ`
cannot admit `ω`-bounded growth on any nontrivial real normed space. -/
theorem not_hasDiscreteZMuGrowth_of_faster_of_dichotomy [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) (hd : HasDiscreteZMuDichotomy Φ μ) :
    ¬ HasDiscreteZMuGrowth Φ ω := by
  rintro ⟨K, a, hg⟩
  have hsub := discreteZSpectrum_subset_Icc_of_growth hω hg
  rcases discreteZSpectrum_of_faster_of_dichotomy hΦ hμ hω hfast hd with heq | heq | heq
  · have htop : (⊤ : EReal) ∈ discreteZSpectrum Φ ω := by rw [heq]; exact mem_singleton ⊤
    exact absurd (hsub htop).2 (not_le.mpr (EReal.coe_lt_top a))
  · have hbot : (⊥ : EReal) ∈ discreteZSpectrum Φ ω := by rw [heq]; exact mem_singleton ⊥
    exact absurd (hsub hbot).1 (not_le.mpr (EReal.bot_lt_coe (-a)))
  · have htop : (⊤ : EReal) ∈ discreteZSpectrum Φ ω := by
      rw [heq]; exact mem_insert_of_mem ⊥ (mem_singleton ⊤)
    exact absurd (hsub htop).2 (not_le.mpr (EReal.coe_lt_top a))

/-- Discrete faster-rate spectral collapse: if `Φ` has `ω`-bounded growth and `μ` is faster than
`ω`, then `discreteZSpectrum Φ μ = {0}` on any nontrivial real normed space. -/
theorem discreteZSpectrum_eq_singleton_zero_of_faster_of_growth [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) (hg : HasDiscreteZMuGrowth Φ ω) :
    discreteZSpectrum Φ μ = {(0 : EReal)} := by
  obtain ⟨K, a, hg₀⟩ := hg
  have hK0 : 0 ≤ K := by linarith [hg₀.1]
  set a' : ℝ := a + 1
  have ha' : 0 < a' := by linarith [hg₀.2.1]
  have hg' : HasDiscreteZMuGrowthWith Φ ω K a' := hg₀.mono hω le_rfl (by linarith)
  have hpos : ∀ γ : ℝ, 0 < γ → ∃ K' α' : ℝ,
      HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K' α' 1 := by
    intro γ hγ
    obtain ⟨M, hM, hbd⟩ := hfast (-γ / 2) (-a') (by linarith) (neg_lt_zero.mpr ha')
    refine ⟨K * M, -γ / 2, hasDiscreteZMuDichotomyWith_id hμ
      (one_le_mul_of_one_le_of_one_le hg'.1 hM) (by linarith) fun k n hnk ↦ ?_⟩
    have hdiv_μ := hμ.div_pos k n
    rw [discreteZWeightedEvol_def, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv_μ.le _)]
    have h1 := mul_le_mul_of_nonneg_left (hg'.bound_of_le hω hnk)
      (Real.rpow_nonneg hdiv_μ.le (-γ))
    have h2 := rpow_neg_mul_le_of_rpow_le (γ := γ) hdiv_μ (hω.div_pos k n) hK0 (hbd k n hnk)
    refine h1.trans (h2.trans_eq ?_)
    congr 2; ring
  have hneg : ∀ γ : ℝ, γ < 0 → ∃ K' β' : ℝ,
      HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) 0 μ K' (-1) β' := by
    intro γ hγ
    obtain ⟨M, hM, hbd⟩ :=
      (isDiscreteFaster_iff_pos hμ hω).mp hfast (-γ / 2) a' (by linarith) ha'
    refine ⟨K * M, -γ / 2, hasDiscreteZMuDichotomyWith_zero hμ
      (one_le_mul_of_one_le_of_one_le hg'.1 hM) (by linarith) fun k n hkn ↦ ?_⟩
    have hdiv_μ := hμ.div_pos k n
    rw [discreteZWeightedEvol_def, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv_μ.le _)]
    have h1 := mul_le_mul_of_nonneg_left (hg'.bound_of_ge hω hkn)
      (Real.rpow_nonneg hdiv_μ.le (-γ))
    have h2 := rpow_neg_mul_le_of_rpow_le (γ := γ) (p := -a') hdiv_μ (hω.div_pos k n) hK0
      (by simpa only [neg_neg] using hbd k n hkn)
    refine h1.trans (h2.trans_eq ?_)
    congr 2; ring
  ext γ
  rw [mem_discreteZSpectrum_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      obtain ⟨K', β', hd⟩ := hneg (-1) (by norm_num)
      exact (Iic_subset_discreteZResolvent_of_zero hμ hd) (mem_Iic.mpr bot_le)
    | top =>
      exfalso; apply hγ
      obtain ⟨K', α', hd⟩ := hpos 1 one_pos
      exact (Ici_subset_discreteZResolvent_of_id hμ hd) (mem_Ici.mpr le_top)
    | coe r =>
      by_contra hne
      have hr : r ≠ 0 := fun h ↦ hne (by simp [h])
      apply hγ
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · obtain ⟨K', β', hd⟩ := hneg r hlt
        exact (Iic_subset_discreteZResolvent_of_zero hμ hd) (mem_Iic.mpr le_rfl)
      · obtain ⟨K', α', hd⟩ := hpos r hgt
        exact (Ici_subset_discreteZResolvent_of_id hμ hd) (mem_Ici.mpr le_rfl)
  · rintro rfl hr
    rw [← EReal.coe_zero, hasDiscreteZExtendedDichotomy_coe_iff,
      hasDiscreteZMuDichotomy_iff] at hr
    obtain ⟨P, K₀, α₀, β₀, hd₀⟩ := hr
    have hmin : 0 < min (-α₀) β₀ := lt_min (neg_pos.mpr hd₀.2.1) hd₀.2.2.1
    set δ : ℝ := (min (-α₀) β₀) / 2
    have hδ_pos : 0 < δ := half_pos hmin
    have hδ_lt : δ < min (-α₀) β₀ := half_lt_self hmin
    have hd_pos := hd₀.weighted_of_abs_sub_lt (γ := δ) hμ
      (by rw [sub_zero, abs_of_pos hδ_pos]; exact hδ_lt)
    have hd_neg := hd₀.weighted_of_abs_sub_lt (γ := -δ) hμ
      (by rw [sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt)
    obtain ⟨K₁, α₁, hid⟩ := hpos δ hδ_pos
    obtain ⟨K₂, β₂, hzero⟩ := hneg (-δ) (neg_lt_zero.mpr hδ_pos)
    have hP_id : P = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      discreteZDichotomyProj_eq_of_dichotomy hΦ hμ hd_pos hid
    have hP_zero : P = 0 :=
      discreteZDichotomyProj_eq_of_dichotomy hΦ hμ hd_neg hzero
    exact id_fun_ne_zero (hP_id.symm.trans hP_zero)

/-- Discrete dual obstruction: if `Φ` has `ω`-bounded growth and `μ` is faster than `ω`, then
`Φ` cannot admit `μ`-dichotomy on any nontrivial real normed space. -/
theorem not_hasDiscreteZMuDichotomy_of_faster_of_growth [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hfast : IsDiscreteFaster μ ω) (hg : HasDiscreteZMuGrowth Φ ω) :
    ¬ HasDiscreteZMuDichotomy Φ μ := by
  intro hd
  have h0_mem : (0 : EReal) ∈ discreteZSpectrum Φ μ := by
    rw [discreteZSpectrum_eq_singleton_zero_of_faster_of_growth hΦ hμ hω hfast hg]
    exact mem_singleton _
  rw [mem_discreteZSpectrum_iff, ← EReal.coe_zero, hasDiscreteZExtendedDichotomy_coe_iff,
    discreteZWeightedEvol_zero] at h0_mem
  exact h0_mem hd

end DiscreteDuality

/-! ### 4. Continuous-time duality theorems -/

section ContinuousDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `Φ` admits a continuous-time uniform `μ`-dichotomy with projector `P` and `μ` is faster
than `ω`, then every `(ω, γ)`-shifted evolution family admits a uniform `ω`-dichotomy with the
same projector `P`. -/
theorem HasContUniformZMuDichotomyWith.shifted_of_faster
    {Φ : ℝ → ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ} {K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith Φ P μ K α β)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) (γ : ℝ) :
    ∃ K' α' β' : ℝ, HasContUniformZMuDichotomyWith (shiftedEvol Φ ω γ) P ω K' α' β' := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  set α' : ℝ := min γ 0 - 1
  set β' : ℝ := max γ 0 + 1
  have hα' : α' < 0 := by linarith [min_le_right γ 0]
  have hβ' : 0 < β' := by linarith [le_max_right γ 0]
  obtain ⟨M₁, hM₁, hbd₁⟩ := hfast α α' hα hα'
  obtain ⟨M₂, hM₂, hbd₂⟩ := (isContFaster_iff_pos hμ hω).mp hfast β β' hβ hβ'
  set M : ℝ := max M₁ M₂
  have hM : 1 ≤ M := hM₁.trans (le_max_left _ _)
  refine ⟨K * M, α' - γ, β' - γ, hasContUniformZMuDichotomyWith_iff.mpr
    ⟨one_le_mul_of_one_le_of_one_le hK hM, by linarith [min_le_left γ 0],
     by linarith [le_max_left γ 0], hidem, fun t s ↦ ?_, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩⟩
  · rw [shiftedEvol_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm t s]
  · have hdiv_ω := hω.div_pos t s
    rw [shiftedEvol_def, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv_ω.le _)]
    have hM₁_le : (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α' :=
      (hbd₁ t s hst).trans
        (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (Real.rpow_nonneg hdiv_ω.le α'))
    exact (mul_le_mul_of_nonneg_left (hfwd t s hst) (Real.rpow_nonneg hdiv_ω.le (-γ))).trans
      (rpow_neg_mul_rpow_le_of_le hdiv_ω (by linarith) hM₁_le)
  · have hdiv_ω := hω.div_pos t s
    rw [shiftedEvol_def, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv_ω.le _)]
    have hM₂_le : (μ t / μ s) ^ β ≤ M * (ω t / ω s) ^ β' :=
      (hbd₂ t s hts).trans
        (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (Real.rpow_nonneg hdiv_ω.le β'))
    exact (mul_le_mul_of_nonneg_left (hbwd t s hts) (Real.rpow_nonneg hdiv_ω.le (-γ))).trans
      (rpow_neg_mul_rpow_le_of_le hdiv_ω (by linarith) hM₂_le)

/-- Under a continuous-time uniform `μ`-dichotomy with `μ` faster than `ω`, the extended
`ω`-dichotomy spectrum is contained in `{⊥, ⊤}`. -/
theorem contExtendedSpectrum_subset_bot_top_of_faster_of_dichotomy
    {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) (hd : HasContUniformZMuDichotomy Φ μ) :
    contExtendedSpectrum Φ ω ⊆ {(⊥ : EReal), (⊤ : EReal)} := by
  obtain ⟨P, K, α, β, hdP⟩ := hd
  intro γ hγ
  cases γ with
  | bot => exact mem_insert _ _
  | top => exact mem_insert_of_mem _ (mem_singleton _)
  | coe r =>
    exfalso; apply hγ
    rw [mem_contExtendedResolvent_iff, hasContExtendedDichotomy_coe_iff]
    obtain ⟨K', α', β', hdr⟩ :=
      HasContUniformZMuDichotomyWith.shifted_of_faster hdP hμ hω hfast r
    exact ⟨P, K', α', β', hdr⟩

/-- If `Φ` has continuous-time uniform `μ`-dichotomy with projector `0` and `μ` is faster than
`ω`, then `contExtendedSpectrum Φ ω = {⊤}` on any nontrivial real normed space. -/
theorem contExtendedSpectrum_eq_top_of_faster_of_dichotomy_zero [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) {K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith Φ 0 μ K α β) :
    contExtendedSpectrum Φ ω = {(⊤ : EReal)} := by
  have hw := HasContUniformZMuDichotomyWith.shifted_of_faster hd hμ hω hfast
  ext γ
  rw [mem_contExtendedSpectrum_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      rw [hasContExtendedDichotomy_bot_iff]
      obtain ⟨K', α', β', hd0⟩ := hw 0
      exact ⟨0, K', α', β', hd0⟩
    | top => rfl
    | coe r =>
      exfalso; apply hγ
      rw [hasContExtendedDichotomy_coe_iff]
      obtain ⟨K', α', β', hdr⟩ := hw r
      exact ⟨0, K', α', β', hdr⟩
  · rintro rfl hr
    rw [hasContExtendedDichotomy_top_iff] at hr
    obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
    obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
    exact id_fun_ne_zero (contDichotomyProj_eq_of_dichotomy hΦ hω hd₁ hd₂)

/-- If `Φ` has continuous-time uniform `μ`-dichotomy with projector `id` and `μ` is faster than
`ω`, then `contExtendedSpectrum Φ ω = {⊥}` on any nontrivial real normed space. -/
theorem contExtendedSpectrum_eq_bot_of_faster_of_dichotomy_id [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) {K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    contExtendedSpectrum Φ ω = {(⊥ : EReal)} := by
  have hw := HasContUniformZMuDichotomyWith.shifted_of_faster hd hμ hω hfast
  ext γ
  rw [mem_contExtendedSpectrum_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot => rfl
    | top =>
      exfalso; apply hγ
      rw [hasContExtendedDichotomy_top_iff]
      obtain ⟨K', α', β', hd0⟩ := hw 0
      exact ⟨0, K', α', β', hd0⟩
    | coe r =>
      exfalso; apply hγ
      rw [hasContExtendedDichotomy_coe_iff]
      obtain ⟨K', α', β', hdr⟩ := hw r
      exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, K', α', β', hdr⟩
  · rintro rfl hr
    rw [hasContExtendedDichotomy_bot_iff] at hr
    obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
    obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
    exact id_fun_ne_zero (contDichotomyProj_eq_of_dichotomy hΦ hω hd₂ hd₁)

/-- If `Φ` has continuous-time uniform `μ`-dichotomy with nontrivial projector `P` (`0 ≠ P ≠ id`)
and `μ` is faster than `ω`, then `contExtendedSpectrum Φ ω = {⊥, ⊤}`. -/
theorem contExtendedSpectrum_eq_pair_of_faster_of_dichotomy
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {P : ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) {K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith Φ P μ K α β)
    (hP0 : P ≠ 0) (hPid : P ≠ fun _ ↦ ContinuousLinearMap.id ℝ E) :
    contExtendedSpectrum Φ ω = {(⊥ : EReal), (⊤ : EReal)} := by
  have hw := HasContUniformZMuDichotomyWith.shifted_of_faster hd hμ hω hfast
  ext γ
  rw [mem_contExtendedSpectrum_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot => exact Or.inl rfl
    | top => exact Or.inr rfl
    | coe r =>
      exfalso; apply hγ
      rw [hasContExtendedDichotomy_coe_iff]
      obtain ⟨K', α', β', hdr⟩ := hw r
      exact ⟨P, K', α', β', hdr⟩
  · rintro (rfl | rfl) hr
    · rw [hasContExtendedDichotomy_bot_iff] at hr
      obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
      obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
      exact hP0 (contDichotomyProj_eq_of_dichotomy hΦ hω hd₂ hd₁)
    · rw [hasContExtendedDichotomy_top_iff] at hr
      obtain ⟨r, K₁, α₁, β₁, hd₁⟩ := hr
      obtain ⟨K₂, α₂, β₂, hd₂⟩ := hw r
      exact hPid (contDichotomyProj_eq_of_dichotomy hΦ hω hd₂ hd₁)

/-- Continuous-time slower-rate spectrum trichotomy: if `Φ` has uniform `μ`-dichotomy and `μ` is
faster than `ω`, then `contExtendedSpectrum Φ ω` equals `{⊤}`, `{⊥}`, or `{⊥, ⊤}`. -/
theorem contExtendedSpectrum_of_faster_of_dichotomy [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) (hd : HasContUniformZMuDichotomy Φ μ) :
    contExtendedSpectrum Φ ω = {(⊤ : EReal)} ∨
      contExtendedSpectrum Φ ω = {(⊥ : EReal)} ∨
      contExtendedSpectrum Φ ω = {(⊥ : EReal), (⊤ : EReal)} := by
  rcases hd with ⟨P, K, α, β, hdP⟩
  by_cases hP0 : P = 0
  · subst hP0
    exact Or.inl (contExtendedSpectrum_eq_top_of_faster_of_dichotomy_zero hΦ hμ hω hfast hdP)
  · by_cases hPid : P = fun _ ↦ ContinuousLinearMap.id ℝ E
    · subst hPid
      exact Or.inr (Or.inl
        (contExtendedSpectrum_eq_bot_of_faster_of_dichotomy_id hΦ hμ hω hfast hdP))
    · exact Or.inr (Or.inr
        (contExtendedSpectrum_eq_pair_of_faster_of_dichotomy hΦ hμ hω hfast hdP hP0 hPid))

/-- Continuous-time duality obstruction: if `Φ` admits uniform `μ`-dichotomy and `μ` is faster than
`ω`, then `Φ` cannot admit uniform `ω`-bounded growth on any nontrivial real normed space. -/
theorem not_hasContUniformMuGrowth_of_faster_of_dichotomy [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) (hd : HasContUniformZMuDichotomy Φ μ) :
    ¬ HasContUniformMuGrowth Φ ω := by
  rintro ⟨K, a, hg⟩
  have hsub := contExtendedSpectrum_subset_Icc_of_growth hω hg
  rcases contExtendedSpectrum_of_faster_of_dichotomy hΦ hμ hω hfast hd with heq | heq | heq
  · have htop : (⊤ : EReal) ∈ contExtendedSpectrum Φ ω := by rw [heq]; exact mem_singleton ⊤
    exact absurd (hsub htop).2 (not_le.mpr (EReal.coe_lt_top a))
  · have hbot : (⊥ : EReal) ∈ contExtendedSpectrum Φ ω := by rw [heq]; exact mem_singleton ⊥
    exact absurd (hsub hbot).1 (not_le.mpr (EReal.bot_lt_coe (-a)))
  · have htop : (⊤ : EReal) ∈ contExtendedSpectrum Φ ω := by
      rw [heq]; exact mem_insert_of_mem ⊥ (mem_singleton ⊤)
    exact absurd (hsub htop).2 (not_le.mpr (EReal.coe_lt_top a))

/-- Continuous-time faster-rate spectral collapse: if `Φ` has uniform `ω`-bounded growth and `μ`
is faster than `ω`, then `contExtendedSpectrum Φ μ = {0}` on any nontrivial real normed space. -/
theorem contExtendedSpectrum_eq_singleton_zero_of_faster_of_growth [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) (hg : HasContUniformMuGrowth Φ ω) :
    contExtendedSpectrum Φ μ = {(0 : EReal)} := by
  obtain ⟨K, a, hg₀⟩ := hg
  have hK0 : 0 ≤ K := by linarith [hg₀.1]
  set a' : ℝ := a + 1
  have ha' : 0 < a' := by linarith [hg₀.2.1]
  have hg' : HasContUniformMuGrowthWith Φ ω K a' := hg₀.mono hω le_rfl (by linarith)
  have hpos : ∀ γ : ℝ, 0 < γ → ∃ K' α' : ℝ,
      HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K' α' 1 := by
    intro γ hγ
    obtain ⟨M, hM, hbd⟩ := hfast (-γ / 2) (-a') (by linarith) (neg_lt_zero.mpr ha')
    refine ⟨K * M, -γ / 2, hasContUniformZMuDichotomyWith_id hμ
      (one_le_mul_of_one_le_of_one_le hg'.1 hM) (by linarith) fun t s hst ↦ ?_⟩
    have hdiv_μ := hμ.div_pos t s
    rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hdiv_μ.le _)]
    have h1 := mul_le_mul_of_nonneg_left (hg'.bound_of_le hω hst)
      (Real.rpow_nonneg hdiv_μ.le (-γ))
    have h2 := rpow_neg_mul_le_of_rpow_le (γ := γ) hdiv_μ (hω.div_pos t s) hK0 (hbd t s hst)
    refine h1.trans (h2.trans_eq ?_)
    congr 2; ring
  have hneg : ∀ γ : ℝ, γ < 0 → ∃ K' β' : ℝ,
      HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) 0 μ K' (-1) β' := by
    intro γ hγ
    obtain ⟨M, hM, hbd⟩ :=
      (isContFaster_iff_pos hμ hω).mp hfast (-γ / 2) a' (by linarith) ha'
    refine ⟨K * M, -γ / 2, hasContUniformZMuDichotomyWith_zero hμ
      (one_le_mul_of_one_le_of_one_le hg'.1 hM) (by linarith) fun t s hts ↦ ?_⟩
    have hdiv_μ := hμ.div_pos t s
    rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hdiv_μ.le _)]
    have h1 := mul_le_mul_of_nonneg_left (hg'.bound_of_ge hω hts)
      (Real.rpow_nonneg hdiv_μ.le (-γ))
    have h2 := rpow_neg_mul_le_of_rpow_le (γ := γ) (p := -a') hdiv_μ (hω.div_pos t s) hK0
      (by simpa only [neg_neg] using hbd t s hts)
    refine h1.trans (h2.trans_eq ?_)
    congr 2; ring
  ext γ
  rw [mem_contExtendedSpectrum_iff, mem_singleton_iff]
  constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      obtain ⟨K', β', hd⟩ := hneg (-1) (by norm_num)
      exact (Iic_subset_contExtendedResolvent_of_zero hμ hd) (mem_Iic.mpr bot_le)
    | top =>
      exfalso; apply hγ
      obtain ⟨K', α', hd⟩ := hpos 1 one_pos
      exact (Ici_subset_contExtendedResolvent_of_id hμ hd) (mem_Ici.mpr le_top)
    | coe r =>
      by_contra hne
      have hr : r ≠ 0 := fun h ↦ hne (by simp [h])
      apply hγ
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · obtain ⟨K', β', hd⟩ := hneg r hlt
        exact (Iic_subset_contExtendedResolvent_of_zero hμ hd) (mem_Iic.mpr le_rfl)
      · obtain ⟨K', α', hd⟩ := hpos r hgt
        exact (Ici_subset_contExtendedResolvent_of_id hμ hd) (mem_Ici.mpr le_rfl)
  · rintro rfl hr
    rw [← EReal.coe_zero, hasContExtendedDichotomy_coe_iff,
      hasContUniformZMuDichotomy_iff] at hr
    obtain ⟨P, K₀, α₀, β₀, hd₀⟩ := hr
    have hmin : 0 < min (-α₀) β₀ := lt_min (neg_pos.mpr hd₀.2.1) hd₀.2.2.1
    set δ : ℝ := (min (-α₀) β₀) / 2
    have hδ_pos : 0 < δ := half_pos hmin
    have hδ_lt : δ < min (-α₀) β₀ := half_lt_self hmin
    have hd_pos := hd₀.shifted_of_abs_sub_lt (γ := δ) hμ
      (by rw [sub_zero, abs_of_pos hδ_pos]; exact hδ_lt)
    have hd_neg := hd₀.shifted_of_abs_sub_lt (γ := -δ) hμ
      (by rw [sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt)
    obtain ⟨K₁, α₁, hid⟩ := hpos δ hδ_pos
    obtain ⟨K₂, β₂, hzero⟩ := hneg (-δ) (neg_lt_zero.mpr hδ_pos)
    have hP_id : P = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      contDichotomyProj_eq_of_dichotomy hΦ hμ hd_pos hid
    have hP_zero : P = 0 :=
      contDichotomyProj_eq_of_dichotomy hΦ hμ hd_neg hzero
    exact id_fun_ne_zero (hP_id.symm.trans hP_zero)

/-- Continuous-time dual obstruction: if `Φ` has uniform `ω`-bounded growth and `μ` is faster than
`ω`, then `Φ` cannot admit uniform `μ`-dichotomy on any nontrivial real normed space. -/
theorem not_hasContUniformZMuDichotomy_of_faster_of_growth [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hfast : IsContFaster μ ω) (hg : HasContUniformMuGrowth Φ ω) :
    ¬ HasContUniformZMuDichotomy Φ μ := by
  intro hd
  have h0_mem : (0 : EReal) ∈ contExtendedSpectrum Φ μ := by
    rw [contExtendedSpectrum_eq_singleton_zero_of_faster_of_growth hΦ hμ hω hfast hg]
    exact mem_singleton _
  rw [mem_contExtendedSpectrum_iff, ← EReal.coe_zero, hasContExtendedDichotomy_coe_iff,
    shiftedEvol_zero] at h0_mem
  exact h0_mem hd

end ContinuousDuality

end Papers.arxiv_2507_21940
