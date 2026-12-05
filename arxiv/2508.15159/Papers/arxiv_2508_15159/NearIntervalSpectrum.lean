module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ramabadran, Johannes van Vliet,
   "Spectrality of Product Sets with a Perturbed Interval Factor", arXiv:2508.15159,
   https://arxiv.org/abs/2508.15159. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15159.NearIntervalOverlap
public import Papers.arxiv_2508_15159.SecondFactorSpectrality
public import Papers.arxiv_2508_15159.WienerLocalInversion

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Near-Interval Spectrum Rigidity (`[KL02]` Theorem 1.2(b)) and Footnote 1 Example

Formalizes Theorem 1.2(b) (`thm_KL_b`), the combined Theorem 1.2 (`thm_KL`), and the
low-frequency zero example from Footnote 1 (`footnote1ExampleSet`, `footnote1Example_properties`)
of Ramabadran and van Vliet (2025), `arXiv:2508.15159`:

1. **`thm_KL_b` (`[KL02]`)**: if $E \subseteq [0, 3/2 - \varepsilon]$ ($\varepsilon > 0$) is
   measurable with Lebesgue measure $1$ and $\Lambda \subseteq \mathbb{R}$ is a spectrum of $E$
   with $0 \in \Lambda$, then $\Lambda = \mathbb{Z}$ (and in particular $\Lambda$ is discrete,
   `discreteTopology_of_isSpectrumOfReal_nearInterval`).
   - $\Lambda \subseteq \mathbb{Z}$ follows by taking $r = 1 - 1 / (n + 2) \to 1^-$ in
     `wiener_sinc_sq_spectral_sum`, forcing $\mathrm{sinc}(\pi \lambda) = 0$ for all
     $\lambda \in \Lambda \setminus \{0\}$.
   - $\mathbb{Z} \subseteq \Lambda$ follows by comparing `wiener_sinc_sq_spectral_sum` for
     $(E, \Lambda)$ and $([0, 1), \mathbb{Z})$ at $r = 1 / (|k| + 2) \in (0, 1)$, where
     $\mathrm{sinc}(\pi r k) > 0$.
2. **`thm_KL`**: combined Theorem 1.2 (`\label{thm_KL}`) pairing `[KL02]` tiling rigidity (a) and
   spectrum rigidity (b).
3. **Footnote 1 example**: $E = [0, 1/2] \cup [3/4, 5/4] \subseteq [0, 5/4]$ has measure $1$ and
   satisfies $\widehat{\mathbf{1}_E}(2/3) = 0$ with $2/3 \in (-1, 1)$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_15159

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Real FourierTransform Topology

/-! ### 1. Theorem 1.2(b): Near-Interval Spectrum Rigidity (`[KL02]`) -/

section SpectrumRigidity

/-- The half-open unit interval $[0, 1)$ admits $\mathbb{Z}$ as a 1D spectrum. -/
theorem unitIco_isSpectrumOfReal_int :
    IsSpectrumOfReal (Set.Ico (0 : ℝ) 1) (Set.range (Int.cast : ℤ → ℝ)) := by
  have hE_eq : finOne '' Set.Ico (0 : ℝ) 1 = unitCubeIco 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ico, mem_unitCubeIco_iff]
    refine ⟨?_, fun hx ↦ ⟨x 0, hx 0, finOne_coord_zero x⟩⟩
    rintro ⟨t, ht, rfl⟩ i
    simpa [finOne_apply] using ht
  have hZ_eq : finOne '' Set.range (Int.cast : ℤ → ℝ) = Set.range (zLatticeVec (d := 1)) := by
    ext x
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨fun _ ↦ k, ?_⟩
      ext i
      simp [zLatticeVec_apply, finOne_apply]
    · rintro ⟨k, rfl⟩
      refine ⟨(k 0 : ℝ), ⟨k 0, rfl⟩, ?_⟩
      ext i
      fin_cases i
      simp [zLatticeVec_apply, finOne_apply]
  have hvol1 : volume (finOne '' Set.Ico (0 : ℝ) 1) = 1 := by
    rw [volume_image_finOne, Real.volume_Ico]
    norm_num
  rw [isSpectrumOfReal_iff]
  refine ⟨measurableSet_Ico, ?_, ?_, ?_⟩
  · rw [Real.volume_Ico]; norm_num
  · rw [Real.volume_Ico]; norm_num
  · rw [hvol1, inv_one, one_smul, hE_eq, hZ_eq]
    exact isSpectralPair_restrict_unitCubeIco 1

private lemma subset_int_of_isSpectrumOfReal_nearInterval
    {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (h0 : (0 : ℝ) ∈ Λ) (hspec : IsSpectrumOfReal E Λ) :
    Λ ⊆ Set.range (Int.cast : ℤ → ℝ) := by
  intro l hl
  by_cases hl0 : l = 0
  · subst hl0
    exact ⟨0, Int.cast_zero⟩
  · let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_lo : ∀ n : ℕ, 1 / 2 ≤ rSeq n := fun n ↦ by
      dsimp only [rSeq]
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn
      linarith
    have hr_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ by linarith [hr_lo n]
    have hr_lt : ∀ n : ℕ, rSeq n < 1 := fun n ↦ by
      dsimp only [rSeq]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      linarith [one_div_pos.mpr hn]
    have hbound : ∀ n : ℕ,
        (1 / 2 : ℝ) * (Real.sinc (Real.pi * rSeq n * l)) ^ 2 ≤ 1 / ((n : ℝ) + 2) := fun n ↦ by
      obtain ⟨hsumm, hsum⟩ := wiener_sinc_sq_spectral_sum hL hε hmeas hsub hvol hspec
        (hr_pos n) (hr_lt n)
      let f : Λ → ℝ := fun x ↦ rSeq n * (Real.sinc (Real.pi * rSeq n * x.1)) ^ 2
      have hne : (⟨0, h0⟩ : Λ) ≠ ⟨l, hl⟩ := fun h ↦ hl0 (congrArg Subtype.val h).symm
      have hpair_le : ∑ x ∈ ({⟨0, h0⟩, ⟨l, hl⟩} : Finset Λ), f x ≤ ∑' x : Λ, f x :=
        hsumm.sum_le_tsum {⟨0, h0⟩, ⟨l, hl⟩} fun x _ ↦
          mul_nonneg (hr_pos n).le (sq_nonneg _)
      rw [Finset.sum_pair hne, hsum] at hpair_le
      have hf0 : f ⟨0, h0⟩ = rSeq n := by
        simp [f]
      have hfl : f ⟨l, hl⟩ = rSeq n * (Real.sinc (Real.pi * rSeq n * l)) ^ 2 := rfl
      have hle_rem : rSeq n * (Real.sinc (Real.pi * rSeq n * l)) ^ 2 ≤ 1 - rSeq n := by
        linarith
      have hhalf_le : (1 / 2 : ℝ) * (Real.sinc (Real.pi * rSeq n * l)) ^ 2 ≤
          rSeq n * (Real.sinc (Real.pi * rSeq n * l)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hr_lo n) (sq_nonneg _)
      have hrem_eq : 1 - rSeq n = 1 / ((n : ℝ) + 2) := by
        dsimp only [rSeq]
        ring
      linarith
    have hr_tend : Tendsto rSeq atTop (𝓝 (1 : ℝ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rSeq] using tendsto_const_nhds.sub hdiv
    have hlhs_tend :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.sinc (Real.pi * rSeq n * l)) ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * (Real.sinc (Real.pi * l)) ^ 2)) := by
      have harg : Tendsto (fun n : ℕ ↦ Real.pi * rSeq n * l) atTop (𝓝 (Real.pi * l)) := by
        simpa [mul_one] using (tendsto_const_nhds.mul hr_tend).mul_const l
      have hsinc := (Real.continuous_sinc.continuousAt.tendsto).comp harg
      exact tendsto_const_nhds.mul (hsinc.pow 2)
    have hrhs_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hle0 : (1 / 2 : ℝ) * (Real.sinc (Real.pi * l)) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hbound)
    have hsinc0 : Real.sinc (Real.pi * l) = 0 := by
      have hsq0 : (Real.sinc (Real.pi * l)) ^ 2 ≤ 0 := by linarith
      have hsq_eq0 : (Real.sinc (Real.pi * l)) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq_eq0
    have hpil_ne : Real.pi * l ≠ 0 := mul_ne_zero Real.pi_ne_zero hl0
    rw [Real.sinc_of_ne_zero hpil_ne, div_eq_zero_iff] at hsinc0
    have hsin0 : Real.sin (Real.pi * l) = 0 := hsinc0.resolve_right hpil_ne
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    refine ⟨k, ?_⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

/-- **Theorem 1.2(b) (`[KL02]`)**: if $E \subseteq [0, L]$ is measurable with measure $1$,
$L = \frac{3}{2} - \varepsilon$ for some $\varepsilon > 0$, $0 \in \Lambda$, and $\Lambda$ is a
spectrum of $E$, then $\Lambda = \mathbb{Z}$. -/
theorem thm_KL_b {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (h0 : (0 : ℝ) ∈ Λ) (hspec : IsSpectrumOfReal E Λ) :
    Λ = Set.range (Int.cast : ℤ → ℝ) := by
  have hΛ_sub : Λ ⊆ Set.range (Int.cast : ℤ → ℝ) :=
    subset_int_of_isSpectrumOfReal_nearInterval hL hε hmeas hsub hvol h0 hspec
  refine Set.Subset.antisymm hΛ_sub ?_
  rintro _ ⟨k₀, rfl⟩
  by_contra hk₀
  let r : ℝ := 1 / (|(k₀ : ℝ)| + 2)
  have hr0 : 0 < r := by
    dsimp only [r]
    positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    have hge : (2 : ℝ) ≤ |(k₀ : ℝ)| + 2 := by linarith [abs_nonneg (k₀ : ℝ)]
    have hle : 1 / (|(k₀ : ℝ)| + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge
    linarith
  have hI_sub : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc 0 (3 / 2 - 1 / 4) := fun x hx ↦
    ⟨hx.1, by linarith [hx.2]⟩
  have hI_vol : volume (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ico]; norm_num
  obtain ⟨hsumm_E, hsum_E⟩ :=
    wiener_sinc_sq_spectral_sum hL hε hmeas hsub hvol hspec hr0 hr1
  obtain ⟨hsumm_I, hsum_I⟩ :=
    wiener_sinc_sq_spectral_sum rfl (by norm_num : (0 : ℝ) < 1 / 4) measurableSet_Ico
      hI_sub hI_vol unitIco_isSpectrumOfReal_int hr0 hr1
  let g : ℤ → ℝ := fun k ↦ r * (Real.sinc (Real.pi * r * (k : ℝ))) ^ 2
  let eZ : ℤ ≃ Set.range (Int.cast : ℤ → ℝ) :=
    Equiv.ofInjective (Int.cast : ℤ → ℝ) Int.cast_injective
  have hsum_Z_eq : (∑' k : ℤ, g k) = 1 := by
    rw [← eZ.tsum_eq (fun m : Set.range (Int.cast : ℤ → ℝ) ↦
      r * (Real.sinc (Real.pi * r * m.1)) ^ 2)] at hsum_I
    exact hsum_I
  have hsumm_Z : Summable g := (eZ.summable_iff).mpr hsumm_I
  let S : Set ℤ := {k : ℤ | (k : ℝ) ∈ Λ}
  let eS : S ≃ Λ :=
    { toFun := fun k ↦ ⟨(k.1 : ℝ), k.2⟩
      invFun := fun l ↦ ⟨(hΛ_sub l.2).choose, by
        change ((hΛ_sub l.2).choose : ℝ) ∈ Λ
        rw [(hΛ_sub l.2).choose_spec]
        exact l.2⟩
      left_inv := fun k ↦ Subtype.ext (Int.cast_injective (hΛ_sub k.2).choose_spec)
      right_inv := fun l ↦ Subtype.ext (hΛ_sub l.2).choose_spec }
  have hsum_S_eq : (∑' k : S, g k.1) = 1 := by
    have heq : (fun k : S ↦ g k.1) =
        fun k : S ↦ r * (Real.sinc (Real.pi * r * (eS k).1)) ^ 2 := rfl
    rw [heq, eS.tsum_eq (fun l : Λ ↦ r * (Real.sinc (Real.pi * r * l.1)) ^ 2)]
    exact hsum_E
  have hsplit := hsumm_Z.tsum_subtype_add_tsum_subtype_compl S
  rw [hsum_Z_eq, hsum_S_eq] at hsplit
  have hcompl_zero : (∑' k : (Sᶜ : Set ℤ), g k.1) = 0 := by linarith
  have hk₀_compl : k₀ ∈ (Sᶜ : Set ℤ) := hk₀
  have hsumm_compl : Summable (fun k : (Sᶜ : Set ℤ) ↦ g k.1) :=
    hsumm_Z.comp_injective Subtype.coe_injective
  have hk₀_le : g k₀ ≤ ∑' k : (Sᶜ : Set ℤ), g k.1 := by
    have hsum_le := hsumm_compl.sum_le_tsum ({⟨k₀, hk₀_compl⟩} : Finset (Sᶜ : Set ℤ))
      (fun k _ ↦ mul_nonneg hr0.le (sq_nonneg _))
    simpa only [Finset.sum_singleton] using hsum_le
  have harg_lt : |Real.pi * r * (k₀ : ℝ)| < Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hr0]
    have hdiv_lt : r * |(k₀ : ℝ)| < 1 := by
      dsimp only [r]
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith
    nlinarith [Real.pi_pos]
  have hsinc_pos : 0 < Real.sinc (Real.pi * r * (k₀ : ℝ)) := Real.sinc_pos harg_lt
  have hg_pos : 0 < g k₀ := mul_pos hr0 (sq_pos_of_pos hsinc_pos)
  linarith

/-- Any spectrum `Λ` containing `0` of a measurable near-interval `E ⊆ [0, 3/2 - ε]` of measure
`1` is automatically discrete in `ℝ`. -/
theorem discreteTopology_of_isSpectrumOfReal_nearInterval
    {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (h0 : (0 : ℝ) ∈ Λ) (hspec : IsSpectrumOfReal E Λ) :
    DiscreteTopology ↥Λ := by
  have hΛ_eq := thm_KL_b hL hε hmeas hsub hvol h0 hspec
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have heq : ({x} : Set ↥Λ) = Metric.ball x 1 := by
    ext y
    refine ⟨by rintro rfl; simp, fun hy ↦ ?_⟩
    by_contra hne
    have hxmem : x.1 ∈ Set.range (Int.cast : ℤ → ℝ) := hΛ_eq ▸ x.2
    have hymem : y.1 ∈ Set.range (Int.cast : ℤ → ℝ) := hΛ_eq ▸ y.2
    obtain ⟨kx, hkx⟩ := hxmem
    obtain ⟨ky, hky⟩ := hymem
    have hkne : ky ≠ kx := fun h ↦ hne (Subtype.ext (by rw [← hky, ← hkx, h]))
    have hsep : (1 : ℝ) ≤ |y.1 - x.1| := by
      rw [← hky, ← hkx, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
    exact not_lt_of_ge hsep hy
  rw [heq]
  exact Metric.isOpen_ball

/-- **Theorem 1.2 (`[KL02]`, combined)**: if $E \subseteq [0, L]$ is measurable with measure $1$,
$L = \frac{3}{2} - \varepsilon$ for some $\varepsilon > 0$, and $0 \in \Lambda$, then both
`IsTranslationalTileByReal E Λ` and `IsSpectrumOfReal E Λ` force $\Lambda = \mathbb{Z}$. -/
theorem thm_KL {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (h0 : (0 : ℝ) ∈ Λ) :
    (IsTranslationalTileByReal E Λ → Λ = Set.range (Int.cast : ℤ → ℝ)) ∧
      (IsSpectrumOfReal E Λ → Λ = Set.range (Int.cast : ℤ → ℝ)) :=
  ⟨fun htile ↦ thm_KL_a_byReal hL hε hsub hvol h0 htile,
   fun hspec ↦ thm_KL_b hL hε hmeas hsub hvol h0 hspec⟩

end SpectrumRigidity

/-! ### 2. Footnote 1 Example: Zero of `hatChar` in `(-1, 1)` -/

section Footnote1Example

/-- Counterexample set $E = [0, 1/2] \cup [3/4, 5/4] \subseteq [0, 5/4]$ of measure $1$ from
Footnote 1 of Ramabadran and van Vliet (2025), whose Fourier transform vanishes at
$2/3 \in (-1, 1)$. -/
def footnote1ExampleSet : Set ℝ := Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (3 / 4) (5 / 4)

/-- Definitional equality for `footnote1ExampleSet`. -/
theorem footnote1ExampleSet_def :
    footnote1ExampleSet = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (3 / 4) (5 / 4) := by rfl

@[simp, grind =]
theorem mem_footnote1ExampleSet_iff {x : ℝ} :
    x ∈ footnote1ExampleSet ↔ x ∈ Set.Icc (0 : ℝ) (1 / 2) ∨ x ∈ Set.Icc (3 / 4) (5 / 4) := by rfl

/-- Properties of the Footnote 1 example set: $E = [0, 1/2] \cup [3/4, 5/4]$ is measurable,
contained in $[0, 3/2 - 1/4]$ of Lebesgue measure $1$, and satisfies
`hatChar E (2 / 3) = 0` (and `𝓕 (E.indicator 1) (2 / 3) = 0`) with $2/3 \in (-1, 1)$. -/
theorem footnote1Example_properties :
    MeasurableSet footnote1ExampleSet ∧
      footnote1ExampleSet ⊆ Set.Icc 0 (3 / 2 - 1 / 4) ∧
      volume footnote1ExampleSet = 1 ∧
      (2 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      hatChar footnote1ExampleSet ((2 / 3 : ℝ) : ℂ) = 0 ∧
      𝓕 (footnote1ExampleSet.indicator (fun _ ↦ (1 : ℂ))) (2 / 3) = 0 := by
  have hm : MeasurableSet footnote1ExampleSet := measurableSet_Icc.union measurableSet_Icc
  have hsub : footnote1ExampleSet ⊆ Set.Icc 0 (3 / 2 - 1 / 4) := by
    rintro x (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (3 / 4) (5 / 4)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  have hvol : volume footnote1ExampleSet = 1 := by
    rw [footnote1ExampleSet_def, measure_union hdisj measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h23_mem : (2 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero : hatChar footnote1ExampleSet ((2 / 3 : ℝ) : ℂ) = 0 := by
    let c : ℂ := -(4 / 3 : ℂ) * Real.pi * Complex.I
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    let g : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ))
    have hg_eq : ∀ x : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((2 / 3 : ℝ) : ℂ) * (x : ℂ))) = g x :=
      fun x ↦ by
        dsimp only [g, c]
        congr 1
        push_cast
        ring
    have hg_cont : Continuous g := by
      dsimp only [g]
      fun_prop
    have hint1 : IntegrableOn g (Set.Icc (0 : ℝ) (1 / 2)) volume :=
      hg_cont.continuousOn.integrableOn_Icc
    have hint2 : IntegrableOn g (Set.Icc (3 / 4) (5 / 4)) volume :=
      hg_cont.continuousOn.integrableOn_Icc
    have hint_ab : ∀ a b : ℝ, a ≤ b →
        ∫ x in Set.Icc a b, g x ∂volume =
          (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := fun a b hab ↦ by
      rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]
      have hd : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (g x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [g, mul_one, mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable a b),
        sub_div]
    rw [hatChar_def]
    simp_rw [hg_eq]
    rw [footnote1ExampleSet_def, setIntegral_union hdisj measurableSet_Icc hint1 hint2,
      hint_ab 0 (1 / 2) (by norm_num), hint_ab (3 / 4) (5 / 4) (by norm_num), ← add_div]
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hexp_neg_pi : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hexp34 : Complex.exp (c * ((3 / 4 : ℝ) : ℂ)) = -1 := by
      rw [show c * ((3 / 4 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
        dsimp only [c]; push_cast; ring, hexp_neg_pi]
    have hexp54 : Complex.exp (c * ((5 / 4 : ℝ) : ℂ)) = -Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) := by
      rw [show c * ((5 / 4 : ℝ) : ℂ) = c * ((1 / 2 : ℝ) : ℂ) + -(Real.pi * Complex.I) by
        dsimp only [c]; push_cast; ring, Complex.exp_add, hexp_neg_pi, mul_neg_one]
    rw [hexp0, hexp34, hexp54]
    ring
  have h𝓕 : 𝓕 (footnote1ExampleSet.indicator (fun _ ↦ (1 : ℂ))) (2 / 3) = 0 := by
    rw [← hatChar_ofReal hm (2 / 3), hzero]
  exact ⟨hm, hsub, hvol, h23_mem, hzero, h𝓕⟩

end Footnote1Example

end Papers.arxiv_2508_15159
