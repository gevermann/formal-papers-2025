module

public import PaperLib.Analysis.Gabor.Basic

import PaperLib.Analysis.InnerProductSpace.MinimalFrame
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Irregular Gabor Frame Criterion and Painless Compact-Support Specialization

This module establishes the Casazza--Christensen irregular Gabor frame criterion in
$L^2(\mathbb{R}, \mathbb{C})$ (`[CC5, Corollary 2.2]`) and its painless compact-support
specializations (`[CB, Theorem 11.4.2]`) used in Section 3 of Christensen, Kim, and Kim
(`arXiv:2509.07503`).

## Main declarations

- Irregular Gabor systems and correlation sums: `irregGaborSystemLp`,
  `irregGaborSystemLp_linear_eq_gaborSystemLp`, `irregGaborDiagSum`, `irregGaborOffDiagSum`,
  `irregGaborOffDiagSum_eq_of_summable`, `irregGaborUpperBoundENN`, `irregGaborLowerBoundENN`,
  `irregGaborDiagSum_congr_ae`, `irregGaborOffDiagSum_congr_ae`.
- Irregular and compactly supported Gabor frame criteria: `isHilbertFrame_irregGaborSystemLp`,
  `irregGaborOffDiagSum_ae_zero_of_support_Icc`, `isHilbertFrame_irregGaborSystemLp_of_support_Icc`,
  `isHilbertFrame_gaborSystemLp_of_support_Icc`, `isGaborFrame_of_support_Icc`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`,
Section 3):
- `\label{252001b}` (Example 3.5, irregular and regular Gabor frame criteria):
  `irregGaborSystemLp`, `irregGaborDiagSum`, `irregGaborOffDiagSum`, `irregGaborUpperBoundENN`,
  `irregGaborLowerBoundENN`, `isHilbertFrame_irregGaborSystemLp`,
  `irregGaborOffDiagSum_ae_zero_of_support_Icc`, `isHilbertFrame_irregGaborSystemLp_of_support_Icc`,
  `isGaborFrame_of_support_Icc`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_07503

public section
noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace Gabor
open scoped ENNReal NNReal FourierTransform InnerProductSpace ComplexConjugate

/-! ### Irregular Gabor systems and correlation sums -/

/-- The irregular-translation Gabor system `{(M_{b m} T_{γ n} g)}_{(n, m) ∈ ℤ × ℤ}` in
`L²(ℝ, ℂ)`. -/
def irregGaborSystemLp (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ) :
    ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
  fun nm ↦ timeFreqShiftLp (γ nm.1) (b * (nm.2 : ℝ)) g

theorem irregGaborSystemLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ) :
    irregGaborSystemLp g γ b = fun nm ↦ timeFreqShiftLp (γ nm.1) (b * (nm.2 : ℝ)) g := by rfl

@[simp, grind =]
theorem irregGaborSystemLp_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ)
    (nm : ℤ × ℤ) :
    irregGaborSystemLp g γ b nm = timeFreqShiftLp (γ nm.1) (b * (nm.2 : ℝ)) g := by rfl

/-- When the translation sequence is regular (`γ n = a * n`), `irregGaborSystemLp` coincides with
`gaborSystemLp g a b`. -/
theorem irregGaborSystemLp_linear_eq_gaborSystemLp (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    irregGaborSystemLp g (fun n : ℤ ↦ a * (n : ℝ)) b = gaborSystemLp g a b := by
  ext nm; rw [irregGaborSystemLp_apply, gaborSystemLp_apply]

/-- Extended-nonnegative diagonal shift-square sum `∑' n : ℤ, ‖g_fn (x - γ n)‖ₑ ^ 2`. -/
def irregGaborDiagSum (g_fn : ℝ → ℂ) (γ : ℤ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℤ, ‖g_fn (x - γ n)‖ₑ ^ 2

theorem irregGaborDiagSum_def (g_fn : ℝ → ℂ) (γ : ℤ → ℝ) (x : ℝ) :
    irregGaborDiagSum g_fn γ x = ∑' n : ℤ, ‖g_fn (x - γ n)‖ₑ ^ 2 := by rfl

@[simp, grind =]
theorem irregGaborDiagSum_apply (g_fn : ℝ → ℂ) (γ : ℤ → ℝ) (x : ℝ) :
    irregGaborDiagSum g_fn γ x = ∑' n : ℤ, ‖g_fn (x - γ n)‖ₑ ^ 2 := by rfl

/-- Extended-nonnegative off-diagonal Walnut correlation sum
`∑' k ≠ 0, ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - k / b))‖ₑ`, taking the value `⊤`
if any inner `n`-series fails to be summable. -/
def irregGaborOffDiagSum (g_fn : ℝ → ℂ) (γ : ℤ → ℝ) (b : ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' k : {k : ℤ // k ≠ 0},
    if Summable (fun n : ℤ ↦ g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))) then
      ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))‖ₑ
    else ⊤

theorem irregGaborOffDiagSum_def (g_fn : ℝ → ℂ) (γ : ℤ → ℝ) (b : ℝ) (x : ℝ) :
    irregGaborOffDiagSum g_fn γ b x = by
      classical
      exact ∑' k : {k : ℤ // k ≠ 0},
        if Summable (fun n : ℤ ↦ g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))) then
          ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))‖ₑ
        else ⊤ := by rfl

/-- When all off-diagonal correlation `n`-series are summable at `x`, `irregGaborOffDiagSum`
reduces to the `ℝ≥0∞` sum of their extended norms. -/
theorem irregGaborOffDiagSum_eq_of_summable {g_fn : ℝ → ℂ} {γ : ℤ → ℝ} {b x : ℝ}
    (hs : ∀ k : {k : ℤ // k ≠ 0},
      Summable (fun n : ℤ ↦ g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b)))) :
    irregGaborOffDiagSum g_fn γ b x =
      ∑' k : {k : ℤ // k ≠ 0},
        ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))‖ₑ := by
  classical
  rw [irregGaborOffDiagSum_def]
  exact tsum_congr fun k ↦ by simp only [hs k, ↓reduceIte]

/-- Extended-nonnegative upper Walnut--Casazza--Christensen bound
`b⁻¹ * essSup (DiagSum + OffDiagSum)`. -/
def irregGaborUpperBoundENN (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal b⁻¹ *
    essSup (fun x ↦ irregGaborDiagSum g γ x + irregGaborOffDiagSum g γ b x) volume

theorem irregGaborUpperBoundENN_def (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ) :
    irregGaborUpperBoundENN g γ b = ENNReal.ofReal b⁻¹ *
      essSup (fun x ↦ irregGaborDiagSum g γ x + irregGaborOffDiagSum g γ b x) volume := by rfl

/-- Extended-nonnegative lower Walnut--Casazza--Christensen bound
`b⁻¹ * essInf (DiagSum - OffDiagSum)`. -/
def irregGaborLowerBoundENN (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal b⁻¹ *
    essInf (fun x ↦ irregGaborDiagSum g γ x - irregGaborOffDiagSum g γ b x) volume

theorem irregGaborLowerBoundENN_def (g : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℤ → ℝ) (b : ℝ) :
    irregGaborLowerBoundENN g γ b = ENNReal.ofReal b⁻¹ *
      essInf (fun x ↦ irregGaborDiagSum g γ x - irregGaborOffDiagSum g γ b x) volume := by rfl

/-- Almost-everywhere congruence of `irregGaborDiagSum` with respect to Lebesgue measure. -/
theorem irregGaborDiagSum_congr_ae {g₁ g₂ : ℝ → ℂ} (hg : g₁ =ᵐ[volume] g₂) (γ : ℤ → ℝ) :
    irregGaborDiagSum g₁ γ =ᵐ[volume] irregGaborDiagSum g₂ γ := by
  have hshift : ∀ n : ℤ, (fun x : ℝ ↦ g₁ (x - γ n)) =ᵐ[volume] fun x : ℝ ↦ g₂ (x - γ n) :=
    fun n ↦ (measurePreserving_sub_right volume (γ n)).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [ae_all_iff.mpr hshift] with x hx
  simp only [irregGaborDiagSum_apply]
  exact tsum_congr fun n ↦ by rw [hx n]

/-- Almost-everywhere congruence of `irregGaborOffDiagSum` with respect to Lebesgue measure. -/
theorem irregGaborOffDiagSum_congr_ae {g₁ g₂ : ℝ → ℂ} (hg : g₁ =ᵐ[volume] g₂) (γ : ℤ → ℝ)
    (b : ℝ) : irregGaborOffDiagSum g₁ γ b =ᵐ[volume] irregGaborOffDiagSum g₂ γ b := by
  classical
  have h1 : ∀ n : ℤ, (fun x : ℝ ↦ g₁ (x - γ n)) =ᵐ[volume] fun x : ℝ ↦ g₂ (x - γ n) :=
    fun n ↦ (measurePreserving_sub_right volume (γ n)).quasiMeasurePreserving.ae_eq_comp hg
  have h2 : ∀ kn : {k : ℤ // k ≠ 0} × ℤ,
      (fun x : ℝ ↦ g₁ (x - (γ kn.2 + (kn.1.1 : ℝ) / b))) =ᵐ[volume]
        fun x : ℝ ↦ g₂ (x - (γ kn.2 + (kn.1.1 : ℝ) / b)) := fun kn ↦
    (measurePreserving_sub_right volume (γ kn.2 + (kn.1.1 : ℝ) / b)).quasiMeasurePreserving
      |>.ae_eq_comp hg
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2] with x hx1 hx2
  rw [irregGaborOffDiagSum_def, irregGaborOffDiagSum_def]
  refine tsum_congr fun k ↦ ?_
  have hfn : (fun n : ℤ ↦ g₁ (x - γ n) * star (g₁ (x - γ n - (k.1 : ℝ) / b))) =
      fun n : ℤ ↦ g₂ (x - γ n) * star (g₂ (x - γ n - (k.1 : ℝ) / b)) := by
    ext n; have hxn2 := hx2 (k, n); simp only [sub_add_eq_sub_sub] at hxn2; rw [hx1 n, hxn2]
  rw [hfn]

/-! ### Casazza--Christensen irregular Gabor frame criterion -/

private lemma summable_and_ofReal_tsum_of_tsum_lt_top {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (h : (∑' i, ENNReal.ofReal (f i)) < ⊤) :
    Summable f ∧ ENNReal.ofReal (∑' i, f i) = ∑' i, ENNReal.ofReal (f i) := by
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ (∑' i, ENNReal.ofReal (f i)).toReal := fun s ↦ by
    have hle : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 i]
      exact sum_le_tsum s
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hf0 i)] using
      ENNReal.toReal_mono h.ne hle
  have hs : Summable f := summable_of_sum_le hf0 hfin
  exact ⟨hs, ENNReal.ofReal_tsum_of_nonneg hf0 hs⟩

private lemma tendsto_sum_Icc_of_hasSum_int {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (𝓝 a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma lp_norm_sq_eq_integral_norm_sq (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 ∂volume := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := u) (g := u))
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner u u)] at h
  simpa only [inner_self_eq_norm_sq] using h

private lemma iUnion_Ico_mul {T : ℝ} (hT : 0 < T) :
    (⋃ k : ℤ, Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T)) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x / T⌋,
    (le_div_iff₀ hT).mp (Int.floor_le _), (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)⟩⟩

private lemma pairwiseDisjoint_Ico_mul {T : ℝ} (hT : 0 < T) :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hj1.trans_lt hk2) hT.le
  have h2 : k < j + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hk1.trans_lt hj2) hT.le
  omega

private lemma setIntegral_Ico_sub_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (k : ℤ) (ψ : ℝ → E) :
    ∫ x in Set.Ico (0 : ℝ) T, ψ (x - (k : ℝ) * T) ∂volume =
      ∫ y in Set.Ico (((-k : ℤ) : ℝ) * T) ((((-k : ℤ) : ℝ) + 1) * T), ψ y ∂volume := by
  have hpre : (fun x : ℝ ↦ x - (k : ℝ) * T) ⁻¹'
      Set.Ico (((-k : ℤ) : ℝ) * T) ((((-k : ℤ) : ℝ) + 1) * T) = Set.Ico (0 : ℝ) T := by
    ext x; simp only [mem_preimage, mem_Ico, Int.cast_neg]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre, (measurePreserving_sub_right volume ((k : ℝ) * T)).setIntegral_preimage_emb
    (measurableEmbedding_subRight ((k : ℝ) * T)) ψ]

private lemma notMem_support_shift_of_notMem_Icc {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) {k : ℤ}
    (hk : k ∉ Finset.Icc ⌊-b * R⌋ ⌈1 + b * R⌉) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) b⁻¹) :
    R < |x - (k : ℝ) * b⁻¹| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hlo | hhi
  · have hk1 : (k : ℝ) < -b * R := (Int.cast_lt.mpr hlo).trans_le (Int.floor_le (-b * R))
    have hk2 : (k : ℝ) * b⁻¹ < -R := by
      have h := mul_lt_mul_of_pos_right hk1 (inv_pos.mpr hb)
      rwa [show -b * R * b⁻¹ = -R by field_simp [hb.ne']] at h
    have hpos : R < x - (k : ℝ) * b⁻¹ := by linarith [hx.1]
    exact hpos.trans_le (le_abs_self _)
  · have hk1 : 1 + b * R < (k : ℝ) := (Int.le_ceil (1 + b * R)).trans_lt (Int.cast_lt.mpr hhi)
    have hk2 : b⁻¹ + R < (k : ℝ) * b⁻¹ := by
      have h := mul_lt_mul_of_pos_right hk1 (inv_pos.mpr hb)
      rwa [show (1 + b * R) * b⁻¹ = b⁻¹ + R by field_simp [hb.ne']] at h
    have hneg : x - (k : ℝ) * b⁻¹ < -R := by linarith [hx.2]
    have hneg0 : x - (k : ℝ) * b⁻¹ < 0 := by linarith
    rw [abs_of_neg hneg0]
    linarith

private lemma integral_eq_sum_setIntegral_Ico_of_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) {ψ : ℝ → E}
    (hψ : Integrable ψ volume) (hsupp : ∀ y : ℝ, R < |y| → ψ y = 0) :
    ∫ y : ℝ, ψ y ∂volume = ∑ k ∈ Finset.Icc ⌊-b * R⌋ ⌈1 + b * R⌉,
      ∫ x in Set.Ico (0 : ℝ) b⁻¹, ψ (x - (k : ℝ) * b⁻¹) ∂volume := by
  have hT : 0 < b⁻¹ := inv_pos.mpr hb
  have hs := hasSum_integral_iUnion (s := fun j : ℤ ↦ Set.Ico ((j : ℝ) * b⁻¹) (((j : ℝ) + 1) * b⁻¹))
    (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_mul hT) hψ.integrableOn
  rw [iUnion_Ico_mul hT, Measure.restrict_univ] at hs
  have hs_neg : HasSum (fun k : ℤ ↦ ∫ x in Set.Ico (0 : ℝ) b⁻¹, ψ (x - (k : ℝ) * b⁻¹) ∂volume)
      (∫ y : ℝ, ψ y ∂volume) := by
    have hcomp := (Equiv.neg ℤ).hasSum_iff.mpr hs
    refine hcomp.congr_fun fun k ↦ ?_
    change ∫ x in Set.Ico (0 : ℝ) b⁻¹, ψ (x - (k : ℝ) * b⁻¹) ∂volume =
      ∫ y in Set.Ico (((-k : ℤ) : ℝ) * b⁻¹) ((((-k : ℤ) : ℝ) + 1) * b⁻¹), ψ y ∂volume
    exact setIntegral_Ico_sub_mul b⁻¹ k ψ
  rw [← hs_neg.tsum_eq]
  refine tsum_eq_sum fun k hk ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  exact hsupp (x - (k : ℝ) * b⁻¹) (notMem_support_shift_of_notMem_Icc hb hR hk hx)

private lemma ae_bounds_of_irregGaborBounds (γ : ℤ → ℝ) {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (hB : irregGaborUpperBoundENN g γ b < ⊤)
    (hA : 0 < irregGaborLowerBoundENN g γ b) :
    let g_fn : ℝ → ℂ := (Lp.aestronglyMeasurable g).mk g
    let A := (irregGaborLowerBoundENN g γ b).toReal
    let B := (irregGaborUpperBoundENN g γ b).toReal
    0 < A ∧ A ≤ B ∧
      ∀ᵐ x ∂volume,
        (∀ m : ℤ, Summable (fun n : ℤ ↦ ‖g_fn (x - (m : ℝ) * b⁻¹ - γ n)‖ ^ 2) ∧
          (∑' n : ℤ, ‖g_fn (x - (m : ℝ) * b⁻¹ - γ n)‖ ^ 2) ≤ b * B) ∧
        (∀ k : {k : ℤ // k ≠ 0},
          Summable (fun n : ℤ ↦ g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹)))) ∧
        Summable (fun k : {k : ℤ // k ≠ 0} ↦
          ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹))‖) ∧
        (∑' n : ℤ, ‖g_fn (x - γ n)‖ ^ 2) +
          (∑' k : {k : ℤ // k ≠ 0},
            ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹))‖) ≤ b * B ∧
        b * A ≤ (∑' n : ℤ, ‖g_fn (x - γ n)‖ ^ 2) -
          (∑' k : {k : ℤ // k ≠ 0},
            ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹))‖) := by
  classical
  set g_fn : ℝ → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg_mk : (g : ℝ → ℂ) =ᵐ[volume] g_fn := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hbinv_pos : 0 < b⁻¹ := inv_pos.mpr hb
  have hbinv_ne0 : ENNReal.ofReal b⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hbinv_pos).ne'
  set U := essSup (fun x ↦ irregGaborDiagSum g_fn γ x + irregGaborOffDiagSum g_fn γ b x) volume
  set L := essInf (fun x ↦ irregGaborDiagSum g_fn γ x - irregGaborOffDiagSum g_fn γ b x) volume
  have hU_eq : irregGaborUpperBoundENN g γ b = ENNReal.ofReal b⁻¹ * U := by
    rw [irregGaborUpperBoundENN_def]
    congr 1
    exact essSup_congr_ae ((irregGaborDiagSum_congr_ae hg_mk γ).add
      (irregGaborOffDiagSum_congr_ae hg_mk γ b))
  have hL_eq : irregGaborLowerBoundENN g γ b = ENNReal.ofReal b⁻¹ * L := by
    rw [irregGaborLowerBoundENN_def]
    congr 1
    exact essInf_congr_ae ((irregGaborDiagSum_congr_ae hg_mk γ).mp
      ((irregGaborOffDiagSum_congr_ae hg_mk γ b).mono fun x ho hd ↦ by dsimp only; rw [hd, ho]))
  have hU_lt : U < ⊤ := by
    by_contra hU_top
    rw [not_lt, top_le_iff] at hU_top
    rw [hU_eq, hU_top, ENNReal.mul_top hbinv_ne0] at hB
    exact lt_irrefl ⊤ hB
  have hL_pos : 0 < L := by
    by_contra hL0
    rw [not_lt, nonpos_iff_eq_zero] at hL0
    rw [hL_eq, hL0, mul_zero] at hA
    exact lt_irrefl 0 hA
  have hae_sup : ∀ᵐ x ∂volume, irregGaborDiagSum g_fn γ x + irregGaborOffDiagSum g_fn γ b x ≤ U :=
    ENNReal.ae_le_essSup _
  have hae_inf : ∀ᵐ x ∂volume, L ≤ irregGaborDiagSum g_fn γ x - irregGaborOffDiagSum g_fn γ b x :=
    eventually_liminf_le (by exact isBounded_ge_of_bot)
  obtain ⟨x₀, hx₀_sup, hx₀_inf⟩ := (hae_sup.and hae_inf).exists
  have hLU : L ≤ U := hx₀_inf.trans ((tsub_le_self.trans le_self_add).trans hx₀_sup)
  have hL_lt : L < ⊤ := hLU.trans_lt hU_lt
  have hAB_enn : irregGaborLowerBoundENN g γ b ≤ irregGaborUpperBoundENN g γ b := by
    rw [hL_eq, hU_eq]; exact mul_le_mul_of_nonneg_left hLU bot_le
  have hA_lt : irregGaborLowerBoundENN g γ b < ⊤ := hAB_enn.trans_lt hB
  have hA_real_pos : 0 < (irregGaborLowerBoundENN g γ b).toReal :=
    ENNReal.toReal_pos hA.ne' hA_lt.ne
  have hAB_real : (irregGaborLowerBoundENN g γ b).toReal ≤ (irregGaborUpperBoundENN g γ b).toReal :=
    ENNReal.toReal_mono hB.ne hAB_enn
  have hbB_eq : b * (irregGaborUpperBoundENN g γ b).toReal = U.toReal := by
    rw [hU_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hbinv_pos.le, ← mul_assoc,
      mul_inv_cancel₀ hb.ne', one_mul]
  have hbA_eq : b * (irregGaborLowerBoundENN g γ b).toReal = L.toReal := by
    rw [hL_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hbinv_pos.le, ← mul_assoc,
      mul_inv_cancel₀ hb.ne', one_mul]
  have hpt : ∀ x : ℝ,
      irregGaborDiagSum g_fn γ x + irregGaborOffDiagSum g_fn γ b x ≤ U →
      L ≤ irregGaborDiagSum g_fn γ x - irregGaborOffDiagSum g_fn γ b x →
      (Summable (fun n : ℤ ↦ ‖g_fn (x - γ n)‖ ^ 2) ∧
        (∑' n : ℤ, ‖g_fn (x - γ n)‖ ^ 2) ≤ b * (irregGaborUpperBoundENN g γ b).toReal) ∧
      (∀ k : {k : ℤ // k ≠ 0},
        Summable (fun n : ℤ ↦ g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹)))) ∧
      Summable (fun k : {k : ℤ // k ≠ 0} ↦
        ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹))‖) ∧
      (∑' n : ℤ, ‖g_fn (x - γ n)‖ ^ 2) +
        (∑' k : {k : ℤ // k ≠ 0},
          ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹))‖) ≤
          b * (irregGaborUpperBoundENN g γ b).toReal ∧
      b * (irregGaborLowerBoundENN g γ b).toReal ≤ (∑' n : ℤ, ‖g_fn (x - γ n)‖ ^ 2) -
        (∑' k : {k : ℤ // k ≠ 0},
          ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) * b⁻¹))‖) := by
    intro x hsup hinf
    have hD_le : irregGaborDiagSum g_fn γ x ≤ U := le_self_add.trans hsup
    have hO_le : irregGaborOffDiagSum g_fn γ b x ≤ U := le_add_self.trans hsup
    have hD_lt : irregGaborDiagSum g_fn γ x < ⊤ := hD_le.trans_lt hU_lt
    have hO_lt : irregGaborOffDiagSum g_fn γ b x < ⊤ := hO_le.trans_lt hU_lt
    have hD_rw : irregGaborDiagSum g_fn γ x =
        ∑' n : ℤ, ENNReal.ofReal (‖g_fn (x - γ n)‖ ^ 2) := by
      rw [irregGaborDiagSum_apply]
      exact tsum_congr fun n ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    obtain ⟨hD_sum, hD_ofReal⟩ := summable_and_ofReal_tsum_of_tsum_lt_top
      (fun _ ↦ sq_nonneg _) (hD_rw ▸ hD_lt)
    have hO_inner : ∀ k : {k : ℤ // k ≠ 0},
        Summable (fun n : ℤ ↦ g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))) := by
      intro k; by_contra hns
      have htop : (⊤ : ℝ≥0∞) ≤ irregGaborOffDiagSum g_fn γ b x := by
        rw [irregGaborOffDiagSum_def]
        refine le_trans ?_ (le_tsum (a := k) _)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa only [Complex.star_def] using h) hns]
      exact hO_lt.not_ge htop
    have hO_rw : irregGaborOffDiagSum g_fn γ b x =
        ∑' k : {k : ℤ // k ≠ 0},
          ENNReal.ofReal ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))‖ := by
      rw [irregGaborOffDiagSum_eq_of_summable hO_inner]
      exact tsum_congr fun _ ↦ (ofReal_norm _).symm
    obtain ⟨hO_sum, hO_ofReal⟩ := summable_and_ofReal_tsum_of_tsum_lt_top
      (fun _ ↦ norm_nonneg _) (hO_rw ▸ hO_lt)
    set d_val := ∑' n : ℤ, ‖g_fn (x - γ n)‖ ^ 2
    set o_val := ∑' k : {k : ℤ // k ≠ 0},
      ‖∑' n : ℤ, g_fn (x - γ n) * star (g_fn (x - γ n - (k.1 : ℝ) / b))‖
    have hd0 : 0 ≤ d_val := tsum_nonneg fun _ ↦ sq_nonneg _
    have ho0 : 0 ≤ o_val := tsum_nonneg fun _ ↦ norm_nonneg _
    have hD_eq : irregGaborDiagSum g_fn γ x = ENNReal.ofReal d_val := hD_rw.trans hD_ofReal.symm
    have hO_eq : irregGaborOffDiagSum g_fn γ b x = ENNReal.ofReal o_val :=
      hO_rw.trans hO_ofReal.symm
    have hd_ub : d_val ≤ b * (irregGaborUpperBoundENN g γ b).toReal := by
      rw [hbB_eq]
      have h1 := ENNReal.toReal_mono hU_lt.ne (hD_eq ▸ hD_le)
      rwa [ENNReal.toReal_ofReal hd0] at h1
    have hdo_ub : d_val + o_val ≤ b * (irregGaborUpperBoundENN g γ b).toReal := by
      rw [hbB_eq]
      have hadd : ENNReal.ofReal (d_val + o_val) ≤ U := by
        rwa [ENNReal.ofReal_add hd0 ho0, ← hD_eq, ← hO_eq]
      simpa only [ENNReal.toReal_ofReal (add_nonneg hd0 ho0)] using
        ENNReal.toReal_mono hU_lt.ne hadd
    have hdo_lb : b * (irregGaborLowerBoundENN g γ b).toReal ≤ d_val - o_val := by
      rw [hbA_eq]
      have hsub : L ≤ ENNReal.ofReal (d_val - o_val) := by
        rwa [ENNReal.ofReal_sub d_val ho0, ← hD_eq, ← hO_eq]
      have hL_toReal_pos : 0 < L.toReal := ENNReal.toReal_pos hL_pos.ne' hL_lt.ne
      have hle_max := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
      rw [ENNReal.toReal_ofReal'] at hle_max
      have hpos_sub : 0 ≤ d_val - o_val := by
        by_contra hneg; rw [max_eq_right (le_of_lt (not_le.mp hneg))] at hle_max; linarith
      rwa [max_eq_left hpos_sub] at hle_max
    simp only [div_eq_mul_inv] at hO_inner hO_sum o_val
    exact ⟨⟨hD_sum, hd_ub⟩, hO_inner, hO_sum, hdo_ub, hdo_lb⟩
  have hae_both : ∀ᵐ x ∂volume,
      irregGaborDiagSum g_fn γ x + irregGaborOffDiagSum g_fn γ b x ≤ U ∧
      L ≤ irregGaborDiagSum g_fn γ x - irregGaborOffDiagSum g_fn γ b x := hae_sup.and hae_inf
  have hae_shifts : ∀ m : ℤ, ∀ᵐ x ∂volume,
      irregGaborDiagSum g_fn γ (x - (m : ℝ) * b⁻¹) +
        irregGaborOffDiagSum g_fn γ b (x - (m : ℝ) * b⁻¹) ≤ U ∧
      L ≤ irregGaborDiagSum g_fn γ (x - (m : ℝ) * b⁻¹) -
        irregGaborOffDiagSum g_fn γ b (x - (m : ℝ) * b⁻¹) := fun m ↦
    (measurePreserving_sub_right volume ((m : ℝ) * b⁻¹)).quasiMeasurePreserving.tendsto_ae hae_both
  refine ⟨hA_real_pos, hAB_real, ?_⟩
  filter_upwards [ae_all_iff.mpr hae_shifts] with x hx
  have hx0 := hpt x (by simpa using (hx 0).1) (by simpa using (hx 0).2)
  exact ⟨fun m ↦ (hpt (x - (m : ℝ) * b⁻¹) (hx m).1 (hx m).2).1,
    hx0.2.1, hx0.2.2.1, hx0.2.2.2.1, hx0.2.2.2.2⟩

private lemma finset_double_sum_diff_reindex {M_lo M_hi : ℤ}
    {H : ℤ → ℤ → ℝ} (hzero : ∀ j : ℤ, ∀ l ∉ Finset.Icc M_lo M_hi, H j l = 0) :
    (∑ j ∈ Finset.Icc M_lo M_hi, ∑ l ∈ Finset.Icc M_lo M_hi, H j l) =
      ∑ k ∈ Finset.Icc (M_lo - M_hi) (M_hi - M_lo),
        ∑ j ∈ Finset.Icc M_lo M_hi, H j (j + k) := by
  set K := Finset.Icc M_lo M_hi
  set K₀ := Finset.Icc (M_lo - M_hi) (M_hi - M_lo)
  rw [Finset.sum_comm (s := K₀) (t := K)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  let emb : ℤ ↪ ℤ := ⟨fun k ↦ j + k, fun _ _ h ↦ add_left_cancel h⟩
  have hmap : ∑ k ∈ K₀, H j (j + k) = ∑ l ∈ K₀.map emb, H j l := (Finset.sum_map K₀ emb _).symm
  rw [hmap]
  refine Finset.sum_subset (fun l hl ↦ ?_) (fun l _ hlK ↦ hzero j l hlK)
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
  exact Finset.mem_map.mpr ⟨l - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
    change j + (l - j) = l; omega⟩

private lemma aestronglyMeasurable_tsum_sub_zero {β : Type*} [NormedAddCommGroup β]
    {F : ℤ → ℝ → β} (hF_meas : ∀ k : ℤ, AEStronglyMeasurable (F k) volume)
    (hF_sum : ∀ᵐ y ∂volume, Summable (fun k : {k : ℤ // k ≠ 0} ↦ F k.1 y)) :
    AEStronglyMeasurable (fun y : ℝ ↦ ∑' k : {k : ℤ // k ≠ 0}, F k.1 y) volume := by
  let F₀ : ℤ → ℝ → β := fun k y ↦ if k = 0 then 0 else F k y
  have hF₀_meas : ∀ k : ℤ, AEStronglyMeasurable (F₀ k) volume := fun k ↦ by
    by_cases hk : k = 0
    · simpa [F₀, hk] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : β)) volume)
    · simpa [F₀, hk] using hF_meas k
  have h_eq : (fun y : ℝ ↦ ∑' k : {k : ℤ // k ≠ 0}, F k.1 y) =
      fun y : ℝ ↦ ∑' k : ℤ, F₀ k y := by
    ext y
    have hsub : (∑' k : {k : ℤ // k ≠ 0}, F₀ k.1 y) = ∑' k : ℤ, F₀ k y := by
      rw [← tsum_subtype_eq_of_support_subset (f := fun k ↦ F₀ k y) (s := {k : ℤ | k ≠ 0})]
      · rfl
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        exact fun h ↦ hk (by simp [F₀, h])
    rw [← hsub]
    exact tsum_congr fun k ↦ by simp [F₀, k.2]
  rw [h_eq]
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) N) fun k _ ↦
      hF₀_meas k) ?_
  filter_upwards [hF_sum] with y hy
  have hs_sub : Summable (fun k : {k : ℤ | k ≠ 0} ↦ F₀ k.1 y) :=
    hy.congr fun k ↦ by simp [F₀, k.2]
  have hs_ind : Summable ({k : ℤ | k ≠ 0}.indicator (fun k ↦ F₀ k y)) :=
    summable_subtype_iff_indicator.mp hs_sub
  have hs_int : Summable (fun k : ℤ ↦ F₀ k y) := hs_ind.congr fun k ↦ by
    by_cases hk : k = 0 <;> simp [F₀, hk]
  exact tendsto_sum_Icc_of_hasSum_int hs_int.hasSum

private lemma frame_bounds_bounded_compactSupport (γ : ℤ → ℝ) {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (hB : irregGaborUpperBoundENN g γ b < ⊤)
    (hA : 0 < irregGaborLowerBoundENN g γ b)
    {f_fn : ℝ → ℂ} (hf_meas : Measurable f_fn) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hf_bd : ∀ x : ℝ, ‖f_fn x‖ ≤ M) (hf_supp : ∀ x : ℝ, R < |x| → f_fn x = 0)
    (hf : MemLp f_fn 2 volume) :
    Summable (fun nm : ℤ × ℤ ↦ ‖⟪irregGaborSystemLp g γ b nm, hf.toLp f_fn⟫_ℂ‖ ^ 2) ∧
      (irregGaborLowerBoundENN g γ b).toReal * ‖hf.toLp f_fn‖ ^ 2 ≤
        (∑' nm : ℤ × ℤ, ‖⟪irregGaborSystemLp g γ b nm, hf.toLp f_fn⟫_ℂ‖ ^ 2) ∧
      (∑' nm : ℤ × ℤ, ‖⟪irregGaborSystemLp g γ b nm, hf.toLp f_fn⟫_ℂ‖ ^ 2) ≤
        (irregGaborUpperBoundENN g γ b).toReal * ‖hf.toLp f_fn‖ ^ 2 := by
  classical
  set g_fn : ℝ → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg_mk : (g : ℝ → ℂ) =ᵐ[volume] g_fn := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg_meas : Measurable g_fn := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg_memLp : MemLp g_fn 2 volume := (Lp.memLp g).ae_eq hg_mk
  set A := (irregGaborLowerBoundENN g γ b).toReal
  set B := (irregGaborUpperBoundENN g γ b).toReal
  obtain ⟨hA_pos, hAB, hae_g⟩ := ae_bounds_of_irregGaborBounds γ hb g hB hA
  have hB_pos : 0 < B := hA_pos.trans_le hAB
  set T : ℝ := b⁻¹
  have hT : 0 < T := inv_pos.mpr hb
  set M_lo : ℤ := ⌊-b * R⌋
  set M_hi : ℤ := ⌈1 + b * R⌉
  set K : Finset ℤ := Finset.Icc M_lo M_hi
  set f := hf.toLp f_fn
  let φ : ℤ → ℝ → ℂ := fun n y ↦ f_fn y * star (g_fn (y - γ n))
  let Φ : ℤ → ℝ → ℂ := fun n x ↦ ∑ j ∈ K, φ n (x - (j : ℝ) * T)
  have hφ_meas : ∀ n : ℤ, Measurable (φ n) := fun n ↦
    hf_meas.mul (continuous_star.measurable.comp (hg_meas.comp (measurable_id.sub_const (γ n))))
  have hΦ_meas : ∀ n : ℤ, Measurable (Φ n) := fun n ↦
    Finset.measurable_sum K fun j _ ↦ (hφ_meas n).comp (measurable_id.sub_const ((j : ℝ) * T))
  have hφ_memLp : ∀ n : ℤ, MemLp (φ n) 2 volume := fun n ↦ by
    have hgn : MemLp (fun y : ℝ ↦ g_fn (y - γ n)) 2 volume :=
      hg_memLp.comp_measurePreserving (measurePreserving_sub_right volume (γ n))
    refine (hgn.norm.const_mul M).mono' (hφ_meas n).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    dsimp only [φ]
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hf_bd y) (norm_nonneg _)
  have hφ_int : ∀ n : ℤ, Integrable (φ n) volume := fun n ↦ by
    have hgn_star : MemLp (fun y : ℝ ↦ star (g_fn (y - γ n))) 2 volume :=
      (hg_memLp.comp_measurePreserving (measurePreserving_sub_right volume (γ n))).norm.mono'
        (continuous_star.measurable.comp
          (hg_meas.comp (measurable_id.sub_const (γ n)))).aestronglyMeasurable
        (.of_forall fun _ ↦ by simp)
    exact hf.integrable_mul hgn_star
  have hΦ_memLp_Ioc : ∀ n : ℤ, MemLp (Φ n) 2 (volume.restrict (Set.Ioc 0 T)) := fun n ↦
    memLp_finsetSum K fun j _ ↦
      ((hφ_memLp n).comp_measurePreserving
        (measurePreserving_sub_right volume ((j : ℝ) * T))).restrict (Set.Ioc 0 T)
  have hcoeff : ∀ n m : ℤ, fourierCoeffOn hT (Φ n) m =
      (b : ℂ) * ⟪irregGaborSystemLp g γ b (n, m), f⟫_ℂ := fun n m ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div, inv_inv, Complex.real_smul,
      intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      irregGaborSystemLp_apply, L2.inner_def]
    congr 1
    let ψ : ℝ → ℂ := fun y ↦
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ)) * φ n y
    have hψ_int : Integrable ψ volume :=
      (hφ_int n).norm.mono'
        ((by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ)))
          |>.aestronglyMeasurable.mul (hφ_meas n).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          dsimp only [ψ]
          rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ) =
            ((-2 * Real.pi * b * m * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hψ_supp : ∀ y : ℝ, R < |y| → ψ y = 0 := fun y hy ↦ by
      simp [ψ, φ, hf_supp y hy]
    have hψ_inner : ∫ y : ℝ, ψ y ∂volume =
        ∫ y : ℝ, ⟪(timeFreqShiftLp (γ n) (b * (m : ℝ)) g : ℝ → ℂ) y, (f : ℝ → ℂ) y⟫_ℂ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_timeFreqShiftLp (γ n) (b * (m : ℝ)) g,
        (measurePreserving_sub_right volume (γ n)).quasiMeasurePreserving.ae_eq_comp hg_mk,
        hf.coeFn_toLp] with y htfs hgy hfy
      dsimp only [ψ, φ, Function.comp_apply] at hgy ⊢
      rw [RCLike.inner_apply, htfs, hfy, timeFreqShiftFun_apply, hgy, starRingEnd_apply,
        star_mul', Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * ↑(b * (m : ℝ)) * (y : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (y : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp, ← Complex.star_def]
      ring
    rw [← hψ_inner, integral_eq_sum_setIntegral_Ico_of_support hb hR hψ_int hψ_supp]
    have hint_j : ∀ j ∈ K, IntegrableOn (fun x : ℝ ↦ ψ (x - (j : ℝ) * T)) (Set.Ico 0 T) volume :=
      fun j _ ↦ (hψ_int.comp_sub_right ((j : ℝ) * T)).integrableOn
    rw [← integral_finsetSum K hint_j]
    refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
    simp only [Φ, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ψ]
    congr 1
    rw [fourier_coe_apply]
    have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (T : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) *
          ((x - (j : ℝ) * T : ℝ) : ℂ) +
        (((-m * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      have hT_eq : (T : ℂ) = (b : ℂ)⁻¹ := by simp [T]
      have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      rw [hT_eq, div_inv_eq_mul]
      have hbt : (b : ℂ) * (b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hb_ne
      push_cast
      rw [hT_eq]
      calc 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) * (x : ℂ) * (b : ℂ)
          = -2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * (x : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (j : ℂ) *
                ((b : ℂ) * (b : ℂ)⁻¹ - 1) := by rw [hbt, sub_self, mul_zero, add_zero]; ring
        _ = -2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ) * ((x : ℂ) - (j : ℂ) * (b : ℂ)⁻¹) +
              -(m : ℂ) * (j : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrow : ∀ n : ℤ, HasSum (fun m : ℤ ↦ ‖⟪irregGaborSystemLp g γ b (n, m), f⟫_ℂ‖ ^ 2)
      (b⁻¹ * ∫ x in Set.Ico (0 : ℝ) T, ‖Φ n x‖ ^ 2 ∂volume) := fun n ↦ by
    have hP := hasSum_sq_fourierCoeffOn hT (hΦ_memLp_Ioc n)
    rw [sub_zero, inv_inv, intervalIntegral.integral_of_le hT.le,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc, smul_eq_mul] at hP
    simp_rw [hcoeff n, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, mul_pow] at hP
    have hmul := hP.mul_left (b ^ 2)⁻¹
    have hb2 : (b ^ 2)⁻¹ * b ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hb.ne')
    have hb1 : (b ^ 2)⁻¹ * b = b⁻¹ := by field_simp [hb.ne']
    simpa only [← mul_assoc, hb2, hb1, one_mul] using hmul
  have hΦ_sum_ae : ∀ᵐ x ∂volume, Summable (fun n : ℤ ↦ ‖Φ n x‖ ^ 2) ∧
      (∑' n : ℤ, ‖Φ n x‖ ^ 2) ≤ (K.card : ℝ) ^ 2 * M ^ 2 * (b * B) ∧
      ∀ j l : ℤ, Summable (fun n : ℤ ↦
        star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)) := by
    filter_upwards [hae_g] with x hx
    have hjl : ∀ j l : ℤ, Summable (fun n : ℤ ↦
        ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖) ∧
        (∑' n : ℤ, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖) ≤
          M ^ 2 * (b * B) := fun j l ↦ by
      have hj := (hx.1 j).1; have hl := (hx.1 l).1
      have hdom : Summable (fun n : ℤ ↦ M ^ 2 * ((1 / 2) *
          (‖g_fn (x - (j : ℝ) * T - γ n)‖ ^ 2 + ‖g_fn (x - (l : ℝ) * T - γ n)‖ ^ 2))) :=
        ((hj.add hl).mul_left (1 / 2)).mul_left (M ^ 2)
      have hle : ∀ n : ℤ, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖ ≤
          M ^ 2 * ((1 / 2) *
            (‖g_fn (x - (j : ℝ) * T - γ n)‖ ^ 2 + ‖g_fn (x - (l : ℝ) * T - γ n)‖ ^ 2)) := fun n ↦ by
        dsimp only [φ]
        rw [norm_mul, norm_star, norm_mul, norm_star, norm_mul, norm_star]
        have hfmul : ‖f_fn (x - (j : ℝ) * T)‖ * ‖f_fn (x - (l : ℝ) * T)‖ ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul (hf_bd _) (hf_bd _) (norm_nonneg _) hM
        have hgg : ‖g_fn (x - (j : ℝ) * T - γ n)‖ * ‖g_fn (x - (l : ℝ) * T - γ n)‖ ≤
            (1 / 2) * (‖g_fn (x - (j : ℝ) * T - γ n)‖ ^ 2 +
              ‖g_fn (x - (l : ℝ) * T - γ n)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖g_fn (x - (j : ℝ) * T - γ n)‖ - ‖g_fn (x - (l : ℝ) * T - γ n)‖)]
        calc ‖f_fn (x - (j : ℝ) * T)‖ * ‖g_fn (x - (j : ℝ) * T - γ n)‖ *
              (‖f_fn (x - (l : ℝ) * T)‖ * ‖g_fn (x - (l : ℝ) * T - γ n)‖)
            = (‖f_fn (x - (j : ℝ) * T)‖ * ‖f_fn (x - (l : ℝ) * T)‖) *
              (‖g_fn (x - (j : ℝ) * T - γ n)‖ * ‖g_fn (x - (l : ℝ) * T - γ n)‖) := by ring
          _ ≤ M ^ 2 * ((1 / 2) * (‖g_fn (x - (j : ℝ) * T - γ n)‖ ^ 2 +
              ‖g_fn (x - (l : ℝ) * T - γ n)‖ ^ 2)) :=
            mul_le_mul hfmul hgg (by positivity) (sq_nonneg M)
      have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
      refine ⟨hsum, (hsum.tsum_le_tsum hle hdom).trans ?_⟩
      rw [tsum_mul_left, tsum_mul_left, hj.tsum_add hl]
      nlinarith [(hx.1 j).2, (hx.1 l).2, sq_nonneg M, mul_pos hb hB_pos]
    have hΦ_le : ∀ n : ℤ, ‖Φ n x‖ ^ 2 ≤
        ∑ j ∈ K, ∑ l ∈ K, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖ := fun n ↦ by
      calc ‖Φ n x‖ ^ 2 ≤ (∑ j ∈ K, ‖φ n (x - (j : ℝ) * T)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K _) 2
        _ = ∑ j ∈ K, ∑ l ∈ K, ‖φ n (x - (j : ℝ) * T)‖ * ‖φ n (x - (l : ℝ) * T)‖ := by
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ j ∈ K, ∑ l ∈ K, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [norm_mul, norm_star]
    have hdom_Φ : Summable (fun n : ℤ ↦
        ∑ j ∈ K, ∑ l ∈ K, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖) :=
      summable_sum fun j _ ↦ summable_sum fun l _ ↦ (hjl j l).1
    have hsum_Φ := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hΦ_le hdom_Φ
    refine ⟨hsum_Φ, (hsum_Φ.tsum_le_tsum hΦ_le hdom_Φ).trans ?_, fun j l ↦ (hjl j l).1.of_norm⟩
    rw [Summable.tsum_finsetSum (fun j _ ↦ summable_sum fun l _ ↦ (hjl j l).1)]
    calc (∑ j ∈ K, ∑' n : ℤ, ∑ l ∈ K, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖)
        = ∑ j ∈ K, ∑ l ∈ K, ∑' n : ℤ, ‖star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)‖ :=
          Finset.sum_congr rfl fun j _ ↦ Summable.tsum_finsetSum fun l _ ↦ (hjl j l).1
      _ ≤ ∑ _j ∈ K, ∑ _l ∈ K, M ^ 2 * (b * B) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ (hjl j l).2
      _ = (K.card : ℝ) ^ 2 * M ^ 2 * (b * B) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  set μT := volume.restrict (Set.Ico (0 : ℝ) T)
  have hΦ_int_n : ∀ n : ℤ, Integrable (fun x : ℝ ↦ ‖Φ n x‖ ^ 2) μT := fun n ↦ by
    change Integrable (fun x : ℝ ↦ ‖Φ n x‖ ^ 2) (volume.restrict (Set.Ico 0 T))
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (memLp_two_iff_integrable_sq_norm (hΦ_meas n).aestronglyMeasurable).mp (hΦ_memLp_Ioc n)
  have hΦ_sum_int : Summable (fun n : ℤ ↦ ∫ x, ‖‖Φ n x‖ ^ 2‖ ∂μT) := by
    set C_dom := (K.card : ℝ) ^ 2 * M ^ 2 * (b * B)
    have hμT_ae : ∀ᵐ x ∂μT, Summable (fun n : ℤ ↦ ‖Φ n x‖ ^ 2) ∧
        (∑' n : ℤ, ‖Φ n x‖ ^ 2) ≤ C_dom :=
      ae_restrict_of_ae (hΦ_sum_ae.mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
    refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (c := (volume.real (Set.Ico (0 : ℝ) T)) * max C_dom 0) fun s ↦ ?_
    have hμT_fin : volume (Set.Ico (0 : ℝ) T) < ⊤ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
    calc ∑ n ∈ s, ∫ x, ‖‖Φ n x‖ ^ 2‖ ∂μT
        = ∫ x, (∑ n ∈ s, ‖Φ n x‖ ^ 2) ∂μT := by
          rw [← integral_finsetSum s fun n _ ↦ (hΦ_int_n n).norm]
          exact integral_congr_ae (.of_forall fun _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Real.norm_of_nonneg (sq_nonneg _))
      _ ≤ ∫ _x, max C_dom 0 ∂μT := by
          refine integral_mono_ae (integrable_finsetSum s fun n _ ↦ hΦ_int_n n)
            (integrable_const _) (hμT_ae.mono fun _ hx ↦ ?_)
          exact (hx.1.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans (hx.2.trans (le_max_left _ _))
      _ = (volume.real (Set.Ico (0 : ℝ) T)) * max C_dom 0 := by
          rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]; rfl
  have hswap_n := MeasureTheory.hasSum_integral_of_summable_integral_norm hΦ_int_n hΦ_sum_int
  have hprod_sum : Summable (fun nm : ℤ × ℤ ↦ ‖⟪irregGaborSystemLp g γ b nm, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun n ↦ (hrow n).summable, by
      simp_rw [fun n ↦ (hrow n).tsum_eq]; exact hswap_n.summable.mul_left b⁻¹⟩
  have htsum_eq1 : (∑' nm : ℤ × ℤ, ‖⟪irregGaborSystemLp g γ b nm, f⟫_ℂ‖ ^ 2) =
      b⁻¹ * ∫ x in Set.Ico (0 : ℝ) T, (∑' n : ℤ, ‖Φ n x‖ ^ 2) ∂volume := by
    rw [hprod_sum.tsum_prod]; simp_rw [fun n ↦ (hrow n).tsum_eq]
    rw [tsum_mul_left, hswap_n.tsum_eq]
  set K₀ : Finset ℤ := Finset.Icc (M_lo - M_hi) (M_hi - M_lo)
  let c_corr : ℤ → ℝ → ℂ := fun k y ↦
    ∑' n : ℤ, g_fn (y - γ n) * star (g_fn (y - γ n - (k : ℝ) * T))
  let Ψ : ℤ → ℝ → ℝ := fun k y ↦
    RCLike.re (star (f_fn y) * f_fn (y - (k : ℝ) * T) * c_corr k y)
  have hc_meas : ∀ k : ℤ, AEStronglyMeasurable (c_corr k) volume := fun k ↦ by
    have hterm : ∀ n : ℤ, Measurable (fun y : ℝ ↦
        g_fn (y - γ n) * star (g_fn (y - γ n - (k : ℝ) * T))) := fun n ↦
      (hg_meas.comp (measurable_id.sub_const (γ n))).mul
        (continuous_star.measurable.comp
          (hg_meas.comp ((measurable_id.sub_const (γ n)).sub_const ((k : ℝ) * T))))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ (Finset.measurable_sum (Finset.Icc (-(N : ℤ)) N)
        fun n _ ↦ hterm n).aestronglyMeasurable) ?_
    filter_upwards [hae_g] with y hy
    by_cases hk : k = 0
    · subst hk
      have hs0 : Summable (fun n : ℤ ↦ g_fn (y - γ n) * star (g_fn (y - γ n - (0 : ℤ) * T))) := by
        refine Summable.of_norm ?_
        simpa only [Int.cast_zero, zero_mul, sub_zero, norm_mul, norm_star, ← sq] using
          (by simpa using (hy.1 0).1 : Summable (fun n : ℤ ↦ ‖g_fn (y - γ n)‖ ^ 2))
      exact tendsto_sum_Icc_of_hasSum_int hs0.hasSum
    · exact tendsto_sum_Icc_of_hasSum_int (hy.2.1 ⟨k, hk⟩).hasSum
  have hc_bound_ae : ∀ k : ℤ, ∀ᵐ y ∂volume, ‖c_corr k y‖ ≤ b * B := fun k ↦ by
    filter_upwards [hae_g] with y hy
    have hy0 := hy.1 0; simp only [Int.cast_zero, zero_mul, sub_zero] at hy0
    have hyk' : Summable (fun n : ℤ ↦ ‖g_fn (y - γ n - (k : ℝ) * T)‖ ^ 2) ∧
        (∑' n : ℤ, ‖g_fn (y - γ n - (k : ℝ) * T)‖ ^ 2) ≤ b * B := by
      simpa only [show ∀ n : ℤ, y - (k : ℝ) * T - γ n = y - γ n - (k : ℝ) * T from
        fun _ ↦ by ring] using hy.1 k
    have hdom := (hy0.1.add hyk'.1).mul_left (1 / 2)
    have hle : ∀ n : ℤ, ‖g_fn (y - γ n) * star (g_fn (y - γ n - (k : ℝ) * T))‖ ≤
        (1 / 2) * (‖g_fn (y - γ n)‖ ^ 2 + ‖g_fn (y - γ n - (k : ℝ) * T)‖ ^ 2) := fun n ↦ by
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖g_fn (y - γ n)‖ - ‖g_fn (y - γ n - (k : ℝ) * T)‖)]
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
    refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hle hdom).trans ?_)
    rw [tsum_mul_left, hy0.1.tsum_add hyk'.1]; linarith [hy0.2, hyk'.2]
  have hΨ_int : ∀ k : ℤ, Integrable (Ψ k) volume := fun k ↦ by
    have hmeas : AEStronglyMeasurable (Ψ k) volume :=
      RCLike.continuous_re.comp_aestronglyMeasurable
        ((((continuous_star.measurable.comp hf_meas).mul
          (hf_meas.comp (measurable_id.sub_const ((k : ℝ) * T)))).aestronglyMeasurable).mul
          (hc_meas k))
    have hdom : Integrable (fun y : ℝ ↦
        (b * B / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2)) volume :=
      (hf.norm.integrable_sq.add
        (hf.norm.integrable_sq.comp_sub_right ((k : ℝ) * T))).const_mul (b * B / 2)
    refine hdom.mono' hmeas ?_
    filter_upwards [hc_bound_ae k] with y hy
    dsimp only [Ψ]
    calc ‖RCLike.re (star (f_fn y) * f_fn (y - (k : ℝ) * T) * c_corr k y)‖
        ≤ ‖star (f_fn y) * f_fn (y - (k : ℝ) * T) * c_corr k y‖ := by
          rw [Real.norm_eq_abs]; exact RCLike.abs_re_le_norm _
      _ = ‖f_fn y‖ * ‖f_fn (y - (k : ℝ) * T)‖ * ‖c_corr k y‖ := by
          rw [norm_mul, norm_mul, norm_star]
      _ ≤ ‖f_fn y‖ * ‖f_fn (y - (k : ℝ) * T)‖ * (b * B) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ ≤ (b * B / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖f_fn y‖ - ‖f_fn (y - (k : ℝ) * T)‖), mul_pos hb hB_pos]
  have hΨ_supp : ∀ (k : ℤ) (y : ℝ), R < |y| → Ψ k y = 0 := fun k y hy ↦ by
    simp [Ψ, hf_supp y hy]
  have hΦ_expand_ae : ∀ᵐ x ∂μT, (∑' n : ℤ, ‖Φ n x‖ ^ 2) =
      ∑ k ∈ K₀, ∑ j ∈ K, Ψ k (x - (j : ℝ) * T) := by
    filter_upwards [ae_restrict_of_ae hΦ_sum_ae, ae_restrict_mem measurableSet_Ico] with x hx hx_mem
    have hpt_sq : ∀ n : ℤ, ‖Φ n x‖ ^ 2 =
        ∑ j ∈ K, ∑ l ∈ K, RCLike.re (star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)) :=
      fun n ↦ by
        have hz : ‖Φ n x‖ ^ 2 = RCLike.re (star (Φ n x) * Φ n x) := by
          rw [Complex.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        rw [hz]; simp only [Φ, star_sum, Finset.sum_mul, Finset.mul_sum, map_sum]
        rw [Finset.sum_comm]
    simp_rw [hpt_sq]
    have hre_sum : ∀ j l : ℤ, Summable (fun n : ℤ ↦
        RCLike.re (star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T))) ∧
        (∑' n : ℤ, RCLike.re (star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T))) =
          Ψ (l - j) (x - (j : ℝ) * T) := fun j l ↦ by
      have hs_re := (RCLike.reCLM (K := ℂ)).hasSum (hx.2.2 j l).hasSum
      refine ⟨hs_re.summable, hs_re.tsum_eq.trans ?_⟩
      change RCLike.re (∑' n : ℤ, star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T)) =
        Ψ (l - j) (x - (j : ℝ) * T)
      dsimp only [Ψ, c_corr, φ]; congr 1
      have hsub1 : x - (j : ℝ) * T - ((l - j : ℤ) : ℝ) * T = x - (l : ℝ) * T := by push_cast; ring
      have hsub2 : ∀ n : ℤ, x - (j : ℝ) * T - γ n - ((l - j : ℤ) : ℝ) * T =
          x - (l : ℝ) * T - γ n := fun _ ↦ by push_cast; ring
      simp_rw [hsub1, hsub2, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp only [star_mul', star_star]; ring
    rw [Summable.tsum_finsetSum (fun j _ ↦ summable_sum fun l _ ↦ (hre_sum j l).1)]
    have h1 : (∑ j ∈ K, ∑' n : ℤ, ∑ l ∈ K,
          RCLike.re (star (φ n (x - (j : ℝ) * T)) * φ n (x - (l : ℝ) * T))) =
        ∑ j ∈ K, ∑ l ∈ K, Ψ (l - j) (x - (j : ℝ) * T) :=
      Finset.sum_congr rfl fun j _ ↦
        (Summable.tsum_finsetSum fun l _ ↦ (hre_sum j l).1).trans
          (Finset.sum_congr rfl fun l _ ↦ (hre_sum j l).2)
    rw [h1]
    have hzero_l : ∀ j : ℤ, ∀ l ∉ K, Ψ (l - j) (x - (j : ℝ) * T) = 0 := fun j l hl ↦ by
      have hsub1 : x - (j : ℝ) * T - ((l - j : ℤ) : ℝ) * T = x - (l : ℝ) * T := by push_cast; ring
      have hfl0 : f_fn (x - (l : ℝ) * T) = 0 :=
        hf_supp _ (notMem_support_shift_of_notMem_Icc hb hR hl hx_mem)
      dsimp only [Ψ]; rw [hsub1, hfl0, mul_zero, zero_mul, map_zero]
    rw [finset_double_sum_diff_reindex hzero_l]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [add_sub_cancel_left]
  have hint_eq_K₀ : ∫ x in Set.Ico (0 : ℝ) T, (∑' n : ℤ, ‖Φ n x‖ ^ 2) ∂volume =
      ∑ k ∈ K₀, ∫ y : ℝ, Ψ k y ∂volume := by
    rw [integral_congr_ae hΦ_expand_ae,
      integral_finsetSum K₀ (fun k _ ↦ integrable_finsetSum K fun j _ ↦
        ((hΨ_int k).comp_sub_right ((j : ℝ) * T)).integrableOn)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum K (fun j _ ↦ ((hΨ_int k).comp_sub_right ((j : ℝ) * T)).integrableOn),
      ← integral_eq_sum_setIntegral_Ico_of_support hb hR (hΨ_int k) (hΨ_supp k)]
  have h0_mem : (0 : ℤ) ∈ K₀ := by
    have h1 : (M_lo : ℝ) ≤ -b * R := Int.floor_le _
    have h2 : 1 + b * R ≤ (M_hi : ℝ) := Int.le_ceil _
    have h4 : M_lo ≤ M_hi := by
      exact_mod_cast (by nlinarith [mul_nonneg hb.le hR] : (M_lo : ℝ) ≤ M_hi)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsplit : (∑ k ∈ K₀, ∫ y : ℝ, Ψ k y ∂volume) =
      (∫ y : ℝ, Ψ 0 y ∂volume) + ∑ k ∈ K₀.erase 0, ∫ y : ℝ, Ψ k y ∂volume :=
    (Finset.add_sum_erase K₀ (fun k ↦ ∫ y : ℝ, Ψ k y ∂volume) h0_mem).symm
  let d_fn : ℝ → ℝ := fun y ↦ ∑' n : ℤ, ‖g_fn (y - γ n)‖ ^ 2
  let o_fn : ℝ → ℝ := fun y ↦ ∑' k : {k : ℤ // k ≠ 0}, ‖c_corr k.1 y‖
  have hd_eq : ∀ᵐ y ∂volume, Ψ 0 y = ‖f_fn y‖ ^ 2 * d_fn y := by
    filter_upwards [hae_g] with y _
    dsimp only [Ψ, c_corr, d_fn]; simp only [Int.cast_zero, zero_mul, sub_zero]
    have hc0 : (∑' n : ℤ, g_fn (y - γ n) * star (g_fn (y - γ n))) = ((d_fn y : ℝ) : ℂ) := by
      have hterm : ∀ n : ℤ, g_fn (y - γ n) * star (g_fn (y - γ n)) =
          ((‖g_fn (y - γ n)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
        rw [mul_comm, Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
      simp_rw [hterm]; exact (Complex.ofReal_tsum _).symm
    have hff : star (f_fn y) * f_fn y = ((‖f_fn y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, RCLike.conj_mul, Complex.ofReal_pow]; rfl
    rw [hc0, hff, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
  have hf_norm_sq : ‖f‖ ^ 2 = ∫ y : ℝ, ‖f_fn y‖ ^ 2 ∂volume := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  have ho_meas : AEStronglyMeasurable o_fn volume :=
    aestronglyMeasurable_tsum_sub_zero (fun k ↦ (hc_meas k).norm) (hae_g.mono fun _ hy ↦ hy.2.2.1)
  have ho_int : Integrable (fun y : ℝ ↦ ‖f_fn y‖ ^ 2 * o_fn y) volume := by
    refine (hf.norm.integrable_sq.const_mul (b * B)).mono'
      ((hf.norm.aestronglyMeasurable.pow 2).mul ho_meas) ?_
    filter_upwards [hae_g] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)),
      mul_comm (b * B)]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (tsum_nonneg fun _ ↦ sq_nonneg _)).trans hy.2.2.2.1) (sq_nonneg _)
  have htail_bound : |∑ k ∈ K₀.erase 0, ∫ y : ℝ, Ψ k y ∂volume| ≤
      ∫ y : ℝ, ‖f_fn y‖ ^ 2 * o_fn y ∂volume := by
    have hΨ_abs : ∀ k ∈ K₀.erase 0, |∫ y : ℝ, Ψ k y ∂volume| ≤
        ∫ y : ℝ, (1 / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2) * ‖c_corr k y‖ ∂volume :=
      fun k _ ↦ by
        refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hΨ_int k).abs ?_ ?_)
        · refine ((hf.norm.integrable_sq.add
            (hf.norm.integrable_sq.comp_sub_right ((k : ℝ) * T))).const_mul ((b * B) / 2)).mono'
            ((((hf.norm.aestronglyMeasurable.pow 2).add
              ((hf.norm.integrable_sq.comp_sub_right ((k : ℝ) * T)).aestronglyMeasurable)).const_mul
              (1 / 2)).mul (hc_meas k).norm) ?_
          filter_upwards [hc_bound_ae k] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))) (norm_nonneg _))]
          change (1 / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2) * ‖c_corr k y‖ ≤
            (b * B / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2)
          nlinarith [sq_nonneg ‖f_fn y‖, sq_nonneg ‖f_fn (y - (k : ℝ) * T)‖]
        · filter_upwards [hc_bound_ae k] with y _
          dsimp only [Ψ]
          calc |RCLike.re (star (f_fn y) * f_fn (y - (k : ℝ) * T) * c_corr k y)|
              ≤ ‖star (f_fn y) * f_fn (y - (k : ℝ) * T) * c_corr k y‖ := RCLike.abs_re_le_norm _
            _ = (‖f_fn y‖ * ‖f_fn (y - (k : ℝ) * T)‖) * ‖c_corr k y‖ := by
                rw [norm_mul, norm_mul, norm_star]
            _ ≤ ((1 / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2)) * ‖c_corr k y‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                nlinarith [sq_nonneg (‖f_fn y‖ - ‖f_fn (y - (k : ℝ) * T)‖)]
    have hc_symm : ∀ (k : ℤ) (y : ℝ), ‖c_corr k (y + (k : ℝ) * T)‖ = ‖c_corr (-k) y‖ :=
      fun k y ↦ by
        have hcongr : c_corr k (y + (k : ℝ) * T) = star (c_corr (-k) y) := by
          dsimp only [c_corr]
          have hst : (fun n : ℤ ↦
                g_fn (y + (k : ℝ) * T - γ n) * star (g_fn (y + (k : ℝ) * T - γ n - (k : ℝ) * T))) =
              fun n : ℤ ↦
                star (g_fn (y - γ n) * star (g_fn (y - γ n - ((-k : ℤ) : ℝ) * T))) := by
            ext n; rw [star_mul', star_star, mul_comm]
            rw [show y + (k : ℝ) * T - γ n - (k : ℝ) * T = y - γ n by ring,
              show y + (k : ℝ) * T - γ n = y - γ n - ((-k : ℤ) : ℝ) * T by push_cast; ring]
          rw [hst, ← tsum_star]
        rw [hcongr, norm_star]
    have hterm_shift : ∀ k : ℤ,
        Integrable (fun y : ℝ ↦ ‖f_fn y‖ ^ 2 * ‖c_corr k y‖) volume ∧
        Integrable (fun y : ℝ ↦ ‖f_fn (y - (k : ℝ) * T)‖ ^ 2 * ‖c_corr k y‖) volume ∧
        (∫ y : ℝ, (1 / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2) * ‖c_corr k y‖ ∂volume =
          (1 / 2) * (∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr k y‖ ∂volume) +
            (1 / 2) * (∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr (-k) y‖ ∂volume)) := fun k ↦ by
      have hi1 : Integrable (fun y : ℝ ↦ ‖f_fn y‖ ^ 2 * ‖c_corr k y‖) volume := by
        refine (hf.norm.integrable_sq.const_mul (b * B)).mono'
          ((hf.norm.aestronglyMeasurable.pow 2).mul (hc_meas k).norm) ?_
        filter_upwards [hc_bound_ae k] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), mul_comm (b * B)]
        exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
      have hi2 : Integrable (fun y : ℝ ↦ ‖f_fn (y - (k : ℝ) * T)‖ ^ 2 * ‖c_corr k y‖) volume := by
        refine ((hf.norm.integrable_sq.comp_sub_right ((k : ℝ) * T)).const_mul (b * B)).mono'
          (((hf.norm.integrable_sq.comp_sub_right ((k : ℝ) * T)).aestronglyMeasurable).mul
            (hc_meas k).norm) ?_
        filter_upwards [hc_bound_ae k] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), mul_comm (b * B)]
        exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
      have hcov : (∫ y : ℝ, ‖f_fn (y - (k : ℝ) * T)‖ ^ 2 * ‖c_corr k y‖ ∂volume) =
          ∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr (-k) y‖ ∂volume := by
        rw [← integral_add_right_eq_self
          (fun y : ℝ ↦ ‖f_fn (y - (k : ℝ) * T)‖ ^ 2 * ‖c_corr k y‖) ((k : ℝ) * T)]
        exact integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [add_sub_cancel_right, hc_symm k y])
      have hlin : (fun y : ℝ ↦
          (1 / 2) * (‖f_fn y‖ ^ 2 + ‖f_fn (y - (k : ℝ) * T)‖ ^ 2) * ‖c_corr k y‖) =
          fun y : ℝ ↦ (1 / 2) * (‖f_fn y‖ ^ 2 * ‖c_corr k y‖) +
            (1 / 2) * (‖f_fn (y - (k : ℝ) * T)‖ ^ 2 * ‖c_corr k y‖) := by ext y; ring
      refine ⟨hi1, hi2, ?_⟩
      rw [hlin, integral_add (hi1.const_mul (1 / 2)) (hi2.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul, hcov]
    have hK₀_symm : ∀ k ∈ K₀.erase 0, -k ∈ K₀.erase 0 := fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega, by omega⟩
    have hsum_neg : ∑ k ∈ K₀.erase 0, ∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr (-k) y‖ ∂volume =
        ∑ k ∈ K₀.erase 0, ∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr k y‖ ∂volume :=
      Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hK₀_symm k hk)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun b hb ↦ ⟨-b, hK₀_symm b hb, neg_neg b⟩) (fun _ _ ↦ rfl)
    calc |∑ k ∈ K₀.erase 0, ∫ y : ℝ, Ψ k y ∂volume|
        ≤ ∑ k ∈ K₀.erase 0, |∫ y : ℝ, Ψ k y ∂volume| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ K₀.erase 0,
            ((1 / 2) * (∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr k y‖ ∂volume) +
              (1 / 2) * (∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr (-k) y‖ ∂volume)) :=
          Finset.sum_le_sum fun k hk ↦ (hΨ_abs k hk).trans_eq (hterm_shift k).2.2
      _ = ∑ k ∈ K₀.erase 0, ∫ y : ℝ, ‖f_fn y‖ ^ 2 * ‖c_corr k y‖ ∂volume := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_neg]; ring
      _ = ∫ y : ℝ, (∑ k ∈ K₀.erase 0, ‖f_fn y‖ ^ 2 * ‖c_corr k y‖) ∂volume := by
          rw [← integral_finsetSum (K₀.erase 0) fun k _ ↦ (hterm_shift k).1]
      _ ≤ ∫ y : ℝ, ‖f_fn y‖ ^ 2 * o_fn y ∂volume := by
          refine integral_mono_ae
            (integrable_finsetSum (K₀.erase 0) fun k _ ↦ (hterm_shift k).1) ho_int ?_
          filter_upwards [hae_g] with y hy
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          let emb : {k : ℤ // k ∈ K₀.erase 0} ↪ {k : ℤ // k ≠ 0} :=
            ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
              fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
          have hsub : ∑ k ∈ K₀.erase 0, ‖c_corr k y‖ =
              ∑ k ∈ (K₀.erase 0).attach.map emb, ‖c_corr k.1 y‖ := by
            rw [Finset.sum_map, ← Finset.sum_attach (K₀.erase 0)]; rfl
          rw [hsub]; exact hy.2.2.1.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  have hd_int : Integrable (fun y : ℝ ↦ ‖f_fn y‖ ^ 2 * d_fn y) volume := by
    refine (hf.norm.integrable_sq.const_mul (b * B)).mono'
      ((hΨ_int 0).aestronglyMeasurable.congr hd_eq) ?_
    filter_upwards [hae_g] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)),
      mul_comm (b * B)]
    exact mul_le_mul_of_nonneg_left (by simpa [d_fn] using (hy.1 0).2) (sq_nonneg _)
  obtain ⟨htail_lo, htail_hi⟩ := abs_le.mp htail_bound
  have hΨ0_eq : ∫ y : ℝ, Ψ 0 y ∂volume = ∫ y : ℝ, ‖f_fn y‖ ^ 2 * d_fn y ∂volume :=
    integral_congr_ae hd_eq
  have hlow_int : (b * A) * ‖f‖ ^ 2 ≤
      ∫ x in Set.Ico (0 : ℝ) T, (∑' n : ℤ, ‖Φ n x‖ ^ 2) ∂volume := by
    rw [hint_eq_K₀, hsplit, hΨ0_eq, hf_norm_sq, ← integral_const_mul]
    have hle : ∫ y : ℝ, (b * A) * ‖f_fn y‖ ^ 2 ∂volume ≤
        ∫ y : ℝ, (‖f_fn y‖ ^ 2 * d_fn y - ‖f_fn y‖ ^ 2 * o_fn y) ∂volume := by
      refine integral_mono_ae (hf.norm.integrable_sq.const_mul (b * A)) (hd_int.sub ho_int) ?_
      filter_upwards [hae_g] with y hy
      rw [← mul_sub, mul_comm (b * A)]; exact mul_le_mul_of_nonneg_left hy.2.2.2.2 (sq_nonneg _)
    rw [integral_sub hd_int ho_int] at hle; linarith
  have hupp_int : ∫ x in Set.Ico (0 : ℝ) T, (∑' n : ℤ, ‖Φ n x‖ ^ 2) ∂volume ≤
      (b * B) * ‖f‖ ^ 2 := by
    rw [hint_eq_K₀, hsplit, hΨ0_eq, hf_norm_sq, ← integral_const_mul]
    have hle : ∫ y : ℝ, (‖f_fn y‖ ^ 2 * d_fn y + ‖f_fn y‖ ^ 2 * o_fn y) ∂volume ≤
        ∫ y : ℝ, (b * B) * ‖f_fn y‖ ^ 2 ∂volume := by
      refine integral_mono_ae (hd_int.add ho_int) (hf.norm.integrable_sq.const_mul (b * B)) ?_
      filter_upwards [hae_g] with y hy
      rw [← mul_add, mul_comm (b * B)]; exact mul_le_mul_of_nonneg_left hy.2.2.2.1 (sq_nonneg _)
    rw [integral_add hd_int ho_int] at hle; linarith
  refine ⟨hprod_sum, ?_, ?_⟩
  · rw [htsum_eq1]
    calc A * ‖f‖ ^ 2 = b⁻¹ * ((b * A) * ‖f‖ ^ 2) := by field_simp [hb.ne']
      _ ≤ b⁻¹ * ∫ x in Set.Ico (0 : ℝ) T, (∑' n : ℤ, ‖Φ n x‖ ^ 2) ∂volume :=
          mul_le_mul_of_nonneg_left hlow_int hT.le
  · rw [htsum_eq1]
    calc b⁻¹ * ∫ x in Set.Ico (0 : ℝ) T, (∑' n : ℤ, ‖Φ n x‖ ^ 2) ∂volume
        ≤ b⁻¹ * ((b * B) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hupp_int hT.le
      _ = B * ‖f‖ ^ 2 := by field_simp [hb.ne']

private lemma isHilbertFrame_of_dense {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {v : ι → H} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {S : Set H} (hS : Dense S)
    (hS_bd : ∀ u ∈ S, Summable (fun i ↦ ‖⟪v i, u⟫_𝕜‖ ^ 2) ∧
      A * ‖u‖ ^ 2 ≤ (∑' i, ‖⟪v i, u⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, u⟫_𝕜‖ ^ 2) ≤ B * ‖u‖ ^ 2) :
    IsHilbertFrame 𝕜 v A B := by
  have hB : 0 ≤ B := (hA.trans_le hAB).le
  have hfin_le : ∀ (F : Finset ι) (x : H),
      ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := fun F x ↦ by
    have hcont : Continuous (fun y : H ↦ ∑ i ∈ F, ‖⟪v i, y⟫_𝕜‖ ^ 2) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_const.inner continuous_id).norm.pow 2
    have hclosed : IsClosed {y : H | ∑ i ∈ F, ‖⟪v i, y⟫_𝕜‖ ^ 2 ≤ B * ‖y‖ ^ 2} :=
      isClosed_le hcont (continuous_const.mul (continuous_norm.pow 2))
    have hsub : S ⊆ {y : H | ∑ i ∈ F, ‖⟪v i, y⟫_𝕜‖ ^ 2 ≤ B * ‖y‖ ^ 2} := fun y hy ↦
      ((hS_bd y hy).1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hS_bd y hy).2.2
    exact hclosed.closure_subset_iff.mpr hsub (hS x)
  have hv_bessel : IsBesselFamily 𝕜 v B := isBesselFamily_iff.mpr ⟨hB, fun x ↦ by
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun F ↦ hfin_le F x)
    exact ⟨hsum, hsum.tsum_le_of_sum_le (fun F ↦ hfin_le F x)⟩⟩
  refine isHilbertFrame_iff.mpr ⟨hA, hAB, fun x ↦ ⟨hv_bessel.summable x, ?_, hv_bessel.tsum_le x⟩⟩
  have hnorm_eq : ∀ y : H, ∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2 = ‖hv_bessel.analysisCLM y‖ ^ 2 := fun y ↦
    (hv_bessel.norm_analysisCLM_apply_sq y).symm
  simp_rw [hnorm_eq]
  have hclosed_low : IsClosed {y : H | A * ‖y‖ ^ 2 ≤ ‖hv_bessel.analysisCLM y‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((hv_bessel.analysisCLM.continuous.norm).pow 2)
  have hsub_low : S ⊆ {y : H | A * ‖y‖ ^ 2 ≤ ‖hv_bessel.analysisCLM y‖ ^ 2} := fun y hy ↦ by
    change A * ‖y‖ ^ 2 ≤ ‖hv_bessel.analysisCLM y‖ ^ 2
    rw [hv_bessel.norm_analysisCLM_apply_sq]
    exact (hS_bd y hy).2.1
  exact hclosed_low.closure_subset_iff.mpr hsub_low (hS x)

/-- **Casazza--Christensen irregular Gabor frame criterion** (`[CC5, Corollary 2.2]`):
for any irregular translation sequence `γ : ℤ → ℝ`, `b > 0`, and `g ∈ L²(ℝ, ℂ)`, if
`irregGaborUpperBoundENN g γ b < ⊤` and `0 < irregGaborLowerBoundENN g γ b`, then
`irregGaborSystemLp g γ b` is a Hilbert frame for `L²(ℝ, ℂ)` with frame bounds
`(irregGaborLowerBoundENN g γ b).toReal` and `(irregGaborUpperBoundENN g γ b).toReal`. -/
theorem isHilbertFrame_irregGaborSystemLp (γ : ℤ → ℝ) {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (hB : irregGaborUpperBoundENN g γ b < ⊤)
    (hA : 0 < irregGaborLowerBoundENN g γ b) :
    InnerProductSpace.IsHilbertFrame ℂ (irregGaborSystemLp g γ b)
      (irregGaborLowerBoundENN g γ b).toReal (irregGaborUpperBoundENN g γ b).toReal := by
  obtain ⟨hA_pos, hAB, _⟩ := ae_bounds_of_irregGaborBounds γ hb g hB hA
  let S : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
    {f | ∃ (f_fn : ℝ → ℂ), f =ᵐ[volume] f_fn ∧ HasCompactSupport f_fn ∧ ContDiff ℝ (⊤ : ℕ∞) f_fn}
  have hS_dense : Dense S :=
    Lp.dense_hasCompactSupport_contDiff (p := 2) ENNReal.ofNat_ne_top
  refine isHilbertFrame_of_dense hA_pos hAB hS_dense fun f ⟨f_fn, hfae, hcs, hcd⟩ ↦ ?_
  have hf_meas : Measurable f_fn := hcd.continuous.measurable
  obtain ⟨M₀, hM₀⟩ := hcd.continuous.bounded_above_of_compact_support hcs
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hf_bd : ∀ x : ℝ, ‖f_fn x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hf_supp : ∀ x : ℝ, R < |x| → f_fn x = 0 := fun x hx ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hR₀ hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    linarith [hball.trans (le_max_left R₀ 0)]
  have hf_memLp : MemLp f_fn 2 volume := hcd.continuous.memLp_of_hasCompactSupport hcs
  have hf_eq : f = hf_memLp.toLp f_fn := Lp.ext (hfae.trans hf_memLp.coeFn_toLp.symm)
  rw [hf_eq]
  exact frame_bounds_bounded_compactSupport γ hb g hB hA hf_meas hM hR hf_bd hf_supp hf_memLp

/-- Painless vanishing of the off-diagonal correlation sum `irregGaborOffDiagSum g γ b`:
if `g : ℝ → ℂ` vanishes outside `Set.Icc u v` (`u < v`) and `0 < b ≤ (v - u)⁻¹`, then
`irregGaborOffDiagSum g γ b =ᵐ[volume] 0`. -/
theorem irregGaborOffDiagSum_ae_zero_of_support_Icc {g : ℝ → ℂ} {u v b : ℝ} (huv : u < v)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0) (hb : b ∈ Set.Ioc 0 (v - u)⁻¹)
    (γ : ℤ → ℝ) :
    irregGaborOffDiagSum g γ b =ᵐ[volume] 0 := by
  classical
  let N_null : Set ℝ := ⋃ n : ℤ, {γ n + u, γ n + v}
  have hN_cnt : N_null.Countable :=
    Set.countable_iUnion fun _ ↦ (Set.countable_singleton _).insert _
  have hN_zero : volume N_null = 0 := hN_cnt.measure_zero volume
  have hae : ∀ᵐ x ∂volume, x ∉ N_null := ae_iff.mpr (by simpa only [not_not])
  filter_upwards [hae] with x hx
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hvu_inv : v - u ≤ b⁻¹ := by
    have h1 := one_div_le_one_div_of_le hb.1 hb.2
    simpa only [one_div, inv_inv] using h1
  have hvanish : ∀ (k : {k : ℤ // k ≠ 0}) (n : ℤ),
      g (x - γ n) * star (g (x - γ n - (k.1 : ℝ) / b)) = 0 := fun k n ↦ by
    by_cases h1 : x - γ n ∈ Set.Icc u v
    · have hne_u : x - γ n ≠ u := fun h ↦
        hx (mem_iUnion.mpr ⟨n, mem_insert_iff.mpr (Or.inl (by linarith))⟩)
      have hne_v : x - γ n ≠ v := fun h ↦
        hx (mem_iUnion.mpr ⟨n, mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by linarith)))⟩)
      have h1_open : u < x - γ n ∧ x - γ n < v :=
        ⟨lt_of_le_of_ne h1.1 hne_u.symm, lt_of_le_of_ne h1.2 hne_v⟩
      have h2_not : x - γ n - (k.1 : ℝ) / b ∉ Set.Icc u v := fun h2 ↦ by
        rcases lt_or_gt_of_ne k.2 with hk_neg | hk_pos
        · have hk1 : (k.1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : k.1 ≤ -1)
          have hdiv : b⁻¹ ≤ -((k.1 : ℝ) / b) := by
            rw [← neg_div, le_div_iff₀ hb.1]
            calc b⁻¹ * b = 1 := inv_mul_cancel₀ hb.1.ne'
              _ ≤ -(k.1 : ℝ) := by linarith
          have hlt : v < x - γ n - (k.1 : ℝ) / b := by linarith [h1_open.1, hvu_inv, hdiv]
          exact hlt.not_ge h2.2
        · have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.1)
          have hdiv : b⁻¹ ≤ (k.1 : ℝ) / b := by
            rw [le_div_iff₀ hb.1]
            calc b⁻¹ * b = 1 := inv_mul_cancel₀ hb.1.ne'
              _ ≤ (k.1 : ℝ) := hk1
          have hlt : x - γ n - (k.1 : ℝ) / b < u := by linarith [h1_open.2, hvu_inv, hdiv]
          exact hlt.not_ge h2.1
      rw [hsupp _ h2_not, star_zero, mul_zero]
    · rw [hsupp _ h1, zero_mul]
  rw [irregGaborOffDiagSum_eq_of_summable (fun k ↦ by
    simp_rw [hvanish k]; exact summable_zero)]
  simp_rw [hvanish, tsum_zero, eNorm_zero, tsum_zero, Pi.zero_apply]

/-- **Painless irregular Gabor frame criterion** (`[CC5]` / `[CB, Theorem 11.4.2]`):
if `g : ℝ → ℂ` belongs to `L²(ℝ, ℂ)` and vanishes outside `Set.Icc u v` (`u < v`),
`0 < b ≤ (v - u)⁻¹`, and `A₀ ≤ ∑' n, ‖g (x - γ n)‖ ^ 2 ≤ B₀` a.e. with `0 < A₀ ≤ B₀`, then
`irregGaborSystemLp (hg.toLp g) γ b` is a `(A₀ / b, B₀ / b)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_irregGaborSystemLp_of_support_Icc {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) (γ : ℤ → ℝ) {A₀ B₀ : ℝ}
    (hA₀ : 0 < A₀) (hAB₀ : A₀ ≤ B₀)
    (hdiag : ∀ᵐ x ∂volume, Summable (fun n : ℤ ↦ ‖g (x - γ n)‖ ^ 2) ∧
      A₀ ≤ (∑' n : ℤ, ‖g (x - γ n)‖ ^ 2) ∧ (∑' n : ℤ, ‖g (x - γ n)‖ ^ 2) ≤ B₀) :
    InnerProductSpace.IsHilbertFrame ℂ (irregGaborSystemLp (hg.toLp g) γ b) (A₀ / b) (B₀ / b) := by
  have hB₀ : 0 < B₀ := hA₀.trans_le hAB₀
  have hDiag_ae : irregGaborDiagSum (hg.toLp g : ℝ → ℂ) γ =ᵐ[volume] irregGaborDiagSum g γ :=
    irregGaborDiagSum_congr_ae hg.coeFn_toLp γ
  have hOff_ae : irregGaborOffDiagSum (hg.toLp g : ℝ → ℂ) γ b =ᵐ[volume] 0 :=
    (irregGaborOffDiagSum_congr_ae hg.coeFn_toLp γ b).trans
      (irregGaborOffDiagSum_ae_zero_of_support_Icc huv hsupp hb γ)
  have hDiag_bounds : ∀ᵐ x ∂volume,
      ENNReal.ofReal A₀ ≤ irregGaborDiagSum g γ x ∧
      irregGaborDiagSum g γ x ≤ ENNReal.ofReal B₀ := by
    filter_upwards [hdiag] with x hx
    have hrw : irregGaborDiagSum g γ x = ∑' n : ℤ, ENNReal.ofReal (‖g (x - γ n)‖ ^ 2) := by
      rw [irregGaborDiagSum_apply]
      exact tsum_congr fun n ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hrw, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hx.1]
    exact ⟨ENNReal.ofReal_le_ofReal hx.2.1, ENNReal.ofReal_le_ofReal hx.2.2⟩
  have hU_le : irregGaborUpperBoundENN (hg.toLp g) γ b ≤ ENNReal.ofReal (B₀ / b) := by
    rw [irregGaborUpperBoundENN_def, div_eq_mul_inv, mul_comm B₀ b⁻¹,
      ENNReal.ofReal_mul (inv_nonneg.mpr hb.1.le)]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    refine essSup_le_of_ae_le (ENNReal.ofReal B₀) ?_
    filter_upwards [hDiag_ae, hOff_ae, hDiag_bounds] with x hd ho hbnd
    rw [hd, ho, Pi.zero_apply, add_zero]
    exact hbnd.2
  have hL_ge : ENNReal.ofReal (A₀ / b) ≤ irregGaborLowerBoundENN (hg.toLp g) γ b := by
    rw [irregGaborLowerBoundENN_def, div_eq_mul_inv, mul_comm A₀ b⁻¹,
      ENNReal.ofReal_mul (inv_nonneg.mpr hb.1.le)]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    refine le_essInf_of_ae_le (ENNReal.ofReal A₀) ?_
    filter_upwards [hDiag_ae, hOff_ae, hDiag_bounds] with x hd ho hbnd
    rw [hd, ho, Pi.zero_apply, tsub_zero]
    exact hbnd.1
  have hB_lt : irregGaborUpperBoundENN (hg.toLp g) γ b < ⊤ :=
    hU_le.trans_lt ENNReal.ofReal_lt_top
  have hA_pos : 0 < irregGaborLowerBoundENN (hg.toLp g) γ b :=
    (ENNReal.ofReal_pos.mpr (div_pos hA₀ hb.1)).trans_le hL_ge
  have hf := isHilbertFrame_irregGaborSystemLp γ hb.1 (hg.toLp g) hB_lt hA_pos
  have hL_le_U : irregGaborLowerBoundENN (hg.toLp g) γ b ≤
      irregGaborUpperBoundENN (hg.toLp g) γ b := by
    rw [irregGaborLowerBoundENN_def, irregGaborUpperBoundENN_def]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hsup : ∀ᵐ x ∂volume,
        irregGaborDiagSum (hg.toLp g) γ x + irregGaborOffDiagSum (hg.toLp g) γ b x ≤
          essSup (fun x ↦ irregGaborDiagSum (hg.toLp g) γ x +
            irregGaborOffDiagSum (hg.toLp g) γ b x) volume := ENNReal.ae_le_essSup _
    have hinf : ∀ᵐ x ∂volume,
        essInf (fun x ↦ irregGaborDiagSum (hg.toLp g) γ x - irregGaborOffDiagSum (hg.toLp g) γ b x)
          volume ≤ irregGaborDiagSum (hg.toLp g) γ x - irregGaborOffDiagSum (hg.toLp g) γ b x :=
      eventually_liminf_le (f := ae volume) (isBounded_ge_of_bot (α := ℝ≥0∞))
    obtain ⟨x₀, hxsup, hxinf⟩ := (hsup.and hinf).exists
    exact hxinf.trans ((tsub_le_self.trans le_self_add).trans hxsup)
  have hL_ne : irregGaborLowerBoundENN (hg.toLp g) γ b ≠ ⊤ := (hL_le_U.trans_lt hB_lt).ne
  have hA_le_real : A₀ / b ≤ (irregGaborLowerBoundENN (hg.toLp g) γ b).toReal := by
    simpa only [ENNReal.toReal_ofReal (div_pos hA₀ hb.1).le] using
      ENNReal.toReal_mono hL_ne hL_ge
  have hB_ge_real : (irregGaborUpperBoundENN (hg.toLp g) γ b).toReal ≤ B₀ / b := by
    simpa only [ENNReal.toReal_ofReal (div_pos hB₀ hb.1).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_le
  rw [InnerProductSpace.isHilbertFrame_iff] at hf ⊢
  refine ⟨div_pos hA₀ hb.1, div_le_div_of_nonneg_right hAB₀ hb.1.le, fun f ↦ ?_⟩
  obtain ⟨hs, hlow, hupp⟩ := hf.2.2 f
  exact ⟨hs, (mul_le_mul_of_nonneg_right hA_le_real (sq_nonneg ‖f‖)).trans hlow,
    hupp.trans (mul_le_mul_of_nonneg_right hB_ge_real (sq_nonneg ‖f‖))⟩

/-- **Regular painless compact-support Gabor frame criterion** (`[CB, Theorem 11.4.2]`):
if `g : ℝ → ℂ` belongs to `L²(ℝ, ℂ)`, vanishes outside `Set.Icc u v` (`u < v`),
`0 < b ≤ (v - u)⁻¹`, and `A₀ ≤ ∑' n, ‖g (x - a * n)‖ ^ 2 ≤ B₀` a.e. with `0 < A₀ ≤ B₀`, then
`gaborSystemLp (hg.toLp g) a b` is an `(A₀ / b, B₀ / b)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_gaborSystemLp_of_support_Icc {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) (a : ℝ) {A₀ B₀ : ℝ}
    (hA₀ : 0 < A₀) (hAB₀ : A₀ ≤ B₀)
    (hdiag : ∀ᵐ x ∂volume, Summable (fun n : ℤ ↦ ‖g (x - a * (n : ℝ))‖ ^ 2) ∧
      A₀ ≤ (∑' n : ℤ, ‖g (x - a * (n : ℝ))‖ ^ 2) ∧
      (∑' n : ℤ, ‖g (x - a * (n : ℝ))‖ ^ 2) ≤ B₀) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp (hg.toLp g) a b) (A₀ / b) (B₀ / b) := by
  rw [← irregGaborSystemLp_linear_eq_gaborSystemLp]
  exact isHilbertFrame_irregGaborSystemLp_of_support_Icc hg huv hsupp hb
    (fun n : ℤ ↦ a * (n : ℝ)) hA₀ hAB₀ hdiag

/-- Regular Gabor frame criterion (`[CB, Theorem 11.4.2]`): if `g : ℝ → ℂ` belongs to
`L²(ℝ, ℂ)` and vanishes outside `Set.Icc u v` (`u < v`), `0 < b ≤ (v - u)⁻¹`, and
`A₀ ≤ ∑' n, ‖g (x - a * n)‖ ^ 2 ≤ B₀` a.e. with `0 < A₀ ≤ B₀`, then `IsGaborFrame g a b`. -/
theorem isGaborFrame_of_support_Icc {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) (a : ℝ) {A₀ B₀ : ℝ}
    (hA₀ : 0 < A₀) (hAB₀ : A₀ ≤ B₀)
    (hdiag : ∀ᵐ x ∂volume, Summable (fun n : ℤ ↦ ‖g (x - a * (n : ℝ))‖ ^ 2) ∧
      A₀ ≤ (∑' n : ℤ, ‖g (x - a * (n : ℝ))‖ ^ 2) ∧ (∑' n : ℤ, ‖g (x - a * (n : ℝ))‖ ^ 2) ≤ B₀) :
    IsGaborFrame g a b :=
  isGaborFrame_iff.mpr ⟨hg, isGaborFrameLp_iff.mpr ⟨A₀ / b, B₀ / b,
    isHilbertFrame_gaborSystemLp_of_support_Icc hg huv hsupp hb a hA₀ hAB₀ hdiag⟩⟩

end
end

end Papers.arxiv_2509_07503
