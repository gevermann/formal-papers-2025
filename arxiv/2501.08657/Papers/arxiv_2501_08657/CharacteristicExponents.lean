module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.SymmetricQuadIntegrals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Characteristic Exponents for Principal-Value Truncated Fractional Operators

Formalizes the principal-value $\mathcal{I}^+_k$ characteristic exponent families and their unique
positive roots used in Galise–Ishii (`arXiv:2501.08657`):

* `Papers.«arxiv-2501.08657».cHatPos`, `Papers.«arxiv-2501.08657».cPerp`,
  `Papers.«arxiv-2501.08657».cTrunc`, `Papers.«arxiv-2501.08657».gammaBar`:
  principal-value $\mathcal{I}^+_k$ characteristic exponents $\hat c(\gamma)$, $c^\perp(\gamma)$,
  $c_k(\gamma)$, their $\gamma$-derivatives, blowup as $\gamma \to 1^-$, positivity for $k = 1$
  and $s \ge 1/2$, and unique root $\bar\gamma(k, s) \in (0, 1)$.
* `Papers.«arxiv-2501.08657».cHatNeg`:
  negative-power $\mathcal{I}^+_1$ characteristic exponent for $1/2 < s < 1$, its vanishing at
  $\gamma = 2s - 1$, and strict positivity on $(0, 2s - 1)$.

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Principal-value $\mathcal{I}^+_k$ exponents (`cHatPos`, `cPerp`, `cTrunc`, `gammaBar`) -/

section TruncatedExponents

/-- Principal-value tangent exponent $\hat c(\gamma)$. -/
@[expose] def cHatPos (s γ : ℝ) : ℝ :=
  fracConst s * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s)

theorem cHatPos_def (s γ : ℝ) : cHatPos s γ = fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s) := rfl

@[simp] theorem cHatPos_zero (s : ℝ) : cHatPos s 0 = 0 := by
  rw [cHatPos_def]; simp only [neg_zero, Real.rpow_zero]; norm_num

/-- First $\gamma$-derivative integral of `cHatPos s`. -/
@[expose] def cHatPosDeriv (s γ : ℝ) : ℝ :=
  -fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ) ^ (-γ) * Real.log (1 + τ) + |1 - τ| ^ (-γ) * Real.log |1 - τ|) / τ ^ (1 + 2 * s)

theorem cHatPosDeriv_def (s γ : ℝ) : cHatPosDeriv s γ = -fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ) ^ (-γ) * Real.log (1 + τ) + |1 - τ| ^ (-γ) * Real.log |1 - τ|) /
      τ ^ (1 + 2 * s) := rfl

/-- Second $\gamma$-derivative integral of `cHatPos s`. -/
@[expose] def cHatPosDeriv2 (s γ : ℝ) : ℝ :=
  fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ) ^ (-γ) * (Real.log (1 + τ)) ^ 2 + |1 - τ| ^ (-γ) * (Real.log |1 - τ|) ^ 2) /
      τ ^ (1 + 2 * s)

theorem cHatPosDeriv2_def (s γ : ℝ) : cHatPosDeriv2 s γ = fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ) ^ (-γ) * (Real.log (1 + τ)) ^ 2 + |1 - τ| ^ (-γ) * (Real.log |1 - τ|) ^ 2) /
      τ ^ (1 + 2 * s) := rfl

/-- Orthogonal principal-value exponent $c^\perp(\gamma)$. -/
@[expose] def cPerp (s γ : ℝ) : ℝ :=
  2 * fracConst s * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s)

theorem cPerp_def (s γ : ℝ) : cPerp s γ = 2 * fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s) := rfl

@[simp] theorem cPerp_zero (s : ℝ) : cPerp s 0 = 0 := by
  rw [cPerp_def]; simp only [neg_zero, zero_div, Real.rpow_zero]; norm_num

/-- First $\gamma$-derivative integral of `cPerp s`. -/
@[expose] def cPerpDeriv (s γ : ℝ) : ℝ :=
  -fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2) ^ (-γ / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s)

theorem cPerpDeriv_def (s γ : ℝ) : cPerpDeriv s γ = -fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2) ^ (-γ / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) := rfl

/-- Second $\gamma$-derivative integral of `cPerp s`. -/
@[expose] def cPerpDeriv2 (s γ : ℝ) : ℝ :=
  (fracConst s / 2) * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2) ^ (-γ / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s)

theorem cPerpDeriv2_def (s γ : ℝ) : cPerpDeriv2 s γ = (fracConst s / 2) * ∫ τ in Set.Ioi (0 : ℝ),
    ((1 + τ ^ 2) ^ (-γ / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s) := rfl

/-- Combined $\mathcal{I}^+_k$ characteristic exponent $c_k(\gamma)$. -/
@[expose] def cTrunc (k : ℕ) (s γ : ℝ) : ℝ := cHatPos s γ + ((k : ℝ) - 1) * cPerp s γ

theorem cTrunc_def (k : ℕ) (s γ : ℝ) :
    cTrunc k s γ = cHatPos s γ + ((k : ℝ) - 1) * cPerp s γ := rfl

@[simp] theorem cTrunc_zero (k : ℕ) (s : ℝ) : cTrunc k s 0 = 0 := by simp [cTrunc_def]

/-- First $\gamma$-derivative of `cTrunc k s`. -/
@[expose] def cTruncDeriv (k : ℕ) (s γ : ℝ) : ℝ :=
  cHatPosDeriv s γ + ((k : ℝ) - 1) * cPerpDeriv s γ

theorem cTruncDeriv_def (k : ℕ) (s γ : ℝ) :
    cTruncDeriv k s γ = cHatPosDeriv s γ + ((k : ℝ) - 1) * cPerpDeriv s γ := rfl

/-- Second $\gamma$-derivative of `cTrunc k s`. -/
@[expose] def cTruncDeriv2 (k : ℕ) (s γ : ℝ) : ℝ :=
  cHatPosDeriv2 s γ + ((k : ℝ) - 1) * cPerpDeriv2 s γ

theorem cTruncDeriv2_def (k : ℕ) (s γ : ℝ) :
    cTruncDeriv2 k s γ = cHatPosDeriv2 s γ + ((k : ℝ) - 1) * cPerpDeriv2 s γ := rfl

/-- Unique root $\bar\gamma(k, s) \in (0, 1)$ of `cTrunc k s`. -/
@[expose] def gammaBar (k : ℕ) (s : ℝ) : ℝ :=
  sInf {γ : ℝ | γ ∈ Set.Ioo 0 1 ∧ 0 ≤ cTrunc k s γ}

theorem gammaBar_def (k : ℕ) (s : ℝ) :
    gammaBar k s = sInf {γ : ℝ | γ ∈ Set.Ioo 0 1 ∧ 0 ≤ cTrunc k s γ} := rfl

private lemma cPerp_eq_symmQuad (s γ : ℝ) : cPerp s γ = fracConst s * symmQuadInt 0 s γ := by
  rw [cPerp_def, symmQuadInt_def, show (∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 0 * τ) ^ (-γ / 2) +
      (1 + τ ^ 2 - 0 * τ) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s) by
    rw [← integral_const_mul]; congr 1; ext τ; simp only [zero_mul, add_zero, sub_zero]; ring]
  ring

private lemma cPerpDeriv_eq_symmQuad (s γ : ℝ) :
    cPerpDeriv s γ = fracConst s * symmQuadDeriv 0 s γ := by
  rw [cPerpDeriv_def, symmQuadDeriv_def]
  have heq : (∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2) ^ (-γ / 2) * Real.log (1 + τ ^ 2) +
        (1 + τ ^ 2) ^ (-γ / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ),
        ((1 + τ ^ 2) ^ (-γ / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) := by
    rw [← integral_const_mul]; congr 1; ext τ; ring
  simp only [zero_mul, add_zero, sub_zero] at *; rw [heq]; ring

private lemma cPerpDeriv2_eq_symmQuad (s γ : ℝ) :
    cPerpDeriv2 s γ = fracConst s * symmQuadDeriv2 0 s γ := by
  rw [cPerpDeriv2_def, symmQuadDeriv2_def]
  have heq : (∫ τ in Set.Ioi (0 : ℝ),
      ((1 + τ ^ 2) ^ (-γ / 2) * (Real.log (1 + τ ^ 2)) ^ 2 +
        (1 + τ ^ 2) ^ (-γ / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ),
        ((1 + τ ^ 2) ^ (-γ / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s) := by
    rw [← integral_const_mul]; congr 1; ext τ; ring
  simp only [zero_mul, add_zero, sub_zero] at *; rw [heq]; ring

lemma integrableOn_cPerp {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ} (hγ : -s < γ) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((symmQuad_integrableOn_all (a := 0) le_rfl (by norm_num) hs₀ hs₁ hγ).1.const_mul (1 / 2))
    (fun _ _ ↦ by simp only [zero_mul, add_zero, sub_zero]; ring) measurableSet_Ioi

lemma hasDerivAt_cPerp {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ} (hγ₀ : -s < γ₀) :
    HasDerivAt (cPerp s) (cPerpDeriv s γ₀) γ₀ := by
  rw [cPerpDeriv_eq_symmQuad]
  exact (((hasDerivAt_symmQuad_pair (a := 0) le_rfl (by norm_num) hs₀ hs₁ hγ₀).1).const_mul
    (fracConst s)).congr_of_eventuallyEq (Eventually.of_forall (cPerp_eq_symmQuad s))

lemma hasDerivAt_cPerpDeriv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ} (hγ₀ : -s < γ₀) :
    HasDerivAt (cPerpDeriv s) (cPerpDeriv2 s γ₀) γ₀ := by
  rw [cPerpDeriv2_eq_symmQuad]
  exact (((hasDerivAt_symmQuad_pair (a := 0) le_rfl (by norm_num) hs₀ hs₁ hγ₀).2).const_mul
    (fracConst s)).congr_of_eventuallyEq (Eventually.of_forall (cPerpDeriv_eq_symmQuad s))

lemma cPerpDeriv2_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ} (hγ : -s < γ) :
    0 < cPerpDeriv2 s γ := by
  rw [cPerpDeriv2_eq_symmQuad]
  exact mul_pos (fracConst_pos hs₀ hs₁) (symmQuadDeriv2_pos le_rfl (by norm_num) hs₀ hs₁ hγ)

lemma cPerp_deriv_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    HasDerivAt (cPerp s)
      (-fracConst s * ∫ τ in Set.Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) 0 :=
  (hasDerivAt_cPerp hs₀ hs₁ (by linarith : -s < 0)).congr_deriv (by
    rw [cPerpDeriv_def]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [neg_zero, zero_div, Real.rpow_zero, one_mul])

lemma cPerp_ge_cPerp_one {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∀ γ ∈ Set.Ico (0 : ℝ) 1, cPerp s 1 ≤ cPerp s γ := fun γ hγ ↦ by
  have hanti : MonotoneOn (fun γ ↦ -cPerp s γ) (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun _ hγ ↦ ((hasDerivAt_cPerp hs₀ hs₁
        (by linarith [hγ.1])).neg).continuousAt.continuousWithinAt)
      (fun _ hγ ↦ ((hasDerivAt_cPerp hs₀ hs₁
        (by rw [interior_Icc] at hγ; linarith [hγ.1])).neg).hasDerivWithinAt)
      (fun γ _ ↦ by
        have hpos : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ),
            ((1 + τ ^ 2) ^ (-γ / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) :=
          setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ div_nonneg
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg (by nlinarith)))
            (Real.rpow_nonneg hτ.le _)
        have := (fracConst_pos hs₀ hs₁).le; rw [cPerpDeriv_def]; nlinarith)
  linarith [hanti (mem_Icc.2 ⟨hγ.1, hγ.2.le⟩) (mem_Icc.2 ⟨zero_le_one, le_rfl⟩) hγ.2.le]

private lemma cHatPos_kernel_bounds {s : ℝ} (hs₀ : 0 < s) (_hs₁ : s < 1) (a₀ b₀ : ℝ)
    (ha₀ : -2 * s < a₀) (_hab : a₀ ≤ b₀) (hb₀ : b₀ < 1) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ γ ∈ Icc a₀ b₀,
        |((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s)| ≤ bound τ ∧
        |((1 + τ) ^ (-γ) * Real.log (1 + τ) + |1 - τ| ^ (-γ) * Real.log |1 - τ|) /
            τ ^ (1 + 2 * s)| ≤ bound τ ∧
        |((1 + τ) ^ (-γ) * (Real.log (1 + τ)) ^ 2 + |1 - τ| ^ (-γ) * (Real.log |1 - τ|) ^ 2) /
            τ ^ (1 + 2 * s)| ≤ bound τ := by
  let B : ℝ := max |a₀| |b₀| + 1
  have hγB : ∀ γ ∈ Icc a₀ b₀, |-γ| ≤ B := fun γ hγ ↦ by
    rw [abs_neg]; dsimp [B]; linarith [abs_le_max_abs_Icc hγ]
  obtain ⟨M₁, _, hsmall⟩ := symm_rpow_log_small_triplet_le (g := fun t ↦ 1 + t) (g' := fun _ ↦ 1)
    (g'' := fun _ ↦ 0) (G₁ := 1) (G₂ := 0) (B := B) (L := 1) le_rfl (by positivity) zero_le_one
    (by simp) (fun t _ ↦ ((hasDerivAt_id t).const_add 1).congr_deriv (by ring))
    (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring))
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun τ hτ ↦ ⟨by rw [add_sub_cancel_left, abs_of_nonneg hτ.1.le, one_mul],
      by rw [show 1 + (-τ) - 1 = -τ by ring, abs_neg, abs_of_nonneg hτ.1.le, one_mul]⟩)
  let δ₂ : ℝ := (1 - b₀) / 4; have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  let Mmid := ((2 : ℝ) ^ B + (3 : ℝ) ^ B) * (1 + 4 * 3 + 16 * 3 ^ 2)
  let C₂a : ℝ := (Mmid + 2) * (2 : ℝ) ^ (1 + 2 * s)
  let C₂b : ℝ := (1 + δ₂⁻¹ + δ₂⁻¹ ^ 2) * (2 : ℝ) ^ (1 + 2 * s)
  let r : ℝ := max (-a₀) 0; have hr_nn : 0 ≤ r := le_max_right _ _
  have hrs : r < 2 * s := by
    dsimp [r]; linarith [max_lt (by linarith : -a₀ < 2 * s) (by positivity)]
  let δ₃ : ℝ := (2 * s - r) / 4; have hδ₃ : 0 < δ₃ := by dsimp [δ₃]; linarith
  let K₃ := (1 + δ₃⁻¹ + δ₃⁻¹ ^ 2) * (2 : ℝ) ^ (r + 2 * δ₃); let M₃ := 2 * K₃ + 2
  have h2b_int : IntegrableOn (fun τ : ℝ ↦ C₂b * |τ - 1| ^ (-b₀ - 2 * δ₂)) (Icc (1 / 2) 2) := by
    have hα₂ : (-1 : ℝ) < -b₀ - 2 * δ₂ := by dsimp [δ₂]; linarith
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
    exact (((((TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (α := 0)
      (β := -b₀ - 2 * δ₂) (p := 1 / 2) (q := 1) (by norm_num : (-1 : ℝ) < 0) hα₂).1).congr_set_ae
        Ioc_ae_eq_Icc.symm).congr_fun (fun _ _ ↦ by simp) measurableSet_Icc).union
      ((((TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (α := -b₀ - 2 * δ₂) (β := 0)
        (p := 1) (q := 2) hα₂ (by norm_num : (-1 : ℝ) < 0)).1).congr_set_ae
          Ioc_ae_eq_Icc.symm).congr_fun (fun _ _ ↦ by simp) measurableSet_Icc)).const_mul C₂b
  refine ⟨fun τ ↦ if τ < 1 / 2 then M₁ * τ ^ (1 - 2 * s)
      else if τ ≤ 2 then C₂a + C₂b * |τ - 1| ^ (-b₀ - 2 * δ₂)
      else M₃ * τ ^ (r + 2 * δ₃ - 1 - 2 * s),
    integrableOn_three_pieces (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul M₁)
      (continuousOn_const.integrableOn_Icc.add h2b_int)
      ((integrableOn_Ioi_rpow_of_lt (a := r + 2 * δ₃ - 1 - 2 * s)
        (by dsimp [δ₃]; linarith) (by norm_num)).const_mul M₃),
    ae_Ioi_ne_one.mono fun τ ⟨hτ, hτ1⟩ γ hγ ↦ ?_⟩
  dsimp only; have hγb := hγB γ hγ; split_ifs with hτs hτ2
  · have habs : |1 - τ| = 1 + (-τ) := by rw [abs_of_pos (by linarith)]; ring
    simpa only [← habs] using hsmall (-γ) s hγb τ ⟨hτ, hτs⟩
  · obtain ⟨hp0, hp1, hp2⟩ := mid_rpow_log_triplet_le (u := 1 + τ) (R := 3)
      (by linarith) (by linarith) (by norm_num) hγb
    let u := |1 - τ|; have hu0 : 0 < u := abs_pos.2 (sub_ne_zero.2 hτ1.symm)
    obtain ⟨hq0, hq1, hq2⟩ := sing_rpow_log_triplet_le hu0
      (abs_le.2 ⟨by linarith, by linarith⟩) hγ.2 hδ₂
    have hu_eq : u = |τ - 1| := abs_sub_comm 1 τ
    let S₂ := (Mmid + 2) + (1 + δ₂⁻¹ + δ₂⁻¹ ^ 2) * |τ - 1| ^ (-b₀ - 2 * δ₂)
    exact triplet_sum_div_le S₂ (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hu0.le _)
      hτ hp0 hp1 hp2 (by simpa only [← hu_eq] using hq0) (by simpa only [← hu_eq] using hq1)
      (by simpa only [← hu_eq] using hq2) (by dsimp [S₂, Mmid]; rw [hu_eq]; linarith)
      (by rw [div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_left (inv_rpow_le_two_rpow (not_lt.1 hτs) hs₀)
            (by dsimp [S₂, Mmid]; positivity)).trans_eq (by dsimp [S₂, C₂a, C₂b]; ring))
  · have hτ2' : 2 < τ := not_le.1 hτ2
    have hγr : -γ ≤ r := (show -γ ≤ -a₀ by linarith [hγ.1]).trans (le_max_left _ _)
    obtain ⟨hp0, hp1, hp2⟩ := tail_rpow_log_triplet_le (u := 1 + τ) (B := 2 * τ)
      (by linarith) (by linarith) hγr hr_nn hδ₃
    have hq_abs : |1 - τ| = τ - 1 := by rw [abs_of_neg (by linarith)]; ring
    obtain ⟨hq0, hq1, hq2⟩ := tail_rpow_log_triplet_le (u := |1 - τ|) (B := 2 * τ)
      (by rw [hq_abs]; linarith) (by rw [hq_abs]; linarith) hγr hr_nn hδ₃
    have hK3_eq : (1 + δ₃⁻¹ + δ₃⁻¹ ^ 2) * (2 * τ) ^ (r + 2 * δ₃) = K₃ * τ ^ (r + 2 * δ₃) := by
      rw [Real.mul_rpow (by norm_num) hτ.le]; dsimp [K₃]; ring
    rw [hK3_eq] at hp0 hp1 hp2 hq0 hq1 hq2
    have h1_le : 1 ≤ τ ^ (r + 2 * δ₃) := Real.one_le_rpow (by linarith) (by positivity)
    exact triplet_sum_div_le (M₃ * τ ^ (r + 2 * δ₃)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (abs_nonneg _) _) hτ hp0 hp1 hp2 hq0 hq1 hq2 (by dsimp [M₃]; nlinarith)
      (by rw [mul_div_assoc, ← Real.rpow_sub hτ]; ring_nf; rfl)

private lemma cHatPos_integrableOn_all {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ}
    (hγ₀ : -2 * s < γ) (hγ₁ : γ < 1) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s))
      (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦
      ((1 + τ) ^ (-γ) * Real.log (1 + τ) + |1 - τ| ^ (-γ) * Real.log |1 - τ|) /
        τ ^ (1 + 2 * s)) (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦
      ((1 + τ) ^ (-γ) * (Real.log (1 + τ)) ^ 2 + |1 - τ| ^ (-γ) * (Real.log |1 - τ|) ^ 2) /
        τ ^ (1 + 2 * s)) (Set.Ioi 0) := by
  obtain ⟨bound, hbd_int, hbd⟩ := cHatPos_kernel_bounds hs₀ hs₁ γ γ hγ₀ le_rfl hγ₁
  exact integrableOn_pair_rpow_log_of_bound (p := fun τ ↦ 1 + τ) (q := fun τ ↦ |1 - τ|)
    (by fun_prop) (by fun_prop) hbd_int (hbd.mono fun _ h ↦ h γ ⟨le_rfl, le_rfl⟩)

private lemma hasDerivAt_cHatPos_pair {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ}
    (hγ₀ : -2 * s < γ₀) (hγ₁ : γ₀ < 1) :
    HasDerivAt (cHatPos s) (cHatPosDeriv s γ₀) γ₀ ∧
    HasDerivAt (cHatPosDeriv s) (cHatPosDeriv2 s γ₀) γ₀ := by
  let a₀ := (γ₀ + (-2 * s)) / 2; let b₀ := (γ₀ + 1) / 2
  obtain ⟨bound, hbd_int, hbd⟩ := cHatPos_kernel_bounds hs₀ hs₁ a₀ b₀
    (by dsimp [a₀]; linarith) (by dsimp [a₀, b₀]; linarith) (by dsimp [b₀]; linarith)
  have hall := cHatPos_integrableOn_all hs₀ hs₁ hγ₀ hγ₁
  have hkey := hasDerivAt_pair_rpow_log_integral (a₀ := a₀) (b₀ := b₀) (γ₀ := γ₀)
    (p := fun τ ↦ 1 + τ) (q := fun τ ↦ |1 - τ|) (α := -1) (β := fracConst s) (s := s)
    (by dsimp [a₀]; linarith) (by dsimp [b₀]; linarith) (by fun_prop) (by fun_prop)
    (ae_Ioi_ne_one.mono fun _ ⟨hτ, hτ1⟩ ↦ ⟨by linarith, abs_pos.2 (sub_ne_zero.2 hτ1.symm)⟩)
    hbd_int (by simpa only [neg_one_mul] using hall.1)
    (by simpa only [neg_one_mul] using hall.2.1)
    (hbd.mono fun _ h γ hγ ↦ by simpa only [neg_one_mul, neg_div, abs_neg] using (h γ hγ).2.1)
    (hbd.mono fun _ h γ hγ ↦ by simpa only [neg_one_mul, neg_div, abs_neg] using (h γ hγ).2.2)
  refine ⟨(hkey.1.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ by
      dsimp only; rw [cHatPos_def]; simp only [neg_one_mul])).congr_deriv
      (by rw [cHatPosDeriv_def]; simp only [neg_one_mul, mul_neg, mul_one]),
    (hkey.2.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ by
      dsimp only; rw [cHatPosDeriv_def]; simp only [neg_one_mul, mul_neg, mul_one])).congr_deriv
      (by rw [cHatPosDeriv2_def]; simp only [neg_one_mul, even_two, Even.neg_pow, one_pow,
        mul_one])⟩

lemma integrableOn_cHatPos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ}
    (hγ₀ : -2 * s < γ) (hγ₁ : γ < 1) :
    IntegrableOn (fun τ : ℝ ↦
      ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
  (cHatPos_integrableOn_all hs₀ hs₁ hγ₀ hγ₁).1

lemma hasDerivAt_cHatPos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ}
    (hγ₀ : -2 * s < γ₀) (hγ₁ : γ₀ < 1) : HasDerivAt (cHatPos s) (cHatPosDeriv s γ₀) γ₀ :=
  (hasDerivAt_cHatPos_pair hs₀ hs₁ hγ₀ hγ₁).1

lemma hasDerivAt_cHatPosDeriv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ}
    (hγ₀ : -2 * s < γ₀) (hγ₁ : γ₀ < 1) : HasDerivAt (cHatPosDeriv s) (cHatPosDeriv2 s γ₀) γ₀ :=
  (hasDerivAt_cHatPos_pair hs₀ hs₁ hγ₀ hγ₁).2

lemma hasDerivAt_deriv_cHatPos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ}
    (hγ₀ : -2 * s < γ₀) (hγ₁ : γ₀ < 1) :
    HasDerivAt (deriv (cHatPos s)) (cHatPosDeriv2 s γ₀) γ₀ :=
  (hasDerivAt_cHatPosDeriv hs₀ hs₁ hγ₀ hγ₁).congr_of_eventuallyEq
    ((isOpen_Ioo.mem_nhds ⟨hγ₀, hγ₁⟩ |> eventually_of_mem) fun _ hγ ↦
      (hasDerivAt_cHatPos hs₀ hs₁ hγ.1 hγ.2).deriv)

lemma continuousOn_cHatPos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ContinuousOn (cHatPos s) (Set.Ico 0 1) := fun _ hγ ↦
  (hasDerivAt_cHatPos hs₀ hs₁ (by linarith [hγ.1]) hγ.2).continuousAt.continuousWithinAt

lemma cHatPosDeriv2_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ}
    (hγ₀ : -2 * s < γ) (hγ₁ : γ < 1) : 0 < cHatPosDeriv2 s γ :=
  mul_pos (fracConst_pos hs₀ hs₁) (setIntegral_Ioi_pos
    (cHatPos_integrableOn_all hs₀ hs₁ hγ₀ hγ₁).2.2 fun τ (hτ : 0 < τ) ↦
      div_pos (add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (sq_pos_of_pos (Real.log_pos (by linarith))))
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))
        (Real.rpow_pos_of_pos hτ _))

lemma strictConvexOn_cHatPos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictConvexOn ℝ (Set.Ico 0 1) (cHatPos s) :=
  strictConvexOn_of_hasDerivAt2_pos (U := Ioo (-2 * s) 1) (convex_Ico 0 1)
    (fun _ hγ ↦ ⟨by linarith [hγ.1], hγ.2⟩) (fun _ hγ ↦ hasDerivAt_cHatPos hs₀ hs₁ hγ.1 hγ.2)
    (fun _ hγ ↦ hasDerivAt_cHatPosDeriv hs₀ hs₁ hγ.1 hγ.2)
    (fun _ hγ ↦ by
      rw [interior_Ico] at hγ; exact cHatPosDeriv2_pos hs₀ hs₁ (by linarith [hγ.1]) hγ.2)

lemma hasDerivAt_cTrunc {k : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ}
    (hγ₀ : -s < γ₀) (hγ₁ : γ₀ < 1) : HasDerivAt (cTrunc k s) (cTruncDeriv k s γ₀) γ₀ :=
  (hasDerivAt_cHatPos hs₀ hs₁ (by linarith) hγ₁).add
    ((hasDerivAt_cPerp hs₀ hs₁ hγ₀).const_mul ((k : ℝ) - 1))

lemma hasDerivAt_cTruncDeriv {k : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ₀ : ℝ}
    (hγ₀ : -s < γ₀) (hγ₁ : γ₀ < 1) : HasDerivAt (cTruncDeriv k s) (cTruncDeriv2 k s γ₀) γ₀ :=
  (hasDerivAt_cHatPosDeriv hs₀ hs₁ (by linarith) hγ₁).add
    ((hasDerivAt_cPerpDeriv hs₀ hs₁ hγ₀).const_mul ((k : ℝ) - 1))

lemma continuousOn_cTrunc {k : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ContinuousOn (cTrunc k s) (Set.Ico 0 1) :=
  (continuousOn_cHatPos hs₀ hs₁).add (continuousOn_const.mul fun _ hγ ↦
    (hasDerivAt_cPerp hs₀ hs₁ (by linarith [hγ.1])).continuousAt.continuousWithinAt)

lemma cTruncDeriv2_pos {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {γ : ℝ}
    (hγ₀ : -s < γ) (hγ₁ : γ < 1) : 0 < cTruncDeriv2 k s γ := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hk)
  rw [cTruncDeriv2_def]
  linarith [cHatPosDeriv2_pos hs₀ hs₁ (by linarith) hγ₁,
    mul_nonneg hk1 (cPerpDeriv2_pos hs₀ hs₁ hγ₀).le]

lemma strictConvexOn_cTrunc {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictConvexOn ℝ (Set.Ico 0 1) (cTrunc k s) :=
  strictConvexOn_of_hasDerivAt2_pos (U := Ioo (-s) 1) (convex_Ico 0 1)
    (fun _ hγ ↦ ⟨by linarith [hγ.1], hγ.2⟩) (fun _ hγ ↦ hasDerivAt_cTrunc hs₀ hs₁ hγ.1 hγ.2)
    (fun _ hγ ↦ hasDerivAt_cTruncDeriv hs₀ hs₁ hγ.1 hγ.2)
    (fun _ hγ ↦ by
      rw [interior_Ico] at hγ; exact cTruncDeriv2_pos hk hs₀ hs₁ (by linarith [hγ.1]) hγ.2)

/-- First derivative of `cHatPos s` at `γ = 0` in terms of `seriesIntegralJ s`. -/
lemma cHatPos_deriv_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    HasDerivAt (cHatPos s) (fracConst s * seriesIntegralJ s) 0 :=
  (hasDerivAt_cHatPos hs₀ hs₁ (by linarith : -2 * s < 0) zero_lt_one).congr_deriv (by
    rw [cHatPosDeriv_def, seriesIntegralJ_def, neg_mul, ← mul_neg, ← integral_neg]
    congr 1; refine setIntegral_congr_ae measurableSet_Ioi
      (ae_Ioi_imp_ne_one.mono fun τ h hmem ↦ ?_)
    obtain ⟨_, hτ1⟩ := h hmem; rw [neg_zero, Real.rpow_zero, one_mul, Real.rpow_zero, one_mul]
    have hprod : (1 + τ) * |1 - τ| = |1 - τ ^ 2| := by
      rw [show 1 - τ ^ 2 = (1 + τ) * (1 - τ) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < 1 + τ)]
    rw [← Real.log_mul (by linarith : 1 + τ ≠ 0) (abs_ne_zero.2 (sub_ne_zero.2 hτ1.symm)), hprod]
    ring)

/-- Half-index identity `J(s) - ∫_0^∞ log(1 + τ²) / τ^{1+2s} dτ = (1/2) J(s/2)`. -/
lemma seriesIntegralJ_sub_log_one_add_sq_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    seriesIntegralJ s - ∫ τ in Set.Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s) =
      (1 / 2) * seriesIntegralJ (s / 2) := by
  have hint2 : IntegrableOn (fun τ : ℝ ↦ Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((symmQuad_integrableOn_all (a := 0) le_rfl (by norm_num) hs₀ hs₁
      (by linarith : -s < 0)).2.1).const_mul (1 / 2)) (fun _ _ ↦ by
      simp only [zero_mul, add_zero, sub_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]; ring)
      measurableSet_Ioi
  rw [seriesIntegralJ_def, ← integral_sub (integrableOn_seriesIntegralJ hs₀ hs₁) hint2]
  have himg : (fun τ : ℝ ↦ τ ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨_, hτ, h⟩ ↦ h ▸ sq_pos_of_pos hτ,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.2 hu, Real.sq_sqrt hu.le⟩⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul (f' := fun τ : ℝ ↦ 2 * τ)
    measurableSet_Ioi
    (fun τ _ ↦ ((hasDerivAt_pow 2 τ).congr_deriv (by norm_num)).hasDerivWithinAt)
    (fun _ hx _ hy hxy ↦ (sq_eq_sq₀ (mem_Ioi.1 hx).le (mem_Ioi.1 hy).le).1 hxy)
    (fun u : ℝ ↦ (-Real.log |1 - u ^ 2|) / u ^ (1 + 2 * (s / 2)))
  rw [himg, ← seriesIntegralJ_def] at hsub
  have heq : seriesIntegralJ (s / 2) = 2 * ∫ τ in Set.Ioi (0 : ℝ),
      ((-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s) - Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) := by
    rw [hsub, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioi (ae_Ioi_imp_ne_one.mono fun τ h hmem ↦ ?_)
    obtain ⟨hτ, hτ1⟩ := h hmem; rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hτ)]
    have h1 : 1 - τ ^ 2 ≠ 0 := fun h0 ↦ by
      rcases sq_eq_one_iff.1 (by linarith : τ ^ 2 = 1) with rfl | _ <;> [exact hτ1 rfl; linarith]
    have hlog : -Real.log |1 - (τ ^ 2) ^ 2| = -Real.log |1 - τ ^ 2| - Real.log (1 + τ ^ 2) := by
      rw [show 1 - (τ ^ 2) ^ 2 = (1 - τ ^ 2) * (1 + τ ^ 2) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 1 + τ ^ 2),
        Real.log_mul (abs_ne_zero.2 h1) (by positivity)]; ring
    have hpow : (τ ^ 2) ^ (1 + 2 * (s / 2)) = τ * τ ^ (1 + 2 * s) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le]; push_cast
      nth_rw 2 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; congr 1; ring
    rw [hlog, hpow]; field_simp [hτ.ne']
  linarith

lemma cTrunc_deriv_zero_neg {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hk1 : k = 1 → s < 1 / 2) : cTruncDeriv k s 0 < 0 := by
  let I := ∫ τ in Set.Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)
  have hd_hat : cHatPosDeriv s 0 = fracConst s * seriesIntegralJ s :=
    ((cHatPos_deriv_zero hs₀ hs₁).unique
      (hasDerivAt_cHatPos hs₀ hs₁ (by linarith) zero_lt_one)).symm
  have hd_perp : cPerpDeriv s 0 = -fracConst s * I :=
    ((cPerp_deriv_zero hs₀ hs₁).unique (hasDerivAt_cPerp hs₀ hs₁ (by linarith))).symm
  have hc := fracConst_pos hs₀ hs₁
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [cTruncDeriv_def]; simp only [Nat.cast_one, sub_self, zero_mul, add_zero, hd_hat]
    exact mul_neg_of_pos_of_neg hc (seriesIntegralJ_neg_of_lt_half hs₀ (hk1 rfl))
  · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hlog_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦
      div_nonneg (Real.log_nonneg (by nlinarith)) (Real.rpow_nonneg hτ.le _)
    have hj_half := seriesIntegralJ_neg_of_lt_half (half_pos hs₀) (by linarith : s / 2 < 1 / 2)
    have hsub := seriesIntegralJ_sub_log_one_add_sq_eq hs₀ hs₁
    have : ((k : ℝ) - 1) * (-fracConst s * I) ≤ -fracConst s * I := by
      nlinarith [show -fracConst s * I ≤ 0 by nlinarith]
    have : fracConst s * seriesIntegralJ s - fracConst s * I < 0 := by
      rw [← mul_sub]; dsimp [I]; rw [hsub]; nlinarith
    rw [cTruncDeriv_def, hd_hat, hd_perp]; linarith

/-- Blowup of `cHatPos s γ` as `γ → 1⁻`. -/
lemma tendsto_cHatPos_nhdsLT_one {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Tendsto (cHatPos s) (𝓝[<] 1) atTop := by
  let C₃ : ℝ := ∫ τ in Ioi (1 : ℝ), 2 / τ ^ (1 + 2 * s)
  have hc3_int : IntegrableOn (fun τ : ℝ ↦ 2 / τ ^ (1 + 2 * s)) (Ioi 1) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) zero_lt_one).const_mul 2)
      (fun τ hτ ↦ by rw [div_eq_mul_inv, Real.rpow_neg (zero_lt_one.trans hτ).le])
      measurableSet_Ioi
  have ht_sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hlb : ∀ γ ∈ Ioo (0 : ℝ) 1,
      fracConst s * ((1 / 2) / (1 - γ) - 1 - C₃) ≤ cHatPos s γ := fun γ hγ ↦ by
    let F : ℝ → ℝ := fun τ ↦ ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s)
    have hF_int : IntegrableOn F (Ioi 0) :=
      integrableOn_cHatPos hs₀ hs₁ (by linarith [hγ.1]) hγ.2
    have hsplit : ∫ τ in Ioi (0 : ℝ), F τ = (∫ τ in Ioc 0 1, F τ) + ∫ τ in Ioi 1, F τ := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hF_int.mono_set Ioc_subset_Ioi_self)
        (hF_int.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hnum_nn : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ (1 + τ) ^ (-γ) + (1 - τ) ^ (-γ) - 2 := fun τ hτ ↦ by
      have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
      have hinv : 1 + τ ≤ (1 - τ)⁻¹ := by
        rw [le_inv_comm₀ (by linarith [hτ.1]) h1τ, inv_eq_one_div,
          le_div_iff₀ (by linarith [hτ.1])]
        nlinarith [sq_nonneg τ]
      have h := Real.rpow_le_rpow_of_nonpos (by linarith [hτ.1] : (0 : ℝ) < 1 + τ) hinv
        (by linarith [hγ.1] : -γ ≤ 0)
      rw [Real.inv_rpow h1τ.le, ← Real.rpow_neg h1τ.le, neg_neg] at h
      linarith [rpow_add_rpow_neg_ge_two h1τ γ]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioo (1 / 2) 1) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpow_int : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (-γ)) (Ioo (1 / 2) 1) :=
      (((TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (α := 0) (β := -γ)
        (p := 1 / 2) (q := 1) (by norm_num : (-1 : ℝ) < 0)
        (by linarith [hγ.2] : -1 < -γ)).1).mono_set Ioo_subset_Ioc_self).congr_fun
        (fun τ hτ ↦ by dsimp; rw [abs_sub_comm τ 1]; simp [abs_of_pos (sub_pos.2 hτ.2)])
        measurableSet_Ioo
    have hmid_le : ∫ τ in Ioo (1 / 2 : ℝ) 1, F τ ≤ ∫ τ in Ioc 0 1, F τ := by
      rw [integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set (hF_int.mono_set Ioo_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
          dsimp [F]; rw [abs_of_pos (sub_pos.2 hτ.2)]
          exact div_nonneg (hnum_nn τ hτ) (Real.rpow_nonneg hτ.1.le _))
        (Eventually.of_forall (Ioo_subset_Ioo (by norm_num) le_rfl))
    have hsing_le : ∫ τ in Ioo (1 / 2 : ℝ) 1, ((1 - τ) ^ (-γ) - 2) ≤
        ∫ τ in Ioo (1 / 2 : ℝ) 1, F τ :=
      setIntegral_mono_on (hpow_int.sub hconst_int)
        (hF_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
        measurableSet_Ioo fun τ hτ ↦ by
        dsimp [F]; rw [abs_of_pos (sub_pos.2 hτ.2)]
        have h1 : (1 - τ) ^ (-γ) - 2 ≤ ((1 + τ) ^ (-γ) + (1 - τ) ^ (-γ) - 2) / 1 := by
          rw [div_one]; linarith [Real.rpow_nonneg (by linarith [hτ.1] : (0 : ℝ) ≤ 1 + τ) (-γ)]
        exact h1.trans (div_le_div_of_nonneg_left (hnum_nn τ ⟨by linarith [hτ.1], hτ.2⟩)
          (Real.rpow_pos_of_pos (by linarith [hτ.1] : (0 : ℝ) < τ) _)
          (Real.rpow_le_one (by linarith [hτ.1]) hτ.2.le (by positivity)))
    have hsing_val : (1 / 2) / (1 - γ) - 1 ≤
        ∫ τ in Ioo (1 / 2 : ℝ) 1, ((1 - τ) ^ (-γ) - 2) := by
      let G : ℝ → ℝ := fun τ ↦ -(1 - τ) ^ (1 - γ) / (1 - γ)
      have h1γ : 1 - γ ≠ 0 := (sub_pos.2 hγ.2).ne'
      have hc : ContinuousAt G (1 / 2) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0))).neg.div_const (1 - γ)
      have hval1 := integral_Ioo_eq_sub_of_hasDerivAt_of_tendsto (f' := fun τ ↦ (1 - τ) ^ (-γ))
        (by norm_num : (1 / 2 : ℝ) < 1) (fun τ hτ ↦
          ((((hasDerivAt_id' τ).const_sub 1).rpow_const (p := 1 - γ)
            (Or.inl (sub_pos.2 hτ.2).ne')).neg.div_const (1 - γ)).congr_deriv (by
              rw [show (1 - γ) - 1 = -γ by ring]; field_simp [h1γ]))
        hpow_int hc.continuousWithinAt.tendsto (by
          have ht2 := ((Real.continuous_rpow_const
            (by linarith [hγ.2] : 0 ≤ 1 - γ)).tendsto 0).comp ht_sub
          rw [Real.zero_rpow h1γ] at ht2; simpa [G] using ht2.neg.div_const (1 - γ))
      rw [integral_sub hpow_int hconst_int, hval1,
        show ∫ _ in Ioo (1 / 2 : ℝ) 1, (2 : ℝ) = 1 by simp; norm_num,
        show G (1 / 2) = -(1 / 2 : ℝ) ^ (1 - γ) / (1 - γ) by dsimp [G]; norm_num]
      have hpow_ge : 1 / 2 ≤ (1 / 2 : ℝ) ^ (1 - γ) := (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hγ.1]))
      linarith [div_le_div_of_nonneg_right hpow_ge (sub_pos.2 hγ.2).le,
        show 0 - -(1 / 2 : ℝ) ^ (1 - γ) / (1 - γ) = (1 / 2 : ℝ) ^ (1 - γ) / (1 - γ) by ring]
    have htail_le : -C₃ ≤ ∫ τ in Ioi (1 : ℝ), F τ := by
      rw [← integral_neg]
      refine setIntegral_mono_on hc3_int.neg (hF_int.mono_set (Ioi_subset_Ioi zero_le_one))
        measurableSet_Ioi fun τ (hτ : 1 < τ) ↦ ?_
      rw [show -(2 / τ ^ (1 + 2 * s)) = (-2) / τ ^ (1 + 2 * s) by ring]; dsimp [F]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + τ) (-γ),
          Real.rpow_nonneg (abs_nonneg (1 - τ)) (-γ)]) (Real.rpow_nonneg (by linarith) _)
    rw [cHatPos_def]; change _ ≤ fracConst s * ∫ τ in Ioi 0, F τ
    exact mul_le_mul_of_nonneg_left (by linarith) (fracConst_pos hs₀ hs₁).le
  exact tendsto_atTop_mono' (𝓝[<] 1) (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hlb)
    (((((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ht_sub (eventually_nhdsWithin_of_forall fun _ (hγ : _ < 1) ↦ sub_pos.2 hγ))).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
      (tendsto_const_nhds (x := -1 - C₃))).const_mul_atTop (fracConst_pos hs₀ hs₁)).congr
      fun γ ↦ by simp only [Function.comp_apply]; rw [mul_sub, mul_sub]; ring)

/-- Positivity of `cHatPos s` on `(0, 1)` when `1 / 2 ≤ s < 1`. -/
lemma cHatPos_pos_of_half_le {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1) :
    ∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 < cHatPos s γ := fun γ hγ ↦
  pos_of_strictConvexOn_deriv_nonneg (strictConvexOn_cHatPos (by linarith) hs₁)
    (cHatPos_zero s) (left_mem_Ico.2 zero_lt_one) (cHatPos_deriv_zero (by linarith) hs₁)
    (mul_nonneg (fracConst_pos (by linarith) hs₁).le (seriesIntegralJ_nonneg_of_half_le hs₀ hs₁))
    (Ioo_subset_Ico_self hγ) hγ.1 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

/-- Existence, uniqueness, and sign characterization of $\bar\gamma(k, s) \in (0, 1)$. -/
lemma gammaBar_spec {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hk1 : k = 1 → s < 1 / 2) :
    gammaBar k s ∈ Set.Ioo 0 1 ∧ cTrunc k s (gammaBar k s) = 0 ∧
      (∀ γ ∈ Set.Ioo 0 (gammaBar k s), cTrunc k s γ < 0) ∧
      (∀ γ ∈ Set.Ioo (gammaBar k s) 1, 0 < cTrunc k s γ) := by
  have hconv := strictConvexOn_cTrunc hk hs₀ hs₁
  obtain ⟨γ₁, hγ₁_mem, hγ₁_neg⟩ := exists_neg_of_hasDerivAt_neg (cTrunc_zero k s) zero_lt_one
    (hasDerivAt_cTrunc hs₀ hs₁ (by linarith) zero_lt_one) (cTrunc_deriv_zero_neg hk hs₀ hs₁ hk1)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hk)
  obtain ⟨γ₂, hγ₂_ge, hγ₂_mem⟩ := ((tendsto_atTop.1 (tendsto_cHatPos_nhdsLT_one hs₀ hs₁)
    (1 - ((k : ℝ) - 1) * cPerp s 1)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hγ₂_pos : 0 < cTrunc k s γ₂ := by
    have hp := cPerp_ge_cPerp_one hs₀ hs₁ γ₂ (Ioo_subset_Ico_self hγ₂_mem)
    rw [cTrunc_def]; nlinarith
  obtain ⟨r, hrS, hr0, hfr⟩ := exists_root_of_strictConvexOn (convex_Ico 0 1)
    (left_mem_Ico.2 zero_lt_one) hconv (continuousOn_cTrunc (k := k) hs₀ hs₁) (cTrunc_zero k s)
    (Ioo_subset_Ico_self hγ₁_mem) hγ₁_mem.1 hγ₁_neg
    (Ioo_subset_Ico_self hγ₂_mem) hγ₂_mem.1 hγ₂_pos
  obtain ⟨hlt, hgt, hsInf⟩ := strictConvexOn_zero_root_unique (convex_Ico 0 1)
    (left_mem_Ico.2 zero_lt_one) hconv (cTrunc_zero k s) hrS hr0 hfr
  rw [show {γ : ℝ | γ ∈ Set.Ico 0 1 ∧ 0 < γ ∧ 0 ≤ cTrunc k s γ} =
      {γ : ℝ | γ ∈ Set.Ioo 0 1 ∧ 0 ≤ cTrunc k s γ} by
    ext γ; simp only [mem_ofPred_eq, mem_Ico, mem_Ioo]
    exact ⟨fun ⟨⟨_, h2⟩, h3, h4⟩ ↦ ⟨⟨h3, h2⟩, h4⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2⟩, h1, h3⟩⟩,
    ← gammaBar_def] at hsInf; subst hsInf
  exact ⟨⟨hr0, hrS.2⟩, hfr, hlt,
    fun γ hγ ↦ hgt γ (Ioo_subset_Ico_self ⟨hr0.trans hγ.1, hγ.2⟩) hγ.1⟩

/-- Radial integral evaluation of `t ↦ t ^ (-γ / 2)` at `θ = 1` in terms of `cHatPos s γ`. -/
lemma radialIntegral_rpow_one_eq_cHatPos {s r : ℝ} (hr : 0 < r) (γ : ℝ) :
    fracConst s * r ^ (-2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
        ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * 1)) ^ (-γ / 2) +
          (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 1)) ^ (-γ / 2) -
          2 * (r ^ 2) ^ (-γ / 2)) / τ ^ (1 + 2 * s) =
      cHatPos s γ * r ^ (-γ - 2 * s) := by
  rw [radialParamIntegral_rpow (s := s) (p := -γ) hr (by norm_num), integral_quad_theta_one,
    cHatPos_def]; ring

/-- Radial integral evaluation of `t ↦ t ^ (-γ / 2)` at `θ = 0` in terms of `cPerp s γ`. -/
lemma radialIntegral_rpow_zero_eq_cPerp {s r : ℝ} (hr : 0 < r) (γ : ℝ) :
    fracConst s * r ^ (-2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
        ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * 0)) ^ (-γ / 2) +
          (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 0)) ^ (-γ / 2) -
          2 * (r ^ 2) ^ (-γ / 2)) / τ ^ (1 + 2 * s) =
      cPerp s γ * r ^ (-γ - 2 * s) := by
  rw [radialParamIntegral_rpow (s := s) (p := -γ) hr (by norm_num),
    show (∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 2 * τ * 0) ^ (-γ / 2) +
        (1 + τ ^ 2 - 2 * τ * 0) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s) by
      rw [← integral_const_mul]; congr 1; ext τ; simp only [mul_zero, add_zero, sub_zero]; ring,
    cPerp_def]; ring

/-- Directional fractional operator on `y ↦ ‖y‖ ^ (-γ)` for a unit vector collinear with `x`. -/
lemma dirFracOp_norm_rpow_eq_cHatPos {N : ℕ} (s γ : ℝ)
    {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hξ : ‖ξ‖ = 1)
    (hinner : |⟪x, ξ⟫_ℝ| = ‖x‖) :
    dirFracOp s ξ (fun y ↦ ‖y‖ ^ (-γ)) x = cHatPos s γ * ‖x‖ ^ (-γ - 2 * s) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hθ : ⟪x, ξ⟫_ℝ / ‖x‖ = 1 ∨ ⟪x, ξ⟫_ℝ / ‖x‖ = -1 := by
    rcases abs_cases ⟪x, ξ⟫_ℝ with ⟨h, _⟩ | ⟨h, _⟩
    · left; rw [← h, hinner, div_self hxn.ne']
    · right; rw [show ⟪x, ξ⟫_ℝ = -‖x‖ by linarith, neg_div, div_self hxn.ne']
  rw [dirFracOp_norm_rpow_eq_integral s (-γ) hx hξ, show (∫ t in Set.Ioi (0 : ℝ),
      ((1 + t ^ 2 + 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖)) ^ (-γ / 2) +
        (1 + t ^ 2 - 2 * t * (⟪x, ξ⟫_ℝ / ‖x‖)) ^ (-γ / 2) - 2) / t ^ (1 + 2 * s)) =
      ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ) ^ (-γ) + |1 - τ| ^ (-γ) - 2) / τ ^ (1 + 2 * s) by
    rw [← integral_quad_theta_one]; congr 1; ext t
    rcases hθ with h | h <;> [rw [h]; (rw [h]; ring_nf)], cHatPos_def]; ring

/-- Directional fractional operator on `y ↦ ‖y‖ ^ (-γ)` for a unit vector orthogonal to `x`. -/
lemma dirFracOp_norm_rpow_eq_cPerp {N : ℕ} (s γ : ℝ)
    {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hξ : ‖ξ‖ = 1)
    (hinner : ⟪x, ξ⟫_ℝ = 0) :
    dirFracOp s ξ (fun y ↦ ‖y‖ ^ (-γ)) x = cPerp s γ * ‖x‖ ^ (-γ - 2 * s) := by
  rw [dirFracOp_norm_rpow_eq_integral s (-γ) hx hξ, hinner, zero_div,
    show (∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2 + 2 * τ * 0) ^ (-γ / 2) +
        (1 + τ ^ 2 - 2 * τ * 0) ^ (-γ / 2) - 2) / τ ^ (1 + 2 * s)) =
      2 * ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (-γ / 2) - 1) / τ ^ (1 + 2 * s) by
      rw [← integral_const_mul]; congr 1; ext τ; simp only [mul_zero, add_zero, sub_zero]; ring,
    cPerp_def]; ring

/-- Truncated frame operator $\sum_{i=1}^k \mathcal{I}_{\xi_i}$ on `y ↦ ‖y‖ ^ (-γ)`
when `x` is aligned with one vector of an orthonormal `k`-frame. -/
lemma frameSumOp_norm_rpow_eq_cTrunc {k N : ℕ} (s γ : ℝ)
    (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (halign : ∃ i : Fin k, |⟪x, frameVec ξ i⟫_ℝ| = ‖x‖) :
    frameSumOp s ξ (fun y ↦ ‖y‖ ^ (-γ)) x = cTrunc k s γ * ‖x‖ ^ (-γ - 2 * s) := by
  obtain ⟨i₀, hi₀_norm⟩ := halign; have hk1 : 1 ≤ k := Nat.succ_le_of_lt i₀.pos
  have hbessel := (frameVec_orthonormal ξ).sum_inner_products_le x (s := Finset.univ)
  have hzero : ∀ j : Fin k, j ≠ i₀ → ⟪x, frameVec ξ j⟫_ℝ = 0 := fun j hj ↦ by
    have hi₀_sq : ‖⟪frameVec ξ i₀, x⟫_ℝ‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [real_inner_comm, Real.norm_eq_abs, hi₀_norm]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, ‖⟪frameVec ξ j, x⟫_ℝ‖ ^ 2 ≤ 0 := by
      have := Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ ‖⟪frameVec ξ j, x⟫_ℝ‖ ^ 2)
        (Finset.mem_univ i₀); linarith
    have hle := Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖⟪frameVec ξ m, x⟫_ℝ‖)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    rw [real_inner_comm, ← norm_eq_zero]
    exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  rw [frameSumOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    dirFracOp_norm_rpow_eq_cHatPos s γ hx (norm_frameVec ξ i₀) hi₀_norm,
    Finset.sum_congr rfl fun j hj ↦ dirFracOp_norm_rpow_eq_cPerp s γ hx (norm_frameVec ξ j)
      (hzero j (Finset.ne_of_mem_erase hj)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one, cTrunc_def]; ring

end TruncatedExponents

/-! ### Negative-power $\mathcal{I}^+_1$ characteristic exponent (`cHatNeg`) -/

section NegativeExponent

/-- Negative-power $\mathcal{I}^+_1$ characteristic exponent for $1/2 < s < 1$. -/
@[expose] def cHatNeg (s γ : ℝ) : ℝ :=
  fracConst s * ∫ τ in Set.Ioi (0 : ℝ), (2 - (1 + τ) ^ γ - |1 - τ| ^ γ) / τ ^ (1 + 2 * s)

theorem cHatNeg_def (s γ : ℝ) : cHatNeg s γ = fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
    (2 - (1 + τ) ^ γ - |1 - τ| ^ γ) / τ ^ (1 + 2 * s) := rfl

@[simp] theorem cHatNeg_zero (s : ℝ) : cHatNeg s 0 = 0 := by
  rw [cHatNeg_def]; simp only [Real.rpow_zero]; norm_num

theorem cHatNeg_eq_neg_cHatPos (s γ : ℝ) : cHatNeg s γ = -cHatPos s (-γ) := by
  rw [cHatNeg_def, cHatPos_def, ← mul_neg, ← integral_neg]; congr 2; ext τ; rw [neg_neg]; ring

lemma integrableOn_cHatNeg {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 2 * s - 1) :
    IntegrableOn (fun τ : ℝ ↦ (2 - (1 + τ) ^ γ - |1 - τ| ^ γ) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
  ((integrableOn_cHatPos (by linarith) hs₁ (γ := -γ) (by linarith) (by linarith)).neg).congr_fun
    (fun _ _ ↦ by rw [Pi.neg_apply, neg_neg]; ring) measurableSet_Ioi

/-- Vanishing of `cHatNeg s` at $\gamma = 2s - 1$. -/
lemma cHatNeg_eq_zero_at_two_s_sub_one {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) :
    cHatNeg s (2 * s - 1) = 0 := by
  rw [cHatNeg_def, show (∫ τ in Set.Ioi (0 : ℝ),
      (2 - (1 + τ) ^ (2 * s - 1) - |1 - τ| ^ (2 * s - 1)) / τ ^ (1 + 2 * s)) =
      -∫ τ in Set.Ioi (0 : ℝ),
        ((1 + τ) ^ (2 * s - 1) + |1 - τ| ^ (2 * s - 1) - 2) / τ ^ (1 + 2 * s) by
      rw [← integral_neg]; congr 1; ext τ; ring,
    (integral_Ioi_rpow_sub_two_eq_zero (α := 2 * s) (by linarith) (by linarith)).2,
    neg_zero, mul_zero]

/-- Strict positivity of `cHatNeg s` on $(0, 2s - 1)$ for $1/2 < s < 1$. -/
lemma cHatNeg_pos {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) :
    ∀ γ ∈ Set.Ioo (0 : ℝ) (2 * s - 1), 0 < cHatNeg s γ := by
  have hconv_hat : StrictConvexOn ℝ (Set.Icc (-(2 * s - 1)) 0) (cHatPos s) :=
    strictConvexOn_of_hasDerivAt2_pos (U := Ioo (-2 * s) 1) (convex_Icc _ _)
      (fun _ hγ ↦ ⟨by linarith [hγ.1], by linarith [hγ.2]⟩)
      (fun _ hγ ↦ hasDerivAt_cHatPos (by linarith) hs₁ hγ.1 hγ.2)
      (fun _ hγ ↦ hasDerivAt_cHatPosDeriv (by linarith) hs₁ hγ.1 hγ.2)
      (fun _ hγ ↦ cHatPosDeriv2_pos (by linarith) hs₁
        (by rw [interior_Icc] at hγ; linarith [hγ.1])
        (by rw [interior_Icc] at hγ; linarith [hγ.2]))
  have hf_conv : StrictConvexOn ℝ (Set.Icc 0 (2 * s - 1)) (fun γ ↦ cHatPos s (-γ)) :=
    ⟨convex_Icc 0 (2 * s - 1), fun x hx y hy hxy a b ha hb hab ↦ by
      change cHatPos s (-(a * x + b * y)) < a * cHatPos s (-x) + b * cHatPos s (-y)
      rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]
      exact hconv_hat.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ (fun h ↦ hxy (neg_inj.1 h)) ha hb hab⟩
  have hfr : cHatPos s (-(2 * s - 1)) = 0 := by
    have h := cHatNeg_eq_zero_at_two_s_sub_one hs₀ hs₁; rw [cHatNeg_eq_neg_cHatPos] at h; linarith
  obtain ⟨hlt, _, _⟩ := strictConvexOn_zero_root_unique (convex_Icc 0 (2 * s - 1))
    (left_mem_Icc.2 (by linarith)) hf_conv (by simp) (right_mem_Icc.2 (by linarith))
    (by linarith) hfr
  intro γ hγ; rw [cHatNeg_eq_neg_cHatPos]; linarith [hlt γ hγ]

/-- Radial integral evaluation of `t ↦ -t ^ (γ / 2)` at `θ = 1` in terms of `cHatNeg s γ`. -/
lemma radialIntegral_neg_rpow_one_eq_cHatNeg {s r : ℝ} (hr : 0 < r) (γ : ℝ) :
    fracConst s * r ^ (-2 * s) * ∫ τ in Set.Ioi (0 : ℝ),
        (2 * (r ^ 2) ^ (γ / 2) - (r ^ 2 * (1 + τ ^ 2 + 2 * τ * 1)) ^ (γ / 2) -
          (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 1)) ^ (γ / 2)) / τ ^ (1 + 2 * s) =
      cHatNeg s γ * r ^ (γ - 2 * s) := by
  have h := radialIntegral_rpow_one_eq_cHatPos (s := s) hr (-γ); rw [neg_neg] at h
  rw [show (∫ τ in Set.Ioi (0 : ℝ),
      (2 * (r ^ 2) ^ (γ / 2) - (r ^ 2 * (1 + τ ^ 2 + 2 * τ * 1)) ^ (γ / 2) -
        (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 1)) ^ (γ / 2)) / τ ^ (1 + 2 * s)) =
      -∫ τ in Set.Ioi (0 : ℝ),
        ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * 1)) ^ (γ / 2) +
          (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 1)) ^ (γ / 2) -
          2 * (r ^ 2) ^ (γ / 2)) / τ ^ (1 + 2 * s) by rw [← integral_neg]; congr 1; ext τ; ring,
    cHatNeg_eq_neg_cHatPos]; linarith

/-- Directional fractional operator on `y ↦ -(‖y‖ ^ γ)` for a unit vector collinear with `x`. -/
lemma dirFracOp_neg_norm_rpow_eq_cHatNeg {N : ℕ} (s γ : ℝ)
    {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hξ : ‖ξ‖ = 1)
    (hinner : |⟪x, ξ⟫_ℝ| = ‖x‖) :
    dirFracOp s ξ (fun y ↦ -(‖y‖ ^ γ)) x = cHatNeg s γ * ‖x‖ ^ (γ - 2 * s) := by
  have h := dirFracOp_norm_rpow_eq_cHatPos s (-γ) hx hξ hinner; rw [neg_neg] at h
  rw [show dirFracOp s ξ (fun y ↦ -(‖y‖ ^ γ)) x = -dirFracOp s ξ (fun y ↦ ‖y‖ ^ γ) x by
    rw [dirFracOp_def, dirFracOp_def, ← mul_neg, ← integral_neg]
    congr 2; ext τ; simp only [secondDiffIntegrand_def]; ring, h, cHatNeg_eq_neg_cHatPos]; ring

end NegativeExponent

end Papers.arxiv_2501_08657

end
