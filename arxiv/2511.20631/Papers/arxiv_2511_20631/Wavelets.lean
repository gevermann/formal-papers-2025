module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2511_20631.Operators

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Kozyrev Wavelets and Proposition 3.2

Formalizes Kozyrev wavelets on $K^n$ and compact $p$-adic analytic $n$-manifolds `(X, 𝒜, ω)` and
proves Proposition 3.2 (`SerreNumber.tex`, lines 403–449) under standard Lean axioms:

1. **Kozyrev wavelets on $K^n$ and manifolds**: `kozyrevWaveletFn`,
   `integral_kozyrevWaveletFn_eq_zero`, `manifoldKozyrevWaveletFn`, `manifoldKozyrevWavelet`,
   `manifoldKozyrevWavelet_integral_eq_zero`, `exists_small_coordBall_of_mem_target`.
2. **Unsmuggled `IsKozyrevWavelet` record**: directly bundles `χ`, `cond`, `hc`, `hc_nontriv`, `ϖ`,
   `hϖ`, `chartIdx`, `center`, `depth`, `depth_ge`, `ball_subset_target`, `freq`, `freq_ne_zero`,
   `x_eq`, `ball_eq`, and `eq_wavelet`, deriving `one_le_dim`, `continuous`, `isSmoothAddChar`,
   `addCharCond_eq`, `mem_ball`, `isAtlasBall`, `support_subset`, `apply_center_ne_zero`,
   `integral_eq_zero`, and `nestedAnnulusDecomposition`.
3. **Pointwise and global Proposition 3.2**:
   `vladimirovZunigaOp_apply_of_isKozyrevWavelet`,
   `vladimirovZunigaOp_apply_of_notMem_ball`,
   `vladimirovZunigaOp_forall_eq_of_isKozyrevWavelet`, and
   `vladimirovZunigaOp_forall_eq_of_pairwiseDisjoint`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

section KozyrevWavelets

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Kozyrev wavelet on $K^n$ (`Section 3`, line 405, with corrected valuation shift `c - d - 1`). -/
@[expose]
noncomputable def kozyrevWaveletFn (n : ℕ) (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) (x : Fin n → K) : ℂ := by
  classical
  exact if x ∈ coordBall K n a d then
    ((((haarProd K n).real (coordBall K n a d)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∏ i : Fin n, χ (((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * x i)
  else 0

/-- `kozyrevWaveletFn` on `coordBall K n a d`. -/
theorem kozyrevWaveletFn_apply_of_mem {n : ℕ} (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) {x : Fin n → K} (hx : x ∈ coordBall K n a d) :
    kozyrevWaveletFn K n χ c d ϖ a j x =
      ((((haarProd K n).real (coordBall K n a d)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∏ i : Fin n,
        χ (((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * x i) := by
  classical
  simp [kozyrevWaveletFn, hx]

/-- Outside `coordBall K n a d`, `kozyrevWaveletFn` vanishes. -/
theorem kozyrevWaveletFn_apply_of_notMem {n : ℕ} (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) {x : Fin n → K} (hx : x ∉ coordBall K n a d) :
    kozyrevWaveletFn K n χ c d ϖ a j x = 0 := by
  classical
  simp [kozyrevWaveletFn, hx]

/-- At the center `a` of `coordBall K n a d`, `kozyrevWaveletFn` is nonzero. -/
theorem kozyrevWaveletFn_apply_center_ne_zero {n : ℕ} (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) :
    kozyrevWaveletFn K n χ c d ϖ a j a ≠ 0 := by
  classical
  have ha : a ∈ coordBall K n a d := self_mem_coordBall K n a d
  simp only [kozyrevWaveletFn, ha, ↓reduceIte]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_)
  · rw [ne_eq, Complex.ofReal_eq_zero, haarProd_real_coordBall]
    exact (Real.rpow_pos_of_pos (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _) _).ne'
  · have hmul : χ (((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * a i) *
        χ (-(((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * a i)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul

/-- On each maximal subball `coordBall K n (subballCenter K n a d ϖ r) (d + 1)`,
`kozyrevWaveletFn` is constant and equals its value at `subballCenter K n a d ϖ r`. -/
theorem kozyrevWaveletFn_apply_of_mem_subball {n : ℕ} {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) (r : Fin n → 𝓀[K]) {x : Fin n → K}
    (hx : x ∈ coordBall K n (subballCenter K n a d ϖ r) (d + 1)) :
    kozyrevWaveletFn K n χ c d ϖ a j x =
      kozyrevWaveletFn K n χ c d ϖ a j (subballCenter K n a d ϖ r) := by
  classical
  have hϖu : TauCeti.IsUniformizer K ϖ := (TauCeti.isUniformizer_def ϖ).mpr hϖ
  have hsub_mem : ∀ y ∈ coordBall K n (subballCenter K n a d ϖ r) (d + 1),
      y ∈ coordBall K n a d := fun y hy ↦
    (coordBall_eq_iUnion_subballs K n a d hϖ).symm ▸ mem_iUnion.mpr ⟨r, hy⟩
  have hxB : x ∈ coordBall K n a d := hsub_mem x hx
  have hrB : subballCenter K n a d ϖ r ∈ coordBall K n a d :=
    hsub_mem _ (self_mem_coordBall K n _ (d + 1))
  simp only [kozyrevWaveletFn, hxB, hrB, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxi := hx i
  rw [UnitaryDoubling.valBall_eq_smul_integer hϖu (d + 1), mem_smul_set] at hxi
  obtain ⟨z, hz, hz_eq⟩ := hxi
  rw [smul_eq_mul, ← Units.val_zpow_eq_zpow_val] at hz_eq
  have hdiff : x i = subballCenter K n a d ϖ r i + ((ϖ ^ (d + 1) : Kˣ) : K) * z := by
    linear_combination -hz_eq
  have hpow : ((ϖ ^ (c - d - 1) : Kˣ) : K) * ((ϖ ^ (d + 1) : Kˣ) : K) =
      ((ϖ ^ c : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; omega
  have hmul_eq : ((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * x i =
      ((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * subballCenter K n a d ϖ r i +
        ((ϖ ^ c : Kˣ) : K) * ((residueSection K (j i) : K) * z) := by
    rw [hdiff]
    calc ((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) *
          (subballCenter K n a d ϖ r i + ((ϖ ^ (d + 1) : Kˣ) : K) * z)
        = ((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) *
            subballCenter K n a d ϖ r i +
          (((ϖ ^ (c - d - 1) : Kˣ) : K) * ((ϖ ^ (d + 1) : Kˣ) : K)) *
            ((residueSection K (j i) : K) * z) := by ring
      _ = _ := by rw [hpow]
  rw [hmul_eq, AddChar.map_add_eq_mul]
  have herr_mem : ((ϖ ^ c : Kˣ) : K) * ((residueSection K (j i) : K) * z) ∈
      UnitaryDoubling.valBall K c := by
    rw [UnitaryDoubling.valBall_eq_smul_integer hϖu c, mem_smul_set]
    exact ⟨(residueSection K (j i) : K) * z, mul_mem (residueSection K (j i)).2 hz,
      by rw [smul_eq_mul, Units.val_zpow_eq_zpow_val]⟩
  rw [hc _ herr_mem, mul_one]

/-- Every `kozyrevWaveletFn` is locally constant on `Fin n → K`. -/
theorem isLocallyConstant_kozyrevWaveletFn {n : ℕ} {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) :
    IsLocallyConstant (kozyrevWaveletFn K n χ c d ϖ a j) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hxB : x ∈ coordBall K n a d
  · rw [coordBall_eq_iUnion_subballs K n a d hϖ, mem_iUnion] at hxB
    obtain ⟨r, hxr⟩ := hxB
    filter_upwards [(isClopen_coordBall K n (subballCenter K n a d ϖ r) (d + 1)).isOpen.mem_nhds
      hxr] with y hyr
    rw [kozyrevWaveletFn_apply_of_mem_subball K hc d hϖ a j r hyr,
      kozyrevWaveletFn_apply_of_mem_subball K hc d hϖ a j r hxr]
  · filter_upwards [(isClopen_coordBall K n a d).isClosed.isOpen_compl.mem_nhds hxB] with y hyB
    rw [kozyrevWaveletFn_apply_of_notMem K χ c d ϖ a j hyB,
      kozyrevWaveletFn_apply_of_notMem K χ c d ϖ a j hxB]

/-- Sum of `kozyrevWaveletFn` over the `q^n` maximal subball centers vanishes for `j ≠ 0`. -/
theorem sum_kozyrevWaveletFn_subballCenter_eq_zero {n : ℕ} {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (c - 1), χ x₀ ≠ 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (a : Fin n → K) {j : Fin n → 𝓀[K]} (hj : j ≠ 0) :
    let _ : Fintype (Fin n → 𝓀[K]) := Fintype.ofFinite _
    ∑ r : Fin n → 𝓀[K], kozyrevWaveletFn K n χ c d ϖ a j (subballCenter K n a d ϖ r) = 0 := by
  classical
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  let _ : Fintype (Fin n → 𝓀[K]) := Fintype.ofFinite _
  have hirr := irreducible_integer_of_normalizedValuation_eq_ofAdd_one K hϖ
  have hϖu : TauCeti.IsUniformizer K ϖ := (TauCeti.isUniformizer_def ϖ).mpr hϖ
  have hval_r : ∀ r : Fin n → 𝓀[K],
      kozyrevWaveletFn K n χ c d ϖ a j (subballCenter K n a d ϖ r) =
      kozyrevWaveletFn K n χ c d ϖ a j a *
        ∏ i : Fin n, χ (((ϖ ^ (c - 1) : Kˣ) : K) *
          (residueSection K (j i) : K) * (residueSection K (r i) : K)) := by
    intro r
    have hrB : subballCenter K n a d ϖ r ∈ coordBall K n a d :=
      (coordBall_eq_iUnion_subballs K n a d hϖ).symm ▸
        mem_iUnion.mpr ⟨r, self_mem_coordBall K n _ (d + 1)⟩
    have haB : a ∈ coordBall K n a d := self_mem_coordBall K n a d
    simp only [kozyrevWaveletFn, hrB, haB, ↓reduceIte]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    have hpow : ((ϖ ^ (c - d - 1) : Kˣ) : K) * ((ϖ ^ d : Kˣ) : K) =
        ((ϖ ^ (c - 1) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    simp only [subballCenter_apply]
    calc ((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) *
          (a i + ((ϖ ^ d : Kˣ) : K) * (residueSection K (r i) : K))
        = ((ϖ ^ (c - d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * a i +
          (((ϖ ^ (c - d - 1) : Kˣ) : K) * ((ϖ ^ d : Kˣ) : K)) *
            (residueSection K (j i) : K) * (residueSection K (r i) : K) := by ring
      _ = _ := by rw [hpow]
  simp_rw [hval_r, ← Finset.mul_sum]
  suffices hprod_sum : ∑ r : Fin n → 𝓀[K],
      ∏ i : Fin n, χ (((ϖ ^ (c - 1) : Kˣ) : K) *
        (residueSection K (j i) : K) * (residueSection K (r i) : K)) = 0 by
    rw [hprod_sum, mul_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hj
  convert (Fintype.prod_sum fun (i : Fin n) (s : 𝓀[K]) ↦
    χ (((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i) : K) *
      (residueSection K s : K))).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
  let ϖ₀ : 𝒪[K] := ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
    (by simp [hϖ])⟩
  have hϖ_shift : ((ϖ ^ (c - 1) : Kˣ) : K) * (ϖ : K) = ((ϖ ^ c : Kˣ) : K) := by
    have h1 : (ϖ ^ (c - 1) : Kˣ) * ϖ = ϖ ^ c := by
      conv_lhs => arg 2; rw [← zpow_one ϖ]
      rw [← zpow_add]; congr 1; omega
    exact congrArg Units.val h1
  have hres_eq_mul : ∀ {a₁ a₂ : 𝒪[K]},
      IsLocalRing.residue 𝒪[K] a₁ = IsLocalRing.residue 𝒪[K] a₂ →
      ∃ w : 𝒪[K], (a₁ : K) - (a₂ : K) = (ϖ : K) * (w : K) := by
    intro a₁ a₂ hres
    have hmem : a₁ - a₂ ∈ Ideal.span {ϖ₀} := by
      rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ₀).mp hirr,
        ← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨w, congrArg Subtype.val hw⟩
  let ψ₁ : 𝓀[K] → ℂ := fun s ↦
    χ (((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) * (residueSection K s : K))
  have hψ₁_add : ∀ s₁ s₂ : 𝓀[K], ψ₁ (s₁ + s₂) = ψ₁ s₁ * ψ₁ s₂ := by
    intro s₁ s₂
    dsimp only [ψ₁]
    obtain ⟨w, hw⟩ := hres_eq_mul (a₁ := residueSection K (s₁ + s₂))
      (a₂ := residueSection K s₁ + residueSection K s₂) (by simp)
    have hw' : (residueSection K (s₁ + s₂) : K) =
        (residueSection K s₁ : K) + (residueSection K s₂ : K) + (ϖ : K) * (w : K) := by
      have : (residueSection K (s₁ + s₂) : K) -
          ((residueSection K s₁ : K) + (residueSection K s₂ : K)) = (ϖ : K) * (w : K) := hw
      linear_combination this
    have hexp_eq : ((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) *
        (residueSection K (s₁ + s₂) : K) =
        ((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) * (residueSection K s₁ : K) +
        ((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) * (residueSection K s₂ : K) +
        ((ϖ ^ c : Kˣ) : K) * ((residueSection K (j i₀) : K) * (w : K)) := by
      rw [hw']
      calc ((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) *
            ((residueSection K s₁ : K) + (residueSection K s₂ : K) + (ϖ : K) * (w : K))
          = ((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) * (residueSection K s₁ : K) +
            ((ϖ ^ (c - 1) : Kˣ) : K) * (residueSection K (j i₀) : K) * (residueSection K s₂ : K) +
            (((ϖ ^ (c - 1) : Kˣ) : K) * (ϖ : K)) * ((residueSection K (j i₀) : K) * (w : K)) := by
            ring
        _ = _ := by rw [hϖ_shift]
    rw [hexp_eq, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    have herr_mem : ((ϖ ^ c : Kˣ) : K) * ((residueSection K (j i₀) : K) * (w : K)) ∈
        UnitaryDoubling.valBall K c := by
      rw [UnitaryDoubling.valBall_eq_smul_integer hϖu c, mem_smul_set]
      exact ⟨(residueSection K (j i₀) : K) * (w : K),
        mul_mem (residueSection K (j i₀)).2 w.2, by rw [smul_eq_mul, Units.val_zpow_eq_zpow_val]⟩
    rw [hc _ herr_mem, mul_one]
  obtain ⟨x₀, hx₀_ball, hx₀_ne⟩ := hc_nontriv
  rw [UnitaryDoubling.valBall_eq_smul_integer hϖu (c - 1), mem_smul_set] at hx₀_ball
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hx₀_ball
  rw [smul_eq_mul, ← Units.val_zpow_eq_zpow_val] at hy₀_eq
  have hj_unit : IsUnit (residueSection K (j i₀)) := by
    by_contra hnot
    apply hi₀
    rw [← residue_residueSection K (j i₀), Pi.zero_apply, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hnot
  obtain ⟨u_j, hu_j⟩ := hj_unit
  let u_inv : 𝒪[K] := ((u_j⁻¹ : 𝒪[K]ˣ) : 𝒪[K])
  let s₀ : 𝓀[K] := IsLocalRing.residue 𝒪[K] (u_inv * ⟨y₀, hy₀⟩)
  have hs₀_ne : ψ₁ s₀ ≠ 1 := by
    intro h1
    apply hx₀_ne
    obtain ⟨w₀, hw₀⟩ := hres_eq_mul (a₁ := residueSection K s₀)
      (a₂ := u_inv * ⟨y₀, hy₀⟩) (by simp [s₀])
    have hu_val : (residueSection K (j i₀) : K) * (u_inv : K) = 1 := by
      have := congrArg (fun z : 𝒪[K] ↦ (z : K)) (Units.mul_inv u_j)
      simpa [hu_j, u_inv] using this
    have hy₀_rep : y₀ = (residueSection K (j i₀) : K) * (residueSection K s₀ : K) -
        (ϖ : K) * ((residueSection K (j i₀) : K) * (w₀ : K)) := by
      have hw₀' : (residueSection K s₀ : K) = (u_inv : K) * y₀ + (ϖ : K) * (w₀ : K) := by
        have : (residueSection K s₀ : K) - (u_inv : K) * y₀ = (ϖ : K) * (w₀ : K) := hw₀
        linear_combination this
      calc y₀ = 1 * y₀ := (one_mul _).symm
        _ = ((residueSection K (j i₀) : K) * (u_inv : K)) * y₀ := by rw [hu_val]
        _ = (residueSection K (j i₀) : K) * ((u_inv : K) * y₀) := by ring
        _ = (residueSection K (j i₀) : K) * ((residueSection K s₀ : K) - (ϖ : K) * (w₀ : K)) := by
            congr 1; linear_combination -hw₀'
        _ = _ := by ring
    have hx₀_rep : x₀ = ((ϖ ^ (c - 1) : Kˣ) : K) *
        (residueSection K (j i₀) : K) * (residueSection K s₀ : K) +
        ((ϖ ^ c : Kˣ) : K) * (-((residueSection K (j i₀) : K) * (w₀ : K))) := by
      calc x₀ = ((ϖ ^ (c - 1) : Kˣ) : K) * y₀ := hy₀_eq.symm
        _ = ((ϖ ^ (c - 1) : Kˣ) : K) *
              ((residueSection K (j i₀) : K) * (residueSection K s₀ : K) -
                (ϖ : K) * ((residueSection K (j i₀) : K) * (w₀ : K))) := by rw [hy₀_rep]
        _ = ((ϖ ^ (c - 1) : Kˣ) : K) *
              (residueSection K (j i₀) : K) * (residueSection K s₀ : K) +
            (((ϖ ^ (c - 1) : Kˣ) : K) * (ϖ : K)) *
              (-((residueSection K (j i₀) : K) * (w₀ : K))) := by ring
        _ = _ := by rw [hϖ_shift]
    rw [hx₀_rep, AddChar.map_add_eq_mul]
    have herr_mem : ((ϖ ^ c : Kˣ) : K) * (-((residueSection K (j i₀) : K) * (w₀ : K))) ∈
        UnitaryDoubling.valBall K c := by
      rw [UnitaryDoubling.valBall_eq_smul_integer hϖu c, mem_smul_set]
      exact ⟨-((residueSection K (j i₀) : K) * (w₀ : K)),
        neg_mem (mul_mem (residueSection K (j i₀)).2 w₀.2),
        by rw [smul_eq_mul, Units.val_zpow_eq_zpow_val]⟩
    rw [hc _ herr_mem, mul_one]
    exact h1
  have hshift : ψ₁ s₀ * ∑ s : 𝓀[K], ψ₁ s = ∑ s : 𝓀[K], ψ₁ s := by
    rw [Finset.mul_sum]
    simp_rw [← hψ₁_add]
    exact Fintype.sum_bijective (fun s ↦ s₀ + s) (Equiv.addLeft s₀).bijective _ _
      (fun _ ↦ rfl)
  have hdiff_zero : (ψ₁ s₀ - 1) * ∑ s : 𝓀[K], ψ₁ s = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hdiff_zero).resolve_left (sub_ne_zero.mpr hs₀_ne)

/-- Oscillatory integral vanishing of `kozyrevWaveletFn` (`\label{Spectrum}`, line 443). -/
theorem integral_kozyrevWaveletFn_eq_zero {n : ℕ} {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (c - 1), χ x₀ ≠ 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (a : Fin n → K) {j : Fin n → 𝓀[K]} (hj : j ≠ 0) :
    ∫ x : Fin n → K, kozyrevWaveletFn K n χ c d ϖ a j x ∂(haarProd K n) = 0 := by
  classical
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  let _ : Fintype (Fin n → 𝓀[K]) := Fintype.ofFinite _
  have hunion : (⋃ r : Fin n → 𝓀[K], coordBall K n (subballCenter K n a d ϖ r) (d + 1)) =
      ⋃ r ∈ (Finset.univ : Finset (Fin n → 𝓀[K])),
        coordBall K n (subballCenter K n a d ϖ r) (d + 1) := by simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ kozyrevWaveletFn_apply_of_notMem K χ c d ϖ a j hx),
    coordBall_eq_iUnion_subballs K n a d hϖ, hunion]
  have hfin : ∀ r : Fin n → 𝓀[K],
      haarProd K n (coordBall K n (subballCenter K n a d ϖ r) (d + 1)) ≠ ∞ := fun r ↦ by
    rw [haarProd_coordBall]
    exact ENNReal.pow_ne_top (ENNReal.zpow_ne_top
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
  have hint_fn : ∀ r ∈ (Finset.univ : Finset (Fin n → 𝓀[K])),
      IntegrableOn (kozyrevWaveletFn K n χ c d ϖ a j)
        (coordBall K n (subballCenter K n a d ϖ r) (d + 1)) (haarProd K n) := fun r _ ↦
    (integrableOn_const (hs := (hfin r).lt_top.ne)).congr_fun
      (fun _ hx ↦ (kozyrevWaveletFn_apply_of_mem_subball K hc d hϖ a j r hx).symm)
      (measurableSet_coordBall K n _ (d + 1))
  rw [integral_biUnion_finset Finset.univ
    (fun r _ ↦ measurableSet_coordBall K n _ (d + 1))
    (fun r₁ _ r₂ _ hne ↦ pairwiseDisjoint_subballs K n a d hϖ hne) hint_fn]
  have hterm : ∀ r : Fin n → 𝓀[K],
      ∫ x in coordBall K n (subballCenter K n a d ϖ r) (d + 1),
        kozyrevWaveletFn K n χ c d ϖ a j x ∂(haarProd K n) =
      ((haarProd K n).real (coordBall K n 0 (d + 1)) : ℂ) *
        kozyrevWaveletFn K n χ c d ϖ a j (subballCenter K n a d ϖ r) := fun r ↦ by
    rw [setIntegral_congr_fun (measurableSet_coordBall K n _ (d + 1))
      (fun _ hx ↦ kozyrevWaveletFn_apply_of_mem_subball K hc d hϖ a j r hx),
      setIntegral_const, Complex.real_smul, haarProd_real_coordBall, haarProd_real_coordBall]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_kozyrevWaveletFn_subballCenter_eq_zero K hc hc_nontriv d hϖ a hj, mul_zero]

/-- Pushforward of `kozyrevWaveletFn K n χ c d ϖ a j` along a chart `𝒜.chart i`. -/
@[expose]
noncomputable def manifoldKozyrevWaveletFn {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ)
    (i : 𝒜.Index) (a : Fin n → K) (j : Fin n → 𝓀[K]) (y : X) : ℂ := by
  classical
  exact if y ∈ (𝒜.chart i).symm '' coordBall K n a d then
    kozyrevWaveletFn K n χ c d ϖ a j (𝒜.chart i y)
  else 0

/-- On `(𝒜.chart i).symm '' coordBall K n a d`, `manifoldKozyrevWaveletFn` pulls back. -/
theorem manifoldKozyrevWaveletFn_apply_of_mem {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ) (i : 𝒜.Index)
    (a : Fin n → K) (j : Fin n → 𝓀[K]) {y : X}
    (hy : y ∈ (𝒜.chart i).symm '' coordBall K n a d) :
    manifoldKozyrevWaveletFn K 𝒜 χ c d ϖ i a j y =
      kozyrevWaveletFn K n χ c d ϖ a j (𝒜.chart i y) := by
  classical
  simp [manifoldKozyrevWaveletFn, hy]

/-- `manifoldKozyrevWaveletFn` is locally constant on any Hausdorff manifold `X`. -/
theorem isLocallyConstant_manifoldKozyrevWaveletFn {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {n : ℕ} [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : 𝒜.Index) (a : Fin n → K) (hsub : coordBall K n a d ⊆ (𝒜.chart i).target)
    (j : Fin n → 𝓀[K]) :
    IsLocallyConstant (manifoldKozyrevWaveletFn K 𝒜 χ c d ϖ i a j) := by
  classical
  let B : Set X := (𝒜.chart i).symm '' coordBall K n a d
  have hB_open : IsOpen B := by
    have hpre : B = (𝒜.chart i).source ∩ (𝒜.chart i) ⁻¹' coordBall K n a d := by
      ext y
      simp only [B, mem_image, mem_inter_iff, mem_preimage]
      refine ⟨?_, fun ⟨hy, hyz⟩ ↦ ⟨𝒜.chart i y, hyz, (𝒜.chart i).left_inv hy⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact ⟨(𝒜.chart i).map_target (hsub hz), by rwa [(𝒜.chart i).right_inv (hsub hz)]⟩
    rw [hpre]
    exact (𝒜.chart i).isOpen_inter_preimage (isClopen_coordBall K n a d).isOpen
  have hB_closed : IsClosed B := by
    have hcomp : IsCompact (coordBall K n a d) := LocalField.isCompact_coordBall K n a d
    exact (hcomp.image_of_continuousOn ((𝒜.chart i).symm.continuousOn.mono hsub)).isClosed
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  by_cases hyB : y ∈ B
  · have hloc := (isLocallyConstant_kozyrevWaveletFn K hc d hϖ a j).isOpen_fiber
      (kozyrevWaveletFn K n χ c d ϖ a j (𝒜.chart i y))
    have hpre_open : IsOpen (B ∩ (𝒜.chart i) ⁻¹'
        ((kozyrevWaveletFn K n χ c d ϖ a j) ⁻¹'
          {kozyrevWaveletFn K n χ c d ϖ a j (𝒜.chart i y)})) := by
      have heq_src : B ∩ (𝒜.chart i) ⁻¹'
          ((kozyrevWaveletFn K n χ c d ϖ a j) ⁻¹'
            {kozyrevWaveletFn K n χ c d ϖ a j (𝒜.chart i y)}) =
          B ∩ ((𝒜.chart i).source ∩ (𝒜.chart i) ⁻¹'
            ((kozyrevWaveletFn K n χ c d ϖ a j) ⁻¹'
              {kozyrevWaveletFn K n χ c d ϖ a j (𝒜.chart i y)})) := by
        ext w
        simp only [mem_inter_iff]
        refine ⟨fun ⟨hwB, hw⟩ ↦ ⟨hwB, ?_, hw⟩, fun ⟨hwB, _, hw⟩ ↦ ⟨hwB, hw⟩⟩
        obtain ⟨z, hz, rfl⟩ := hwB
        exact (𝒜.chart i).map_target (hsub hz)
      rw [heq_src]
      exact hB_open.inter ((𝒜.chart i).isOpen_inter_preimage hloc)
    filter_upwards [hpre_open.mem_nhds ⟨hyB, rfl⟩] with w hw
    simp only [manifoldKozyrevWaveletFn, B, hyB, hw.1, ↓reduceIte]
    exact hw.2
  · filter_upwards [hB_closed.isOpen_compl.mem_nhds hyB] with w hw
    have hw' : w ∉ B := hw
    simp only [manifoldKozyrevWaveletFn, B, hyB, hw', ↓reduceIte]

/-- Packaged `LocallyConstant X ℂ` Kozyrev wavelet pushed forward along a chart `𝒜.chart i`. -/
@[expose]
noncomputable def manifoldKozyrevWavelet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {n : ℕ} [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : 𝒜.Index) (a : Fin n → K) (hsub : coordBall K n a d ⊆ (𝒜.chart i).target)
    (j : Fin n → 𝓀[K]) : LocallyConstant X ℂ :=
  ⟨manifoldKozyrevWaveletFn K 𝒜 χ c d ϖ i a j,
    isLocallyConstant_manifoldKozyrevWaveletFn K 𝒜 hc d hϖ i a hsub j⟩

/-- `manifoldKozyrevWavelet` is nonzero at the ball center `(𝒜.chart i).symm a`. -/
theorem manifoldKozyrevWavelet_apply_center_ne_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {n : ℕ} [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : 𝒜.Index) (a : Fin n → K) (hsub : coordBall K n a d ⊆ (𝒜.chart i).target)
    (j : Fin n → 𝓀[K]) :
    manifoldKozyrevWavelet K 𝒜 hc d hϖ i a hsub j ((𝒜.chart i).symm a) ≠ 0 := by
  classical
  have ha : (𝒜.chart i).symm a ∈ (𝒜.chart i).symm '' coordBall K n a d :=
    ⟨a, self_mem_coordBall K n a d, rfl⟩
  change manifoldKozyrevWaveletFn K 𝒜 χ c d ϖ i a j ((𝒜.chart i).symm a) ≠ 0
  simp only [manifoldKozyrevWaveletFn, ha, ↓reduceIte]
  rw [(𝒜.chart i).right_inv (hsub (self_mem_coordBall K n a d))]
  exact kozyrevWaveletFn_apply_center_ne_zero K χ c d ϖ a j

/-- Unconditional vanishing of `∫ y, manifoldKozyrevWavelet ... y ∂μω.measure`. -/
theorem manifoldKozyrevWavelet_integral_eq_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (c - 1), χ x₀ ≠ 1)
    {d : ℤ} (hd : 𝒜.equalising_depth ≤ d)
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : 𝒜.Index) (a : Fin n → K) (hsub : coordBall K n a d ⊆ (𝒜.chart i).target)
    {j : Fin n → 𝓀[K]} (hj : j ≠ 0) :
    ∫ y : X, manifoldKozyrevWavelet K 𝒜 hc d hϖ i a hsub j y ∂μω.measure = 0 := by
  classical
  let _ : Fintype (Fin n → 𝓀[K]) := Fintype.ofFinite _
  let ψ := manifoldKozyrevWavelet K 𝒜 hc d hϖ i a hsub j
  let B : Set X := (𝒜.chart i).symm '' coordBall K n a d
  let Br : (Fin n → 𝓀[K]) → Set X := fun r ↦
    (𝒜.chart i).symm '' coordBall K n (subballCenter K n a d ϖ r) (d + 1)
  have hcomp_zero : ∀ y ∉ B, ψ y = 0 := fun y hy ↦ by
    change manifoldKozyrevWaveletFn K 𝒜 χ c d ϖ i a j y = 0
    simp [manifoldKozyrevWaveletFn, B, hy]
  have hsub_r : ∀ r : Fin n → 𝓀[K],
      coordBall K n (subballCenter K n a d ϖ r) (d + 1) ⊆ coordBall K n a d := fun r z hz ↦
    (coordBall_eq_iUnion_subballs K n a d hϖ).symm ▸ mem_iUnion.mpr ⟨r, hz⟩
  have hB_eq : B = ⋃ r ∈ (Finset.univ : Finset (Fin n → 𝓀[K])), Br r := by
    ext y
    simp only [B, Br, mem_image, mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    refine ⟨?_, fun ⟨r, z, hzr, heq⟩ ↦ ⟨z, hsub_r r hzr, heq⟩⟩
    rintro ⟨z, hz, rfl⟩
    rw [coordBall_eq_iUnion_subballs K n a d hϖ, mem_iUnion] at hz
    obtain ⟨r, hzr⟩ := hz
    exact ⟨r, z, hzr, rfl⟩
  have hBr_ball : ∀ r : Fin n → 𝓀[K], IsAtlasBall K 𝒜 (Br r) (d + 1) := fun r ↦
    ⟨by omega, i, subballCenter K n a d ϖ r, (hsub_r r).trans hsub, rfl⟩
  have hBr_meas : ∀ r ∈ (Finset.univ : Finset (Fin n → 𝓀[K])), MeasurableSet (Br r) :=
    fun r _ ↦ (hBr_ball r).measurableSet K
  have hBr_disj : ((Finset.univ : Finset (Fin n → 𝓀[K])) : Set (Fin n → 𝓀[K])).PairwiseDisjoint
      Br := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have h1 := congrArg (𝒜.chart i) heq
    rw [(𝒜.chart i).right_inv (hsub (hsub_r r₁ hz₁)),
      (𝒜.chart i).right_inv (hsub (hsub_r r₂ hz₂))] at h1
    subst h1
    exact (pairwiseDisjoint_subballs K n a d hϖ hne).notMem_of_mem_left hz₁ hz₂
  obtain ⟨c_form, hc_form⟩ := 𝒜.coeff_abs_const_on_ball i a d hd hsub
  have hBr_vol : ∀ r : Fin n → 𝓀[K],
      μω.measure.real (Br r) = (Nat.card 𝓀[K] : ℝ) ^ (-c_form - (n : ℤ) * (d + 1)) := fun r ↦
    measureReal_chart_coordBall_eq K 𝒜 i (subballCenter K n a d ϖ r) (d + 1) c_form
      ((hsub_r r).trans hsub) ((hBr_ball r).measurableSet K) (fun z hz ↦ hc_form z (hsub_r r hz))
  have hψ_const : ∀ r : Fin n → 𝓀[K],
      EqOn ψ (fun _ ↦ kozyrevWaveletFn K n χ c d ϖ a j (subballCenter K n a d ϖ r)) (Br r) := by
    rintro r y ⟨z, hz, rfl⟩
    have hyB : (𝒜.chart i).symm z ∈ B := ⟨z, hsub_r r hz, rfl⟩
    change manifoldKozyrevWaveletFn K 𝒜 χ c d ϖ i a j ((𝒜.chart i).symm z) = _
    simp only [manifoldKozyrevWaveletFn, B, hyB, ↓reduceIte]
    rw [(𝒜.chart i).right_inv (hsub (hsub_r r hz))]
    exact kozyrevWaveletFn_apply_of_mem_subball K hc d hϖ a j r hz
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  have hint_r : ∀ r ∈ (Finset.univ : Finset (Fin n → 𝓀[K])),
      IntegrableOn ψ (Br r) μω.measure := fun r hr ↦
    (integrableOn_const (hs := measure_ne_top μω.measure _)).congr_fun
      (hψ_const r).symm (hBr_meas r hr)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero, hB_eq,
    integral_biUnion_finset Finset.univ hBr_meas hBr_disj hint_r]
  have hterm : ∀ r : Fin n → 𝓀[K],
      ∫ y in Br r, ψ y ∂μω.measure =
        (((Nat.card 𝓀[K] : ℝ) ^ (-c_form - (n : ℤ) * (d + 1)) : ℝ) : ℂ) *
          kozyrevWaveletFn K n χ c d ϖ a j (subballCenter K n a d ϖ r) := fun r ↦ by
    rw [setIntegral_congr_fun (hBr_meas r (Finset.mem_univ r)) (hψ_const r),
      setIntegral_const, Complex.real_smul, hBr_vol r]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_kozyrevWaveletFn_subballCenter_eq_zero K hc hc_nontriv d hϖ a hj, mul_zero]

/-- Existence of a small coordinate ball around `(𝒜.chart i).symm a` contained in all overlapping
chart domains. -/
theorem exists_small_coordBall_of_mem_target {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (i : 𝒜.Index) {a : Fin n → K}
    (ha : a ∈ (𝒜.chart i).target) :
    ∃ d : ℤ, 𝒜.equalising_depth ≤ d ∧
      coordBall K n a d ⊆ (𝒜.chart i).target ∧
      ∀ i' : 𝒜.Index, (𝒜.chart i).symm a ∈ (𝒜.chart i').source →
        (𝒜.chart i).symm '' coordBall K n a d ⊆ (𝒜.chart i').source := by
  classical
  let _ := 𝒜.fintypeIndex
  let W : Set X := ⋂ i' ∈ Finset.univ.filter (fun i' ↦ (𝒜.chart i).symm a ∈ (𝒜.chart i').source),
    (𝒜.chart i').source
  have hW_open : IsOpen W := isOpen_biInter_finset fun i' _ ↦ (𝒜.chart i').open_source
  have hW_mem : (𝒜.chart i).symm a ∈ W := by
    simp only [W, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ h ↦ h
  let U : Set (Fin n → K) := (𝒜.chart i).target ∩ (𝒜.chart i).symm ⁻¹' W
  have hU_open : IsOpen U :=
    (𝒜.chart i).continuousOn_invFun.isOpen_inter_preimage (𝒜.chart i).open_target hW_open
  have hU_nhds : (fun z : Fin n → K ↦ a + z) ⁻¹' U ∈ 𝓝 (0 : Fin n → K) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hU_open.mem_nhds ⟨ha, hW_mem⟩)
  have hU_pi := hU_nhds
  rw [nhds_pi, Filter.mem_pi] at hU_pi
  obtain ⟨I, _, t, ht, htU⟩ := hU_pi
  have hm_ex : ∀ i : Fin n, ∃ mᵢ : ℤ, UnitaryDoubling.valBall K mᵢ ⊆ t i := fun i ↦
    LocalField.exists_valBall_subset_of_mem_nhds_zero (ht i)
  choose m hm using hm_ex
  let d₀ : ℤ := (Finset.univ.sup fun i : Fin n ↦ (m i).toNat : ℕ)
  have hd₀_sub : ∀ z ∈ coordBall K n a (max 𝒜.equalising_depth d₀), z ∈ U := by
    intro z hz
    have hpi : z - a ∈ I.pi t := by
      intro i _
      have hle : m i ≤ max 𝒜.equalising_depth d₀ :=
        (Int.self_le_toNat (m i)).trans
          ((Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ i))).trans (le_max_right _ _))
      exact hm i (LocalField.valBall_antitone hle (coordBall_antitone K n a le_rfl hz i))
    have hU_mem := htU hpi
    rwa [mem_preimage, add_sub_cancel] at hU_mem
  refine ⟨max 𝒜.equalising_depth d₀, le_max_left _ _,
    fun z hz ↦ (hd₀_sub z hz).1, fun i' hi' _ ⟨z, hz, heq⟩ ↦ ?_⟩
  exact heq ▸ Set.mem_iInter₂.mp (hd₀_sub z hz).2 i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hi'⟩)

/-- Genuine unsmuggled Kozyrev wavelet witness (`Section 3`, lines 403–418). -/
structure IsKozyrevWavelet {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (ψ : LocallyConstant X ℂ) (x : X) (B : Set X) : Type _ where
  /-- Additive character of `K` used to construct the wavelet. -/
  χ : AddChar K ℂ
  /-- Conductor valuation depth `c` of `χ`. -/
  cond : ℤ
  hc : ∀ y ∈ UnitaryDoubling.valBall K cond, χ y = 1
  hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (cond - 1), χ x₀ ≠ 1
  /-- Uniformizer `ϖ` of `K` with normalized valuation `1`. -/
  ϖ : Kˣ
  hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1
  /-- Index of the chart in `𝒜` containing the wavelet ball. -/
  chartIdx : 𝒜.Index
  /-- Center coordinates of the wavelet ball in chart `chartIdx`. -/
  center : Fin n → K
  /-- Valuation depth of the wavelet ball. -/
  depth : ℤ
  depth_ge : 𝒜.equalising_depth ≤ depth
  ball_subset_target : coordBall K n center depth ⊆ (𝒜.chart chartIdx).target
  /-- Nonzero residue-field frequency vector `j : Fin n → 𝓀[K]`. -/
  freq : Fin n → 𝓀[K]
  freq_ne_zero : freq ≠ 0
  x_eq : x = (𝒜.chart chartIdx).symm center
  ball_eq : B = (𝒜.chart chartIdx).symm '' coordBall K n center depth
  eq_wavelet : ψ = manifoldKozyrevWavelet K 𝒜 hc depth hϖ chartIdx center ball_subset_target freq

/-- The additive character `hψ.χ` of a Kozyrev wavelet is continuous (locally constant). -/
theorem IsKozyrevWavelet.continuous {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : Continuous hψ.χ := by
  rw [continuous_iff_continuousAt]
  intro z
  refine (continuousAt_const (y := hψ.χ z)).congr ?_
  have hnhd : (fun w : K ↦ w - z) ⁻¹' UnitaryDoubling.valBall K hψ.cond ∈ 𝓝 z :=
    ((UnitaryDoubling.isOpen_valBall hψ.cond).preimage
      (continuous_id.sub continuous_const)).mem_nhds
      (by change z - z ∈ UnitaryDoubling.valBall K hψ.cond
          rw [sub_self]; exact UnitaryDoubling.zero_mem_valBall hψ.cond)
  filter_upwards [hnhd] with w hw
  rw [show w = z + (w - z) by ring, AddChar.map_add_eq_mul, hψ.hc _ hw, mul_one]

/-- The additive character `hψ.χ` of a Kozyrev wavelet is a smooth unitary additive character. -/
theorem IsKozyrevWavelet.isSmoothAddChar {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : UnitaryDoubling.IsSmoothAddChar hψ.χ := by
  refine ⟨IsKozyrevWavelet.continuous K hψ, fun z ↦ ?_, ?_⟩
  · by_cases hz : z = 0
    · subst hz; rw [AddChar.map_zero_eq_one, norm_one]
    · set q : ℕ := Nat.card 𝓀[K]
      have hq_pos : 0 < q := Nat.card_pos
      have hq_res : (q : 𝓀[K]) = 0 := by dsimp only [q]; rw [← nsmul_one, card_nsmul_eq_zero']
      have hq_max : (q : 𝒪[K]) ∈ 𝓂[K] := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
        exact hq_res
      have hq1 : (q : K) ∈ UnitaryDoubling.valBall K 1 := by
        rw [← Nat.cast_one (R := ℤ),
          UnitaryDoubling.valBall_natCast_eq_image_maximalIdeal_pow 1, pow_one]
        exact ⟨(q : 𝒪[K]), hq_max, rfl⟩
      have hq_pow : ∀ k : ℕ, (q : K) ^ k ∈ UnitaryDoubling.valBall K (k : ℤ) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, Nat.cast_zero, UnitaryDoubling.valBall_zero]
          exact (𝒪[K]).one_mem
        | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          exact UnitaryDoubling.mul_mem_valBall ih hq1
      set m : ℤ := (TauCeti.normalizedValuation K (Units.mk0 z hz)).toAdd
      set k : ℕ := (hψ.cond - m).toNat
      have hk_le : hψ.cond - (k : ℤ) ≤ m := sub_le_comm.mp (Int.self_le_toNat (hψ.cond - m))
      have hz_mem : z ∈ UnitaryDoubling.valBall K (hψ.cond - (k : ℤ)) :=
        LocalField.valBall_antitone hk_le
          ((UnitaryDoubling.mem_valBall_iff_le_toAdd hz).mpr le_rfl)
      have hprod_mem : (q ^ k : ℕ) • z ∈ UnitaryDoubling.valBall K hψ.cond := by
        rw [nsmul_eq_mul, Nat.cast_pow, show hψ.cond = (k : ℤ) + (hψ.cond - (k : ℤ)) by ring]
        exact UnitaryDoubling.mul_mem_valBall (hq_pow k) hz_mem
      have hpow1 : ‖hψ.χ z‖ ^ (q ^ k) = 1 := by
        rw [← norm_pow, ← AddChar.map_nsmul_eq_pow, hψ.hc _ hprod_mem, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k hq_pos.ne')).mp hpow1
  · obtain ⟨x₀, _, hx₀⟩ := hψ.hc_nontriv
    exact ⟨x₀, hx₀⟩

/-- The additive conductor `UnitaryDoubling.addCharCond hψ.χ` equals `hψ.cond`. -/
theorem IsKozyrevWavelet.addCharCond_eq {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : UnitaryDoubling.addCharCond hψ.χ = hψ.cond :=
  UnitaryDoubling.addCharCond_eq_of_spec (IsKozyrevWavelet.isSmoothAddChar K hψ) hψ.hc
    hψ.hc_nontriv

/-- A Kozyrev wavelet forces positive manifold dimension `1 ≤ n`. -/
theorem IsKozyrevWavelet.one_le_dim {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : 1 ≤ n := by
  by_contra! hn0
  have hn : n = 0 := by omega
  subst hn
  exact hψ.freq_ne_zero (Subsingleton.elim hψ.freq 0)

/-- The center `x` belongs to the supporting ball `B`. -/
theorem IsKozyrevWavelet.mem_ball {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : x ∈ B := by
  have hx0 : (𝒜.chart hψ.chartIdx).symm hψ.center ∈
      (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth :=
    ⟨hψ.center, self_mem_coordBall K n hψ.center hψ.depth, rfl⟩
  exact Eq.mp (congrArg (· ∈ B) hψ.x_eq.symm)
    (Eq.mp (congrArg ((𝒜.chart hψ.chartIdx).symm hψ.center ∈ ·) hψ.ball_eq.symm) hx0)

/-- The support ball `B` of a Kozyrev wavelet is an atlas ball of depth `hψ.depth`. -/
theorem IsKozyrevWavelet.isAtlasBall {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : IsAtlasBall K 𝒜 B hψ.depth :=
  ⟨hψ.depth_ge, hψ.chartIdx, hψ.center, hψ.ball_subset_target, hψ.ball_eq⟩

/-- The support of a Kozyrev wavelet is contained in `B`. -/
theorem IsKozyrevWavelet.support_subset {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : Function.support ψ ⊆ B := by
  intro y hy
  by_contra hnot
  apply hy
  have h1 : ψ y = manifoldKozyrevWaveletFn K 𝒜 hψ.χ hψ.cond hψ.depth hψ.ϖ hψ.chartIdx
      hψ.center hψ.freq y :=
    congrArg (fun f : LocallyConstant X ℂ ↦ f y) hψ.eq_wavelet
  have hnot' : y ∉ (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth :=
    Eq.mp (congrArg (y ∉ ·) hψ.ball_eq) hnot
  exact h1.trans (by simp [manifoldKozyrevWaveletFn, hnot'])

/-- Every Kozyrev wavelet is nonzero at `x`. -/
theorem IsKozyrevWavelet.apply_center_ne_zero {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : ψ x ≠ 0 := by
  have h1 : ψ x = manifoldKozyrevWavelet K 𝒜 hψ.hc hψ.depth hψ.hϖ hψ.chartIdx hψ.center
      hψ.ball_subset_target hψ.freq x :=
    congrArg (fun f : LocallyConstant X ℂ ↦ f x) hψ.eq_wavelet
  have h2 : manifoldKozyrevWavelet K 𝒜 hψ.hc hψ.depth hψ.hϖ hψ.chartIdx hψ.center
      hψ.ball_subset_target hψ.freq x =
      manifoldKozyrevWavelet K 𝒜 hψ.hc hψ.depth hψ.hϖ hψ.chartIdx hψ.center
        hψ.ball_subset_target hψ.freq ((𝒜.chart hψ.chartIdx).symm hψ.center) :=
    congrArg (manifoldKozyrevWavelet K 𝒜 hψ.hc hψ.depth hψ.hϖ hψ.chartIdx hψ.center
      hψ.ball_subset_target hψ.freq) hψ.x_eq
  rw [h1, h2]
  exact manifoldKozyrevWavelet_apply_center_ne_zero K 𝒜 hψ.hc hψ.depth hψ.hϖ
    hψ.chartIdx hψ.center hψ.ball_subset_target hψ.freq

/-- Oscillatory integral vanishing (`\label{Spectrum}`, line 443): `∫_X ψ dμ_ω = 0`. -/
theorem IsKozyrevWavelet.integral_eq_zero {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : ∫ y : X, ψ y ∂μω.measure = 0 := by
  rw [hψ.eq_wavelet]
  exact manifoldKozyrevWavelet_integral_eq_zero K 𝒜 hψ.hc hψ.hc_nontriv hψ.depth_ge
    hψ.hϖ hψ.chartIdx hψ.center hψ.ball_subset_target hψ.freq_ne_zero

/-- Derives `HasNestedAnnulusDecomposition K 𝒜 x B` from `hψ` and `hU`. -/
@[expose]
noncomputable def IsKozyrevWavelet.nestedAnnulusDecomposition {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    HasNestedAnnulusDecomposition K 𝒜 x B :=
  largestBallNestedAnnulusDecomposition K 𝒜 hψ.one_le_dim hU hψ.isAtlasBall hψ.mem_ball

/-- Helper: in any chart `i₀` whose domain contains `B`, `ψ` is constant on the depth
`hψ.depth + 1` subball around any `z ∈ B` and `pointJoin z y = B` for `y ∈ B \ subB`. -/
private theorem eq_on_subBall_and_pointJoin_in_chart {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) (i₀ : 𝒜.Index)
    (hB_src₀ : B ⊆ (𝒜.chart i₀).source)
    (hcover₀ : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart i₀).source)
    {z : X} (hzB : z ∈ B) :
    let subB : Set X :=
      (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1)
    coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1) ⊆ (𝒜.chart i₀).target ∧
      subB ⊆ B ∧
      (∀ y ∈ subB, ψ y = ψ z) ∧
      (∀ y ∈ B \ subB, CommonBallExists K 𝒜 z y ∧ pointJoin K 𝒜 z y = B) := by
  classical
  have hB_src : B ⊆ (𝒜.chart hψ.chartIdx).source := by
    intro y hy
    have hy' : y ∈ (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth :=
      Eq.mp (congrArg (y ∈ ·) hψ.ball_eq) hy
    obtain ⟨w, hw, rfl⟩ := hy'
    exact (𝒜.chart hψ.chartIdx).map_target (hψ.ball_subset_target hw)
  have hd_ge : 𝒜.equalising_depth ≤ hψ.depth := hψ.depth_ge
  obtain ⟨hsubB₀, hB_eq₀⟩ := isAtlasBall_eq_chart_of_subset_source K hψ.isAtlasBall hB_src₀ hzB
  obtain ⟨_hsubB, _hB_eq⟩ := isAtlasBall_eq_chart_of_subset_source K hψ.isAtlasBall hB_src hzB
  have hsub_ant₀ : coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1) ⊆
      coordBall K n (𝒜.chart i₀ z) hψ.depth := coordBall_antitone K n _ (by omega)
  have hsub1₀ : coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1) ⊆ (𝒜.chart i₀).target :=
    hsub_ant₀.trans hsubB₀
  let subB : Set X := (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1)
  have hsubB_sub : subB ⊆ B := by rw [hB_eq₀]; exact image_mono hsub_ant₀
  have hsubB_ball : IsAtlasBall K 𝒜 subB (hψ.depth + 1) :=
    ⟨by omega, i₀, 𝒜.chart i₀ z, hsub1₀, rfl⟩
  have hz_subB : z ∈ subB :=
    ⟨𝒜.chart i₀ z, self_mem_coordBall K n _ _, (𝒜.chart i₀).left_inv (hB_src₀ hzB)⟩
  obtain ⟨_hsub1, hsubB_eq⟩ :=
    isAtlasBall_eq_chart_of_subset_source K hsubB_ball (hsubB_sub.trans hB_src) hz_subB
  have hsub_ant : coordBall K n (𝒜.chart hψ.chartIdx z) (hψ.depth + 1) ⊆
      coordBall K n (𝒜.chart hψ.chartIdx z) hψ.depth := coordBall_antitone K n _ (by omega)
  have hcoord_eq : coordBall K n (𝒜.chart hψ.chartIdx z) hψ.depth =
      coordBall K n hψ.center hψ.depth := by
    obtain ⟨wz, hwz, hwz_eq⟩ := hψ.ball_eq ▸ hzB
    have h1 := congrArg (𝒜.chart hψ.chartIdx) hwz_eq
    rw [(𝒜.chart hψ.chartIdx).right_inv (hψ.ball_subset_target hwz)] at h1
    exact (LocalField.coordBall_eq_of_mem K (h1 ▸ hwz)).symm
  have heq_sub : ∀ y ∈ subB, ψ y = ψ z := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hsubB_eq ▸ hy
    have hyB : (𝒜.chart hψ.chartIdx).symm w ∈ B := hsubB_sub (hsubB_eq ▸ ⟨w, hw, rfl⟩)
    have hw_c : w ∈ coordBall K n hψ.center hψ.depth := hcoord_eq ▸ hsub_ant hw
    have hz_c : 𝒜.chart hψ.chartIdx z ∈ coordBall K n hψ.center hψ.depth :=
      hcoord_eq ▸ self_mem_coordBall K n _ hψ.depth
    have hz_c' := hz_c
    rw [coordBall_eq_iUnion_subballs K n hψ.center hψ.depth hψ.hϖ] at hz_c'
    obtain ⟨r, hr⟩ := mem_iUnion.mp hz_c'
    have hsub_eq :
        coordBall K n (subballCenter K n hψ.center hψ.depth hψ.ϖ r) (hψ.depth + 1) =
          coordBall K n (𝒜.chart hψ.chartIdx z) (hψ.depth + 1) :=
      LocalField.coordBall_eq_of_mem K hr
    have h_lhs : ψ ((𝒜.chart hψ.chartIdx).symm w) =
        manifoldKozyrevWaveletFn K 𝒜 hψ.χ hψ.cond hψ.depth hψ.ϖ hψ.chartIdx
          hψ.center hψ.freq ((𝒜.chart hψ.chartIdx).symm w) :=
      congrArg (fun f : LocallyConstant X ℂ ↦ f ((𝒜.chart hψ.chartIdx).symm w)) hψ.eq_wavelet
    have h_rhs : ψ z =
        manifoldKozyrevWaveletFn K 𝒜 hψ.χ hψ.cond hψ.depth hψ.ϖ hψ.chartIdx
          hψ.center hψ.freq z :=
      congrArg (fun f : LocallyConstant X ℂ ↦ f z) hψ.eq_wavelet
    refine h_lhs.trans (Eq.trans ?_ h_rhs.symm)
    have hyB' : (𝒜.chart hψ.chartIdx).symm w ∈
        (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth := hψ.ball_eq ▸ hyB
    have hxB' : z ∈ (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth :=
      hψ.ball_eq ▸ hzB
    simp only [manifoldKozyrevWaveletFn, hyB', hxB', ↓reduceIte]
    rw [(𝒜.chart hψ.chartIdx).right_inv (hψ.ball_subset_target hw_c),
      kozyrevWaveletFn_apply_of_mem_subball K hψ.hc hψ.depth hψ.hϖ hψ.center hψ.freq r
        (hsub_eq.symm ▸ hw),
      kozyrevWaveletFn_apply_of_mem_subball K hψ.hc hψ.depth hψ.hϖ hψ.center hψ.freq r hr]
  refine ⟨hsub1₀, hsubB_sub, heq_sub, fun y hy ↦ ?_⟩
  obtain ⟨vz, hvz, rfl⟩ := hB_eq₀ ▸ hy.1
  have hvz_not : vz ∉ coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1) :=
    fun hvz1 ↦ hy.2 ⟨vz, hvz1, rfl⟩
  have hy_sph : 𝒜.chart i₀ ((𝒜.chart i₀).symm vz) ∈
      coordSphere K n (𝒜.chart i₀ z) hψ.depth := by
    rw [(𝒜.chart i₀).right_inv (hsubB₀ hvz), mem_coordSphere_iff]
    exact ⟨hvz, hvz_not⟩
  obtain ⟨hcomm, hjoin⟩ := pointJoin_eq_chart_coordBall_of_mem_coordSphere K hψ.depth_ge
    (hB_src₀ hzB) ((𝒜.chart i₀).map_target (hsubB₀ hvz)) hsubB₀ hy_sph
    fun B' m' hB' hzB' _ ↦ hcover₀ B' m' hB' ⟨z, hzB', hzB⟩
  exact ⟨hcomm, hjoin.trans hB_eq₀.symm⟩

/-- Local constancy of `ψ` on maximal subballs around any `z ∈ B`, together with point-join
evaluation for `y ∈ B \ subB` when overlapping atlas balls lie in `(𝒜.chart hψ.chartIdx).source`.
-/
theorem IsKozyrevWavelet.eq_on_subBall_and_pointJoin {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B)
    (hcover : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart hψ.chartIdx).source)
    {z : X} (hzB : z ∈ B) :
    let subB : Set X :=
      (𝒜.chart hψ.chartIdx).symm '' coordBall K n (𝒜.chart hψ.chartIdx z) (hψ.depth + 1)
    coordBall K n (𝒜.chart hψ.chartIdx z) (hψ.depth + 1) ⊆ (𝒜.chart hψ.chartIdx).target ∧
      subB ⊆ B ∧
      (∀ y ∈ subB, ψ y = ψ z) ∧
      (∀ y ∈ B \ subB, CommonBallExists K 𝒜 z y ∧ pointJoin K 𝒜 z y = B) := by
  have hB_src : B ⊆ (𝒜.chart hψ.chartIdx).source := by
    intro y hy
    rw [hψ.ball_eq] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (𝒜.chart hψ.chartIdx).map_target (hψ.ball_subset_target hw)
  exact eq_on_subBall_and_pointJoin_in_chart K hψ hψ.chartIdx hB_src hcover hzB

private theorem integral_ball_eq_zero_of_isKozyrevWavelet {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) : ∫ y in B, ψ y ∂μω.measure = 0 := by
  rw [← hψ.integral_eq_zero K]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyB ↦ ?_
  by_contra hne
  exact hyB (hψ.support_subset K hne)

/-- Shared integral evaluation across the exterior, spherical-shell annulus, and inner subball. -/
private theorem vladimirovZunigaOp_eval_of_annulus {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B)
    {z : X} {subB : Set X} (hsubB : subB ⊆ B) (hsubB_meas : MeasurableSet subB)
    (heq_sub : ∀ y ∈ subB, ψ y = ψ z)
    (hg_complU : EqOn (fun y ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y))
      (fun _ ↦ ψ z) (Set.univ \ largestBall K 𝒜 x))
    (hg_shell : ∀ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      EqOn (fun y ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y))
        (fun _ ↦ ((((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-s) :
          ℝ) : ℂ) * ψ z) (hdecomp.shell k))
    (hg_B_sdiff : EqOn (fun y ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y))
      (fun y ↦ (((μω.measure.real B) ^ (-s) : ℝ) : ℂ) * (ψ z - ψ y)) (B \ subB))
    (hg_sub : EqOn (fun y ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y))
      (fun _ ↦ 0) subB) :
    vladimirovZunigaOp K 𝒜 s ψ z =
      ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
        (∫ y in largestBall K 𝒜 x \ B,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
        (μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ z := by
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  have hU_meas : MeasurableSet (largestBall K 𝒜 x) :=
    hdecomp.isAtlasBall_largestBall.measurableSet K
  have hB_meas : MeasurableSet B := hψ.isAtlasBall.measurableSet K
  have hUB : B ⊆ largestBall K 𝒜 x := hdecomp.ball_subset_largestBall
  let g : X → ℂ := fun y ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y)
  have hint_complU : IntegrableOn g (Set.univ \ largestBall K 𝒜 x) μω.measure :=
    (integrableOn_const (hs := measure_ne_top μω.measure _)).congr_fun hg_complU.symm
      (MeasurableSet.univ.diff hU_meas)
  have hint_shell : ∀ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      IntegrableOn g (hdecomp.shell k) μω.measure := fun k hk ↦
    (integrableOn_const (hs := measure_ne_top μω.measure _)).congr_fun (hg_shell k hk).symm
      (hdecomp.measurableSet_shell k hk)
  have hint_ann : IntegrableOn g (largestBall K 𝒜 x \ B) μω.measure := by
    rw [hdecomp.annulus_eq_biUnion]
    exact integrableOn_finset_iUnion.mpr hint_shell
  have hint_B_sdiff : IntegrableOn g (B \ subB) μω.measure := by
    have hconst_int : Integrable (fun y : X ↦ (((μω.measure.real B) ^ (-s) : ℝ) : ℂ) * (ψ z - ψ y))
        μω.measure :=
      ((integrable_const _).sub
        (ψ.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).const_mul _
    exact hconst_int.integrableOn.congr_fun hg_B_sdiff.symm (hB_meas.diff hsubB_meas)
  have hint_sub : IntegrableOn g subB μω.measure :=
    (integrableOn_const (hs := measure_ne_top μω.measure _)).congr_fun hg_sub.symm hsubB_meas
  have hint_B : IntegrableOn g B μω.measure := by
    have hsplit : B = (B \ subB) ∪ subB := (sdiff_union_of_subset hsubB).symm
    rw [hsplit]; exact hint_B_sdiff.union hint_sub
  have hint_U : IntegrableOn g (largestBall K 𝒜 x) μω.measure := by
    have hsplit : largestBall K 𝒜 x = (largestBall K 𝒜 x \ B) ∪ B :=
      (sdiff_union_of_subset hUB).symm
    rw [hsplit]; exact hint_ann.union hint_B
  have htotal : vladimirovZunigaOp K 𝒜 s ψ z =
      (∫ y in Set.univ \ largestBall K 𝒜 x, g y ∂μω.measure) +
      (∫ y in largestBall K 𝒜 x \ B, g y ∂μω.measure) +
      (∫ y in B, g y ∂μω.measure) := by
    have huniv_eq : ∫ y : X, g y ∂μω.measure =
        (∫ y in Set.univ \ largestBall K 𝒜 x, g y ∂μω.measure) +
        ∫ y in largestBall K 𝒜 x, g y ∂μω.measure := by
      rw [← setIntegral_union disjoint_sdiff_self_left hU_meas hint_complU hint_U,
        sdiff_union_of_subset (subset_univ _), setIntegral_univ]
    have hU_eq : ∫ y in largestBall K 𝒜 x, g y ∂μω.measure =
        (∫ y in largestBall K 𝒜 x \ B, g y ∂μω.measure) +
        ∫ y in B, g y ∂μω.measure := by
      rw [← setIntegral_union disjoint_sdiff_self_left hB_meas hint_ann hint_B,
        sdiff_union_of_subset hUB]
    change ∫ y : X, g y ∂μω.measure = _
    rw [huniv_eq, hU_eq, add_assoc]
  have hpart1 : (∫ y in Set.univ \ largestBall K 𝒜 x, g y ∂μω.measure) =
      ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) : ℝ) : ℂ) * ψ z := by
    rw [setIntegral_congr_fun (MeasurableSet.univ.diff hU_meas) hg_complU,
      setIntegral_const, Complex.real_smul]
  have hpart2 : (∫ y in largestBall K 𝒜 x \ B, g y ∂μω.measure) =
      ((∫ y in largestBall K 𝒜 x \ B,
        (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure : ℝ) : ℂ) * ψ z := by
    have hcongr_g : EqOn g
        (fun y : X ↦ (((μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) : ℝ) : ℂ) * ψ z)
        (largestBall K 𝒜 x \ B) := by
      intro y hy
      simp only [hdecomp.annulus_eq_biUnion, mem_iUnion, exists_prop] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      exact (hg_shell k hk hyk).trans (by
        dsimp only
        rw [hdecomp.measureReal_pointJoin_of_mem_shell k hk y hyk])
    rw [setIntegral_congr_fun (hU_meas.diff hB_meas) hcongr_g, integral_mul_const,
      integral_complex_ofReal]
  have hpart3 : (∫ y in B, g y ∂μω.measure) =
      (((μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ z := by
    have hB_split : B = (B \ subB) ∪ subB := (sdiff_union_of_subset hsubB).symm
    rw [hB_split, setIntegral_union disjoint_sdiff_self_left hsubB_meas
      hint_B_sdiff hint_sub,
      setIntegral_congr_fun (hB_meas.diff hsubB_meas) hg_B_sdiff,
      setIntegral_congr_fun hsubB_meas hg_sub,
      setIntegral_const, smul_zero, add_zero, integral_const_mul]
    have hint_diff : (∫ y in B \ subB, (ψ z - ψ y) ∂μω.measure) =
        ((μω.measure.real B : ℝ) : ℂ) * ψ z := by
      have hsub_int : IntegrableOn (fun _ : X ↦ ψ z) (B \ subB) μω.measure :=
        integrableOn_const (hs := measure_ne_top μω.measure _)
      have hψ_int_diff : IntegrableOn (fun y : X ↦ ψ y) (B \ subB) μω.measure :=
        (ψ.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      rw [integral_sub hsub_int hψ_int_diff, setIntegral_const, Complex.real_smul]
      have hψ_B_zero : ∫ y in B, ψ y ∂μω.measure = 0 :=
        integral_ball_eq_zero_of_isKozyrevWavelet K hψ
      have hψ_B_split : (∫ y in B \ subB, ψ y ∂μω.measure) +
          (∫ y in subB, ψ y ∂μω.measure) = 0 := by
        rw [← setIntegral_union disjoint_sdiff_self_left hsubB_meas
          hψ_int_diff (ψ.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn, ← hB_split, hψ_B_zero]
      have hψ_sub_val : ∫ y in subB, ψ y ∂μω.measure =
          ((μω.measure.real subB : ℝ) : ℂ) * ψ z := by
        rw [setIntegral_congr_fun hsubB_meas heq_sub, setIntegral_const, Complex.real_smul]
      have hψ_diff_val : ∫ y in B \ subB, ψ y ∂μω.measure =
          -((μω.measure.real subB : ℝ) : ℂ) * ψ z := by
        linear_combination hψ_B_split - hψ_sub_val
      rw [hψ_diff_val, Measure.real, Measure.real, Measure.real,
        measure_sdiff hsubB hsubB_meas.nullMeasurableSet (measure_ne_top μω.measure _),
        ENNReal.toReal_sub_of_le (measure_mono hsubB) (measure_ne_top μω.measure _)]
      push_cast; ring
    rw [hint_diff, ← mul_assoc]
    congr 1
    norm_cast
    rw [← hB_split]
    have hB_pos : 0 < μω.measure.real B := by
      rw [hdecomp.measureReal_ball_eq]
      exact zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
    rw [sub_eq_add_neg, Real.rpow_add hB_pos, Real.rpow_one, mul_comm]
  rw [htotal, hpart1, hpart2, hpart3]
  push_cast; ring

/-- Core integral identity for Proposition 3.2 at any point `z ∈ B` inside a chart `i₀`
containing `largestBall K 𝒜 x` and every atlas ball meeting `B`. -/
private theorem vladimirovZunigaOp_apply_mem_ball_of_chart {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) (i₀ : 𝒜.Index)
    (hU_src : largestBall K 𝒜 x ⊆ (𝒜.chart i₀).source)
    (hcover₀ : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart i₀).source)
    {z : X} (hzB : z ∈ B) :
    vladimirovZunigaOp K 𝒜 s ψ z =
      ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
        (∫ y in largestBall K 𝒜 x \ B,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
        (μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ z := by
  classical
  let hdecomp := hψ.nestedAnnulusDecomposition K hU
  have hUB : B ⊆ largestBall K 𝒜 x := hdecomp.ball_subset_largestBall
  have hB_src₀ : B ⊆ (𝒜.chart i₀).source := hUB.trans hU_src
  have hx_src₀ : x ∈ (𝒜.chart i₀).source := hB_src₀ hψ.mem_ball
  have hz_src₀ : z ∈ (𝒜.chart i₀).source := hB_src₀ hzB
  obtain ⟨hsubU₀, hU_eq₀⟩ := isAtlasBall_eq_chart_of_subset_source K hU hU_src (hUB hψ.mem_ball)
  obtain ⟨hrd, hsubB₀, hB_eq₀⟩ :=
    isAtlasBall_eq_chart_of_mem_largestBall K hψ.one_le_dim hsubU₀ hU_eq₀ hψ.isAtlasBall hψ.mem_ball
  have hz_in_d : 𝒜.chart i₀ z ∈ coordBall K n (𝒜.chart i₀ x) hψ.depth := by
    obtain ⟨w, hw, hw_eq⟩ := hB_eq₀ ▸ hzB
    have h1 := congrArg (𝒜.chart i₀) hw_eq
    rw [(𝒜.chart i₀).right_inv (hsubB₀ hw)] at h1
    exact h1 ▸ hw
  have hcoord_k : ∀ k : ℤ, k ≤ hψ.depth →
      coordBall K n (𝒜.chart i₀ z) k = coordBall K n (𝒜.chart i₀ x) k := fun k hk ↦
    (LocalField.coordBall_eq_of_mem K (coordBall_antitone K n _ hk hz_in_d)).symm
  obtain ⟨hsub1₀, hsubB, heq_sub, hjoin_sdiff⟩ :=
    eq_on_subBall_and_pointJoin_in_chart K hψ i₀ hB_src₀ hcover₀ hzB
  have hd_ge : 𝒜.equalising_depth ≤ hψ.depth := hψ.depth_ge
  have hr_ge : 𝒜.equalising_depth ≤ r_outer := hU.1
  let subB : Set X := (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ z) (hψ.depth + 1)
  have hsubB_ball : IsAtlasBall K 𝒜 subB (hψ.depth + 1) :=
    ⟨by omega, i₀, 𝒜.chart i₀ z, hsub1₀, rfl⟩
  have hsubB_meas : MeasurableSet subB := hsubB_ball.measurableSet K
  have hcompl_not : ∀ y ∉ largestBall K 𝒜 x, ¬ CommonBallExists K 𝒜 z y := by
    rintro y hy ⟨m', B', hB', hzB', hyB'⟩
    have hB'_src : B' ⊆ (𝒜.chart i₀).source := hcover₀ B' m' hB' ⟨z, hzB', hzB⟩
    obtain ⟨hsub', hB'_eq⟩ := isAtlasBall_eq_chart_of_subset_source K hB' hB'_src hzB'
    have hy_in : 𝒜.chart i₀ y ∈ coordBall K n (𝒜.chart i₀ z) m' := by
      obtain ⟨w, hw, hw_eq⟩ := hB'_eq ▸ hyB'
      have h1 := congrArg (𝒜.chart i₀) hw_eq
      rw [(𝒜.chart i₀).right_inv (hsub' hw)] at h1
      exact h1 ▸ hw
    rcases le_total m' hψ.depth with hm' | hm'
    · have hx_in : 𝒜.chart i₀ x ∈ coordBall K n (𝒜.chart i₀ z) m' := by
        rw [hcoord_k m' hm']
        exact self_mem_coordBall K n _ m'
      have hxB' : x ∈ B' := hB'_eq ▸ ⟨𝒜.chart i₀ x, hx_in, (𝒜.chart i₀).left_inv hx_src₀⟩
      exact hy (isAtlasBall_subset_largestBall K hB' hxB' hyB')
    · have hy_in_d : 𝒜.chart i₀ y ∈ coordBall K n (𝒜.chart i₀ z) hψ.depth :=
        coordBall_antitone K n (𝒜.chart i₀ z) hm' hy_in
      rw [hcoord_k hψ.depth le_rfl] at hy_in_d
      have hyB : y ∈ B := hB_eq₀ ▸ ⟨𝒜.chart i₀ y, hy_in_d, (𝒜.chart i₀).left_inv (hB'_src hyB')⟩
      exact hy (hUB hyB)
  let g : X → ℂ := fun y ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y)
  have hg_complU : EqOn g (fun _ ↦ ψ z) (Set.univ \ largestBall K 𝒜 x) := by
    intro y hy
    have hψy : ψ y = 0 := by
      by_contra hne
      exact hy.2 (hUB (hψ.support_subset K hne))
    simp [g, vladimirovZunigaKernel_of_not_commonBall K 𝒜 s (hcompl_not y hy.2), hψy]
  have hshell_join : ∀ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      ∀ y ∈ hdecomp.shell k,
        CommonBallExists K 𝒜 z y ∧ pointJoin K 𝒜 z y = pointJoin K 𝒜 x y := by
    intro k hk y hy
    rw [Finset.mem_Ico] at hk
    have hy_ann : y ∈ largestBall K 𝒜 x \ B :=
      hdecomp.annulus_eq_biUnion ▸ mem_biUnion (Finset.mem_Ico.mpr hk) hy
    have hyU : y ∈ largestBall K 𝒜 x := hy_ann.1
    have hyB : y ∉ B := hy_ann.2
    have hy_src₀ : y ∈ (𝒜.chart i₀).source := hU_src hyU
    obtain ⟨wy, hwy, hwy_eq⟩ := hU_eq₀ ▸ hyU
    have hy_in_r : 𝒜.chart i₀ y ∈ coordBall K n (𝒜.chart i₀ x) r_outer := by
      have h1 := congrArg (𝒜.chart i₀) hwy_eq
      rw [(𝒜.chart i₀).right_inv (hsubU₀ hwy)] at h1
      exact h1 ▸ hwy
    have hy_not_d : 𝒜.chart i₀ y ∉ coordBall K n (𝒜.chart i₀ x) hψ.depth := by
      intro hy_d
      exact hyB (hB_eq₀ ▸ ⟨𝒜.chart i₀ y, hy_d, (𝒜.chart i₀).left_inv hy_src₀⟩)
    obtain ⟨k', hk', hk'_sph⟩ :=
      exists_mem_coordSphere_of_mem_sdiff K (𝒜.chart i₀ x) hrd hy_in_r hy_not_d
    rw [Finset.mem_Ico] at hk'
    have hsub_k' : coordBall K n (𝒜.chart i₀ x) k' ⊆ (𝒜.chart i₀).target :=
      (coordBall_antitone K n _ hk'.1).trans hsubU₀
    have hx_join := pointJoin_eq_chart_coordBall_of_mem_coordSphere K
      (by omega : 𝒜.equalising_depth ≤ k') hx_src₀ hy_src₀ hsub_k' hk'_sph
      fun B' m' hB' hxB' _ ↦ (isAtlasBall_subset_largestBall K hB' hxB').trans hU_src
    have hk_eq : k' = k := by
      have h1 := hdecomp.isAtlasBall_pointJoin_of_mem_shell k (Finset.mem_Ico.mpr hk) y hy
      have h2 : IsAtlasBall K 𝒜 (pointJoin K 𝒜 x y) k' := by
        rw [hx_join.2]
        exact ⟨by omega, i₀, 𝒜.chart i₀ x, hsub_k', rfl⟩
      exact h2.depth_eq K hψ.one_le_dim h1
    subst hk_eq
    have hz_sph : 𝒜.chart i₀ y ∈ coordSphere K n (𝒜.chart i₀ z) k' := by
      rw [mem_coordSphere_iff] at hk'_sph ⊢
      rw [hcoord_k k' (by omega)]
      by_cases hk1 : k' + 1 ≤ hψ.depth
      · rw [hcoord_k (k' + 1) hk1]
        exact hk'_sph
      · have hkd : k' = hψ.depth := by omega
        subst hkd
        refine ⟨hk'_sph.1, fun h_in ↦ hy_not_d ?_⟩
        have h_in' : 𝒜.chart i₀ y ∈ coordBall K n (𝒜.chart i₀ z) hψ.depth :=
          coordBall_antitone K n _ (by omega) h_in
        rwa [hcoord_k hψ.depth le_rfl] at h_in'
    have hsub_zk : coordBall K n (𝒜.chart i₀ z) k' ⊆ (𝒜.chart i₀).target := by
      rw [hcoord_k k' (by omega)]
      exact hsub_k'
    have hz_join := pointJoin_eq_chart_coordBall_of_mem_coordSphere K
      (by omega : 𝒜.equalising_depth ≤ k') hz_src₀ hy_src₀ hsub_zk hz_sph
      fun B' m' hB' hzB' _ ↦ hcover₀ B' m' hB' ⟨z, hzB', hzB⟩
    refine ⟨hz_join.1, hz_join.2.trans ?_⟩
    rw [hcoord_k k' (by omega), hx_join.2]
  have hg_shell : ∀ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      EqOn g (fun _ ↦
        ((((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-s) : ℝ) : ℂ) * ψ z)
        (hdecomp.shell k) := by
    intro k hk y hy
    have hy_ann : y ∈ largestBall K 𝒜 x \ B :=
      hdecomp.annulus_eq_biUnion ▸ mem_biUnion hk hy
    have hψy : ψ y = 0 := by
      by_contra hne
      exact hy_ann.2 (hψ.support_subset K hne)
    obtain ⟨hcomm, hjeq⟩ := hshell_join k hk y hy
    have hjoin := hdecomp.measureReal_pointJoin_of_mem_shell k hk y hy
    simp [g, vladimirovZunigaKernel_of_commonBall K 𝒜 s hcomm, hjeq, hjoin, hψy]
  have hg_B_sdiff : EqOn g (fun y ↦ (((μω.measure.real B) ^ (-s) : ℝ) : ℂ) * (ψ z - ψ y))
      (B \ subB) := by
    intro y hy
    obtain ⟨hcomm, hjoin⟩ := hjoin_sdiff y hy
    simp [g, vladimirovZunigaKernel_of_commonBall K 𝒜 s hcomm, hjoin]
  have hg_sub : EqOn g (fun _ ↦ 0) subB := by
    intro y hy
    simp [g, heq_sub y hy]
  exact vladimirovZunigaOp_eval_of_annulus K 𝒜 s hψ hdecomp hsubB hsubB_meas heq_sub
    hg_complU hg_shell hg_B_sdiff hg_sub

/-- Pointwise Proposition 3.2 (`\label{Spectrum}`, lines 426–448):
`Δ_0^s ψ x = λ_ψ * ψ x` derived directly from `IsKozyrevWavelet` and `hU` (no smuggled
`HasNestedAnnulusDecomposition` input). -/
theorem vladimirovZunigaOp_apply_of_isKozyrevWavelet {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    vladimirovZunigaOp K 𝒜 s ψ x =
      ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
        (∫ y in largestBall K 𝒜 x \ B,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
        (μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ x := by
  classical
  let hdecomp := hψ.nestedAnnulusDecomposition K hU
  have hUB : B ⊆ largestBall K 𝒜 x := hdecomp.ball_subset_largestBall
  have hB_src : B ⊆ (𝒜.chart hψ.chartIdx).source := by
    intro y hy
    rw [hψ.ball_eq] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (𝒜.chart hψ.chartIdx).map_target (hψ.ball_subset_target hw)
  obtain ⟨hsubB, hB_eq⟩ := isAtlasBall_eq_chart_of_subset_source K hψ.isAtlasBall hB_src hψ.mem_ball
  have hd_ge : 𝒜.equalising_depth ≤ hψ.depth := hψ.depth_ge
  have hsub_ant : coordBall K n (𝒜.chart hψ.chartIdx x) (hψ.depth + 1) ⊆
      coordBall K n (𝒜.chart hψ.chartIdx x) hψ.depth := coordBall_antitone K n _ (by omega)
  let subB : Set X :=
    (𝒜.chart hψ.chartIdx).symm '' coordBall K n (𝒜.chart hψ.chartIdx x) (hψ.depth + 1)
  have hsubB_ball : IsAtlasBall K 𝒜 subB (hψ.depth + 1) :=
    ⟨by omega, hψ.chartIdx, 𝒜.chart hψ.chartIdx x, hsub_ant.trans hsubB, rfl⟩
  have hsubB_meas : MeasurableSet subB := hsubB_ball.measurableSet K
  have hsubB_sub : subB ⊆ B := by rw [hB_eq]; exact image_mono hsub_ant
  have heq_sub : ∀ y ∈ subB, ψ y = ψ x := by
    rintro y ⟨w, hw, rfl⟩
    have hyB : (𝒜.chart hψ.chartIdx).symm w ∈ B := hsubB_sub ⟨w, hw, rfl⟩
    have hx_chart : 𝒜.chart hψ.chartIdx x = hψ.center := by
      have h := congrArg (𝒜.chart hψ.chartIdx) hψ.x_eq
      rw [(𝒜.chart hψ.chartIdx).right_inv (hψ.ball_subset_target (self_mem_coordBall K n _ _))]
        at h
      exact h
    rw [hx_chart] at hw
    have hw' :
        w ∈ coordBall K n (subballCenter K n hψ.center hψ.depth hψ.ϖ 0) (hψ.depth + 1) := by
      rwa [subballCenter_zero]
    have hx' : hψ.center ∈
        coordBall K n (subballCenter K n hψ.center hψ.depth hψ.ϖ 0) (hψ.depth + 1) := by
      rw [subballCenter_zero]
      exact self_mem_coordBall K n _ _
    have h_lhs : ψ ((𝒜.chart hψ.chartIdx).symm w) =
        manifoldKozyrevWaveletFn K 𝒜 hψ.χ hψ.cond hψ.depth hψ.ϖ hψ.chartIdx
          hψ.center hψ.freq ((𝒜.chart hψ.chartIdx).symm w) :=
      congrArg (fun f : LocallyConstant X ℂ ↦ f ((𝒜.chart hψ.chartIdx).symm w)) hψ.eq_wavelet
    have h_rhs : ψ x =
        manifoldKozyrevWaveletFn K 𝒜 hψ.χ hψ.cond hψ.depth hψ.ϖ hψ.chartIdx
          hψ.center hψ.freq ((𝒜.chart hψ.chartIdx).symm hψ.center) :=
      (congrArg (fun f : LocallyConstant X ℂ ↦ f x) hψ.eq_wavelet).trans
        (congrArg (manifoldKozyrevWavelet K 𝒜 hψ.hc hψ.depth hψ.hϖ hψ.chartIdx hψ.center
          hψ.ball_subset_target hψ.freq) hψ.x_eq)
    refine h_lhs.trans (Eq.trans ?_ h_rhs.symm)
    have hyB' : (𝒜.chart hψ.chartIdx).symm w ∈
        (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth := hψ.ball_eq ▸ hyB
    have hxB' : (𝒜.chart hψ.chartIdx).symm hψ.center ∈
        (𝒜.chart hψ.chartIdx).symm '' coordBall K n hψ.center hψ.depth :=
      hψ.ball_eq ▸ hψ.x_eq ▸ hψ.mem_ball
    simp only [manifoldKozyrevWaveletFn, hyB', hxB', ↓reduceIte]
    rw [(𝒜.chart hψ.chartIdx).right_inv
        (hψ.ball_subset_target (coordBall_antitone K n hψ.center (by omega) hw)),
      (𝒜.chart hψ.chartIdx).right_inv (hψ.ball_subset_target (self_mem_coordBall K n _ _)),
      kozyrevWaveletFn_apply_of_mem_subball K hψ.hc hψ.depth hψ.hϖ hψ.center hψ.freq 0 hw',
      kozyrevWaveletFn_apply_of_mem_subball K hψ.hc hψ.depth hψ.hϖ hψ.center hψ.freq 0 hx']
  have hjoin_sdiff : ∀ y ∈ B \ subB, CommonBallExists K 𝒜 x y ∧ pointJoin K 𝒜 x y = B := by
    rintro y ⟨hyB, hy_not⟩
    have hU_copy := hU
    obtain ⟨_, i₀, a₀, hsub₀, hU_eq₀⟩ := hU_copy
    have hU_src : largestBall K 𝒜 x ⊆ (𝒜.chart i₀).source := by
      rw [hU_eq₀]
      rintro _ ⟨w, hw, rfl⟩
      exact (𝒜.chart i₀).map_target (hsub₀ hw)
    have hB_src₀ : B ⊆ (𝒜.chart i₀).source := hUB.trans hU_src
    obtain ⟨hsubB₀, hB_eq₀⟩ :=
      isAtlasBall_eq_chart_of_subset_source K hψ.isAtlasBall hB_src₀ hψ.mem_ball
    have hsub_ant₀ : coordBall K n (𝒜.chart i₀ x) (hψ.depth + 1) ⊆
        coordBall K n (𝒜.chart i₀ x) hψ.depth := coordBall_antitone K n _ (by omega)
    let subB₀ : Set X :=
      (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) (hψ.depth + 1)
    have hsubB₀_ball : IsAtlasBall K 𝒜 subB₀ (hψ.depth + 1) :=
      ⟨by omega, i₀, 𝒜.chart i₀ x, hsub_ant₀.trans hsubB₀, rfl⟩
    have hx_subB₀ : x ∈ subB₀ :=
      ⟨𝒜.chart i₀ x, self_mem_coordBall K n _ _, (𝒜.chart i₀).left_inv (hB_src₀ hψ.mem_ball)⟩
    have hsubB₀_sub : subB₀ ⊆ B := by rw [hB_eq₀]; exact image_mono hsub_ant₀
    obtain ⟨_hsub1', hsubB_eq'⟩ :=
      isAtlasBall_eq_chart_of_subset_source K hsubB₀_ball (hsubB₀_sub.trans hB_src) hx_subB₀
    have hsubB_eq₀ : subB₀ = subB := hsubB_eq'
    obtain ⟨vz, hvz, rfl⟩ := hB_eq₀ ▸ hyB
    have hvz_not : vz ∉ coordBall K n (𝒜.chart i₀ x) (hψ.depth + 1) :=
      fun hvz1 ↦ hy_not (hsubB_eq₀ ▸ (⟨vz, hvz1, rfl⟩ : (𝒜.chart i₀).symm vz ∈ subB₀))
    have hy_sph : 𝒜.chart i₀ ((𝒜.chart i₀).symm vz) ∈
        coordSphere K n (𝒜.chart i₀ x) hψ.depth := by
      rw [(𝒜.chart i₀).right_inv (hsubB₀ hvz), mem_coordSphere_iff]
      exact ⟨hvz, hvz_not⟩
    obtain ⟨hcomm, hjoin⟩ := pointJoin_eq_chart_coordBall_of_mem_coordSphere K hψ.depth_ge
      (hB_src₀ hψ.mem_ball) ((𝒜.chart i₀).map_target (hsubB₀ hvz)) hsubB₀ hy_sph
      fun B' m' hB' hxB' _ ↦ (isAtlasBall_subset_largestBall K hB' hxB').trans hU_src
    exact ⟨hcomm, hjoin.trans hB_eq₀.symm⟩
  let g : X → ℂ := fun y ↦ (vladimirovZunigaKernel K 𝒜 s x y : ℂ) * (ψ x - ψ y)
  have hg_complU : EqOn g (fun _ ↦ ψ x) (Set.univ \ largestBall K 𝒜 x) := by
    intro y hy
    have hnot_ball : ¬ CommonBallExists K 𝒜 x y := by
      rintro ⟨m, B', hB', hxB', hyB'⟩
      exact hy.2 ⟨B', ⟨m, hB', hxB'⟩, hyB'⟩
    have hψy : ψ y = 0 := by
      by_contra hne
      exact hy.2 (hUB (hψ.support_subset K hne))
    simp [g, vladimirovZunigaKernel_of_not_commonBall K 𝒜 s hnot_ball, hψy]
  have hg_shell : ∀ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      EqOn g (fun _ ↦
        ((((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-s) : ℝ) : ℂ) * ψ x)
        (hdecomp.shell k) := by
    intro k hk y hy
    have hy_ann : y ∈ largestBall K 𝒜 x \ B :=
      hdecomp.annulus_eq_biUnion ▸ mem_biUnion hk hy
    have hψy : ψ y = 0 := by
      by_contra hne
      exact hy_ann.2 (hψ.support_subset K hne)
    have hcomm := hdecomp.commonBallExists_of_mem_shell k hk y hy
    have hjoin := hdecomp.measureReal_pointJoin_of_mem_shell k hk y hy
    simp [g, vladimirovZunigaKernel_of_commonBall K 𝒜 s hcomm, hjoin, hψy]
  have hg_B_sdiff : EqOn g (fun y ↦ (((μω.measure.real B) ^ (-s) : ℝ) : ℂ) * (ψ x - ψ y))
      (B \ subB) := by
    intro y hy
    obtain ⟨hcomm, hjoin⟩ := hjoin_sdiff y hy
    simp [g, vladimirovZunigaKernel_of_commonBall K 𝒜 s hcomm, hjoin]
  have hg_sub : EqOn g (fun _ ↦ 0) subB := by
    intro y hy
    simp [g, heq_sub y hy]
  exact vladimirovZunigaOp_eval_of_annulus K 𝒜 s hψ hdecomp hsubB_sub hsubB_meas heq_sub
    hg_complU hg_shell hg_B_sdiff hg_sub

/-- Proposition 3.2 outside the support (`\label{Spectrum}`, lines 426–448):
for `z ∉ B` satisfying the ball-nesting condition, `Δ_0^s ψ z = 0 = λ_ψ * ψ z`. -/
theorem vladimirovZunigaOp_apply_of_notMem_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {z : X} (hz : z ∉ B)
    (hnest : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → z ∈ B' → (B ∩ B').Nonempty → B ⊆ B') :
    vladimirovZunigaOp K 𝒜 s ψ z = 0 ∧
      vladimirovZunigaOp K 𝒜 s ψ z =
        ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
          (∫ y in largestBall K 𝒜 x \ B,
            (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
          (μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ z := by
  classical
  have hB_meas : MeasurableSet B := hψ.isAtlasBall.measurableSet K
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (hψ.support_subset K hne)
  have hk_const : ∃ c₀ : ℝ, ∀ y ∈ B, vladimirovZunigaKernel K 𝒜 s z y = c₀ := by
    by_cases hex : ∃ y₀ ∈ B, CommonBallExists K 𝒜 z y₀
    · obtain ⟨y₀, hy₀B, hy₀_comm⟩ := hex
      refine ⟨vladimirovZunigaKernel K 𝒜 s z y₀, fun y hyB ↦ ?_⟩
      have hy_comm : CommonBallExists K 𝒜 z y := by
        obtain ⟨m₀, B₀, hB₀, hzB₀, hy₀B₀⟩ := hy₀_comm
        exact ⟨m₀, B₀, hB₀, hzB₀, hnest B₀ m₀ hB₀ hzB₀ ⟨y₀, hy₀B, hy₀B₀⟩ hyB⟩
      have hjoin_eq : pointJoin K 𝒜 z y = pointJoin K 𝒜 z y₀ := by
        ext p
        simp only [mem_pointJoin_iff]
        refine ⟨fun h B' m' hB' hzB' hy₀B' ↦ ?_, fun h B' m' hB' hzB' hyB' ↦ ?_⟩
        · exact h B' m' hB' hzB' (hnest B' m' hB' hzB' ⟨y₀, hy₀B, hy₀B'⟩ hyB)
        · exact h B' m' hB' hzB' (hnest B' m' hB' hzB' ⟨y, hyB, hyB'⟩ hy₀B)
      rw [vladimirovZunigaKernel_of_commonBall K 𝒜 s hy_comm,
        vladimirovZunigaKernel_of_commonBall K 𝒜 s hy₀_comm, hjoin_eq]
    · push Not at hex
      exact ⟨1, fun y hyB ↦ vladimirovZunigaKernel_of_not_commonBall K 𝒜 s (hex y hyB)⟩
  obtain ⟨c₀, hc₀⟩ := hk_const
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  have hcompl_zero : ∀ y ∉ B,
      (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y) = 0 := by
    intro y hyB
    have hψy : ψ y = 0 := by
      by_contra hne
      exact hyB (hψ.support_subset K hne)
    simp [hψz, hψy]
  have hcongr : EqOn (fun y : X ↦ (vladimirovZunigaKernel K 𝒜 s z y : ℂ) * (ψ z - ψ y))
      (fun y : X ↦ (-(c₀ : ℂ)) * ψ y) B := by
    intro y hyB
    dsimp only
    rw [hc₀ y hyB, hψz, zero_sub, mul_neg, neg_mul]
  have hψ_B_zero : ∫ y in B, ψ y ∂μω.measure = 0 :=
    integral_ball_eq_zero_of_isKozyrevWavelet K hψ
  have hval : vladimirovZunigaOp K 𝒜 s ψ z = 0 := by
    rw [vladimirovZunigaOp_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
      setIntegral_congr_fun hB_meas hcongr, integral_const_mul, hψ_B_zero, mul_zero]
  exact ⟨hval, by rw [hval, hψz, mul_zero]⟩

/-- Global Proposition 3.2 (`\label{Spectrum}`, lines 426–448):
`Δ_0^s ψ z = λ_ψ * ψ z` for all `z : X` whenever `largestBall K 𝒜 x` lies in a chart `i₀`
containing every atlas ball meeting `B`. -/
theorem vladimirovZunigaOp_forall_eq_of_isKozyrevWavelet {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ} {i₀ : 𝒜.Index} {a₀ : Fin n → K}
    (hr_eq : 𝒜.equalising_depth ≤ r_outer)
    (hsub₀ : coordBall K n a₀ r_outer ⊆ (𝒜.chart i₀).target)
    (hU_eq : largestBall K 𝒜 x = (𝒜.chart i₀).symm '' coordBall K n a₀ r_outer)
    (hcont : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart i₀).source) :
    ∀ z : X, vladimirovZunigaOp K 𝒜 s ψ z =
      ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
        (∫ y in largestBall K 𝒜 x \ B,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
        (μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ z := by
  have hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer := ⟨hr_eq, i₀, a₀, hsub₀, hU_eq⟩
  have hU_src : largestBall K 𝒜 x ⊆ (𝒜.chart i₀).source := by
    rw [hU_eq]
    rintro _ ⟨w, hw, rfl⟩
    exact (𝒜.chart i₀).map_target (hsub₀ hw)
  intro z
  by_cases hzB : z ∈ B
  · exact vladimirovZunigaOp_apply_mem_ball_of_chart K 𝒜 s hψ hU i₀ hU_src hcont hzB
  · refine (vladimirovZunigaOp_apply_of_notMem_ball K 𝒜 s hψ hzB fun B' m' hB' hzB' hinter ↦ ?_).2
    have hB'_src : B' ⊆ (𝒜.chart i₀).source :=
      hcont B' m' hB' (by rwa [Set.inter_comm])
    obtain ⟨y₀, hy₀B, hy₀B'⟩ := hinter
    obtain ⟨hsub', hB'_eq⟩ := isAtlasBall_eq_chart_of_subset_source K hB' hB'_src hy₀B'
    have hB_src : B ⊆ (𝒜.chart i₀).source :=
      (isAtlasBall_subset_largestBall K hψ.isAtlasBall hψ.mem_ball).trans hU_src
    obtain ⟨_hsubB, hB_eq⟩ := isAtlasBall_eq_chart_of_subset_source K hψ.isAtlasBall hB_src hy₀B
    have hz_in : 𝒜.chart i₀ z ∈ coordBall K n (𝒜.chart i₀ y₀) m' := by
      obtain ⟨w, hw, hw_eq⟩ := hB'_eq ▸ hzB'
      have h1 := congrArg (𝒜.chart i₀) hw_eq
      rw [(𝒜.chart i₀).right_inv (hsub' hw)] at h1
      exact h1 ▸ hw
    have hz_not : 𝒜.chart i₀ z ∉ coordBall K n (𝒜.chart i₀ y₀) hψ.depth := by
      intro hz_inB
      exact hzB (hB_eq ▸ ⟨𝒜.chart i₀ z, hz_inB, (𝒜.chart i₀).left_inv (hB'_src hzB')⟩)
    have hm'_le : m' ≤ hψ.depth := by
      by_contra! hm'_gt
      exact hz_not (coordBall_antitone K n _ (by omega) hz_in)
    intro p hp
    obtain ⟨w, hw, rfl⟩ := hB_eq ▸ hp
    exact hB'_eq ▸ ⟨w, coordBall_antitone K n _ hm'_le hw, rfl⟩

/-- Global Proposition 3.2 (`\label{Spectrum}`, lines 426–448) for pairwise-disjoint chart
domains: `Δ_0^s ψ z = λ_ψ * ψ z` for all `z : X` from just `hψ` and `hU`. -/
theorem vladimirovZunigaOp_forall_eq_of_pairwiseDisjoint {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint fun i : 𝒜.Index ↦ (𝒜.chart i).source))
    {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    ∀ z : X, vladimirovZunigaOp K 𝒜 s ψ z =
      ((μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
        (∫ y in largestBall K 𝒜 x \ B,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
        (μω.measure.real B) ^ (1 - s) : ℝ) : ℂ) * ψ z := by
  have hU_copy := hU
  obtain ⟨hr_eq, i₀, a₀, hsub₀, hU_eq⟩ := hU_copy
  have hU_src : largestBall K 𝒜 x ⊆ (𝒜.chart i₀).source := by
    rw [hU_eq]
    rintro _ ⟨w, hw, rfl⟩
    exact (𝒜.chart i₀).map_target (hsub₀ hw)
  have hB_src : B ⊆ (𝒜.chart i₀).source :=
    (isAtlasBall_subset_largestBall K hψ.isAtlasBall hψ.mem_ball).trans hU_src
  refine vladimirovZunigaOp_forall_eq_of_isKozyrevWavelet K 𝒜 s hψ hr_eq hsub₀ hU_eq ?_
  rintro B' m' ⟨_, j, b, hsub', rfl⟩ ⟨y₀, ⟨w', hw', hw'_eq⟩, hy₀B⟩
  have hij : j = i₀ := by
    by_contra hne
    have hy₀j : y₀ ∈ (𝒜.chart j).source := hw'_eq ▸ (𝒜.chart j).map_target (hsub' hw')
    exact (hdisj hne).notMem_of_mem_left hy₀j (hB_src hy₀B)
  subst hij
  rintro _ ⟨w, hw, rfl⟩
  exact (𝒜.chart j).map_target (hsub' hw)

end KozyrevWavelets

end Papers.arxiv_2511_20631
