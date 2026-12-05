module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2504_13731.Assortativity
public import Papers.arxiv_2504_13731.BIOSChannel
public import Papers.arxiv_2504_13731.BlockDecoding
public import Papers.arxiv_2504_13731.FiniteLengthBounds
public import Papers.arxiv_2504_13731.PartialErrorExponent
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Papers.arxiv_2504_13731.CodingTheorems
import Papers.arxiv_2504_13731.TwoChannelCoding
import TauCeti.Algebra.CharP.Two

/-!
# Bernoulli Parity-Check (BPC) Codes, Theorem 3, Corollary 1, and Threshold Check

Formalization of Section III-B and Section IV-E (`Corollary 1` and
eq. (38)) for Wang, Meng, and Ma, "Systematic Bernoulli Generator Matrix Codes"
(`arXiv:2504.13731v1`).

## Main declarations

- **Noiseless parity-check reduction & Theorem 3**:
  `noiselessBIOSChannel_blockMeasure_eq_count`, `noiselessBIOSChannel_blockDensity_eq_ite`,
  `condFrameError_sys_noiseless`, `LDPC_theorem`.
- **BPC linear codes & Corollary 1**: `bpcCode`, `mem_bpcCode_iff`,
  `bpcCode_finrank_eq`, `bpcCode_finrank_ge`, `bpcCode_rate_ge`, `frameErrorRate_bpcCode_eq`,
  `bpc_capacity_achieving`.
- **Regular LDPC threshold (Section IV-E, eq. (38))**: `regular_ldpc_threshold_iff`,
  `regular_3_6_ldpc_threshold_witness`.
- **Intended-domain joint witness**: `intended_domain_joint_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2504_13731

private lemma sysBlockMeasure_def {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) (k m : ℕ) :
    sysBlockMeasure C₁ C₂ k m = (C₁.blockMeasure (Fin k)).prod (C₂.blockMeasure (Fin m)) := rfl

private lemma sysBlockDensity_def {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2)
    (vy : (Fin k → V) × (Fin m → Y)) :
    sysBlockDensity C₁ C₂ G u vy = C₁.blockDensity u vy.1 * C₂.blockDensity (u ᵥ* G) vy.2 := rfl

/-! ### 1. Noiseless Second Channel and Theorem 3 -/

section NoiselessAndTheorem3

/-- Product measure for `m` memoryless uses of `noiselessBIOSChannel` equals counting measure. -/
theorem noiselessBIOSChannel_blockMeasure_eq_count (m : ℕ) :
    noiselessBIOSChannel.blockMeasure (Fin m) = MeasureTheory.Measure.count := by
  rw [BIOSChannel.blockMeasure_def, noiselessBIOSChannel_baseMeasure]
  refine MeasureTheory.Measure.pi_eq fun s _ ↦ ?_
  have hfin : (Set.univ.pi s).Finite := Set.toFinite _
  have hmem : ∀ i : Fin m, (s i).Finite := fun i ↦ Set.toFinite _
  rw [MeasureTheory.Measure.count_apply_finite _ hfin]
  have hcard : hfin.toFinset = Fintype.piFinset fun i : Fin m ↦ (hmem i).toFinset := by
    ext x; simp
  rw [hcard, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.Measure.count_apply_finite _ (hmem i)]

/-- Block density of `noiselessBIOSChannel` is the indicator `if y = x then 1 else 0`. -/
theorem noiselessBIOSChannel_blockDensity_eq_ite {m : ℕ} (x y : Fin m → ZMod 2) :
    noiselessBIOSChannel.blockDensity x y = if y = x then 1 else 0 := by
  rw [BIOSChannel.blockDensity_def]
  simp_rw [noiselessBIOSChannel_condDensity]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i : Fin m, y i ≠ x i := by
      by_contra hnot; push Not at hnot; exact h (funext hnot)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Conditional FER over `C` and noiseless `G` reduces to fiberwise conditional FER over `C` at
parity syndrome `u ᵥ* G`. -/
theorem condFrameError_sys_noiseless {V : Type*} [MeasurableSpace V] (C : BIOSChannel V)
    {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (dec : (Fin k → V) × (Fin m → ZMod 2) → (Fin k → ZMod 2)) (u : Fin k → ZMod 2) :
    condFrameError (sysBlockMeasure C noiselessBIOSChannel k m)
        (sysBlockDensity C noiselessBIOSChannel G) dec u =
      condFrameError (C.blockMeasure (Fin k)) C.blockDensity (fun v ↦ dec (v, u ᵥ* G)) u := by
  rw [condFrameError_def, condFrameError_def, sysBlockMeasure_def,
    noiselessBIOSChannel_blockMeasure_eq_count]
  let g₁ : (Fin k → V) → ℝ := fun v ↦
    ({v : Fin k → V | dec (v, u ᵥ* G) ≠ u}).indicator (C.blockDensity u) v
  let g₂ : (Fin m → ZMod 2) → ℝ := fun y ↦ if y = u ᵥ* G then 1 else 0
  have hprod : (fun vy : (Fin k → V) × (Fin m → ZMod 2) ↦
      ({z : (Fin k → V) × (Fin m → ZMod 2) | dec z ≠ u}).indicator
        (sysBlockDensity C noiselessBIOSChannel G u) vy) = fun vy ↦ g₁ vy.1 * g₂ vy.2 := by
    ext ⟨v, y⟩
    dsimp only [g₁, g₂]
    by_cases hy : y = u ᵥ* G
    · subst hy
      by_cases hd : dec (v, u ᵥ* G) ≠ u <;>
        simp [Set.indicator, sysBlockDensity_def, noiselessBIOSChannel_blockDensity_eq_ite, hd]
    · simp [Set.indicator, sysBlockDensity_def, noiselessBIOSChannel_blockDensity_eq_ite, hy]
  rw [hprod, MeasureTheory.integral_prod_mul (f := g₁) (g := g₂)]
  have hcount : ∫ y : Fin m → ZMod 2, g₂ y ∂MeasureTheory.Measure.count = 1 := by
    rw [MeasureTheory.integral_count]
    simp [g₂]
  rw [hcount, mul_one]

/-- **Theorem 3 (`\label{LDPC_theorem}`, Section III-B)**:
Suppose `U^k` is transmitted over a BIOS channel `C` and `X^m = U^k G` is transmitted over the
noiseless channel. For any positive `ρ ≤ 1 / 2` and `ε, δ, η > 0`, for all sufficiently large `k`
with `m = ⌊k (1 - C + δ)⌋`, there exists `G : Matrix (Fin k) (Fin m) (ZMod 2)` with
`matrixDensity G < ρ + η`, design code rate `(k - m) / k ≥ C - δ`, and MLD FER `≤ ε`. -/
theorem LDPC_theorem {V : Type*} [MeasurableSpace V] (C : BIOSChannel V)
    {ρ ε δ η : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ))
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        matrixDensity G < ρ + η ∧
        C.biosCapacity - δ ≤ ((k : ℝ) - m) / k ∧
        frameErrorRate (sysBlockMeasure C noiselessBIOSChannel k m)
          (sysBlockDensity C noiselessBIOSChannel G)
          (densityMLDecoder (sysBlockDensity C noiselessBIOSChannel G)) ≤ ε := by
  have hC1 : C.biosCapacity ≤ 1 := C.biosCapacity_le_one
  let δ_L : ℝ := δ / 2
  have hδL : 0 < δ_L := by dsimp [δ_L]; linarith
  let r_lo : ℝ := 1 - C.biosCapacity + 3 * δ / 4
  have hr_pos : 0 < r_lo := by dsimp [r_lo]; linarith
  have hcap : (1 - C.biosCapacity + δ_L) / r_lo < noiselessBIOSChannel.biosCapacity := by
    rw [noiselessBIOSChannel_biosCapacity, div_lt_one hr_pos]
    dsimp [δ_L, r_lo]; linarith
  let m : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ))
  have hm_ev : ∀ᶠ k : ℕ in atTop, r_lo * (k : ℝ) ≤ (m k : ℝ) := by
    let k_n : ℕ := Nat.ceil (4 / δ) + 1
    filter_upwards [Filter.eventually_ge_atTop k_n] with k hk
    have hk_ge : 4 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk)
    have hkδ : 4 ≤ δ * (k : ℝ) := by linarith [(div_le_iff₀ hδ).mp hk_ge]
    have hm_gt := Nat.lt_floor_add_one ((k : ℝ) * (1 - C.biosCapacity + δ))
    dsimp [m, r_lo] at *; linarith
  obtain ⟨k₀, hk₀⟩ := twoChannel_SBGMC_coding_theorem C noiselessBIOSChannel
    hr_pos hδL hcap hρ0 hρ_half hε hη hm_ev
  refine ⟨max k₀ 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k :=
    Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hk))
  obtain ⟨G, hG_dens, hG_fer⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  refine ⟨G, by linarith [(abs_lt.mp hG_dens).2], ?_, hG_fer⟩
  have hm_le : (m k : ℝ) ≤ (k : ℝ) * (1 - C.biosCapacity + δ) :=
    Nat.floor_le (mul_nonneg hk_pos.le (by linarith))
  rw [le_div_iff₀ hk_pos]
  dsimp [m] at hm_le
  linarith

end NoiselessAndTheorem3

/-! ### 2. BPC Codes, Exact Equivalence, and Corollary 1 -/

section BPCCodes

/-- Bernoulli parity-check (BPC) code $\mathscr{C} = \{\bm u \in \mathbb{F}_2^k \mid
\bm u \mathbf{G} = \bm 0\}$ with parity-check matrix $\mathbf{H} = \mathbf{G}^T$
(Section III-B). -/
def bpcCode {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin k) :=
  (Gᵀ).checkedBy

/-- Membership characterization for `bpcCode G`: `u ∈ bpcCode G ↔ u ᵥ* G = 0`. -/
@[simp] theorem mem_bpcCode_iff {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (u : Fin k → ZMod 2) : u ∈ bpcCode G ↔ u ᵥ* G = 0 := by
  rw [bpcCode, Matrix.mem_checkedBy_iff, Matrix.mulVec_transpose]

/-- Computable `Fintype` instance on `bpcCode G`. -/
instance instFintypeBpcCode {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Fintype (bpcCode G) :=
  @Subtype.fintype (Fin k → ZMod 2) (· ∈ bpcCode G)
    (fun u ↦ decidable_of_iff (u ᵥ* G = 0) (mem_bpcCode_iff G u).symm) inferInstance

/-- Exact dimension formula for `bpcCode G`: `dim(bpcCode G) = k - G.rank`. -/
theorem bpcCode_finrank_eq {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Module.finrank (ZMod 2) (bpcCode G) = k - G.rank := by
  rw [bpcCode, Matrix.finrank_checkedBy, Fintype.card_fin, Matrix.rank_transpose]

/-- Dimension lower bound for `bpcCode G` in `ℕ`: `k - m ≤ dim(bpcCode G)`. -/
theorem bpcCode_finrank_ge {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    k - m ≤ Module.finrank (ZMod 2) (bpcCode G) := by
  rw [bpcCode_finrank_eq]
  have hrank : G.rank ≤ m := by
    simpa [Fintype.card_fin] using (Matrix.rank_transpose G).symm.trans_le
      (Matrix.rank_le_card_height (Gᵀ))
  omega

/-- Dimension lower bound for `bpcCode G` in `ℝ`: `(k : ℝ) - m ≤ dim(bpcCode G)`. -/
theorem bpcCode_finrank_real_ge {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (k : ℝ) - m ≤ (Module.finrank (ZMod 2) (bpcCode G) : ℝ) := by
  have hnat := bpcCode_finrank_ge G
  have hle : (k : ℝ) - m ≤ ((k - m : ℕ) : ℝ) := by
    by_cases hmk : m ≤ k
    · rw [Nat.cast_sub hmk]
    · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge hmk), Nat.cast_zero]
      have : (k : ℝ) < m := by exact_mod_cast (lt_of_not_ge hmk)
      linarith
  exact hle.trans (by exact_mod_cast hnat)

/-- Code rate lower bound for `bpcCode G` (`0 < k`): `(k - m) / k ≤ dim(bpcCode G) / k`. -/
theorem bpcCode_rate_ge {k m : ℕ} (hk : 0 < k) (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    ((k : ℝ) - m) / k ≤ (Module.finrank (ZMod 2) (bpcCode G) : ℝ) / k :=
  div_le_div_of_nonneg_right (bpcCode_finrank_real_ge G) (Nat.cast_pos.mpr hk).le

private lemma zmod2_add_self_vec {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 :=
  funext fun i ↦ TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (v i)

/-- **BPC / Two-Channel Equivalence (Section III-B & Corollary 1)**:
Over any BIOS channel `C`, the MLD frame error rate of the BPC code `bpcCode G` equals the
two-channel systematic MLD frame error rate when `U^k` crosses `C` and `X^m = U^k G` crosses the
noiseless channel. -/
theorem frameErrorRate_bpcCode_eq {V : Type*} [MeasurableSpace V] (C : BIOSChannel V)
    {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    frameErrorRate (C.blockMeasure (Fin k)) (fun c : bpcCode G ↦ C.blockDensity c.1)
        (densityMLDecoder fun c : bpcCode G ↦ C.blockDensity c.1) =
      frameErrorRate (sysBlockMeasure C noiselessBIOSChannel k m)
        (sysBlockDensity C noiselessBIOSChannel G)
        (densityMLDecoder (sysBlockDensity C noiselessBIOSChannel G)) := by
  classical
  let _ : MeasurableSpace (bpcCode G) := ⊤
  let _ : MeasurableSingletonClass (bpcCode G) := ⟨fun _ ↦ trivial⟩
  let W_bpc : bpcCode G → (Fin k → V) → ℝ := fun c v ↦ C.blockDensity c.1 v
  let W_sys := sysBlockDensity C noiselessBIOSChannel G
  let decML_bpc := densityMLDecoder W_bpc
  let decML_sys := densityMLDecoder W_sys
  have hML_bpc_meas : Measurable decML_bpc :=
    measurable_densityMLDecoder W_bpc fun c ↦ C.measurable_blockDensity c.1
  have hML_sys_meas : Measurable decML_sys :=
    measurable_densityMLDecoder W_sys fun u ↦ measurable_sysBlockDensity C noiselessBIOSChannel G u
  have hML_bpc := isDensityMLDecoder_densityMLDecoder W_bpc
  have hML_sys := isDensityMLDecoder_densityMLDecoder W_sys
  let S : Finset (Fin m → ZMod 2) := Finset.univ.image fun u : Fin k → ZMod 2 ↦ u ᵥ* G
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Matrix.zero_vecMul G⟩⟩
  let rep : S → (Fin k → ZMod 2) := fun s ↦ (Finset.mem_image.mp s.2).choose
  have hrep : ∀ s : S, rep s ᵥ* G = s.1 := fun s ↦ (Finset.mem_image.mp s.2).choose_spec.2
  let eSC : (Fin k → ZMod 2) ≃ S × bpcCode G :=
    { toFun := fun u ↦
        let s : S := ⟨u ᵥ* G, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
        ⟨s, ⟨u + rep s, (mem_bpcCode_iff G _).mpr (by
          rw [Matrix.add_vecMul, hrep s]; exact zmod2_add_self_vec (u ᵥ* G))⟩⟩
      invFun := fun p ↦ p.2.1 + rep p.1
      left_inv := fun u ↦ by
        dsimp only
        rw [add_assoc, zmod2_add_self_vec, add_zero]
      right_inv := fun ⟨s, c⟩ ↦ by
        have hs : (c.1 + rep s) ᵥ* G = s.1 := by
          rw [Matrix.add_vecMul, (mem_bpcCode_iff G c.1).mp c.2, zero_add, hrep s]
        apply Prod.ext
        · exact Subtype.ext hs
        · refine Subtype.ext ?_
          dsimp only
          have hs_eq : (⟨(c.1 + rep s) ᵥ* G,
              Finset.mem_image.mpr ⟨c.1 + rep s, Finset.mem_univ _, rfl⟩⟩ : S) = s :=
            Subtype.ext hs
          rw [hs_eq, add_assoc, zmod2_add_self_vec, add_zero] }
  have hcard_eq : (Fintype.card (Fin k → ZMod 2) : ℝ) =
      (S.card : ℝ) * (Fintype.card (bpcCode G) : ℝ) := by
    have hnat : Fintype.card (Fin k → ZMod 2) = S.card * Fintype.card (bpcCode G) := by
      simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr eSC
    exact_mod_cast hnat
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  let d₂ : (Fin k → V) × (Fin m → ZMod 2) → (Fin k → ZMod 2) := fun vy ↦
    if hy : vy.2 ∈ S then (decML_bpc (C.blockSymm (rep ⟨vy.2, hy⟩) vy.1)).1 + rep ⟨vy.2, hy⟩
    else 0
  have hd₂_meas : Measurable d₂ := by
    intro A _
    rw [show d₂ ⁻¹' A = ⋃ y : Fin m → ZMod 2, ((fun v ↦ d₂ (v, y)) ⁻¹' A) ×ˢ {y} by
      ext ⟨v, y⟩; simp]
    refine MeasurableSet.iUnion fun y ↦ MeasurableSet.prod ?_ (measurableSet_singleton y)
    by_cases hy : y ∈ S
    · have hfn : (fun v ↦ d₂ (v, y)) =
          fun v ↦ (decML_bpc (C.blockSymm (rep ⟨y, hy⟩) v)).1 + rep ⟨y, hy⟩ := by
        funext v; simp [d₂, hy]
      rw [hfn]
      have hm_out : Measurable (fun c : bpcCode G ↦ c.1 + rep ⟨y, hy⟩) :=
        fun _ _ ↦ trivial
      exact (hm_out.comp (hML_bpc_meas.comp (C.measurable_blockSymm (rep ⟨y, hy⟩))))
        (Set.toFinite A).measurableSet
    · have hfn : (fun v ↦ d₂ (v, y)) = fun _ ↦ (0 : Fin k → ZMod 2) := by
        funext v; simp [d₂, hy]
      rw [hfn]; exact measurable_const (Set.toFinite A).measurableSet
  have hle_sys : frameErrorRate (sysBlockMeasure C noiselessBIOSChannel k m) W_sys decML_sys ≤
      frameErrorRate (C.blockMeasure (Fin k)) W_bpc decML_bpc := by
    have hbayes := frameErrorRate_le_of_isDensityMLDecoder
      (sysBlockMeasure C noiselessBIOSChannel k m) W_sys
      (integral_sysBlockDensity_eq_one C noiselessBIOSChannel G) hML_sys_meas hML_sys hd₂_meas
    have heq_d2 : frameErrorRate (sysBlockMeasure C noiselessBIOSChannel k m) W_sys d₂ =
        frameErrorRate (C.blockMeasure (Fin k)) W_bpc decML_bpc := by
      have hcond_eq : ∀ s : S, ∀ c : bpcCode G,
          condFrameError (sysBlockMeasure C noiselessBIOSChannel k m) W_sys d₂ (c.1 + rep s) =
            condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c := fun s c ↦ by
        rw [condFrameError_sys_noiseless]
        have hsy : (c.1 + rep s) ᵥ* G = s.1 := by
          rw [Matrix.add_vecMul, (mem_bpcCode_iff G c.1).mp c.2, zero_add, hrep s]
        have hcongr_int : condFrameError (C.blockMeasure (Fin k)) C.blockDensity
              (fun v ↦ d₂ (v, (c.1 + rep s) ᵥ* G)) (c.1 + rep s) =
            ∫ v, ({v : Fin k → V |
                decML_bpc (C.blockSymm (rep s) v) ≠ c}).indicator
              (fun v ↦ W_bpc c (C.blockSymm (rep s) v)) v ∂C.blockMeasure (Fin k) := by
          rw [condFrameError_def]
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          have hs_mem : (c.1 + rep s) ᵥ* G ∈ S := hsy ▸ s.2
          have hs_sub : (⟨(c.1 + rep s) ᵥ* G, hs_mem⟩ : S) = s := Subtype.ext hsy
          have hd₂_val : d₂ (v, (c.1 + rep s) ᵥ* G) =
              (decML_bpc (C.blockSymm (rep s) v)).1 + rep s := by
            simp only [d₂, hs_mem, ↓reduceDIte, hs_sub]
          have hne_iff : d₂ (v, (c.1 + rep s) ᵥ* G) ≠ c.1 + rep s ↔
              decML_bpc (C.blockSymm (rep s) v) ≠ c := by
            rw [hd₂_val, ne_eq, ne_eq, not_iff_not]
            constructor
            · intro h; exact Subtype.ext (add_right_cancel h)
            · intro h; rw [h]
          have hdens : C.blockDensity (c.1 + rep s) v = W_bpc c (C.blockSymm (rep s) v) := by
            simpa [W_bpc] using C.blockDensity_add c.1 (rep s) v
          by_cases hc : decML_bpc (C.blockSymm (rep s) v) ≠ c
          · simp [Set.indicator, hne_iff.mpr hc, hc, hdens]
          · simp [Set.indicator, mt hne_iff.mp hc, hc]
        rw [hcongr_int]
        have hmp := (C.measurePreserving_blockSymm (rep s)).integral_comp'
          (f := C.blockSymm_MeasurableEquiv (rep s))
          (fun w ↦ ({w : Fin k → V | decML_bpc w ≠ c}).indicator (W_bpc c) w)
        rw [condFrameError_def]
        refine Eq.trans ?_ hmp
        congr 1
      rw [frameErrorRate_def, frameErrorRate_def, hcard_eq,
        ← Equiv.sum_comp eSC.symm, Fintype.sum_prod_type]
      have hsum : (∑ s : S, ∑ c : bpcCode G,
          condFrameError (sysBlockMeasure C noiselessBIOSChannel k m) W_sys d₂ (eSC.symm (s, c))) =
          (S.card : ℝ) * ∑ c : bpcCode G,
            condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c := by
        simp_rw [show ∀ s : S, ∀ c : bpcCode G, eSC.symm (s, c) = c.1 + rep s from fun _ _ ↦ rfl,
          hcond_eq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [hsum, mul_div_mul_left _ _ hS_ne]
    exact hbayes.trans_eq heq_d2
  have hle_bpc : frameErrorRate (C.blockMeasure (Fin k)) W_bpc decML_bpc ≤
      frameErrorRate (sysBlockMeasure C noiselessBIOSChannel k m) W_sys decML_sys := by
    have hs_bd : ∀ s : S,
        ∑ c : bpcCode G, condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c ≤
          ∑ c : bpcCode G, condFrameError (sysBlockMeasure C noiselessBIOSChannel k m)
            W_sys decML_sys (c.1 + rep s) := fun s ↦ by
      let ds : (Fin k → V) → bpcCode G := fun v ↦
        if h : decML_sys (C.blockSymm (rep s) v, s.1) + rep s ∈ bpcCode G then
          ⟨decML_sys (C.blockSymm (rep s) v, s.1) + rep s, h⟩
        else 0
      have hds_meas : Measurable ds := by
        have hcomp : ds = (fun u : Fin k → ZMod 2 ↦
            if h : u + rep s ∈ bpcCode G then ⟨u + rep s, h⟩ else 0) ∘
            (fun v ↦ decML_sys (C.blockSymm (rep s) v, s.1)) := rfl
        rw [hcomp]
        refine Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet) ?_
        have hpair : Measurable (fun v : Fin k → V ↦ (C.blockSymm (rep s) v, s.1)) :=
          (C.measurable_blockSymm (rep s)).prodMk measurable_const
        exact hML_sys_meas.comp hpair
      have hbayes := frameErrorRate_le_of_isDensityMLDecoder (C.blockMeasure (Fin k)) W_bpc
        (fun c ↦ C.integral_blockDensity_eq_one c.1) hML_bpc_meas hML_bpc hds_meas
      have hcard_bpc : (0 : ℝ) < Fintype.card (bpcCode G) := by positivity
      have hsum_le : ∑ c : bpcCode G, condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c ≤
          ∑ c : bpcCode G, condFrameError (C.blockMeasure (Fin k)) W_bpc ds c := by
        rw [frameErrorRate_def, frameErrorRate_def] at hbayes
        exact (div_le_div_iff_of_pos_right hcard_bpc).mp hbayes
      refine hsum_le.trans (Finset.sum_le_sum fun c _ ↦ ?_)
      have hsy : (c.1 + rep s) ᵥ* G = s.1 := by
        rw [Matrix.add_vecMul, (mem_bpcCode_iff G c.1).mp c.2, zero_add, hrep s]
      rw [condFrameError_sys_noiseless, hsy]
      have hint_l : Integrable (fun v ↦ ({v : Fin k → V | ds v ≠ c}).indicator (W_bpc c) v)
          (C.blockMeasure (Fin k)) :=
        (C.integrable_blockDensity c.1).indicator
          ((measurableSet_singleton c).compl.preimage hds_meas)
      have hdec_m_slice : Measurable (fun v : Fin k → V ↦ decML_sys (v, s.1)) :=
        hML_sys_meas.comp (measurable_id.prodMk measurable_const)
      have hint_r : Integrable (fun v ↦
          ({v : Fin k → V | decML_sys (v, s.1) ≠ c.1 + rep s}).indicator
            (C.blockDensity (c.1 + rep s)) v) (C.blockMeasure (Fin k)) :=
        (C.integrable_blockDensity (c.1 + rep s)).indicator
          ((measurableSet_singleton (c.1 + rep s)).compl.preimage hdec_m_slice)
      have hcomp := (C.measurePreserving_blockSymm (rep s)).integral_comp'
        (f := C.blockSymm_MeasurableEquiv (rep s))
        (fun w ↦ ({w : Fin k → V | decML_sys (w, s.1) ≠ c.1 + rep s}).indicator
          (C.blockDensity (c.1 + rep s)) w)
      rw [condFrameError_def, condFrameError_def, ← hcomp]
      refine MeasureTheory.integral_mono hint_l
        ((C.measurePreserving_blockSymm (rep s)).integrable_comp_of_integrable hint_r) fun v ↦ ?_
      have hdens : W_bpc c v = C.blockDensity (c.1 + rep s) (C.blockSymm (rep s) v) := by
        simpa only [W_bpc, add_assoc, zmod2_add_self_vec, add_zero] using
          C.blockDensity_add (c.1 + rep s) (rep s) v
      by_cases hdv : ds v = c
      · rw [Set.indicator_of_notMem (by simp [hdv])]
        exact Set.indicator_nonneg (fun _ _ ↦ C.blockDensity_nonneg _ _) _
      · have hne_sys : decML_sys (C.blockSymm (rep s) v, s.1) ≠ c.1 + rep s := fun heq ↦ hdv (by
          apply Subtype.ext
          have hmem : decML_sys (C.blockSymm (rep s) v, s.1) + rep s ∈ bpcCode G := by
            rw [heq, add_assoc, zmod2_add_self_vec, add_zero]; exact c.2
          dsimp only [ds]
          rw [dite_eq_left hmem]
          dsimp only
          rw [heq, add_assoc, zmod2_add_self_vec, add_zero])
        simp [Set.indicator, hdv, hne_sys, hdens]
    have hsum_all : (S.card : ℝ) * ∑ c : bpcCode G,
          condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c ≤
        ∑ u : Fin k → ZMod 2, condFrameError (sysBlockMeasure C noiselessBIOSChannel k m)
          W_sys decML_sys u := by
      calc (S.card : ℝ) * ∑ c : bpcCode G,
            condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c
          = ∑ _s : S, ∑ c : bpcCode G,
              condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c := by simp
        _ ≤ ∑ s : S, ∑ c : bpcCode G,
              condFrameError (sysBlockMeasure C noiselessBIOSChannel k m) W_sys decML_sys
                (c.1 + rep s) := Finset.sum_le_sum fun s _ ↦ hs_bd s
        _ = ∑ u : Fin k → ZMod 2, condFrameError (sysBlockMeasure C noiselessBIOSChannel k m)
              W_sys decML_sys u := by
            rw [← Equiv.sum_comp eSC.symm, Fintype.sum_prod_type]; rfl
    rw [frameErrorRate_def, frameErrorRate_def, hcard_eq]
    have hcard_bpc : (0 : ℝ) < Fintype.card (bpcCode G) := by positivity
    rw [div_le_div_iff₀ hcard_bpc (mul_pos (Nat.cast_pos.mpr hS_pos) hcard_bpc)]
    calc (∑ c : bpcCode G, condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c) *
            ((S.card : ℝ) * Fintype.card (bpcCode G))
        = ((S.card : ℝ) * ∑ c : bpcCode G,
            condFrameError (C.blockMeasure (Fin k)) W_bpc decML_bpc c) *
            Fintype.card (bpcCode G) := by ring
      _ ≤ (∑ u : Fin k → ZMod 2, condFrameError (sysBlockMeasure C noiselessBIOSChannel k m)
            W_sys decML_sys u) * Fintype.card (bpcCode G) :=
          mul_le_mul_of_nonneg_right hsum_all hcard_bpc.le
  exact le_antisymm hle_bpc hle_sys

/-- **Corollary 1 (Section IV-E, lines 680–685)**:
The Bernoulli parity-check (BPC) linear code ensemble `bpcCode G` achieves capacity `C.biosCapacity`
over any BIOS channel `C`: for any positive `ρ ≤ 1 / 2` and `ε, δ, η > 0`, for sufficiently large
`k` and `m = ⌊k (1 - C + δ)⌋`, there exists `G` with `matrixDensity G < ρ + η`, code rate
`dim(bpcCode G) / k ≥ C - δ`, and MLD FER at most `ε`. -/
theorem bpc_capacity_achieving {V : Type*} [MeasurableSpace V] (C : BIOSChannel V)
    {ρ ε δ η : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ))
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        0 < k ∧
        matrixDensity G < ρ + η ∧
        C.biosCapacity - δ ≤ (Module.finrank (ZMod 2) (bpcCode G) : ℝ) / k ∧
        frameErrorRate (C.blockMeasure (Fin k)) (fun c : bpcCode G ↦ C.blockDensity c.1)
          (densityMLDecoder fun c : bpcCode G ↦ C.blockDensity c.1) ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := LDPC_theorem C hρ0 hρ_half hε hδ hη
  refine ⟨max k₀ 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hk)
  obtain ⟨G, hG_dens, hG_rate, hG_fer⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  refine ⟨G, hk_pos, hG_dens, hG_rate.trans (bpcCode_rate_ge hk_pos G), ?_⟩
  rw [frameErrorRate_bpcCode_eq]
  exact hG_fer

end BPCCodes

/-! ### 3. Regular LDPC Threshold Condition (Section IV-E, eq. (38)) -/

section RegularLDPCThreshold

/-- **Section IV-E eq. (38) Equivalence**: for a `(d_c, d_r)`-regular parity-check matrix
$\mathbf{H} = \mathbf{G}^T$ with edge-count balance $k d_c = m d_r$, the two-channel threshold
$k (1 - C(\mathrm{BSC}(p))) < m H_2(\rho_{d_r})$ is equivalent to
$d_r H_2(p) < d_c H_2(\rho_{d_r})$. -/
theorem regular_ldpc_threshold_iff {k m d_c d_r : ℕ} (hk : 0 < k) (hdr : 0 < d_r)
    (hbal : k * d_c = m * d_r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (k : ℝ) * (1 - (bscBIOSChannel p hp0 hp1).biosCapacity) <
        (m : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r) ↔
      (d_r : ℝ) * Real.qaryEntropyBase 2 p <
        (d_c : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdr_pos : (0 : ℝ) < d_r := Nat.cast_pos.mpr hdr
  have hbal_r : (k : ℝ) * (d_c : ℝ) = (m : ℝ) * (d_r : ℝ) := by exact_mod_cast hbal
  rw [bscBIOSChannel_biosCapacity, sub_sub_cancel]
  constructor <;> intro h
  · have h1 := mul_lt_mul_of_pos_right h hdr_pos
    have h2 : (k : ℝ) * ((d_r : ℝ) * Real.qaryEntropyBase 2 p) <
        (k : ℝ) * ((d_c : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r)) := by
      calc (k : ℝ) * ((d_r : ℝ) * Real.qaryEntropyBase 2 p)
          = (k : ℝ) * Real.qaryEntropyBase 2 p * (d_r : ℝ) := by ring
        _ < (m : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r) * (d_r : ℝ) := h1
        _ = ((m : ℝ) * (d_r : ℝ)) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r) := by ring
        _ = (k : ℝ) * ((d_c : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r)) := by
            rw [← hbal_r]; ring
    exact lt_of_mul_lt_mul_left h2 hk_pos.le
  · have h1 := mul_lt_mul_of_pos_left h hk_pos
    have h2 : ((k : ℝ) * Real.qaryEntropyBase 2 p) * (d_r : ℝ) <
        ((m : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r)) * (d_r : ℝ) := by
      calc ((k : ℝ) * Real.qaryEntropyBase 2 p) * (d_r : ℝ)
          = (k : ℝ) * ((d_r : ℝ) * Real.qaryEntropyBase 2 p) := by ring
        _ < (k : ℝ) * ((d_c : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r)) := h1
        _ = ((k : ℝ) * (d_c : ℝ)) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r) := by ring
        _ = ((m : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb p d_r)) * (d_r : ℝ) := by
            rw [hbal_r]; ring
    exact lt_of_mul_lt_mul_right h2 hdr_pos.le

private lemma abs_log_one_sub_add_le {x : ℝ} (hx : |x| < 1) {n : ℕ} {err : ℝ}
    (herr : |x| ^ (n + 1) / (1 - |x|) ≤ err) :
    |Real.log (1 - x) + ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)| ≤ err := by
  have h := (Real.abs_log_sub_add_sum_range_le hx n).trans herr
  rwa [add_comm] at h

private lemma log_two_bounds :
    (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

private lemma log_three_bounds :
    (1.0986122885 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0986122888 :=
  ⟨Real.log_three_gt_d9, Real.log_three_lt_d9⟩

private lemma log_five_bounds :
    (1.6094379123 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.6094379126 :=
  ⟨Real.log_five_gt_d9, Real.log_five_lt_d9⟩

/-- Concrete threshold check for the `(3, 6)`-regular LDPC ensemble (Section IV-E, line 690):
eq. (38) holds at `p = 0.102` and fails at `p = 0.103`, locating the threshold near `0.102`. -/
theorem regular_3_6_ldpc_threshold_witness :
    (6 : ℝ) * Real.qaryEntropyBase 2 (102 / 1000) <
        (3 : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb (102 / 1000) 6) ∧
      (3 : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb (103 / 1000) 6) <
        (6 : ℝ) * Real.qaryEntropyBase 2 (103 / 1000) := by
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith [h2.1]
  have h10_lo : (2.3025850926 : ℝ) < Real.log 10 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [h2.1, h5.1]
  have h10_hi : Real.log 10 < 2.3025850934 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [h2.2, h5.2]
  have h910_lo : (-0.1053605164 : ℝ) < Real.log (9 / 10) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [h3.1, h10_hi]
  have h910_hi : Real.log (9 / 10) < -0.1053605150 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [h3.2, h10_lo]
  have h110_lo : (-2.3025850934 : ℝ) < Real.log (1 / 10) := by
    rw [one_div, Real.log_inv]; linarith [h10_hi]
  have h110_hi : Real.log (1 / 10) < -2.3025850926 := by
    rw [one_div, Real.log_inv]; linarith [h10_lo]
  have h38_lo : (-0.9808292539 : ℝ) < Real.log (3 / 8) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; linarith [h3.1, h2.2]
  have h38_hi : Real.log (3 / 8) < -0.9808292521 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; linarith [h3.2, h2.1]
  have h58_lo : (-0.4700036301 : ℝ) < Real.log (5 / 8) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; linarith [h5.1, h2.2]
  have h58_hi : Real.log (5 / 8) < -0.4700036283 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; linarith [h5.2, h2.1]
  have hp102_tail : |Real.log (1 - (-1 / 50 : ℝ)) +
      ∑ i ∈ Finset.range 3, (-1 / 50 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)| ≤ 1 / 5000000 :=
    abs_log_one_sub_add_le (by norm_num) (by norm_num)
  have hq102_tail : |Real.log (1 - (1 / 450 : ℝ)) +
      ∑ i ∈ Finset.range 2, (1 / 450 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)| ≤ 1 / 50000000 :=
    abs_log_one_sub_add_le (by norm_num) (by norm_num)
  have hr_tail : |Real.log (1 - (1 / 125 : ℝ)) +
      ∑ i ∈ Finset.range 3, (1 / 125 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)| ≤ 1 / 100000000 :=
    abs_log_one_sub_add_le (by norm_num) (by norm_num)
  have h1mr_tail : |Real.log (1 - (-3 / 625 : ℝ)) +
      ∑ i ∈ Finset.range 3, (-3 / 625 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)| ≤ 1 / 100000000 :=
    abs_log_one_sub_add_le (by norm_num) (by norm_num)
  have hp103_tail : |Real.log (1 - (-3 / 100 : ℝ)) +
      ∑ i ∈ Finset.range 4, (-3 / 100 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)| ≤ 1 / 10000000 :=
    abs_log_one_sub_add_le (by norm_num) (by norm_num)
  have hq103_tail : |Real.log (1 - (1 / 300 : ℝ)) +
      ∑ i ∈ Finset.range 2, (1 / 300 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)| ≤ 1 / 10000000 :=
    abs_log_one_sub_add_le (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    at hp102_tail hq102_tail hr_tail h1mr_tail hp103_tail hq103_tail
  have hlog_p102 : (-2.282783 : ℝ) ≤ Real.log (102 / 1000) := by
    have hs := abs_le.mp hp102_tail
    norm_num at hs
    rw [show (102 / 1000 : ℝ) = (1 / 10) * (1 - (-1 / 50 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [h110_lo, hs.1]
  have hlog_q102 : (-0.107587 : ℝ) ≤ Real.log (1 - (102 / 1000 : ℝ)) := by
    have hs := abs_le.mp hq102_tail
    norm_num at hs
    rw [show (1 - (102 / 1000 : ℝ)) = (9 / 10) * (1 - (1 / 450 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [h910_lo, hs.1]
  have hlog_r372 : Real.log (372 / 1000 : ℝ) ≤ -0.98886 := by
    have hs := abs_le.mp hr_tail
    norm_num at hs
    rw [show (372 / 1000 : ℝ) = (3 / 8) * (1 - (1 / 125 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [h38_hi, hs.2]
  have hlog_1mr372 : Real.log (1 - (372 / 1000 : ℝ)) ≤ -0.46521 := by
    have hs := abs_le.mp h1mr_tail
    norm_num at hs
    rw [show (1 - (372 / 1000 : ℝ)) = (5 / 8) * (1 - (-3 / 625 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [h58_hi, hs.2]
  have hlog_p103 : Real.log (103 / 1000 : ℝ) ≤ -2.27302 := by
    have hs := abs_le.mp hp103_tail
    norm_num at hs
    rw [show (103 / 1000 : ℝ) = (1 / 10) * (1 - (-3 / 100 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [h110_hi, hs.2]
  have hlog_q103 : Real.log (1 - (103 / 1000 : ℝ)) ≤ -0.10869 := by
    have hs := abs_le.mp hq103_tail
    norm_num at hs
    rw [show (1 - (103 / 1000 : ℝ)) = (9 / 10) * (1 - (1 / 300 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [h910_hi, hs.2]
  have hlog_38 : (-0.98083 : ℝ) ≤ Real.log (3 / 8) := by linarith
  have hlog_58 : (-0.470004 : ℝ) ≤ Real.log (1 - (3 / 8 : ℝ)) := by
    rw [show (1 - (3 / 8 : ℝ)) = 5 / 8 by norm_num]; linarith
  have hmono : StrictMonoOn (Real.qaryEntropyBase 2) (Set.Icc 0 (1 / 2)) := by
    rw [show (1 / 2 : ℝ) = 1 - 1 / ((2 : ℕ) : ℝ) by norm_num]
    exact Real.qaryEntropyBase_strictMonoOn (by decide)
  have hrho102_lt : (372 / 1000 : ℝ) < paritySuccessProb (102 / 1000) 6 := by
    rw [paritySuccessProb_def]; norm_num
  have hrho102_half : paritySuccessProb (102 / 1000) 6 ≤ 1 / 2 :=
    paritySuccessProb_le_half (by norm_num) 6
  have hrho103_lt : paritySuccessProb (103 / 1000) 6 < 3 / 8 := by
    rw [paritySuccessProb_def]; norm_num
  have hrho103_nn : 0 ≤ paritySuccessProb (103 / 1000) 6 :=
    paritySuccessProb_nonneg (by norm_num) (by norm_num) 6
  have hq2 : ∀ x : ℝ, Real.qaryEntropyBase 2 x =
      (-x * Real.log x - (1 - x) * Real.log (1 - x)) / Real.log 2 := fun x ↦ by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Real.logb]
    norm_num [Real.log_one]
    ring
  have hH_102_lt : (6 : ℝ) * Real.qaryEntropyBase 2 (102 / 1000) <
      (3 : ℝ) * Real.qaryEntropyBase 2 (372 / 1000) := by
    rw [hq2, hq2, mul_div_assoc', mul_div_assoc']
    exact div_lt_div_of_pos_right (by linarith) hlog2_pos
  have hH_103_lt : (3 : ℝ) * Real.qaryEntropyBase 2 (3 / 8) <
      (6 : ℝ) * Real.qaryEntropyBase 2 (103 / 1000) := by
    rw [hq2, hq2, mul_div_assoc', mul_div_assoc']
    exact div_lt_div_of_pos_right (by linarith) hlog2_pos
  refine ⟨hH_102_lt.trans (mul_lt_mul_of_pos_left (hmono ⟨by norm_num, by norm_num⟩
    ⟨by linarith, hrho102_half⟩ hrho102_lt) (by norm_num)), ?_⟩
  exact (mul_lt_mul_of_pos_left (hmono ⟨hrho103_nn, by linarith⟩
    ⟨by norm_num, by norm_num⟩ hrho103_lt) (by norm_num)).trans hH_103_lt

end RegularLDPCThreshold

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section JointWitness

/-- Joint intended-domain witness showing that the discrete BSC (`ε = 1 / 10`), continuous
BPSK-AWGN (`σ = 1`), bipartite assortativity matrices (`neutralBgmMatrix`, `p4BgmMatrix`,
`assortativeBgmMatrix`), BPC codes (`bpcCode`), and Theorems 1–5 + Corollary 1 are jointly
satisfied on genuine non-degenerate objects. -/
theorem intended_domain_joint_witness :
    let C_bsc := bscBIOSChannel (1 / 10) (by norm_num) (by norm_num)
    let C_awgn := bpskAwgnBIOSChannel 1 one_pos
    C_bsc.IsNondegenerate ∧ 0 < C_bsc.biosCapacity ∧
      C_awgn.IsNondegenerate ∧ 0 < C_awgn.biosCapacity ∧
      (0 < excessDegreeVar (bgmBipartiteGraph neutralBgmMatrix) ∧
        assortativityCoeff (bgmBipartiteGraph neutralBgmMatrix) = 0) ∧
      (assortativityCoeff (bgmBipartiteGraph p4BgmMatrix) < 0 ∧
        assortativityCoeff (bgmBipartiteGraph assortativeBgmMatrix) = 1) ∧
      (∃ k₁ : ℕ, ∀ k ≥ k₁, ∃ G₁ : Matrix (Fin k) (Fin (Nat.floor
          ((k : ℝ) * (1 - C_bsc.biosCapacity + 1 / 100) / (C_bsc.biosCapacity - 1 / 100))))
          (ZMod 2),
        frameErrorRate (C_bsc.blockMeasure (Fin (k + _)))
          (fun u y ↦ C_bsc.blockDensity (Fin.append u (u ᵥ* G₁)) y)
          (densityMLDecoder fun u y ↦ C_bsc.blockDensity (Fin.append u (u ᵥ* G₁)) y) ≤ 1 / 10 ∧
        matrixDensity G₁ ≤ 1 / 10 + 1 / 100) ∧
      (∃ k₂ : ℕ, ∀ k ≥ k₂, ∃ G₂ : Matrix (Fin k) (Fin (Nat.floor
          ((k : ℝ) * (1 - C_awgn.biosCapacity + 1 / 100)))) (ZMod 2),
        0 < k ∧ matrixDensity G₂ < 1 / 10 + 1 / 100 ∧
        C_awgn.biosCapacity - 1 / 100 ≤ (Module.finrank (ZMod 2) (bpcCode G₂) : ℝ) / k ∧
        frameErrorRate (C_awgn.blockMeasure (Fin k))
          (fun c : bpcCode G₂ ↦ C_awgn.blockDensity c.1)
          (densityMLDecoder fun c : bpcCode G₂ ↦ C_awgn.blockDensity c.1) ≤ 1 / 10) ∧
      ((∑ i : Fin 3, ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm
          ((Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) neutralBgmMatrix).row i)) / 1)) /
          (3 : ℝ) ≤
        bitErrorRate (C_awgn.blockMeasure (Fin (3 + 3)))
          (fun u y ↦ C_awgn.blockDensity (Fin.append u (u ᵥ* neutralBgmMatrix)) y)
          (densityMLDecoder fun u y ↦
            C_awgn.blockDensity (Fin.append u (u ᵥ* neutralBgmMatrix)) y)) ∧
      (1 - ∏ i : Fin (greedyOrthogonalRows neutralBgmMatrix).length,
          (1 - ProbabilityTheory.gaussianQ (Real.sqrt (hammingNorm
            ((Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) neutralBgmMatrix).row
              ((greedyOrthogonalRows neutralBgmMatrix)[i]))) / 1)) ≤
        frameErrorRate (C_awgn.blockMeasure (Fin 3 ⊕ Fin 3))
          (fun u y ↦ C_awgn.blockDensity
            (u ᵥ* Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) neutralBgmMatrix) y)
          (densityMLDecoder fun u y ↦ C_awgn.blockDensity
            (u ᵥ* Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) neutralBgmMatrix) y)) := by
  intro C_bsc C_awgn
  have hbsc_nd : C_bsc.IsNondegenerate :=
    (bscBIOSChannel_isNondegenerate_iff (1 / 10) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbsc_cap : 0 < C_bsc.biosCapacity := C_bsc.isNondegenerate_iff_biosCapacity_pos.mp hbsc_nd
  have hawgn_nd : C_awgn.IsNondegenerate := bpskAwgnBIOSChannel_isNondegenerate 1 one_pos
  have hawgn_cap : 0 < C_awgn.biosCapacity :=
    C_awgn.isNondegenerate_iff_biosCapacity_pos.mp hawgn_nd
  have h102_lt : (1 / 100 : ℝ) < C_bsc.biosCapacity := by
    have hlt := regular_3_6_ldpc_threshold_witness.1
    have hpos_rhs : 0 < (3 : ℝ) * Real.qaryEntropyBase 2 (paritySuccessProb (102 / 1000) 6) :=
      mul_pos (by norm_num) (Real.qaryEntropyBase_pos (by decide)
        (paritySuccessProb_pos (by norm_num) (by norm_num) (by decide))
        ((paritySuccessProb_le_half (by norm_num) 6).trans_lt (by norm_num)))
    have hq_110 : Real.qaryEntropyBase 2 (1 / 10 : ℝ) < Real.qaryEntropyBase 2 (102 / 1000) :=
      Real.qaryEntropyBase_strictMonoOn (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hq_ub : Real.qaryEntropyBase 2 (102 / 1000 : ℝ) < 1 / 2 := by
      have hle := Real.qaryEntropyBase_le_one (q := 2) (x := paritySuccessProb (102 / 1000) 6)
        (by decide) (paritySuccessProb_nonneg (ρ := 102 / 1000) (by norm_num) (by norm_num) 6)
        (paritySuccessProb_le_one (ρ := 102 / 1000) (by norm_num) (by norm_num) 6)
      linarith
    have hcap_eq : C_bsc.biosCapacity = 1 - Real.qaryEntropyBase 2 (1 / 10) :=
      bscBIOSChannel_biosCapacity (1 / 10) (by norm_num) (by norm_num)
    linarith
  obtain ⟨k₁, hk₁⟩ := main_theorem C_bsc (ρ := 1 / 10) (ε := 1 / 10) (δ := 1 / 100)
    (η := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h102_lt (by norm_num)
  obtain ⟨k₂, hk₂⟩ := bpc_capacity_achieving C_awgn (ρ := 1 / 10) (ε := 1 / 10) (δ := 1 / 100)
    (η := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdec_fin : Measurable (densityMLDecoder fun u y ↦
      C_awgn.blockDensity (Fin.append u (u ᵥ* neutralBgmMatrix)) y) :=
    measurable_densityMLDecoder _ fun u ↦ C_awgn.measurable_blockDensity _
  have hdec_sum : Measurable (densityMLDecoder fun u y ↦ C_awgn.blockDensity
      (u ᵥ* Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) neutralBgmMatrix) y) :=
    measurable_densityMLDecoder _ fun u ↦ C_awgn.measurable_blockDensity _
  refine ⟨hbsc_nd, hbsc_cap, hawgn_nd, hawgn_cap, assortativityCoeff_neutralBgmMatrix_eq_zero,
    ⟨assortativityCoeff_p4BgmMatrix_lt_zero.2, assortativityCoeff_assortativeBgmMatrix_eq_one.2⟩,
    ⟨k₁, fun k hk ↦ ?_⟩, ⟨k₂, hk₂⟩,
    theorem_BER_bound (by decide) neutralBgmMatrix 1 one_pos hdec_fin,
    theorem_FER_bound_greedy neutralBgmMatrix 1 one_pos hdec_sum⟩
  obtain ⟨G₁, hG₁_dens, _, hG₁_fer⟩ := hk₁ k hk
  exact ⟨G₁, hG₁_fer, hG₁_dens⟩

end JointWitness

end Papers.arxiv_2504_13731
end
