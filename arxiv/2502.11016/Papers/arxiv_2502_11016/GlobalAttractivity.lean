module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.EnvelopeFixedPoint

/-!
# Global Attractivity Criteria for Non-Autonomous Discrete-Time Hopfield Networks

Main global attractivity criteria for the zero state of non-autonomous discrete-time Hopfield neural
networks with time-varying leakage delays and unbounded distributed delays corresponding to
Theorem 3.4 of `arXiv:2502.11016v1`:

1. Vanishing of every nonnegative fixed point of a sublinear `(H6*)` activation-envelope operator
   governed by an M-matrix (`eq_zero_of_envelope_fixedPt_of_isMMatrix`), proved via the Fiedler–Pták
   weak sign-reversal characterization.
2. Global attractivity under `(H1)`–`(H5)`, `SatisfiesBoundedH6Star` (or `(H6)`), and
   `(mHat F G).IsMMatrix` (`tendsto_solution_zero_of_boundedH6Star`,
   `tendsto_norm_solution_zero_of_boundedH6Star`, `tendsto_solution_zero_of_h6`,
   `tendsto_norm_solution_zero_of_h6`).
3. Global attractivity under `(H1)`–`(H5)`, `(H6*)`, and singular permutation-irreducible
   M-matrix structure of `mPlus F G` (`tendsto_solution_zero_of_h6Star_singular_irreducible`,
   `tendsto_norm_solution_zero_of_h6Star_singular_irreducible`, plus a version without `(H1)`).
4. Forward time-shift operator `DiscreteHopfieldSystem.shift` and exact trajectory-shift invariance
   `DiscreteHopfieldSystem.solution_shift_add`.

## Main declarations

* `DiscreteHopfieldSystem.eq_zero_of_envelope_fixedPt_of_isMMatrix`
* `DiscreteHopfieldSystem.tendsto_solution_zero_of_boundedH6Star`
* `DiscreteHopfieldSystem.tendsto_norm_solution_zero_of_boundedH6Star`
* `DiscreteHopfieldSystem.tendsto_solution_zero_of_h6`
* `DiscreteHopfieldSystem.tendsto_norm_solution_zero_of_h6`
* `DiscreteHopfieldSystem.tendsto_solution_zero_of_h6Star_singular_irreducible`
* `DiscreteHopfieldSystem.tendsto_norm_solution_zero_of_h6Star_singular_irreducible`
* `DiscreteHopfieldSystem.tendsto_solution_zero_of_h6Star_singular_irreducible_no_h1`
* `DiscreteHopfieldSystem.shift`, `DiscreteHopfieldSystem.solution_shift_add`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 3, Theorem 3.4 (`\label{teo-principal}`, lines 541–599).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix Topology

namespace DiscreteHopfieldSystem

section GlobalAttractivity

variable {n P : ℕ}

/-- Any nonnegative vector `S : Fin n → ℝ` satisfying the sublinear activation-envelope fixed-point
system with weights `α < 1`, `wb ≥ 0`, `wc ≥ 0` under `(H6*)` must equal `0` whenever the
associated comparison matrix
`Matrix.diagonal (fun i ↦ 1 - α i) - Matrix.of (fun i j ↦ wc i j * G i j + ∑ p, wb i j p * F i j p)`
is an M-matrix. -/
theorem eq_zero_of_envelope_fixedPt_of_isMMatrix {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, α i < 1)
    {wb : Fin n → Fin n → Fin P → ℝ} (hwb : ∀ i j p, 0 ≤ wb i j p)
    {wc : Fin n → Fin n → ℝ} (hwc : ∀ i j, 0 ≤ wc i j)
    (h6s : sys.SatisfiesH6Star F G)
    (hM : (Matrix.diagonal (fun i ↦ 1 - α i) -
      Matrix.of fun i j ↦ wc i j * G i j + ∑ p : Fin P, wb i j p * F i j p).IsMMatrix)
    {S : Fin n → ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ i : Fin n, S i = (1 / (1 - α i)) * ∑ j : Fin n,
      (wc i j * activationEnvelope (sys.g i j) (S j) +
        ∑ p : Fin P, wb i j p * activationEnvelope (sys.f i j p) (S j))) :
    S = 0 := by
  obtain ⟨hf_h6s, hg_h6s⟩ := satisfiesH6Star_iff.mp h6s
  by_contra hSne
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ 1 - α i) -
      Matrix.of fun i j ↦ wc i j * G i j + ∑ p : Fin P, wb i j p * F i j p
  obtain ⟨i, hSi_ne, hi_nonneg⟩ := hM.isP0Matrix.exists_ne_zero_and_mul_mulVec_nonneg hSne
  have hSi_pos : 0 < S i := lt_of_le_of_ne (hS0 i) hSi_ne.symm
  have hAS_nonneg : 0 ≤ (A *ᵥ S) i := nonneg_of_mul_nonneg_right hi_nonneg hSi_pos
  have h1α : 0 < 1 - α i := sub_pos.mpr (hα i)
  let t : Fin n → ℝ := fun j ↦
    wc i j * activationEnvelope (sys.g i j) (S j) +
      ∑ p : Fin P, wb i j p * activationEnvelope (sys.f i j p) (S j)
  let u : Fin n → ℝ := fun j ↦ (wc i j * G i j + ∑ p : Fin P, wb i j p * F i j p) * S j
  have hsum_eq : (1 - α i) * S i = ∑ j : Fin n, t j := by
    have hSi_eq := hS i
    dsimp only [t]
    rw [hSi_eq, ← mul_assoc, mul_one_div_cancel h1α.ne', one_mul]
  have ht_le_u (j : Fin n) : t j ≤ u j := by
    dsimp only [t, u]
    have hg_le : wc i j * activationEnvelope (sys.g i j) (S j) ≤ wc i j * (G i j * S j) :=
      mul_le_mul_of_nonneg_left ((hg_h6s i j).activationEnvelope_le_mul (hS0 j)) (hwc i j)
    have hf_le : (∑ p : Fin P, wb i j p * activationEnvelope (sys.f i j p) (S j)) ≤
        ∑ p : Fin P, wb i j p * (F i j p * S j) :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
        ((hf_h6s i j p).activationEnvelope_le_mul (hS0 j)) (hwb i j p)
    have hrew : wc i j * (G i j * S j) + (∑ p : Fin P, wb i j p * (F i j p * S j)) =
        (wc i j * G i j + ∑ p : Fin P, wb i j p * F i j p) * S j := by
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    exact (add_le_add hg_le hf_le).trans_eq hrew
  have hpos_lhs : 0 < ∑ j : Fin n, t j := hsum_eq ▸ mul_pos h1α hSi_pos
  have hex_pos : ∃ j₀ : Fin n, 0 < t j₀ := by
    by_contra hall_nonpos
    push Not at hall_nonpos
    have hle0 : (∑ j : Fin n, t j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall_nonpos j
    linarith
  obtain ⟨j₀, hj₀_pos⟩ := hex_pos
  have hSj₀_pos : 0 < S j₀ := by
    rcases eq_or_lt_of_le (hS0 j₀) with h0 | hpos
    · exfalso
      have ht0 : t j₀ = 0 := by
        dsimp only [t]
        rw [Pi.zero_apply] at h0
        rw [← h0, activationEnvelope_zero (hg_h6s i j₀).apply_zero, mul_zero, zero_add]
        exact Finset.sum_eq_zero fun p _ ↦ by
          rw [activationEnvelope_zero (hf_h6s i j₀ p).apply_zero, mul_zero]
      linarith
    · exact hpos
  have hlt_j₀ : t j₀ < u j₀ := by
    dsimp only [t, u] at hj₀_pos ⊢
    have hrew : wc i j₀ * (G i j₀ * S j₀) + (∑ p : Fin P, wb i j₀ p * (F i j₀ p * S j₀)) =
        (wc i j₀ * G i j₀ + ∑ p : Fin P, wb i j₀ p * F i j₀ p) * S j₀ := by
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [← hrew]
    rcases lt_or_ge 0 (wc i j₀ * activationEnvelope (sys.g i j₀) (S j₀)) with hcg_pos | hcg_nonpos
    · have hwc_pos : 0 < wc i j₀ :=
        pos_of_mul_pos_left hcg_pos
          (activationEnvelope_nonneg (hg_h6s i j₀).continuous hSj₀_pos.le)
      have hcg_lt : wc i j₀ * activationEnvelope (sys.g i j₀) (S j₀) <
          wc i j₀ * (G i j₀ * S j₀) :=
        mul_lt_mul_of_pos_left ((hg_h6s i j₀).activationEnvelope_lt_mul hSj₀_pos) hwc_pos
      have hbf_le : (∑ p : Fin P, wb i j₀ p * activationEnvelope (sys.f i j₀ p) (S j₀)) ≤
          ∑ p : Fin P, wb i j₀ p * (F i j₀ p * S j₀) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          ((hf_h6s i j₀ p).activationEnvelope_le_mul hSj₀_pos.le) (hwb i j₀ p)
      exact add_lt_add_of_lt_of_le hcg_lt hbf_le
    · have hsum_bf_pos : 0 < ∑ p : Fin P, wb i j₀ p * activationEnvelope (sys.f i j₀ p) (S j₀) :=
        by linarith
      have hex_p : ∃ p₀ : Fin P,
          0 < wb i j₀ p₀ * activationEnvelope (sys.f i j₀ p₀) (S j₀) := by
        by_contra hp_nonpos
        push Not at hp_nonpos
        have hle0 := Finset.sum_nonpos fun p (_ : p ∈ Finset.univ) ↦ hp_nonpos p
        linarith
      obtain ⟨p₀, hp₀_pos⟩ := hex_p
      have hwb_pos : 0 < wb i j₀ p₀ :=
        pos_of_mul_pos_left hp₀_pos
          (activationEnvelope_nonneg (hf_h6s i j₀ p₀).continuous hSj₀_pos.le)
      have hbf_lt : (∑ p : Fin P, wb i j₀ p * activationEnvelope (sys.f i j₀ p) (S j₀)) <
          ∑ p : Fin P, wb i j₀ p * (F i j₀ p * S j₀) := by
        refine Finset.sum_lt_sum
          (fun p _ ↦ mul_le_mul_of_nonneg_left
            ((hf_h6s i j₀ p).activationEnvelope_le_mul hSj₀_pos.le) (hwb i j₀ p))
          ⟨p₀, Finset.mem_univ p₀,
            mul_lt_mul_of_pos_left ((hf_h6s i j₀ p₀).activationEnvelope_lt_mul hSj₀_pos) hwb_pos⟩
      have hcg_le : wc i j₀ * activationEnvelope (sys.g i j₀) (S j₀) ≤
          wc i j₀ * (G i j₀ * S j₀) :=
        mul_le_mul_of_nonneg_left ((hg_h6s i j₀).activationEnvelope_le_mul hSj₀_pos.le) (hwc i j₀)
      exact add_lt_add_of_le_of_lt hcg_le hbf_lt
  have hsum_lt : (∑ j : Fin n, t j) < ∑ j : Fin n, u j :=
    Finset.sum_lt_sum (fun j _ ↦ ht_le_u j) ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
  have hAS_eq : (A *ᵥ S) i = (1 - α i) * S i - ∑ j : Fin n, u j :=
    diag_sub_of_mulVec_apply α _ S i
  linarith

private lemma tendsto_solution_zero_of_limsup_nonpos {sys : DiscreteHopfieldSystem n P} {σ : ℕ}
    {ψ : PastHistory n} (hbdd : Bornology.IsBounded (Set.range (sys.solution σ ψ)))
    (hlim : ∀ i : Fin n,
      Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop ≤ 0) :
    Tendsto (fun m : ℕ ↦ sys.solution σ ψ (m : ℤ)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun m ↦
    hb.trans_le (abs_nonneg (sys.solution σ ψ (m : ℤ) i)), fun b hb ↦ ?_⟩
  exact Filter.eventually_lt_of_limsup_lt ((hlim i).trans_lt hb)
    (isBoundedUnder_abs_solution_of_isBounded_range hbdd i)

/-- Global attractivity in vector trajectory form under `(H1)`–`(H5)`,
`SatisfiesBoundedH6Star sys F G`, and `(sys.mHat F G).IsMMatrix`: for every initial time `σ : ℕ`
and bounded history `ψ : PastHistory n`, `sys.solution σ ψ (m : ℤ) → 0` as `m → ∞`. -/
theorem tendsto_solution_zero_of_boundedH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (hb6 : sys.SatisfiesBoundedH6Star F G)
    (hM : (sys.mHat F G).IsMMatrix) (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ sys.solution σ ψ (m : ℤ)) atTop (𝓝 0) := by
  have hbdd := sys.isBounded_range_solution_of_boundedH6Star h1 h3 h4 h5 hb6 σ ψ
  obtain ⟨S, hS0, hlim_le, hS_eq⟩ :=
    sys.exists_limsup_le_fixedPt_of_boundedH6Star h1 h2 h3 h4 h5 hb6 σ ψ
  have hM' : (Matrix.diagonal (fun i ↦ 1 - sys.aLimsup i) -
      Matrix.of fun i j ↦
        sys.cLimsup i j * G i j + ∑ p : Fin P, sys.bLimsup i j p * F i j p).IsMMatrix := by
    rwa [← sys.dHat_def, ← sys.mHat_def F G]
  have hS_zero : S = 0 := eq_zero_of_envelope_fixedPt_of_isMMatrix (fun i ↦ h1.aLimsup_lt_one i)
    h3.bLimsup_nonneg h3.cLimsup_nonneg (satisfiesBoundedH6Star_iff.mp hb6).1 hM' hS0 hS_eq
  exact tendsto_solution_zero_of_limsup_nonpos hbdd fun i ↦ (hlim_le i).trans_eq (by simp [hS_zero])

/-- Global attractivity in norm form under `(H1)`–`(H5)`, `SatisfiesBoundedH6Star sys F G`, and
`(sys.mHat F G).IsMMatrix`: `‖sys.solution σ ψ (m : ℤ)‖ → 0` as `m → ∞`. -/
theorem tendsto_norm_solution_zero_of_boundedH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (hb6 : sys.SatisfiesBoundedH6Star F G)
    (hM : (sys.mHat F G).IsMMatrix) (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ ‖sys.solution σ ψ (m : ℤ)‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (sys.tendsto_solution_zero_of_boundedH6Star h1 h2 h3 h4 h5 hb6 hM σ ψ)

/-- Global attractivity in vector trajectory form under `(H1)`–`(H6)` and
`(sys.mHat F G).IsMMatrix`: for every `σ : ℕ` and `ψ : PastHistory n`,
`sys.solution σ ψ (m : ℤ) → 0` as `m → ∞`. -/
theorem tendsto_solution_zero_of_h6 {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6 : sys.SatisfiesH6 F G) (hM : (sys.mHat F G).IsMMatrix)
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ sys.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  sys.tendsto_solution_zero_of_boundedH6Star h1 h2 h3 h4 h5 h6.satisfiesBoundedH6Star hM σ ψ

/-- Global attractivity in norm form under `(H1)`–`(H6)` and `(sys.mHat F G).IsMMatrix`: for every
`σ : ℕ` and `ψ : PastHistory n`, `‖sys.solution σ ψ (m : ℤ)‖ → 0` as `m → ∞`. -/
theorem tendsto_norm_solution_zero_of_h6 {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6 : sys.SatisfiesH6 F G) (hM : (sys.mHat F G).IsMMatrix)
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ ‖sys.solution σ ψ (m : ℤ)‖) atTop (𝓝 0) :=
  sys.tendsto_norm_solution_zero_of_boundedH6Star h1 h2 h3 h4 h5 h6.satisfiesBoundedH6Star hM σ ψ

/-- Global attractivity in vector trajectory form under `(H1)`–`(H5)`, `(H6*)`, and singular
permutation-irreducible M-matrix structure of `sys.mPlus F G`: for every `σ : ℕ` and
`ψ : PastHistory n`, `sys.solution σ ψ (m : ℤ) → 0` as `m → ∞`. -/
theorem tendsto_solution_zero_of_h6Star_singular_irreducible {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6s : sys.SatisfiesH6Star F G)
    (hsing : (sys.mPlus F G).IsSingularMMatrix) (hirr : IsPermIrreducible (sys.mPlus F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ sys.solution σ ψ (m : ℤ)) atTop (𝓝 0) := by
  have hbdd := sys.isBounded_range_solution_of_h6Star_singular_irreducible h3 h4 h5 h6s hsing hirr
    σ ψ
  obtain ⟨S, hS0, hlim_le, hS_eq⟩ :=
    sys.exists_limsup_le_fixedPt_of_h6Star_singular_irreducible h1 h2 h3 h4 h5 h6s hsing hirr σ ψ
  have hM' : (Matrix.diagonal (fun i ↦ 1 - sys.aSup i) -
      Matrix.of fun i j ↦
        sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p).IsMMatrix := by
    rw [← sys.dPlus_def, ← sys.mPlus_def F G]
    exact hsing.isMMatrix
  have hS_zero : S = 0 := eq_zero_of_envelope_fixedPt_of_isMMatrix (satisfiesH1_iff.mp h1)
    sys.bSup_nonneg sys.cSup_nonneg h6s hM' hS0 hS_eq
  exact tendsto_solution_zero_of_limsup_nonpos hbdd fun i ↦ (hlim_le i).trans_eq (by simp [hS_zero])

/-- Global attractivity in norm form under `(H1)`–`(H5)`, `(H6*)`, and singular
permutation-irreducible M-matrix structure of `sys.mPlus F G`: for every `σ : ℕ` and
`ψ : PastHistory n`, `‖sys.solution σ ψ (m : ℤ)‖ → 0` as `m → ∞`. -/
theorem tendsto_norm_solution_zero_of_h6Star_singular_irreducible {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6s : sys.SatisfiesH6Star F G)
    (hsing : (sys.mPlus F G).IsSingularMMatrix) (hirr : IsPermIrreducible (sys.mPlus F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ ‖sys.solution σ ψ (m : ℤ)‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (sys.tendsto_solution_zero_of_h6Star_singular_irreducible h1 h2 h3 h4 h5 h6s hsing hirr σ ψ)

/-- Global attractivity under `(H2)`–`(H5)`, `(H6*)`, and singular permutation-irreducible
M-matrix structure of `sys.mPlus F G`, automatically deriving `(H1)`. -/
theorem tendsto_solution_zero_of_h6Star_singular_irreducible_no_h1
    {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6s : sys.SatisfiesH6Star F G)
    (hsing : (sys.mPlus F G).IsSingularMMatrix) (hirr : IsPermIrreducible (sys.mPlus F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ sys.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  sys.tendsto_solution_zero_of_h6Star_singular_irreducible
    (h6s.satisfiesH1_of_isSingularMMatrix_mPlus hsing hirr) h2 h3 h4 h5 h6s hsing hirr σ ψ

/-- Shift the time-dependent parameters of `sys` forward by `k₀ : ℕ` steps (`m ↦ m + k₀`). -/
def shift (sys : DiscreteHopfieldSystem n P) (k₀ : ℕ)
    (ha : ∀ i m, |sys.a i (m + k₀)| < 1) : DiscreteHopfieldSystem n P where
  a i m := sys.a i (m + k₀)
  abs_a_lt_one := ha
  ν i m := sys.ν i (m + k₀)
  b i j p m := sys.b i j p (m + k₀)
  τ i j p m := sys.τ i j p (m + k₀)
  c i j m := sys.c i j (m + k₀)
  ζ := sys.ζ
  f := sys.f
  g := sys.g
  extInput i m := sys.extInput i (m + k₀)

/-- Shifting `sys` by `k₀` steps turns the trajectory `sys.solution (σ + k₀) ψ` into the
trajectory of `sys.shift k₀ ha` started at `σ` with initial slice at `(σ + k₀ : ℤ)`. -/
theorem solution_shift_add (sys : DiscreteHopfieldSystem n P) (k₀ σ : ℕ)
    (ha : ∀ i m, |sys.a i (m + k₀)| < 1) (ψ : PastHistory n) (t : ℤ) :
    (sys.shift k₀ ha).solution σ
      (historySlice (sys.solution (σ + k₀) ψ)
        (sys.isBoundedOnNonpos_solution (σ + k₀) ψ) ((σ + k₀ : ℕ) : ℤ)) t =
      sys.solution (σ + k₀) ψ (t + (k₀ : ℤ)) := by
  let sys' := sys.shift k₀ ha
  let x := sys.solution (σ + k₀) ψ
  let ψ₀ := historySlice x (sys.isBoundedOnNonpos_solution (σ + k₀) ψ) ((σ + k₀ : ℕ) : ℤ)
  have hstage : ∀ k : ℕ, ∀ s : ℤ, s ≤ ((σ + k : ℕ) : ℤ) →
      sys'.solution σ ψ₀ s = x (s + (k₀ : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs' : s ≤ (σ : ℤ) := by simpa using hs
      rw [sys'.solution_of_le σ ψ₀ hs', historySlice_apply]
      congr 1; push_cast; omega
    | succ k ih =>
      intro s hs
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact ih s (by push_cast at hlt ⊢; omega)
      · set m : ℕ := σ + k
        have hm : σ ≤ m := Nat.le_add_right σ k
        have hs_eq : ((σ + (k + 1) : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast [m]; omega
        have rhs_eq : ((m : ℤ) + 1) + (k₀ : ℤ) = ((m + k₀ : ℕ) : ℤ) + 1 := by
          push_cast [m]; omega
        rw [hs_eq, rhs_eq]; ext i
        dsimp only [x]
        rw [sys'.solution_step σ ψ₀ hm i,
          sys.solution_step (σ + k₀) ψ (by omega : σ + k₀ ≤ m + k₀) i]
        have hle_m : ∀ d : ℕ, (m : ℤ) - (d : ℤ) ≤ ((σ + k : ℕ) : ℤ) := fun d ↦ by
          push_cast [m]; omega
        have hidx (d : ℕ) : (m : ℤ) - (d : ℤ) + (k₀ : ℤ) = ((m + k₀ : ℕ) : ℤ) - (d : ℤ) := by
          push_cast; omega
        rw [ih _ (hle_m (sys'.ν i m)), hidx]
        refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) ?_) rfl
        · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by
            rw [ih _ (hle_m (sys'.τ i j p m)), hidx]; rfl
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          exact tsum_congr fun l ↦ by rw [ih _ (hle_m l), hidx]; rfl
  exact hstage (t - (σ : ℤ)).toNat t (by push_cast; omega)

end GlobalAttractivity

end DiscreteHopfieldSystem

end Papers.arxiv_2502_11016
