module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04967.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Combined-Power Envelope and Threshold Analysis (`arXiv:2506.04967v1`, Section 5 Part 1)

Formalizes the envelope definitions, threshold constants, local basin sets, Pohozaev manifold,
and **Lemmas 5.1--5.2** (lines 994--1120) of Alves, Ding, and Ji (`arXiv:2506.04967v1`) under
standard Lean axioms for `f(t) = μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t` with `0 < μ` and
`2 < q < 10 / 3 < p < 6`:

* Envelope `combinedEnvelope`, slice `combinedEnvelopeSlice`, constants `combinedRatio`,
  `combinedK`, `combinedMassThreshold` (`a₀ = (1 / (2 K)) ^ (3 / 4)`), radii `combinedRho` and
  `combinedRhoZero`, sets `ballZero`, `localBasin`, `localBasinBoundary`, value `localMinLevel`,
  and Pohozaev functional `combinedPohozaev` with `combinedPohozaevSet`.
* **Lemma 5.1**: `combinedEnvelopeSlice_apply_combinedRho`,
  `combinedEnvelopeSlice_max`.
* **Lemma 5.2**: `combinedEnvelope_nonneg_of_le`,
  `combinedEnvelope_pos_rhoZero`.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Envelope, threshold constants, local basin, and Pohozaev manifold -/

/-- The Gagliardo--Nirenberg lower-bound envelope `h(a, ρ)` on `S(a)` (line 1002). -/
def combinedEnvelope (μ q p a ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (μ / q) * gnConst q * ρ ^ (q * gnBeta q - 2) * a ^ ((1 - gnBeta q) * q) -
    (1 / p) * gnConst p * ρ ^ (p * gnBeta p - 2) * a ^ ((1 - gnBeta p) * p)

/-- Definitional unfolding lemma for `combinedEnvelope`. -/
theorem combinedEnvelope_def (μ q p a ρ : ℝ) :
    combinedEnvelope μ q p a ρ =
      (1 / 2 : ℝ) - (μ / q) * gnConst q * ρ ^ (q * gnBeta q - 2) * a ^ ((1 - gnBeta q) * q) -
        (1 / p) * gnConst p * ρ ^ (p * gnBeta p - 2) * a ^ ((1 - gnBeta p) * p) := by rfl

/-- The one-variable slice `g_a(ρ) := h(a, ρ)` for fixed `a > 0` (line 1004). -/
def combinedEnvelopeSlice (μ q p a ρ : ℝ) : ℝ := combinedEnvelope μ q p a ρ

/-- Definitional unfolding lemma for `combinedEnvelopeSlice`. -/
theorem combinedEnvelopeSlice_def (μ q p a ρ : ℝ) :
    combinedEnvelopeSlice μ q p a ρ = combinedEnvelope μ q p a ρ := by rfl

/-- Equation `\eqref{Eq-Phi>f}` (lines 994--1008): for `0 ≤ μ`, `2 < q ≤ p < 6`, `0 < a`, and
`u ∈ sphere a`, `combinedEnergy μ q p u ≥ combinedEnvelope μ q p a (homoNorm u) * homoNorm u ^ 2`
under standard Lean axioms. -/
theorem combinedEnergy_ge_envelope {μ q p a : ℝ} (hμ : 0 ≤ μ) (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    combinedEnvelope μ q p a (homoNorm u) * homoNorm u ^ 2 ≤ combinedEnergy μ q p u := by
  have hρ : 0 < homoNorm u := homoNorm_pos_of_ne_zero (ne_zero_of_mem_sphere ha hu)
  have hpow (r : ℝ) : homoNorm u ^ (r * gnBeta r - 2) * homoNorm u ^ 2 =
      homoNorm u ^ (r * gnBeta r) := by
    rw [← Real.rpow_natCast (homoNorm u) 2, ← Real.rpow_add hρ]; congr 1; push_cast; ring
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have h1 : (μ / q) * (∫ z : E₂, |u.val z| ^ q) ≤
      (μ / q) * gnConst q * homoNorm u ^ (q * gnBeta q - 2) *
        a ^ ((1 - gnBeta q) * q) * homoNorm u ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (gagliardo_nirenberg_of_mem_sphere ⟨hq.le, (hqp.trans_lt hp).le⟩ ha.le hu)
      (div_nonneg hμ hq_pos.le)).trans_eq (by rw [← hpow q]; ring)
  have h2 : (1 / p) * (∫ z : E₂, |u.val z| ^ p) ≤
      (1 / p) * gnConst p * homoNorm u ^ (p * gnBeta p - 2) *
        a ^ ((1 - gnBeta p) * p) * homoNorm u ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (gagliardo_nirenberg_of_mem_sphere ⟨(hq.trans_le hqp).le, hp.le⟩ ha.le hu)
      (one_div_pos.mpr hp_pos).le).trans_eq (by rw [← hpow p]; ring)
  rw [sq_homoNorm] at h1 h2
  rw [combinedEnergy_def, combinedEnvelope_def, sub_mul, sub_mul, sq_homoNorm]; linarith

/-- Base ratio `(-(q β_q - 2) / (p β_p - 2)) * (p μ / q) * (C_q / C_p)` in Lemma 5.1. -/
def combinedRatio (μ q p : ℝ) : ℝ :=
  (-(q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p)

/-- Definitional unfolding lemma for `combinedRatio`. -/
theorem combinedRatio_def (μ q p : ℝ) :
    combinedRatio μ q p =
      (-(q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p) := by rfl

/-- Constant `K > 0` in Lemma 5.1 (lines 1024--1034). -/
def combinedK (μ q p : ℝ) : ℝ :=
  (μ / q) * gnConst q *
      combinedRatio μ q p ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
    (1 / p) * gnConst p *
      combinedRatio μ q p ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q))

/-- Definitional unfolding lemma for `combinedK`. -/
theorem combinedK_def (μ q p : ℝ) :
    combinedK μ q p =
      (μ / q) * gnConst q *
          combinedRatio μ q p ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
        (1 / p) * gnConst p *
          combinedRatio μ q p ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) := by rfl

/-- Mass threshold `a₀ = (1 / (2 * K)) ^ (3 / 4) > 0` (`\eqref{eq-a0}`). -/
def combinedMassThreshold (μ q p : ℝ) : ℝ := (1 / (2 * combinedK μ q p)) ^ (3 / 4 : ℝ)

/-- Definitional unfolding lemma for `combinedMassThreshold`. -/
theorem combinedMassThreshold_def (μ q p : ℝ) :
    combinedMassThreshold μ q p = (1 / (2 * combinedK μ q p)) ^ (3 / 4 : ℝ) := by rfl

/-- Unique global maximizer `ρ_a` of `g_a` on `(0, ∞)` (`\eqref{eq-rho0}`, lines 1044--1048). -/
def combinedRho (μ q p a : ℝ) : ℝ :=
  combinedRatio μ q p ^ (1 / (p * gnBeta p - q * gnBeta q)) *
    a ^ (((1 - gnBeta q) * q - (1 - gnBeta p) * p) / (p * gnBeta p - q * gnBeta q))

/-- Definitional unfolding lemma for `combinedRho`. -/
theorem combinedRho_def (μ q p a : ℝ) :
    combinedRho μ q p a =
      combinedRatio μ q p ^ (1 / (p * gnBeta p - q * gnBeta q)) *
        a ^ (((1 - gnBeta q) * q - (1 - gnBeta p) * p) / (p * gnBeta p - q * gnBeta q)) := by rfl

/-- Reference basin radius `ρ₀ := ρ_{a₀} > 0` (line 1109). -/
def combinedRhoZero (μ q p : ℝ) : ℝ := combinedRho μ q p (combinedMassThreshold μ q p)

/-- Definitional unfolding lemma for `combinedRhoZero`. -/
theorem combinedRhoZero_def (μ q p : ℝ) :
    combinedRhoZero μ q p = combinedRho μ q p (combinedMassThreshold μ q p) := by rfl

/-- Homogeneous open ball `B_ρ = {u ∈ X : ‖u‖₀ < ρ}` (lines 1111--1115). -/
def ballZero (ρ : ℝ) : Set PlanarKPEnergy := {u : PlanarKPEnergy | homoNorm u < ρ}

/-- Definitional unfolding lemma for `ballZero`. -/
theorem ballZero_def (ρ : ℝ) : ballZero ρ = {u : PlanarKPEnergy | homoNorm u < ρ} := by rfl

/-- Membership characterization for `ballZero ρ`. -/
@[simp] theorem mem_ballZero_iff {ρ : ℝ} {u : PlanarKPEnergy} :
    u ∈ ballZero ρ ↔ homoNorm u < ρ := by rfl

/-- Local minimization basin `V(a) := S(a) ∩ B_{ρ₀}` (line 1111). -/
def localBasin (μ q p a : ℝ) : Set PlanarKPEnergy := sphere a ∩ ballZero (combinedRhoZero μ q p)

/-- Definitional unfolding lemma for `localBasin`. -/
theorem localBasin_def (μ q p a : ℝ) :
    localBasin μ q p a = sphere a ∩ ballZero (combinedRhoZero μ q p) := by rfl

/-- Membership characterization for `localBasin μ q p a`. -/
@[simp] theorem mem_localBasin_iff {μ q p a : ℝ} {u : PlanarKPEnergy} :
    u ∈ localBasin μ q p a ↔ u ∈ sphere a ∧ homoNorm u < combinedRhoZero μ q p := by rfl

/-- Boundary `∂V(a) := {u ∈ S(a) : ‖u‖₀ = ρ₀}` of `localBasin` in `sphere a` (line 1115). -/
def localBasinBoundary (μ q p a : ℝ) : Set PlanarKPEnergy :=
  {u ∈ sphere a | homoNorm u = combinedRhoZero μ q p}

/-- Definitional unfolding lemma for `localBasinBoundary`. -/
theorem localBasinBoundary_def (μ q p a : ℝ) :
    localBasinBoundary μ q p a = {u ∈ sphere a | homoNorm u = combinedRhoZero μ q p} := by rfl

/-- Membership characterization for `localBasinBoundary μ q p a`. -/
@[simp] theorem mem_localBasinBoundary_iff {μ q p a : ℝ} {u : PlanarKPEnergy} :
    u ∈ localBasinBoundary μ q p a ↔ u ∈ sphere a ∧ homoNorm u = combinedRhoZero μ q p := by rfl

/-- Local minimization level `m(a) := inf_{u ∈ V(a)} J_μ(u)` (line 1119). -/
def localMinLevel (μ q p a : ℝ) : ℝ := sInf (combinedEnergy μ q p '' localBasin μ q p a)

/-- Definitional unfolding lemma for `localMinLevel`. -/
theorem localMinLevel_def (μ q p a : ℝ) :
    localMinLevel μ q p a = sInf (combinedEnergy μ q p '' localBasin μ q p a) := by rfl

/-- Scaling-derivative Pohozaev functional `P_μ(u)` (`\eqref{Eq-psi_v}`, lines 1157--1164). -/
def combinedPohozaev (μ q p : ℝ) (u : PlanarKPEnergy) : ℝ :=
  (2 / 3 : ℝ) * homoNormSq u - (μ * (q - 2) / q) * (∫ z : E₂, |u.val z| ^ q) -
    ((p - 2) / p) * ∫ z : E₂, |u.val z| ^ p

/-- Definitional unfolding lemma for `combinedPohozaev`. -/
theorem combinedPohozaev_def (μ q p : ℝ) (u : PlanarKPEnergy) :
    combinedPohozaev μ q p u =
      (2 / 3 : ℝ) * homoNormSq u - (μ * (q - 2) / q) * (∫ z : E₂, |u.val z| ^ q) -
        ((p - 2) / p) * ∫ z : E₂, |u.val z| ^ p := by rfl

/-- Constrained Pohozaev manifold `𝒫_{μ, a} := {u ∈ S(a) : P_μ(u) = 0}` (line 1153). -/
def combinedPohozaevSet (μ q p a : ℝ) : Set PlanarKPEnergy :=
  {u ∈ sphere a | combinedPohozaev μ q p u = 0}

/-- Definitional unfolding lemma for `combinedPohozaevSet`. -/
theorem combinedPohozaevSet_def (μ q p a : ℝ) :
    combinedPohozaevSet μ q p a = {u ∈ sphere a | combinedPohozaev μ q p u = 0} := by rfl

/-- Membership characterization for `combinedPohozaevSet μ q p a`. -/
@[simp] theorem mem_combinedPohozaevSet_iff {μ q p a : ℝ} {u : PlanarKPEnergy} :
    u ∈ combinedPohozaevSet μ q p a ↔ u ∈ sphere a ∧ combinedPohozaev μ q p u = 0 := by rfl

/-! ### Lemma 5.1: Envelope maximization and threshold analysis -/

/-- Positivity `0 < combinedRatio μ q p` in the mixed regime `0 < μ`, `2 < q < 10 / 3 < p`. -/
theorem combinedRatio_pos {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) : 0 < combinedRatio μ q p := by
  have hqb := mul_gnBeta_lt_two_of_lt_ten_thirds (by linarith) hq
  have hpb := two_lt_mul_gnBeta_of_ten_thirds_lt hp10
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  rw [combinedRatio_def]
  exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (by positivity))
    (div_pos (gnConst_pos q) (gnConst_pos p))

/-- Positivity `0 < combinedK μ q p` in the mixed regime `0 < μ`, `2 < q < 10 / 3 < p`. -/
theorem combinedK_pos {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) : 0 < combinedK μ q p := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hR := combinedRatio_pos hμ hq2 hq hp10
  rw [combinedK_def]
  exact add_pos
    (mul_pos (mul_pos (div_pos hμ hq0) (gnConst_pos q)) (Real.rpow_pos_of_pos hR _))
    (mul_pos (mul_pos (one_div_pos.mpr hp0) (gnConst_pos p)) (Real.rpow_pos_of_pos hR _))

/-- Positivity `0 < combinedMassThreshold μ q p` in the mixed regime. -/
theorem combinedMassThreshold_pos {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) : 0 < combinedMassThreshold μ q p :=
  Real.rpow_pos_of_pos (one_div_pos.mpr (mul_pos two_pos (combinedK_pos hμ hq2 hq hp10))) _

/-- Algebraic simplification showing the exponent of `a` in `combinedRho` equals `1 / 3`. -/
theorem combinedRho_eq {μ q p a : ℝ} (hq0 : q ≠ 0) (hp0 : p ≠ 0) (hqp : q ≠ p) :
    combinedRho μ q p a =
      combinedRatio μ q p ^ (1 / (p * gnBeta p - q * gnBeta q)) * a ^ (1 / 3 : ℝ) := by
  rw [combinedRho_def]; congr 2
  rw [one_sub_gnBeta_mul hq0, one_sub_gnBeta_mul hp0, mul_gnBeta hp0, mul_gnBeta hq0]
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hqp.symm
  calc ((6 - q) / 2 - (6 - p) / 2) / ((3 * p - 6) / 2 - (3 * q - 6) / 2)
      = ((p - q) / 2) / (3 * (p - q) / 2) := by ring_nf
    _ = 1 / 3 := by field_simp [hsub]

/-- Positivity `0 < combinedRho μ q p a` for `0 < a` in the mixed regime. -/
theorem combinedRho_pos {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (ha : 0 < a) : 0 < combinedRho μ q p a :=
  mul_pos (Real.rpow_pos_of_pos (combinedRatio_pos hμ hq2 hq hp10) _) (Real.rpow_pos_of_pos ha _)

/-- Positivity `0 < combinedRhoZero μ q p` in the mixed regime. -/
theorem combinedRhoZero_pos {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) : 0 < combinedRhoZero μ q p :=
  combinedRho_pos hμ hq2 hq hp10 (combinedMassThreshold_pos hμ hq2 hq hp10)

private lemma gnBeta_diff_pos {q p : ℝ} (hq0 : 0 < q) (hq : q < 10 / 3) (hp10 : 10 / 3 < p) :
    0 < p * gnBeta p - q * gnBeta q := by
  linarith [mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq, two_lt_mul_gnBeta_of_ten_thirds_lt hp10]

private lemma third_mul_gnBeta_add_eq {r : ℝ} (hr0 : r ≠ 0) :
    (1 / 3 : ℝ) * (r * gnBeta r - 2) + (1 - gnBeta r) * r = 4 / 3 := by
  rw [mul_gnBeta hr0, one_sub_gnBeta_mul hr0]; ring

/-- Derivative of `ρ ↦ combinedEnvelopeSlice μ q p a ρ` on `(0, ∞)`. -/
theorem hasDerivAt_combinedEnvelopeSlice {μ q p a ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (combinedEnvelopeSlice μ q p a)
      (-(q * gnBeta q - 2) * (μ / q) * gnConst q * a ^ ((1 - gnBeta q) * q) *
          ρ ^ (q * gnBeta q - 3) -
        (p * gnBeta p - 2) * (1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p) *
          ρ ^ (p * gnBeta p - 3)) ρ := by
  have hd (s c : ℝ) : HasDerivAt (fun x : ℝ ↦ c * x ^ s) (s * c * ρ ^ (s - 1)) ρ :=
    ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hρ.ne')).const_mul c).congr_deriv (by ring)
  have hfun : combinedEnvelopeSlice μ q p a = fun x : ℝ ↦
      (1 / 2 : ℝ) - ((μ / q) * gnConst q * a ^ ((1 - gnBeta q) * q)) * x ^ (q * gnBeta q - 2) -
        ((1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p)) * x ^ (p * gnBeta p - 2) := by
    ext x; rw [combinedEnvelopeSlice_def, combinedEnvelope_def]; ring
  rw [hfun]
  refine (((hasDerivAt_const ρ (1 / 2 : ℝ)).sub (hd _ _)).sub (hd _ _)).congr_deriv ?_
  rw [show q * gnBeta q - 2 - 1 = q * gnBeta q - 3 by ring,
    show p * gnBeta p - 2 - 1 = p * gnBeta p - 3 by ring]; ring

private lemma combinedEnvelopeSlice_strictMono_strictAnti {μ q p a : ℝ} (hμ : 0 < μ)
    (hq2 : 2 < q) (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (ha : 0 < a) :
    StrictMonoOn (combinedEnvelopeSlice μ q p a) (Ioc 0 (combinedRho μ q p a)) ∧
      StrictAntiOn (combinedEnvelopeSlice μ q p a) (Ici (combinedRho μ q p a)) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hΔ : 0 < p * gnBeta p - q * gnBeta q := gnBeta_diff_pos hq0 hq hp10
  have hqb : q * gnBeta q < 2 := mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq
  have hpb : 2 < p * gnBeta p := two_lt_mul_gnBeta_of_ten_thirds_lt hp10
  have hρa : 0 < combinedRho μ q p a := combinedRho_pos hμ hq2 hq hp10 ha
  have hcont_pos : ContinuousOn (combinedEnvelopeSlice μ q p a) (Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_combinedEnvelopeSlice hx).continuousAt.continuousWithinAt
  let A : ℝ := -(q * gnBeta q - 2) * (μ / q) * gnConst q * a ^ ((1 - gnBeta q) * q)
  let B : ℝ := (p * gnBeta p - 2) * (1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p)
  have hB : 0 < B := mul_pos (mul_pos (mul_pos (by linarith) (one_div_pos.mpr hp0))
    (gnConst_pos p)) (Real.rpow_pos_of_pos ha _)
  have hρa_pow : (combinedRho μ q p a) ^ (p * gnBeta p - q * gnBeta q) = A / B := by
    rw [combinedRho_def, Real.mul_rpow (Real.rpow_nonneg (combinedRatio_pos hμ hq2 hq hp10).le _)
      (Real.rpow_nonneg ha.le _), ← Real.rpow_mul (combinedRatio_pos hμ hq2 hq hp10).le,
      ← Real.rpow_mul ha.le, one_div_mul_cancel hΔ.ne', div_mul_cancel₀ _ hΔ.ne',
      Real.rpow_one, Real.rpow_sub ha, combinedRatio_def]
    dsimp only [A, B]
    have hpb2 : p * gnBeta p - 2 ≠ 0 := by linarith
    field_simp [hq0.ne', hp0.ne', (gnConst_pos p).ne', (Real.rpow_pos_of_pos ha _).ne', hpb2]
  have hderiv_fac (x : ℝ) (hx : 0 < x) : deriv (combinedEnvelopeSlice μ q p a) x =
      x ^ (q * gnBeta q - 3) * B *
        ((combinedRho μ q p a) ^ (p * gnBeta p - q * gnBeta q) -
          x ^ (p * gnBeta p - q * gnBeta q)) := by
    rw [(hasDerivAt_combinedEnvelopeSlice hx).deriv, hρa_pow,
      show x ^ (p * gnBeta p - 3) = x ^ (q * gnBeta q - 3) * x ^ (p * gnBeta p - q * gnBeta q) by
        rw [← Real.rpow_add hx]; congr 1; ring]
    change A * x ^ (q * gnBeta q - 3) -
        B * (x ^ (q * gnBeta q - 3) * x ^ (p * gnBeta p - q * gnBeta q)) = _
    field_simp [hB.ne']
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioc 0 _) (hcont_pos.mono Ioc_subset_Ioi_self) ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) (hcont_pos.mono fun _ hx ↦ hρa.trans_le hx) ?_⟩
  · intro x hx; rw [interior_Ioc] at hx; rw [hderiv_fac x hx.1]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) hB)
      (sub_pos.mpr (Real.rpow_lt_rpow hx.1.le hx.2 hΔ))
  · intro x hx; rw [interior_Ici] at hx; rw [hderiv_fac x (hρa.trans hx)]
    exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos (hρa.trans hx) _) hB)
      (sub_neg.mpr (Real.rpow_lt_rpow hρa.le hx hΔ))

/-- Explicit value `g_a(ρ_a) = 1 / 2 - K * a ^ (4 / 3)` at the maximizer `ρ_a` (Lemma 5.1). -/
theorem combinedEnvelopeSlice_apply_combinedRho {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (ha : 0 < a) :
    combinedEnvelopeSlice μ q p a (combinedRho μ q p a) =
      (1 / 2 : ℝ) - combinedK μ q p * a ^ (4 / 3 : ℝ) := by
  have hq0 : q ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hqp : q ≠ p := by linarith
  have hR := combinedRatio_pos hμ hq2 hq hp10
  have hterm (r : ℝ) (hr0 : r ≠ 0) :
      (combinedRho μ q p a) ^ (r * gnBeta r - 2) * a ^ ((1 - gnBeta r) * r) =
        combinedRatio μ q p ^ ((r * gnBeta r - 2) / (p * gnBeta p - q * gnBeta q)) *
          a ^ (4 / 3 : ℝ) := by
    rw [combinedRho_eq hq0 hp0 hqp, Real.mul_rpow (Real.rpow_nonneg hR.le _)
      (Real.rpow_nonneg ha.le _), ← Real.rpow_mul hR.le, ← Real.rpow_mul ha.le, mul_assoc,
      ← Real.rpow_add ha, one_div_mul_eq_div, third_mul_gnBeta_add_eq hr0]
  rw [combinedEnvelopeSlice_def, combinedEnvelope_def, combinedK_def,
    mul_assoc ((μ / q) * gnConst q), hterm q hq0, mul_assoc ((1 / p) * gnConst p), hterm p hp0]
  ring

/-- **Lemma 5.1** (`\label{lem5-g}`, lines 1009--1087): for every `a > 0`, `combinedRho μ q p a` is
the unique global maximizer of `combinedEnvelopeSlice μ q p a` on `(0, ∞)`, with maximum value
`1 / 2 - combinedK μ q p * a ^ (4 / 3)`, which is `> 0`, `= 0`, or `< 0` according as `a < a₀`,
`a = a₀`, or `a > a₀` (`a₀ = combinedMassThreshold μ q p`) under standard Lean axioms. -/
theorem combinedEnvelopeSlice_max {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (ha : 0 < a) :
    let ρ_a := combinedRho μ q p a
    let m_val := combinedEnvelopeSlice μ q p a ρ_a
    IsGreatest (combinedEnvelopeSlice μ q p a '' Ioi 0) m_val ∧
      (∀ ρ > 0, ρ ≠ ρ_a → combinedEnvelopeSlice μ q p a ρ < m_val) ∧
      m_val = (1 / 2 : ℝ) - combinedK μ q p * a ^ (4 / 3 : ℝ) ∧
      (0 < m_val ↔ a < combinedMassThreshold μ q p) ∧
      (m_val = 0 ↔ a = combinedMassThreshold μ q p) ∧
      (m_val < 0 ↔ combinedMassThreshold μ q p < a) := by
  intro ρ_a m_val
  have hρa : 0 < ρ_a := combinedRho_pos hμ hq2 hq hp10 ha
  obtain ⟨hmono, hanti⟩ := combinedEnvelopeSlice_strictMono_strictAnti hμ hq2 hq hp10 ha
  have hstrict : ∀ ρ > 0, ρ ≠ ρ_a → combinedEnvelopeSlice μ q p a ρ < m_val := fun ρ hρ hne ↦
    (lt_or_gt_of_ne hne).elim (fun hlt ↦ hmono ⟨hρ, hlt.le⟩ ⟨hρa, le_rfl⟩ hlt)
      (fun hgt ↦ hanti le_rfl hgt.le hgt)
  have hgreat : IsGreatest (combinedEnvelopeSlice μ q p a '' Ioi 0) m_val :=
    ⟨⟨ρ_a, hρa, rfl⟩, by
      rintro _ ⟨ρ, hρ, rfl⟩
      exact (eq_or_ne ρ ρ_a).elim (fun h ↦ by rw [h]) (fun h ↦ (hstrict ρ hρ h).le)⟩
  have hval := combinedEnvelopeSlice_apply_combinedRho hμ hq2 hq hp10 ha
  have hK := combinedK_pos hμ hq2 hq hp10
  have ha0_pos := combinedMassThreshold_pos hμ hq2 hq hp10
  have ha0_pow : (combinedMassThreshold μ q p) ^ (4 / 3 : ℝ) = 1 / (2 * combinedK μ q p) := by
    rw [combinedMassThreshold_def, ← Real.rpow_mul (by positivity)]; norm_num
  have hm_eq : m_val = combinedK μ q p *
      ((combinedMassThreshold μ q p) ^ (4 / 3 : ℝ) - a ^ (4 / 3 : ℝ)) := by
    dsimp only [m_val, ρ_a]; rw [hval, ha0_pow]; field_simp [hK.ne']
  have hpow_lt := Real.rpow_lt_rpow_iff ha.le ha0_pos.le (by norm_num : (0 : ℝ) < 4 / 3)
  have hpow_gt := Real.rpow_lt_rpow_iff ha0_pos.le ha.le (by norm_num : (0 : ℝ) < 4 / 3)
  refine ⟨hgreat, hstrict, hval, ?_, ?_, ?_⟩
  · rw [hm_eq, mul_pos_iff_of_pos_left hK, sub_pos, hpow_lt]
  · rw [hm_eq, mul_eq_zero, or_iff_right hK.ne', sub_eq_zero]
    exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hlt ↦ (hpow_gt.mpr hlt).ne h)
        (not_lt.mp fun hlt ↦ (hpow_lt.mpr hlt).ne h.symm), fun h ↦ by rw [h]⟩
  · rw [hm_eq, ← hpow_gt]
    exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hK.le),
      fun h ↦ mul_neg_of_pos_of_neg hK (sub_neg.mpr h)⟩

/-! ### Lemma 5.2: Monotonicity and quasi-concavity of the envelope -/

private lemma combinedEnvelope_ge_min_on_Icc {μ q p a ρ₁ ρ₂ ρ : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (ha : 0 < a) (hρ₁ : 0 < ρ₁) (hρ : ρ ∈ Icc ρ₁ ρ₂) :
    min (combinedEnvelope μ q p a ρ₁) (combinedEnvelope μ q p a ρ₂) ≤
      combinedEnvelope μ q p a ρ := by
  obtain ⟨hmono, hanti⟩ := combinedEnvelopeSlice_strictMono_strictAnti hμ hq2 hq hp10 ha
  exact (le_total ρ (combinedRho μ q p a)).elim
    (fun hle ↦ (min_le_left _ _).trans
      (hmono.monotoneOn ⟨hρ₁, hρ.1.trans hle⟩ ⟨hρ₁.trans_le hρ.1, hle⟩ hρ.1))
    (fun hge ↦ (min_le_right _ _).trans (hanti.antitoneOn hge (hge.trans hρ.2) hρ.2))

/-- **Lemma 5.2** (`\label{lem5-f}`, lines 1088--1108): if `(a₁, ρ₁) ∈ (0, ∞) × (0, ∞)` satisfies
`0 ≤ h(a₁, ρ₁)`, then for every `a₂ ∈ (0, a₁]` and `ρ₂ ∈ [(a₂ / a₁) * ρ₁, ρ₁]`, `0 ≤ h(a₂, ρ₂)`
under standard Lean axioms. -/
theorem combinedEnvelope_nonneg_of_le {μ q p a₁ ρ₁ a₂ ρ₂ : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha₁ : 0 < a₁) (hρ₁ : 0 < ρ₁)
    (hh₁ : 0 ≤ combinedEnvelope μ q p a₁ ρ₁) (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁)
    (hρ₂ : ρ₂ ∈ Icc ((a₂ / a₁) * ρ₁) ρ₁) :
    0 ≤ combinedEnvelope μ q p a₂ ρ₂ := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hexp_q : 0 ≤ (1 - gnBeta q) * q := by rw [one_sub_gnBeta_mul hq0.ne']; linarith
  have hexp_p : 0 ≤ (1 - gnBeta p) * p := by rw [one_sub_gnBeta_mul hp0.ne']; linarith
  have hright : combinedEnvelope μ q p a₁ ρ₁ ≤ combinedEnvelope μ q p a₂ ρ₁ := by
    have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha₂.le ha₂₁ hexp_q)
      (mul_nonneg (mul_nonneg (div_nonneg hμ.le hq0.le) (gnConst_pos q).le)
        (Real.rpow_nonneg hρ₁.le (q * gnBeta q - 2)))
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha₂.le ha₂₁ hexp_p)
      (mul_nonneg (mul_nonneg (one_div_pos.mpr hp0).le (gnConst_pos p).le)
        (Real.rpow_nonneg hρ₁.le (p * gnBeta p - 2)))
    rw [combinedEnvelope_def, combinedEnvelope_def]; linarith
  have hleft : combinedEnvelope μ q p a₁ ρ₁ ≤ combinedEnvelope μ q p a₂ ((a₂ / a₁) * ρ₁) := by
    let θ : ℝ := a₂ / a₁
    have hθ0 : 0 < θ := div_pos ha₂ ha₁
    have hscale (r : ℝ) (hr2 : 2 < r) :
        (θ * ρ₁) ^ (r * gnBeta r - 2) * a₂ ^ ((1 - gnBeta r) * r) ≤
          ρ₁ ^ (r * gnBeta r - 2) * a₁ ^ ((1 - gnBeta r) * r) := by
      have hid : (θ * ρ₁) ^ (r * gnBeta r - 2) * (θ * a₁) ^ ((1 - gnBeta r) * r) =
          θ ^ (r - 2) * (ρ₁ ^ (r * gnBeta r - 2) * a₁ ^ ((1 - gnBeta r) * r)) := by
        rw [Real.mul_rpow hθ0.le hρ₁.le, Real.mul_rpow hθ0.le ha₁.le,
          show θ ^ (r * gnBeta r - 2) * ρ₁ ^ (r * gnBeta r - 2) *
              (θ ^ ((1 - gnBeta r) * r) * a₁ ^ ((1 - gnBeta r) * r)) =
            (θ ^ (r * gnBeta r - 2) * θ ^ ((1 - gnBeta r) * r)) *
              (ρ₁ ^ (r * gnBeta r - 2) * a₁ ^ ((1 - gnBeta r) * r)) by ring,
          ← Real.rpow_add hθ0]; congr 2; ring
      rw [show a₂ = θ * a₁ from (div_mul_cancel₀ a₂ ha₁.ne').symm, hid]
      exact mul_le_of_le_one_left
        (mul_nonneg (Real.rpow_nonneg hρ₁.le _) (Real.rpow_nonneg ha₁.le _))
        (Real.rpow_le_one hθ0.le ((div_le_one ha₁).mpr ha₂₁) (by linarith))
    have h1 := mul_le_mul_of_nonneg_left (hscale q hq2)
      (mul_nonneg (div_nonneg hμ.le hq0.le) (gnConst_pos q).le)
    have h2 := mul_le_mul_of_nonneg_left (hscale p (by linarith))
      (mul_nonneg (one_div_pos.mpr hp0).le (gnConst_pos p).le)
    dsimp only [θ] at h1 h2; rw [← mul_assoc, ← mul_assoc] at h1 h2
    rw [combinedEnvelope_def, combinedEnvelope_def]; linarith
  exact (le_min (hh₁.trans hleft) (hh₁.trans hright)).trans
    (combinedEnvelope_ge_min_on_Icc hμ hq2 hq hp10 ha₂ (mul_pos (div_pos ha₂ ha₁) hρ₁) hρ₂)

/-- Strict positivity `0 < h(a, ρ₀)` for `a ∈ (0, combinedMassThreshold μ q p)` (line 1109). -/
theorem combinedEnvelope_pos_rhoZero {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) :
    0 < combinedEnvelope μ q p a (combinedRhoZero μ q p) := by
  have ha0_pos := combinedMassThreshold_pos hμ hq2 hq hp10
  have hρ0_pos := combinedRhoZero_pos hμ hq2 hq hp10
  have hh0 : combinedEnvelope μ q p (combinedMassThreshold μ q p) (combinedRhoZero μ q p) = 0 :=
    (combinedEnvelopeSlice_max hμ hq2 hq hp10 ha0_pos).2.2.2.2.1.mpr rfl
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hexp_q : 0 < (1 - gnBeta q) * q := by rw [one_sub_gnBeta_mul hq0.ne']; linarith
  have hexp_p : 0 < (1 - gnBeta p) * p := by rw [one_sub_gnBeta_mul hp0.ne']; linarith
  have h1 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.1.le ha.2 hexp_q)
    (mul_pos (mul_pos (div_pos hμ hq0) (gnConst_pos q))
      (Real.rpow_pos_of_pos hρ0_pos (q * gnBeta q - 2)))
  have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.1.le ha.2 hexp_p)
    (mul_pos (mul_pos (one_div_pos.mpr hp0) (gnConst_pos p))
      (Real.rpow_pos_of_pos hρ0_pos (p * gnBeta p - 2)))
  rw [← hh0, combinedEnvelope_def, combinedEnvelope_def]; linarith

end Papers.arxiv_2506_04967
