module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.AuxiliaryIndex
public import Papers.arxiv_2511_08171.ResolverStability

/-!
# `C_λ` Calibration, `L^p` Monotonicity, and Repaired Stabilized Resolver

Formalizes the calibration constant `C_λ` enforcing `λ_{0,p} = 1` (`main.tex` L485, L781), the
`L^{p*}` antitonicity and `λ_{k,p}` monotonicity remarks (`main.tex` L616--620), the repaired
auxiliary-index stabilized resolver `stabilizedResolverRep`, automatic positivity preservation for
coarse DFP updates (`stabilizedResolver_pos_of_coarse`), and the repaired uniform spectral stability
theorem `thm1_repaired_auxiliary` / `thm1_repaired_of_hrGramian_ne_zero`.

## Main declarations

* `Papers.«arxiv-2511.08171».calibrateCLam`, `Papers.«arxiv-2511.08171».calibrateCLam_pos`,
  `Papers.«arxiv-2511.08171».resolverDamping_calibrateCLam_eq_one`: initial damping calibration
  `λ_{0,p} = 1`.
* `Papers.«arxiv-2511.08171».normalizedStabilizerLpStar_sq_anti`,
  `Papers.«arxiv-2511.08171».resolverDamping_mono_of_le`: `p`-monotonicity of the normalized
  `L^{p*}` stabilizer norm squared and damping factor `λ_{k,p}`.
* `Papers.«arxiv-2511.08171».auxEtaOfResolver`, `Papers.«arxiv-2511.08171».stabilizedResolverRep`,
  `Papers.«arxiv-2511.08171».stabilizedResolver_pos_of_coarse`,
  `Papers.«arxiv-2511.08171».thm1_repaired_auxiliary`,
  `Papers.«arxiv-2511.08171».thm1_repaired_of_hrGramian_ne_zero`: repaired stabilized resolver,
  coarse DFP positivity preservation, and uniform spectral boundedness (`eqn19`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.3
(`eqn19`, `eqn24`, `eqn25`, `eqn26`, `eqn30`, `eqn33`, `thm1`, L485, L616--620) and Section 5
(`alg1`, L781), combining the `auxEtaWeightRep` safeguard repair and coarse-invariance condition
into `thm1_repaired_auxiliary` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: `C_λ` Calibration (`λ_{0,p} = 1`) and `L^p` Monotonicity -/

section CalibrationAndLpMonotonicity

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Calibration constant `C_λ` chosen from `(ζ₁, η₁, r₁)` so that `λ_{0,p} = 1`. -/
def calibrateCLam (Ω : Opens (Euclid d)) (scheme : UpdateScheme) (p pstar : ℝ≥0∞)
    (ζ₁ : StrongDual ℝ (LinftySpace Ω)) (η₁ r₁ : LinftySpace Ω) : ℝ :=
  (resolverDamping Ω scheme p pstar 1 ζ₁ η₁ r₁)⁻¹

/-- Definitional unfolding of `calibrateCLam`. -/
theorem calibrateCLam_def (Ω : Opens (Euclid d)) (scheme : UpdateScheme) (p pstar : ℝ≥0∞)
    (ζ₁ : StrongDual ℝ (LinftySpace Ω)) (η₁ r₁ : LinftySpace Ω) :
    calibrateCLam Ω scheme p pstar ζ₁ η₁ r₁ =
      (resolverDamping Ω scheme p pstar 1 ζ₁ η₁ r₁)⁻¹ := by rfl

/-- Scaling linearity of `resolverDamping` with respect to the normalization factor `cLam`. -/
theorem resolverDamping_smul_cLam (Ω : Opens (Euclid d)) (scheme : UpdateScheme)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    resolverDamping Ω scheme p pstar cLam ζhat ηhat r =
      cLam * resolverDamping Ω scheme p pstar 1 ζhat ηhat r := by
  cases scheme <;> simp only [resolverDamping_def, dfpDamping_def, bfgDamping_def] <;> ring

private lemma eLpNorm_pos_of_ne_zero {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) {g : LinftySpace Ω} (hg : g ≠ 0) :
    0 < (eLpNorm (⇑g) p (VolMeasure Ω)).toReal :=
  ENNReal.toReal_pos
    (fun h0 ↦ hg (Lp.ext (((eLpNorm_eq_zero_iff hp0).mp h0).trans
      (Lp.coeFn_zero ℝ ∞ (VolMeasure Ω)).symm)))
    (eLpNorm_lt_top_of_mem_linftySpace hfin g p).ne

/-- Positivity of the unit-normalized damping `resolverDamping ... 1 ζ₁ η₁ r₁` whenever `p ≠ 0`,
`Ω` has positive finite volume, `0 < ⟨ζ₁, η₁⟩`, `(scheme = .dfp → 0 < ⟨ζ₁, r₁⟩)`, and
`⟨ζ₁, η₁⟩ ≠ ⟨ζ₁, r₁⟩`. -/
theorem unitDamping_pos (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (hposV : 0 < (VolMeasure Ω Set.univ).toReal) (scheme : UpdateScheme) {p pstar : ℝ≥0∞}
    (hp0 : p ≠ 0) {ζ₁ : StrongDual ℝ (LinftySpace Ω)} {η₁ r₁ : LinftySpace Ω}
    (hpos_eta : 0 < ζ₁ η₁) (hpos_r : scheme = .dfp → 0 < ζ₁ r₁)
    (hne_pair : ζ₁ η₁ ≠ ζ₁ r₁) :
    0 < resolverDamping Ω scheme p pstar 1 ζ₁ η₁ r₁ := by
  have hVpow : 0 < (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) :=
    Real.rpow_pos_of_pos hposV _
  cases hs : scheme with
  | dfp =>
    rw [resolverDamping_def, dfpDamping_def]; dsimp only
    let u := (Real.sqrt (ζ₁ η₁))⁻¹ • η₁
    let v := (Real.sqrt (ζ₁ r₁))⁻¹ • r₁
    have hr := hpos_r hs
    have huv_add : u + v ≠ 0 := fun h0 ↦ by
      have hval := congrArg ζ₁ h0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_zero,
        inv_mul_eq_div, inv_mul_eq_div, Real.div_sqrt, Real.div_sqrt] at hval
      linarith [Real.sqrt_pos.mpr hpos_eta, Real.sqrt_pos.mpr hr]
    have huv_sub : u - v ≠ 0 := fun h0 ↦ by
      have hval := congrArg ζ₁ h0
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_zero,
        inv_mul_eq_div, inv_mul_eq_div, Real.div_sqrt, Real.div_sqrt] at hval
      have hsq : Real.sqrt (ζ₁ η₁) = Real.sqrt (ζ₁ r₁) := sub_eq_zero.mp hval
      exact hne_pair ((Real.sqrt_inj hpos_eta.le hr.le).mp hsq)
    have hn1 := eLpNorm_pos_of_ne_zero hp0 hfin huv_add
    have hn2 := eLpNorm_pos_of_ne_zero hp0 hfin huv_sub
    positivity
  | bfg =>
    rw [resolverDamping_def, bfgDamping_def]; dsimp only
    let w := (2 : ℝ) • (η₁ - r₁) - (ζ₁ (η₁ - r₁) / ζ₁ η₁) • η₁
    have hη_ne : η₁ ≠ 0 := fun h0 ↦ hpos_eta.ne' (by rw [h0, map_zero])
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hval := congrArg ζ₁ h0
      simp only [w, map_sub, map_smul, smul_eq_mul, map_zero] at hval
      have hsimp : 2 * (ζ₁ η₁ - ζ₁ r₁) - (ζ₁ η₁ - ζ₁ r₁) / ζ₁ η₁ * ζ₁ η₁ = ζ₁ η₁ - ζ₁ r₁ := by
        field_simp [hpos_eta.ne']; ring
      rw [hsimp] at hval
      exact hne_pair (sub_eq_zero.mp hval)
    have hn1 := eLpNorm_pos_of_ne_zero hp0 hfin hη_ne
    have hn2 := eLpNorm_pos_of_ne_zero hp0 hfin hw_ne
    positivity

/-- Positivity of `calibrateCLam` under the hypotheses of `unitDamping_pos`. -/
theorem calibrateCLam_pos (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (hposV : 0 < (VolMeasure Ω Set.univ).toReal) (scheme : UpdateScheme) {p pstar : ℝ≥0∞}
    (hp0 : p ≠ 0) {ζ₁ : StrongDual ℝ (LinftySpace Ω)} {η₁ r₁ : LinftySpace Ω}
    (hpos_eta : 0 < ζ₁ η₁) (hpos_r : scheme = .dfp → 0 < ζ₁ r₁)
    (hne_pair : ζ₁ η₁ ≠ ζ₁ r₁) :
    0 < calibrateCLam Ω scheme p pstar ζ₁ η₁ r₁ :=
  inv_pos.mpr (unitDamping_pos hfin hposV scheme hp0 hpos_eta hpos_r hne_pair)

/-- Calibration identity `λ_{0,p} = 1` for `calibrateCLam` (`main.tex` L485 & L781). -/
theorem resolverDamping_calibrateCLam_eq_one (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (hposV : 0 < (VolMeasure Ω Set.univ).toReal) (scheme : UpdateScheme) {p pstar : ℝ≥0∞}
    (hp0 : p ≠ 0) {ζ₁ : StrongDual ℝ (LinftySpace Ω)} {η₁ r₁ : LinftySpace Ω}
    (hpos_eta : 0 < ζ₁ η₁) (hpos_r : scheme = .dfp → 0 < ζ₁ r₁)
    (hne_pair : ζ₁ η₁ ≠ ζ₁ r₁) :
    resolverDamping Ω scheme p pstar (calibrateCLam Ω scheme p pstar ζ₁ η₁ r₁) ζ₁ η₁ r₁ = 1 := by
  rw [resolverDamping_smul_cLam, calibrateCLam_def]
  exact inv_mul_cancel₀ (unitDamping_pos hfin hposV scheme hp0 hpos_eta hpos_r hne_pair).ne'

private lemma invConjExp_conj_eq {p pstar : ℝ≥0∞} [p.HolderConjugate pstar] :
    invConjExp pstar = 1 - invConjExp p := by
  have h1 : p⁻¹ + pstar⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p pstar
  have hp_ne : (p⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p pstar)).ne'
  have hps_ne : (pstar⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le pstar p)).ne'
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add hp_ne hps_ne, ENNReal.toReal_one] at hreal
  rw [invConjExp_def, invConjExp_def]
  linarith

private lemma holderConjugate_antitone {p₁ p₁star p₂ p₂star : ℝ≥0∞}
    [p₁.HolderConjugate p₁star] [p₂.HolderConjugate p₂star] (hp : p₁ ≤ p₂) :
    p₂star ≤ p₁star := by
  rw [← ENNReal.inv_le_inv]
  have hp₁_ne : (p₁⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p₁ p₁star)).ne'
  have hp₂_ne : (p₂⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p₂ p₂star)).ne'
  have h1_ne : (p₁star⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p₁star p₁)).ne'
  have h2_ne : (p₂star⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p₂star p₂)).ne'
  rw [← ENNReal.toReal_le_toReal h1_ne h2_ne]
  have hp_real : (p₂⁻¹ : ℝ≥0∞).toReal ≤ (p₁⁻¹ : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono hp₁_ne (ENNReal.inv_le_inv.mpr hp)
  have he1 : (invConjExp p₁star : ℝ) = 1 - invConjExp p₁ := invConjExp_conj_eq
  have he2 : (invConjExp p₂star : ℝ) = 1 - invConjExp p₂ := invConjExp_conj_eq
  rw [invConjExp_def, invConjExp_def] at he1 he2
  linarith

/-- Antitonicity of `|Ω|^{-2/p*} ‖𝒮 ξ‖_{L^{p*}(Ω)}²` in `p` (equivalently monotonicity in `p*`)
for Hölder conjugate exponents `1 ≤ p₁ ≤ p₂ ≤ ∞` (`main.tex` L616--620). -/
theorem normalizedStabilizerLpStar_sq_anti (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) {p₁ p₁star p₂ p₂star : ℝ≥0∞}
    [p₁.HolderConjugate p₁star] [p₂.HolderConjugate p₂star]
    (hp : p₁ ≤ p₂) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ((VolMeasure Ω Set.univ).toReal ^ (-invConjExp p₂star) *
        (eLpNorm (⇑(stabilizer P ξ)) p₂star (VolMeasure Ω)).toReal) ^ 2 ≤
      ((VolMeasure Ω Set.univ).toReal ^ (-invConjExp p₁star) *
        (eLpNorm (⇑(stabilizer P ξ)) p₁star (VolMeasure Ω)).toReal) ^ 2 := by
  have hpstar : p₂star ≤ p₁star := holderConjugate_antitone hp
  have hmono := normalizedLp_mono P hfin hpstar (stabilizer P ξ)
  exact pow_le_pow_left₀ (by positivity) hmono 2

/-- Monotonicity of `λ_{k,p}` with respect to `p`: for fixed `cLam ≥ 0` and conjugate pairs
`1 ≤ p₁ ≤ p₂ ≤ ∞`, larger `p` produces larger damping `λ_{k,p₁} ≤ λ_{k,p₂}` (`main.tex`
L620). -/
theorem resolverDamping_mono_of_le (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (scheme : UpdateScheme)
    {p₁ p₁star p₂ p₂star : ℝ≥0∞} [p₁.HolderConjugate p₁star] [p₂.HolderConjugate p₂star]
    (hp : p₁ ≤ p₂) {cLam : ℝ} (hcLam : 0 ≤ cLam) (ζhat : StrongDual ℝ (LinftySpace Ω))
    (ηhat r : LinftySpace Ω) (hpos : scheme = .bfg → 0 < ζhat ηhat) :
    resolverDamping Ω scheme p₁ p₁star cLam ζhat ηhat r ≤
      resolverDamping Ω scheme p₂ p₂star cLam ζhat ηhat r := by
  let V := (VolMeasure Ω Set.univ).toReal
  have hVpos : 0 < V :=
    ENNReal.toReal_pos ((P.vol_pos ⟨0, P.numCells_pos⟩).trans_le (measure_mono (subset_univ _))).ne'
      (by rw [volMeasure_univ]; exact hfin.ne)
  have hrewrite : ∀ {p pstar : ℝ≥0∞} [p.HolderConjugate pstar] (f₁ f₂ : LinftySpace Ω),
      V ^ (2 * invConjExp pstar) * (eLpNorm (⇑f₁) p (VolMeasure Ω)).toReal *
          (eLpNorm (⇑f₂) p (VolMeasure Ω)).toReal =
        V ^ 2 * ((V ^ (-invConjExp p) * (eLpNorm (⇑f₁) p (VolMeasure Ω)).toReal) *
          (V ^ (-invConjExp p) * (eLpNorm (⇑f₂) p (VolMeasure Ω)).toReal)) := by
    intro p pstar _ f₁ f₂
    have hexp : 2 * invConjExp pstar = 2 + (-invConjExp p + -invConjExp p) := by
      rw [invConjExp_conj_eq (p := p) (pstar := pstar)]; ring
    rw [hexp, Real.rpow_add hVpos, Real.rpow_add hVpos, Real.rpow_two]; ring
  cases hs : scheme with
  | dfp =>
    rw [resolverDamping_def, dfpDamping_def, resolverDamping_def, dfpDamping_def]; dsimp only
    let u := (Real.sqrt (ζhat ηhat))⁻¹ • ηhat; let v := (Real.sqrt (ζhat r))⁻¹ • r
    have hrearr_dfp : ∀ {p pstar : ℝ≥0∞} [p.HolderConjugate pstar],
        cLam * (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
            (eLpNorm (⇑(u + v)) p (VolMeasure Ω)).toReal *
            (eLpNorm (⇑(u - v)) p (VolMeasure Ω)).toReal =
          cLam * (V ^ 2 *
            ((V ^ (-invConjExp p) * (eLpNorm (⇑(u + v)) p (VolMeasure Ω)).toReal) *
              (V ^ (-invConjExp p) * (eLpNorm (⇑(u - v)) p (VolMeasure Ω)).toReal))) :=
      fun {p pstar} _ ↦ by
        rw [← hrewrite (p := p) (pstar := pstar) (u + v) (u - v)]
        change cLam * V ^ _ * _ * _ = _
        ring
    rw [hrearr_dfp (p := p₁) (pstar := p₁star), hrearr_dfp (p := p₂) (pstar := p₂star)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg V)) hcLam
    exact mul_le_mul (normalizedLp_mono P hfin hp (u + v)) (normalizedLp_mono P hfin hp (u - v))
      (by positivity) (by positivity)
  | bfg =>
    rw [resolverDamping_def, bfgDamping_def, resolverDamping_def, bfgDamping_def]; dsimp only
    let w := (2 : ℝ) • (ηhat - r) - (ζhat (ηhat - r) / ζhat ηhat) • ηhat
    have hη_pos := (hpos hs).le
    have hrearr_bfg : ∀ {p pstar : ℝ≥0∞} [p.HolderConjugate pstar],
        cLam * (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
            ((eLpNorm (⇑ηhat) p (VolMeasure Ω)).toReal / ζhat ηhat) *
            (eLpNorm (⇑w) p (VolMeasure Ω)).toReal =
          (cLam / ζhat ηhat) * (V ^ 2 *
            ((V ^ (-invConjExp p) * (eLpNorm (⇑ηhat) p (VolMeasure Ω)).toReal) *
              (V ^ (-invConjExp p) * (eLpNorm (⇑w) p (VolMeasure Ω)).toReal))) :=
      fun {p pstar} _ ↦ by
        rw [← hrewrite (p := p) (pstar := pstar) ηhat w]
        change cLam * V ^ _ * _ * _ = _
        ring
    rw [hrearr_bfg (p := p₁) (pstar := p₁star), hrearr_bfg (p := p₂) (pstar := p₂star)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg V))
      (div_nonneg hcLam hη_pos)
    exact mul_le_mul (normalizedLp_mono P hfin hp ηhat) (normalizedLp_mono P hfin hp w)
      (by positivity) (by positivity)

end CalibrationAndLpMonotonicity

/-! ### Section 2: Repaired Auxiliary Stabilized Resolver and Theorem 1 -/

section RepairedStabilizedResolver

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Auxiliary index function `η̂` constructed from `(ζ̂, u, R)` via `eqn30`, repaired `eqn25`
(`auxEtaWeightRep`), and `eqn24` (`auxEtaConvex`). -/
def auxEtaOfResolver (a b : ℝ) (ζhat : StrongDual ℝ (LinftySpace Ω)) (u : LinftySpace Ω)
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) : LinftySpace Ω :=
  let ηtilde := auxTildeEta a b u (R ζhat)
  auxEtaConvex (auxEtaWeightRep ζhat u ηtilde) ηtilde u

/-- Definitional unfolding of `auxEtaOfResolver`. -/
theorem auxEtaOfResolver_def (a b : ℝ) (ζhat : StrongDual ℝ (LinftySpace Ω))
    (u : LinftySpace Ω) (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) :
    auxEtaOfResolver a b ζhat u R =
      let ηtilde := auxTildeEta a b u (R ζhat)
      auxEtaConvex (auxEtaWeightRep ζhat u ηtilde) ηtilde u := by rfl

/-- Repaired stabilized resolver sequence `ℛ̃^k` coupling `stabilizedResolver` with the repaired
auxiliary safeguard `auxEtaOfResolver`. -/
def stabilizedResolverRep (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (a b : ℝ)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (useq : ℕ → LinftySpace Ω) :
    ℕ → (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
  | 0 => initialResolver P D
  | k + 1 =>
    let Rprev := stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq k
    let ηhat := auxEtaOfResolver a b (ζseq k) (useq k) Rprev
    let δR := resolverCorrection scheme (ζseq k) ηhat (Rprev (ζseq k))
    let lam := resolverDamping Ω scheme p pstar cLam (ζseq k) ηhat (Rprev (ζseq k))
    initialResolver P D +
      (1 + lam)⁻¹ • (Rprev - initialResolver P D + stabilizerConjugate P hfin δR)

/-- Base case `ℛ̃^0 = ℛ⁰` of `stabilizedResolverRep`. -/
@[simp, grind =]
theorem stabilizedResolverRep_zero (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (a b : ℝ)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (useq : ℕ → LinftySpace Ω) :
    stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq 0 =
      initialResolver P D := by rfl

/-- Recursive step `ℛ̃^{k+1}` of `stabilizedResolverRep`. -/
@[simp, grind =]
theorem stabilizedResolverRep_succ (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (a b : ℝ)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (useq : ℕ → LinftySpace Ω) (k : ℕ) :
    stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq (k + 1) =
      let Rprev := stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq k
      let ηhat := auxEtaOfResolver a b (ζseq k) (useq k) Rprev
      let δR := resolverCorrection scheme (ζseq k) ηhat (Rprev (ζseq k))
      let lam := resolverDamping Ω scheme p pstar cLam (ζseq k) ηhat (Rprev (ζseq k))
      initialResolver P D +
        (1 + lam)⁻¹ • (Rprev - initialResolver P D + stabilizerConjugate P hfin δR) := by rfl

/-- Identification of `stabilizedResolverRep` with `stabilizedResolver` driven by
`ηseq j := auxEtaOfResolver a b (ζseq j) (useq j) (stabilizedResolverRep ... j)`. -/
theorem stabilizedResolverRep_eq_stabilizedResolver (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (a b : ℝ)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (useq : ℕ → LinftySpace Ω) (k : ℕ) :
    stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq k =
      stabilizedResolver scheme P hfin D p pstar cLam ζseq
        (fun j ↦ auxEtaOfResolver a b (ζseq j) (useq j)
          (stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq j)) k := by
  induction k with
  | zero => rw [stabilizedResolverRep_zero, stabilizedResolver_zero]
  | succ k ih =>
    rw [stabilizedResolverRep_succ, stabilizedResolver_succ]
    dsimp only
    rw [ih]

private lemma stabilizerConjugate_dfp_eq_zero_of_lam_zero
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) {p pstar : ℝ≥0∞} (hp0 : p ≠ 0) {cLam : ℝ}
    (hcLam : 0 < cLam) (hposV : 0 < (VolMeasure Ω Set.univ).toReal)
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat r : LinftySpace Ω}
    (hpos_eta : 0 < ζhat ηhat) (hpos_r : 0 < ζhat r)
    (hlam0 : dfpDamping Ω p pstar cLam ζhat ηhat r = 0) :
    dfpDelta ζhat ηhat r = 0 := by
  let u := (Real.sqrt (ζhat ηhat))⁻¹ • ηhat
  let v := (Real.sqrt (ζhat r))⁻¹ • r
  have huv_add : u + v ≠ 0 := fun h0 ↦ by
    have hval := congrArg ζhat h0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_zero,
      inv_mul_eq_div, inv_mul_eq_div, Real.div_sqrt, Real.div_sqrt] at hval
    linarith [Real.sqrt_pos.mpr hpos_eta, Real.sqrt_pos.mpr hpos_r]
  have hn1 := eLpNorm_pos_of_ne_zero hp0 hfin huv_add
  have hVpow : 0 < (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) :=
    Real.rpow_pos_of_pos hposV _
  rw [dfpDamping_def] at hlam0
  dsimp only at hlam0
  have hn2 : (eLpNorm (⇑(u - v)) p (VolMeasure Ω)).toReal = 0 := by
    rcases mul_eq_zero.mp hlam0 with hleft | hright
    · exact absurd hleft (mul_pos (mul_pos hcLam hVpow) hn1).ne'
    · exact hright
  have huv_sub : u = v := sub_eq_zero.mp <| by
    by_contra! hne
    exact (eLpNorm_pos_of_ne_zero hp0 hfin hne).ne' hn2
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [dfpDelta_apply, zero_apply]
  have hrew : ∀ (s : ℝ) (g : LinftySpace Ω), 0 ≤ s →
      (s⁻¹ * ξ g) • g = ξ ((Real.sqrt s)⁻¹ • g) • ((Real.sqrt s)⁻¹ • g) := fun s g hs ↦ by
    rw [map_smul, smul_eq_mul, smul_smul]
    have hsq : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hs]
    rw [← hsq]; ring
  rw [hrew (ζhat ηhat) ηhat hpos_eta.le, hrew (ζhat r) r hpos_r.le]
  change ξ u • u - ξ v • v = 0
  rw [huv_sub, sub_self]

private lemma stabilizerConjugate_stabilizedResolver_eq (scheme : UpdateScheme)
    (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (hcoarse : stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (ηseq : ℕ → LinftySpace Ω) (k : ℕ) :
    stabilizerConjugate P hfin (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k) =
      stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k := by
  induction k with
  | zero => rw [stabilizedResolver_zero]; exact hcoarse
  | succ m ih =>
    have hstep : ∀ (R₀ Rprev δR : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (lam : ℝ),
        stabilizerConjugate P hfin R₀ = R₀ → stabilizerConjugate P hfin Rprev = Rprev →
        stabilizerConjugate P hfin
            (R₀ + (1 + lam)⁻¹ • (Rprev - R₀ + stabilizerConjugate P hfin δR)) =
          R₀ + (1 + lam)⁻¹ • (Rprev - R₀ + stabilizerConjugate P hfin δR) := by
      intro R₀ Rprev δR lam h0 hp
      have h : stabilizerConjugate P hfin
            (R₀ + (1 + lam)⁻¹ • (Rprev - R₀ + stabilizerConjugate P hfin δR)) =
          stabilizerConjugate P hfin R₀ + (1 + lam)⁻¹ • (stabilizerConjugate P hfin Rprev -
            stabilizerConjugate P hfin R₀ + stabilizerConjugate P hfin δR) :=
        ContinuousLinearMap.ext fun _ ↦ by
          simp only [stabilizerConjugate_apply, add_apply, smul_apply, sub_apply, map_add,
            map_smul, map_sub, stabilizer_idempotent]
      rwa [h0, hp] at h
    rw [stabilizedResolver_succ]
    exact hstep _ _ _ _ hcoarse ih

private lemma stabilizedResolver_dfp_step_pos (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) {p pstar : ℝ≥0∞}
    (hp0 : p ≠ 0) {cLam : ℝ} (hcLam : 0 < cLam) (hposV : 0 < (VolMeasure Ω Set.univ).toReal)
    (Rprev : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    (hsymm : ∀ a b : StrongDual ℝ (LinftySpace Ω), a (Rprev b) = b (Rprev a))
    (hpsd : ∀ a : StrongDual ℝ (LinftySpace Ω), 0 ≤ a (Rprev a))
    (hconj : stabilizerConjugate P hfin Rprev = Rprev)
    {ζk : StrongDual ℝ (LinftySpace Ω)} {ηk : LinftySpace Ω}
    (hη : 0 < ζk ηk) (hR : 0 < ζk (Rprev ζk))
    {ξ : StrongDual ℝ (LinftySpace Ω)}
    (hξ0 : 0 < ξ (initialResolver P D ξ)) (hξ_prev : 0 < ξ (Rprev ξ)) :
    let δR := resolverCorrection .dfp ζk ηk (Rprev ζk)
    let lam := resolverDamping Ω .dfp p pstar cLam ζk ηk (Rprev ζk)
    0 < ξ ((initialResolver P D +
      (1 + lam)⁻¹ • (Rprev - initialResolver P D + stabilizerConjugate P hfin δR)) ξ) := by
  intro δR lam
  have hlam : 0 ≤ lam := resolverDamping_nonneg Ω .dfp p pstar hcLam.le
    (fun h ↦ absurd h (by simp)) _
  have hden : 0 < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one hlam
  have hsplit : ξ ((initialResolver P D +
        (1 + lam)⁻¹ • (Rprev - initialResolver P D + stabilizerConjugate P hfin δR)) ξ) =
      (lam / (1 + lam)) * ξ (initialResolver P D ξ) +
        (1 + lam)⁻¹ * (ξ (Rprev ξ) + ξ (stabilizerConjugate P hfin δR ξ)) := by
    simp only [add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, smul_eq_mul]
    field_simp [hden.ne']; ring
  rcases eq_or_lt_of_le hlam with hlam0 | hlam_pos
  · have hlam0' : dfpDamping Ω p pstar cLam ζk ηk (Rprev ζk) = 0 := by
      have hl := hlam0.symm
      dsimp only [lam] at hl
      rwa [resolverDamping_def] at hl
    have hδ0 : dfpDelta ζk ηk (Rprev ζk) = 0 :=
      stabilizerConjugate_dfp_eq_zero_of_lam_zero hfin hp0 hcLam hposV hη hR hlam0'
    have hδ0' : δR = 0 := by dsimp only [δR]; rw [resolverCorrection_def]; exact hδ0
    have hconj0 : stabilizerConjugate P hfin δR = 0 := ContinuousLinearMap.ext fun η ↦ by
      rw [stabilizerConjugate_apply, hδ0', zero_apply, map_zero, map_zero, zero_apply]
    rw [hsplit, ← hlam0, zero_div, zero_mul, zero_add, hconj0, zero_apply, map_zero, add_zero,
      add_zero, inv_one, one_mul]
    exact hξ_prev
  · have hterm1 : 0 < (lam / (1 + lam)) * ξ (initialResolver P D ξ) :=
      mul_pos (div_pos hlam_pos hden) hξ0
    have hSξ : ξ (Rprev ξ) + ξ (stabilizerConjugate P hfin δR ξ) = (linftyToDual hfin
        (stabilizer P ξ)) ((Rprev + δR) (linftyToDual hfin (stabilizer P ξ))) := by
      let Sξ := linftyToDual hfin (stabilizer P ξ)
      have hc := congrArg (fun T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω ↦ ξ (T ξ))
        hconj
      have h1 : ξ (Rprev ξ) = Sξ (Rprev Sξ) :=
        hc.symm.trans (stabilizerConjugate_pairing_eq P hfin Rprev ξ)
      have h2 : ξ (stabilizerConjugate P hfin δR ξ) = Sξ (δR Sξ) :=
        stabilizerConjugate_pairing_eq P hfin δR ξ
      exact (congrArg₂ (· + ·) h1 h2).trans
        ((Sξ.map_add _ _).symm.trans (congrArg Sξ (add_apply Rprev δR Sξ).symm))
    have hupd : 0 ≤ (linftyToDual hfin (stabilizer P ξ))
        ((Rprev + δR) (linftyToDual hfin (stabilizer P ξ))) := by
      have hδ_eq : δR = dfpDelta ζk ηk (Rprev ζk) := resolverCorrection_def .dfp _ _ _
      rw [hδ_eq]
      exact dfpUpdate_self_nonneg Rprev hsymm hpsd hη hR _
    have hterm2 : 0 ≤ (1 + lam)⁻¹ * (ξ (Rprev ξ) + ξ (stabilizerConjugate P hfin δR ξ)) := by
      rw [hSξ]; exact mul_nonneg (inv_nonneg.mpr hden.le) hupd
    rw [hsplit]; linarith

/-- Automatic strict positivity preservation for coarse DFP stabilized resolvers: whenever
`𝒮 ℛ⁰ 𝒮 = ℛ⁰`, `p ≠ 0`, `cLam > 0`, `0 < ⟨ζseq j, ηseq j⟩` (`j < k`), and
`0 < ⟨ζseq j, ℛ⁰ (ζseq j)⟩` (`j < k`), we have `0 < ⟨ξ, ℛ̃^k ξ⟩` for every `ξ` with
`0 < ⟨ξ, ℛ⁰ ξ⟩`. -/
theorem stabilizedResolver_pos_of_coarse (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (hcoarse : stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D)
    {p pstar : ℝ≥0∞} (hp0 : p ≠ 0) {cLam : ℝ} (hcLam : 0 < cLam)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) (k : ℕ)
    (hpos_eta : ∀ j < k, 0 < ζseq j (ηseq j))
    (hpos_R0 : ∀ j < k, 0 < ζseq j (initialResolver P D (ζseq j))) :
    (∀ j < k, 0 < ζseq j (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq j (ζseq j))) ∧
      ∀ ξ : StrongDual ℝ (LinftySpace Ω),
        0 < ξ (initialResolver P D ξ) →
          0 < ξ (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq k ξ) := by
  have hVpos : 0 < (VolMeasure Ω Set.univ).toReal :=
    ENNReal.toReal_pos ((P.vol_pos ⟨0, P.numCells_pos⟩).trans_le (measure_mono (subset_univ _))).ne'
      (by rw [volMeasure_univ]; exact hfin.ne)
  induction k with
  | zero =>
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun ξ hξ ↦ ?_⟩
    rwa [stabilizedResolver_zero]
  | succ k ih =>
    obtain ⟨ih_R, ih_all⟩ := ih (fun j hj ↦ hpos_eta j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hpos_R0 j (Nat.lt_succ_of_lt hj))
    have hR_all : ∀ j < k + 1,
        0 < ζseq j (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq j (ζseq j)) :=
      fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | h_eq
        · exact ih_R j hlt
        · rw [h_eq]; exact ih_all (ζseq k) (hpos_R0 k (Nat.lt_succ_self k))
    refine ⟨hR_all, fun ξ hξ ↦ ?_⟩
    have hpsd_k : ∀ a : StrongDual ℝ (LinftySpace Ω),
        0 ≤ a (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq k a) := fun a ↦
      stabilizedResolver_self_nonneg_of_coarse .dfp P hfin D hcoarse hcLam.le ζseq ηseq k
        (fun j hj ↦ hpos_eta j (Nat.lt_succ_of_lt hj)) (fun _ j hj ↦ ih_R j hj) a
    have hsymm_k := stabilizedResolver_symm .dfp P hfin D p pstar cLam ζseq ηseq k
    have hconj_R :=
      stabilizerConjugate_stabilizedResolver_eq .dfp P hfin D hcoarse p pstar cLam ζseq ηseq k
    rw [stabilizedResolver_succ]
    exact stabilizedResolver_dfp_step_pos P hfin D hp0 hcLam hVpos
      (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq k) hsymm_k hpsd_k hconj_R
      (hpos_eta k (Nat.lt_succ_self k)) (hR_all k (Nat.lt_succ_self k)) hξ (ih_all ξ hξ)

/-- **Repaired Theorem 1 under `auxEtaWeightRep`**: assuming `[a, b]` admissibility of `useq`,
`0 < ⟨ζseq j, useq j⟩` for `j < k`, and (for DFP) coarse invariance `𝒮 ℛ⁰ 𝒮 = ℛ⁰` and initial
positivity `0 < ⟨ζseq j, ℛ⁰ (ζseq j)⟩`, the repaired stabilized resolver `stabilizedResolverRep`
enjoys uniform spectral boundedness (`eqn19`). -/
theorem thm1_repaired_auxiliary (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b)
    {p pstar : ℝ≥0∞} [p.HolderConjugate pstar] {cLam : ℝ} (hcLam : 0 < cLam)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (useq : ℕ → LinftySpace Ω) (k : ℕ)
    (hmem : ∀ j < k, useq j ∈ admissibleSet Ω a b)
    (hpos_u : ∀ j < k, 0 < ζseq j (useq j))
    (hcoarse_dfp : scheme = .dfp →
      stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D ∧
      ∀ j < k, 0 < ζseq j (initialResolver P D (ζseq j)))
    (ζ : StrongDual ℝ (LinftySpace Ω)) :
    ζ (stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq k ζ) ≤
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ζ‖ ^ 2 := by
  let ηseq : ℕ → LinftySpace Ω := fun j ↦ auxEtaOfResolver a b (ζseq j) (useq j)
    (stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq j)
  have hpos_eta : ∀ j < k, 0 < ζseq j (ηseq j) := fun j hj ↦
    (lemma3_repaired hab (hmem j hj) (hpos_u j hj) _).2.2
  have hp0 : p ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p pstar)).ne'
  have hpos_R : scheme = .dfp →
      ∀ j < k, 0 < ζseq j (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq j (ζseq j)) :=
    fun hs j hj ↦ by
      subst hs
      obtain ⟨hc, hr0⟩ := hcoarse_dfp rfl
      exact (stabilizedResolver_pos_of_coarse P hfin D hc hp0 hcLam ζseq ηseq k hpos_eta hr0).1
        j hj
  rw [stabilizedResolverRep_eq_stabilizedResolver]
  exact thm1 scheme P hfin D hcLam ζseq ηseq k hpos_eta hpos_R ζ

/-- **Repaired Theorem 1 for the HR-DtN Gramian**: when `ζseq j = 𝒢_D[u_j] (useq j) ≠ 0`,
`0 < ⟨ζseq j, useq j⟩` holds unconditionally, so `thm1_repaired_auxiliary` applies directly. -/
theorem thm1_repaired_of_hrGramian_ne_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (𝒜_seq : ℕ → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (hA_seq : ∀ j, IsCoercive (𝒜_seq j))
    (Bτ_seq : ℕ → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (scheme : UpdateScheme) (P : CoarsePartition Ω) (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b)
    {p pstar : ℝ≥0∞} [p.HolderConjugate pstar] {cLam : ℝ} (hcLam : 0 < cLam)
    (useq : ℕ → LinftySpace Ω) (k : ℕ)
    (hmem : ∀ j < k, useq j ∈ admissibleSet Ω a b)
    (hne : ∀ j < k,
      hrGramian hd hΩ ΓD hΓD hαd hαn (hA_seq j) (Bτ_seq j) (useq j) ≠ 0)
    (hcoarse_dfp : scheme = .dfp →
      stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D ∧
      ∀ j < k, hrGramian hd hΩ ΓD hΓD hαd hαn (hA_seq j) (Bτ_seq j) (useq j)
          (initialResolver P D
            (hrGramian hd hΩ ΓD hΓD hαd hαn (hA_seq j) (Bτ_seq j) (useq j))) ≠ 0)
    (ζ : StrongDual ℝ (LinftySpace Ω)) :
    let ζseq := fun j ↦ hrGramian hd hΩ ΓD hΓD hαd hαn (hA_seq j) (Bτ_seq j) (useq j)
    ζ (stabilizedResolverRep scheme P hfin D a b p pstar cLam ζseq useq k ζ) ≤
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ζ‖ ^ 2 := by
  intro ζseq
  have hpos_u : ∀ j < k, 0 < ζseq j (useq j) := fun j hj ↦
    (lemma3_repaired_of_hrGramian_ne_zero hd hΩ ΓD hΓD hαd hαn (hA_seq j) (Bτ_seq j) hab
      (hmem j hj) (hne j hj) 0).1
  refine thm1_repaired_auxiliary scheme P hfin D hab hcLam ζseq useq k hmem hpos_u ?_ ζ
  intro hs
  obtain ⟨hc, hne0⟩ := hcoarse_dfp hs
  refine ⟨hc, fun j hj ↦ lt_of_le_of_ne (initialResolver_self_nonneg P D (ζseq j)) ?_⟩
  exact (hne0 j hj).symm

end RepairedStabilizedResolver

end Papers.arxiv_2511_08171
