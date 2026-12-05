module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18486.MultipoleOrthonormality

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.HankelNonvanishing

/-!
# Multipole Coefficient Extraction and Exterior Boundary Equivalence

Formalizes the radial and tangential multipole coefficient extraction formulas `(eq:Coeff_radial)`,
repaired `(eq:Coeff_Electric)`, and repaired `(eq:Coeff_Magnetic)`, and establishes the full
three-way equivalence on $S_e$ and $\{x \in \mathbb{R}^3 : r_0 \le \|x\|_2\}$ between specifying
$(E_r, B_r)$, tangential $E_t$, tangential $B_t$, or the outgoing multipole coefficients
$(a_E, a_M)$.

## Main declarations

* Coefficient extraction (`(eq:Coeff_radial)` and repaired `(eq:Coeff_Electric)`,
  `(eq:Coeff_Magnetic)`):
  `Papers.arxiv_2512_18486.coeffAE_eq_radial_integral`,
  `Papers.arxiv_2512_18486.coeffAM_eq_radial_integral`,
  `Papers.arxiv_2512_18486.coeffAM_eq_radial_induction_integral`,
  `Papers.arxiv_2512_18486.coeffAE_eq_tangential_electric_integral`,
  `Papers.arxiv_2512_18486.coeffAM_eq_tangential_electric_integral`,
  `Papers.arxiv_2512_18486.coeffAE_eq_tangential_magnetic_integral`,
  `Papers.arxiv_2512_18486.coeffAM_eq_tangential_magnetic_integral`.
* Three-way boundary and exterior characterization equivalences:
  `Papers.arxiv_2512_18486.eqOn_sphere_of_same_outgoingMultipole`,
  `Papers.arxiv_2512_18486.tfae_boundaryCharacterization_of_isOutgoingMultipoleOnSphere`,
  `Papers.arxiv_2512_18486.tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior`,
  `Papers.arxiv_2512_18486.matchesTangentialOn_outerSphere_of_matchesRadialOnSphere`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
`\label{sec:multipole}` (lines 232--298) and `\label{sec:Proof}` (lines 324--332):
* `\label{eq:Coeff_radial}` (lines 239--251): `coeffAE_eq_radial_integral`,
  `coeffAM_eq_radial_integral`, `coeffAM_eq_radial_induction_integral`.
* `\label{eq:Coeff_Electric}` (lines 255--267): `coeffAE_eq_tangential_electric_integral`,
  `coeffAM_eq_tangential_electric_integral`.
* `\label{eq:Coeff_Magnetic}` (lines 271--282): `coeffAE_eq_tangential_magnetic_integral`,
  `coeffAM_eq_tangential_magnetic_integral`.
* Equivalent boundary and exterior characterizations (lines 283--292, 327--332):
  `tfae_boundaryCharacterization_of_isOutgoingMultipoleOnSphere`,
  `tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior`,
  `matchesTangentialOn_outerSphere_of_matchesRadialOnSphere`.

## Formalization Notes

* `\label{eq:Coeff_Electric}` (line 259): The $a_E(l,m)$ formula omits the factor $-i k = k / i$
  in front of $r_0 / Z_0$.
* `\label{eq:Coeff_Magnetic}` (line 278): The $a_M(l,m)$ formula omits the factor $i k = -k / i$
  in front of $r_0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter MeasureTheory Metric Set
open scoped Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev UnitSphere3 := sphere (0 : E3) 1

private lemma vectorSphericalInner_finset_sum_right {ι : Type*} (s : Finset ι) (Φ : Vec3R → Vec3C)
    (G : ι → Vec3R → Vec3C) (hΦ : Continuous (fun u : UnitSphere3 ↦ Φ u.1.ofLp))
    (hG : ∀ i ∈ s, Continuous (fun u : UnitSphere3 ↦ G i u.1.ofLp)) :
    vectorSphericalInner Φ (fun x ↦ ∑ i ∈ s, G i x) =
      ∑ i ∈ s, vectorSphericalInner Φ (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact vectorSphericalInner_zero_right Φ
  | insert a s ha ih =>
    have h1 : Integrable (fun u : UnitSphere3 ↦
        hermitianDot (Φ u.1.ofLp) (G a u.1.ofLp)) (volume : Measure E3).toSphere :=
      integrable_unitSphere_of_continuous
        (continuous_hermitianDot_comp hΦ (hG a (Finset.mem_insert_self a s)))
    have h2 : Integrable (fun u : UnitSphere3 ↦
        hermitianDot (Φ u.1.ofLp) (∑ i ∈ s, G i u.1.ofLp)) (volume : Measure E3).toSphere :=
      integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ
        (continuous_finsetSum s fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)))
    have h3 : vectorSphericalInner Φ (fun x ↦ ∑ i ∈ s, G i x) =
        ∑ i ∈ s, vectorSphericalInner Φ (G i) :=
      ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    have hsum : vectorSphericalInner Φ (fun x ↦ ∑ i ∈ insert a s, G i x) =
        vectorSphericalInner Φ (fun x ↦ G a x + ∑ i ∈ s, G i x) := by
      simp only [Finset.sum_insert ha]
    rw [hsum, vectorSphericalInner_add_right (G₁ := G a) (G₂ := fun x ↦ ∑ i ∈ s, G i x) h1 h2,
      h3, Finset.sum_insert ha]

private lemma expandedElectricMode_scale_unitSphere {r₀ : ℝ} (hr₀ : 0 < r₀) (Z₀ : ℂ) {k : ℂ}
    (hk : k ≠ 0) {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ)
    (u : UnitSphere3) :
    expandedElectricMode Z₀ k l m aE aM (r₀ • u.1.ofLp) =
      (Z₀ * (aE * (1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (r₀ : ℂ))))) • paperVectorHarmonicY l m u.1.ofLp +
        (Z₀ * (aE * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l (k * (r₀ : ℂ))))) • paperVectorHarmonicZ l m u.1.ofLp +
        (Z₀ * (aM * Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) •
          paperVectorHarmonicX l m u.1.ofLp := by
  rw [expandedElectricMode_eq_riccati Z₀ hk l m aE aM (smul_ofLp_unitSphere_ne_zero hr₀ u),
    euclidNormR_smul_ofLp_unitSphere hr₀ u, paperVectorHarmonicY_smul_pos hl hm hr₀,
    paperVectorHarmonicZ_smul_pos hl hm hr₀, paperVectorHarmonicX_smul_pos hl hm hr₀,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul]

private lemma expandedMagneticFieldMode_scale_unitSphere {r₀ : ℝ} (hr₀ : 0 < r₀) {k : ℂ}
    (hk : k ≠ 0) {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ)
    (u : UnitSphere3) :
    expandedMagneticFieldMode k l m aE aM (r₀ • u.1.ofLp) =
      (aM * (-1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) • paperVectorHarmonicY l m u.1.ofLp +
        (aE * Complex.sphericalHankel1 l (k * (r₀ : ℂ))) • paperVectorHarmonicX l m u.1.ofLp -
        (aM * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l (k * (r₀ : ℂ)))) • paperVectorHarmonicZ l m u.1.ofLp := by
  rw [expandedMagneticFieldMode_eq_riccati hk l m aE aM (smul_ofLp_unitSphere_ne_zero hr₀ u),
    euclidNormR_smul_ofLp_unitSphere hr₀ u, paperVectorHarmonicY_smul_pos hl hm hr₀,
    paperVectorHarmonicX_smul_pos hl hm hr₀, paperVectorHarmonicZ_smul_pos hl hm hr₀]

private lemma continuous_three_smul_harm {Ψ₁ Ψ₂ Ψ₃ : Vec3R → Vec3C}
    (hΨ₁ : Continuous (fun u : UnitSphere3 ↦ Ψ₁ u.1.ofLp))
    (hΨ₂ : Continuous (fun u : UnitSphere3 ↦ Ψ₂ u.1.ofLp))
    (hΨ₃ : Continuous (fun u : UnitSphere3 ↦ Ψ₃ u.1.ofLp)) (c₁ c₂ c₃ : ℂ) :
    Continuous (fun u : UnitSphere3 ↦ c₁ • Ψ₁ u.1.ofLp + c₂ • Ψ₂ u.1.ofLp + c₃ • Ψ₃ u.1.ofLp) :=
  ((hΨ₁.const_smul c₁).add (hΨ₂.const_smul c₂)).add (hΨ₃.const_smul c₃)

private lemma vectorSphericalInner_three_smul_right {Φ Ψ₁ Ψ₂ Ψ₃ : Vec3R → Vec3C}
    (hΦ : Continuous (fun u : UnitSphere3 ↦ Φ u.1.ofLp))
    (hΨ₁ : Continuous (fun u : UnitSphere3 ↦ Ψ₁ u.1.ofLp))
    (hΨ₂ : Continuous (fun u : UnitSphere3 ↦ Ψ₂ u.1.ofLp))
    (hΨ₃ : Continuous (fun u : UnitSphere3 ↦ Ψ₃ u.1.ofLp)) (c₁ c₂ c₃ : ℂ) :
    vectorSphericalInner Φ (fun x ↦ c₁ • Ψ₁ x + c₂ • Ψ₂ x + c₃ • Ψ₃ x) =
      c₁ * vectorSphericalInner Φ Ψ₁ + c₂ * vectorSphericalInner Φ Ψ₂ +
        c₃ * vectorSphericalInner Φ Ψ₃ := by
  have h12 : Integrable (fun u : UnitSphere3 ↦
      hermitianDot (Φ u.1.ofLp) (c₁ • Ψ₁ u.1.ofLp + c₂ • Ψ₂ u.1.ofLp))
      (volume : Measure E3).toSphere :=
    integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ
      ((hΨ₁.const_smul c₁).add (hΨ₂.const_smul c₂)))
  have h3 : Integrable (fun u : UnitSphere3 ↦
      hermitianDot (Φ u.1.ofLp) (c₃ • Ψ₃ u.1.ofLp)) (volume : Measure E3).toSphere :=
    integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ (hΨ₃.const_smul c₃))
  have h1 : Integrable (fun u : UnitSphere3 ↦
      hermitianDot (Φ u.1.ofLp) (c₁ • Ψ₁ u.1.ofLp)) (volume : Measure E3).toSphere :=
    integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ (hΨ₁.const_smul c₁))
  have h2 : Integrable (fun u : UnitSphere3 ↦
      hermitianDot (Φ u.1.ofLp) (c₂ • Ψ₂ u.1.ofLp)) (volume : Measure E3).toSphere :=
    integrable_unitSphere_of_continuous (continuous_hermitianDot_comp hΦ (hΨ₂.const_smul c₂))
  rw [vectorSphericalInner_add_right (G₁ := fun x ↦ c₁ • Ψ₁ x + c₂ • Ψ₂ x)
      (G₂ := fun x ↦ c₃ • Ψ₃ x) h12 h3,
    vectorSphericalInner_add_right (G₁ := fun x ↦ c₁ • Ψ₁ x) (G₂ := fun x ↦ c₂ • Ψ₂ x) h1 h2,
    vectorSphericalInner_smul_right, vectorSphericalInner_smul_right,
    vectorSphericalInner_smul_right]

private lemma inner_multipoleElectricSum_core {r₀ : ℝ} (hr₀ : 0 < r₀) (Z₀ : ℂ) {k : ℂ}
    (hk : k ≠ 0) (N : ℕ) (aE aM : ℕ → ℤ → ℂ) {l : ℕ} {m : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (hlN : l ≤ N)
    (Φ : Vec3R → Vec3C) (hΦ : Continuous (fun u : UnitSphere3 ↦ Φ u.1.ofLp)) (cY cZ cX : ℂ)
    (hY : ∀ l₁ m₁, 1 ≤ l₁ → m₁.natAbs ≤ l₁ →
      vectorSphericalInner Φ (paperVectorHarmonicY l₁ m₁) = if (l, m) = (l₁, m₁) then cY else 0)
    (hZ : ∀ l₁ m₁, 1 ≤ l₁ → m₁.natAbs ≤ l₁ →
      vectorSphericalInner Φ (paperVectorHarmonicZ l₁ m₁) = if (l, m) = (l₁, m₁) then cZ else 0)
    (hX : ∀ l₁ m₁, 1 ≤ l₁ → m₁.natAbs ≤ l₁ →
      vectorSphericalInner Φ (paperVectorHarmonicX l₁ m₁) = if (l, m) = (l₁, m₁) then cX else 0) :
    vectorSphericalInner Φ
        (fun u ↦ multipoleElectricSum N Z₀ k aE aM (r₀ • u)) =
      cY * (Z₀ * (aE l m * (1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (r₀ : ℂ))))) +
      cZ * (Z₀ * (aE l m * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l (k * (r₀ : ℂ))))) +
      cX * (Z₀ * (aM l m * Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) := by
  let term : ℕ → ℤ → Vec3R → Vec3C := fun l₁ m₁ u ↦
    (Z₀ * (aE l₁ m₁ * (1 / (k * (r₀ : ℂ)) * (degreeFactor l₁ : ℂ) *
        Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ))))) • paperVectorHarmonicY l₁ m₁ u +
      (Z₀ * (aE l₁ m₁ * (Complex.I / (k * (r₀ : ℂ)) *
        Complex.riccatiHankel1 l₁ (k * (r₀ : ℂ))))) • paperVectorHarmonicZ l₁ m₁ u +
      (Z₀ * (aM l₁ m₁ * Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ)))) •
        paperVectorHarmonicX l₁ m₁ u
  have heq : vectorSphericalInner Φ (fun u ↦ multipoleElectricSum N Z₀ k aE aM (r₀ • u)) =
      vectorSphericalInner Φ (fun u ↦ ∑ l₁ ∈ Finset.Icc 1 N,
        ∑ m₁ ∈ azimuthalRange l₁, term l₁ m₁ u) := by
    rw [vectorSphericalInner_def, vectorSphericalInner_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    congr 1
    simp only [multipoleElectricSum_apply]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    exact expandedElectricMode_scale_unitSphere hr₀ Z₀ hk (Finset.mem_Icc.mp hl₁).1
      (order_mem_azimuthalRange.mp hm₁) (aE l₁ m₁) (aM l₁ m₁) u
  have hterm_cont (l₁ : ℕ) (m₁ : ℤ) :
      Continuous (fun u : UnitSphere3 ↦ term l₁ m₁ u.1.ofLp) :=
    continuous_three_smul_harm (continuous_paperVectorHarmonicY_unitSphere l₁ m₁)
      (continuous_paperVectorHarmonicZ_unitSphere l₁ m₁)
      (continuous_paperVectorHarmonicX_unitSphere l₁ m₁) _ _ _
  rw [heq, vectorSphericalInner_finset_sum_right _ _ _ hΦ fun l₁ _ ↦
    continuous_finsetSum _ fun m₁ _ ↦ hterm_cont l₁ m₁]
  have hinner : ∀ l₁ ∈ Finset.Icc 1 N,
      vectorSphericalInner Φ (fun u ↦ ∑ m₁ ∈ azimuthalRange l₁, term l₁ m₁ u) =
        ∑ m₁ ∈ azimuthalRange l₁, vectorSphericalInner Φ (term l₁ m₁) :=
    fun l₁ _ ↦ vectorSphericalInner_finset_sum_right _ _ _ hΦ fun m₁ _ ↦ hterm_cont l₁ m₁
  rw [Finset.sum_congr rfl hinner]
  have hmode : ∀ l₁ ∈ Finset.Icc 1 N, ∀ m₁ ∈ azimuthalRange l₁,
      vectorSphericalInner Φ (term l₁ m₁) =
        if l = l₁ ∧ m = m₁ then
          cY * (Z₀ * (aE l m * (1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
              Complex.sphericalHankel1 l (k * (r₀ : ℂ))))) +
          cZ * (Z₀ * (aE l m * (Complex.I / (k * (r₀ : ℂ)) *
              Complex.riccatiHankel1 l (k * (r₀ : ℂ))))) +
          cX * (Z₀ * (aM l m * Complex.sphericalHankel1 l (k * (r₀ : ℂ))))
        else 0 := by
    intro l₁ hl₁ m₁ hm₁
    have hl₁' : 1 ≤ l₁ := (Finset.mem_Icc.mp hl₁).1
    have hm₁' : m₁.natAbs ≤ l₁ := order_mem_azimuthalRange.mp hm₁
    rw [show term l₁ m₁ = fun u ↦
        (Z₀ * (aE l₁ m₁ * (1 / (k * (r₀ : ℂ)) * (degreeFactor l₁ : ℂ) *
          Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ))))) • paperVectorHarmonicY l₁ m₁ u +
        (Z₀ * (aE l₁ m₁ * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l₁ (k * (r₀ : ℂ))))) • paperVectorHarmonicZ l₁ m₁ u +
        (Z₀ * (aM l₁ m₁ * Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ)))) •
          paperVectorHarmonicX l₁ m₁ u from rfl,
      vectorSphericalInner_three_smul_right hΦ
        (continuous_paperVectorHarmonicY_unitSphere l₁ m₁)
        (continuous_paperVectorHarmonicZ_unitSphere l₁ m₁)
        (continuous_paperVectorHarmonicX_unitSphere l₁ m₁),
      hY l₁ m₁ hl₁' hm₁', hZ l₁ m₁ hl₁' hm₁', hX l₁ m₁ hl₁' hm₁']
    by_cases heq' : l = l₁ ∧ m = m₁
    · rcases heq' with ⟨rfl, rfl⟩
      simp; ring
    · have hp : (l, m) ≠ (l₁, m₁) := fun h ↦ heq' (Prod.ext_iff.mp h)
      simp [hp, heq']
  have hl_mem : l ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hl, hlN⟩
  have hm_mem : m ∈ azimuthalRange l := order_mem_azimuthalRange.mpr hm
  rw [Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun m₁ hm₁ ↦ hmode l₁ hl₁ m₁ hm₁,
    Finset.sum_eq_single l (fun l₁ _ hne ↦ Finset.sum_eq_zero fun m₁ _ ↦ by simp [hne.symm])
      (fun hlabs ↦ absurd hl_mem hlabs),
    Finset.sum_eq_single m (fun m₁ _ hne ↦ by simp [hne.symm])
      (fun hmabs ↦ absurd hm_mem hmabs)]
  simp

private lemma inner_multipoleMagneticSum_core {r₀ : ℝ} (hr₀ : 0 < r₀) {k : ℂ} (hk : k ≠ 0)
    (N : ℕ) (aE aM : ℕ → ℤ → ℂ) {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hlN : l ≤ N) (Φ : Vec3R → Vec3C) (hΦ : Continuous (fun u : UnitSphere3 ↦ Φ u.1.ofLp))
    (cY cX cZ : ℂ)
    (hY : ∀ l₁ m₁, 1 ≤ l₁ → m₁.natAbs ≤ l₁ →
      vectorSphericalInner Φ (paperVectorHarmonicY l₁ m₁) = if (l, m) = (l₁, m₁) then cY else 0)
    (hX : ∀ l₁ m₁, 1 ≤ l₁ → m₁.natAbs ≤ l₁ →
      vectorSphericalInner Φ (paperVectorHarmonicX l₁ m₁) = if (l, m) = (l₁, m₁) then cX else 0)
    (hZ : ∀ l₁ m₁, 1 ≤ l₁ → m₁.natAbs ≤ l₁ →
      vectorSphericalInner Φ (paperVectorHarmonicZ l₁ m₁) = if (l, m) = (l₁, m₁) then cZ else 0) :
    vectorSphericalInner Φ (fun u ↦ multipoleMagneticSum N k aE aM (r₀ • u)) =
      cY * (aM l m * (-1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) +
      cX * (aE l m * Complex.sphericalHankel1 l (k * (r₀ : ℂ))) -
      cZ * (aM l m * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l (k * (r₀ : ℂ)))) := by
  let term : ℕ → ℤ → Vec3R → Vec3C := fun l₁ m₁ u ↦
    (aM l₁ m₁ * (-1 / (k * (r₀ : ℂ)) * (degreeFactor l₁ : ℂ) *
        Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ)))) • paperVectorHarmonicY l₁ m₁ u +
      (aE l₁ m₁ * Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ))) •
        paperVectorHarmonicX l₁ m₁ u +
      (-(aM l₁ m₁ * (Complex.I / (k * (r₀ : ℂ)) *
        Complex.riccatiHankel1 l₁ (k * (r₀ : ℂ))))) • paperVectorHarmonicZ l₁ m₁ u
  have heq : vectorSphericalInner Φ (fun u ↦ multipoleMagneticSum N k aE aM (r₀ • u)) =
      vectorSphericalInner Φ (fun u ↦ ∑ l₁ ∈ Finset.Icc 1 N,
        ∑ m₁ ∈ azimuthalRange l₁, term l₁ m₁ u) := by
    rw [vectorSphericalInner_def, vectorSphericalInner_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    congr 1
    simp only [multipoleMagneticSum_apply]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [expandedMagneticFieldMode_scale_unitSphere hr₀ hk (Finset.mem_Icc.mp hl₁).1
      (order_mem_azimuthalRange.mp hm₁) (aE l₁ m₁) (aM l₁ m₁) u]
    simp [term, sub_eq_add_neg]
  have hterm_cont (l₁ : ℕ) (m₁ : ℤ) :
      Continuous (fun u : UnitSphere3 ↦ term l₁ m₁ u.1.ofLp) :=
    continuous_three_smul_harm (continuous_paperVectorHarmonicY_unitSphere l₁ m₁)
      (continuous_paperVectorHarmonicX_unitSphere l₁ m₁)
      (continuous_paperVectorHarmonicZ_unitSphere l₁ m₁) _ _ _
  rw [heq, vectorSphericalInner_finset_sum_right _ _ _ hΦ fun l₁ _ ↦
    continuous_finsetSum _ fun m₁ _ ↦ hterm_cont l₁ m₁]
  have hinner : ∀ l₁ ∈ Finset.Icc 1 N,
      vectorSphericalInner Φ (fun u ↦ ∑ m₁ ∈ azimuthalRange l₁, term l₁ m₁ u) =
        ∑ m₁ ∈ azimuthalRange l₁, vectorSphericalInner Φ (term l₁ m₁) :=
    fun l₁ _ ↦ vectorSphericalInner_finset_sum_right _ _ _ hΦ fun m₁ _ ↦ hterm_cont l₁ m₁
  rw [Finset.sum_congr rfl hinner]
  have hmode : ∀ l₁ ∈ Finset.Icc 1 N, ∀ m₁ ∈ azimuthalRange l₁,
      vectorSphericalInner Φ (term l₁ m₁) =
        if l = l₁ ∧ m = m₁ then
          cY * (aM l m * (-1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
              Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) +
          cX * (aE l m * Complex.sphericalHankel1 l (k * (r₀ : ℂ))) -
          cZ * (aM l m * (Complex.I / (k * (r₀ : ℂ)) *
              Complex.riccatiHankel1 l (k * (r₀ : ℂ))))
        else 0 := by
    intro l₁ hl₁ m₁ hm₁
    have hl₁' : 1 ≤ l₁ := (Finset.mem_Icc.mp hl₁).1
    have hm₁' : m₁.natAbs ≤ l₁ := order_mem_azimuthalRange.mp hm₁
    rw [show term l₁ m₁ = fun u ↦
        (aM l₁ m₁ * (-1 / (k * (r₀ : ℂ)) * (degreeFactor l₁ : ℂ) *
          Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ)))) • paperVectorHarmonicY l₁ m₁ u +
        (aE l₁ m₁ * Complex.sphericalHankel1 l₁ (k * (r₀ : ℂ))) •
          paperVectorHarmonicX l₁ m₁ u +
        (-(aM l₁ m₁ * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l₁ (k * (r₀ : ℂ))))) • paperVectorHarmonicZ l₁ m₁ u from rfl,
      vectorSphericalInner_three_smul_right hΦ
        (continuous_paperVectorHarmonicY_unitSphere l₁ m₁)
        (continuous_paperVectorHarmonicX_unitSphere l₁ m₁)
        (continuous_paperVectorHarmonicZ_unitSphere l₁ m₁),
      hY l₁ m₁ hl₁' hm₁', hX l₁ m₁ hl₁' hm₁', hZ l₁ m₁ hl₁' hm₁']
    by_cases heq' : l = l₁ ∧ m = m₁
    · rcases heq' with ⟨rfl, rfl⟩
      simp; ring
    · have hp : (l, m) ≠ (l₁, m₁) := fun h ↦ heq' (Prod.ext_iff.mp h)
      simp [hp, heq']
  have hl_mem : l ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hl, hlN⟩
  have hm_mem : m ∈ azimuthalRange l := order_mem_azimuthalRange.mpr hm
  rw [Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun m₁ hm₁ ↦ hmode l₁ hl₁ m₁ hm₁,
    Finset.sum_eq_single l (fun l₁ _ hne ↦ Finset.sum_eq_zero fun m₁ _ ↦ by simp [hne.symm])
      (fun hlabs ↦ absurd hl_mem hlabs),
    Finset.sum_eq_single m (fun m₁ _ hne ↦ by simp [hne.symm])
      (fun hmabs ↦ absurd hm_mem hmabs)]
  simp

private lemma inner_eq_const_of_L2 {r₀ : ℝ} (hr₀ : 0 < r₀) {Φ F : Vec3R → Vec3C}
    (hΦ : Continuous (fun u : UnitSphere3 ↦ Φ u.1.ofLp))
    (hF : ContinuousOn F {y : Vec3R | euclidNormR y = r₀}) (SN : ℕ → Vec3R → Vec3C)
    (hSN : ∀ N, Continuous (fun u : UnitSphere3 ↦ SN N (r₀ • u.1.ofLp)))
    (hL2 : Tendsto (fun N ↦ ∫ u : UnitSphere3,
      complexVecNormSq (F (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂(volume : Measure E3).toSphere)
      atTop (𝓝 0))
    (l : ℕ) (c : ℂ) (hconst : ∀ N ≥ l, vectorSphericalInner Φ (fun u ↦ SN N (r₀ • u)) = c) :
    vectorSphericalInner Φ (fun u ↦ F (r₀ • u)) = c :=
  tendsto_nhds_unique
    (tendsto_vectorSphericalInner_of_L2_tendsto
      (Φ := Φ) (F := fun x ↦ F (r₀ • x)) (FN := fun N x ↦ SN N (r₀ • x))
      hΦ (continuous_on_unitSphere_of_continuousOn hr₀ hF) hSN hL2)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨l, fun N hN ↦ (hconst N hN).symm⟩))

private lemma electric_inners_of_expansion {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) :
    vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ E (r₀ • u)) =
        Z₀ * (aE l m * (1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) ∧
      vectorSphericalInner (paperVectorHarmonicZ l m) (fun u ↦ E (r₀ • u)) =
        Z₀ * (aE l m * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l (k * (r₀ : ℂ)))) ∧
      vectorSphericalInner (paperVectorHarmonicX l m) (fun u ↦ E (r₀ • u)) =
        Z₀ * (aM l m * Complex.sphericalHankel1 l (k * (r₀ : ℂ))) := by
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp with
    ⟨hr₀, _, hk, hEc, _, hL2E, _⟩
  have hFN_u (N : ℕ) :
      Continuous (fun u : UnitSphere3 ↦ multipoleElectricSum N Z₀ k aE aM (r₀ • u.1.ofLp)) :=
    continuous_on_unitSphere_of_continuousOn hr₀ fun y hy ↦
      (contDiffAt_multipoleElectricSum N Z₀ hk aE aM
        (ne_zero_of_euclidNormR_pos (hy ▸ hr₀))).continuousAt.continuousWithinAt
  have hmZ : |m| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨inner_eq_const_of_L2 hr₀ (continuous_paperVectorHarmonicY_unitSphere l m) hEc _ hFN_u
      hL2E l _ fun N hN ↦ ?_,
    inner_eq_const_of_L2 hr₀ (continuous_paperVectorHarmonicZ_unitSphere l m) hEc _ hFN_u
      hL2E l _ fun N hN ↦ ?_,
    inner_eq_const_of_L2 hr₀ (continuous_paperVectorHarmonicX_unitSphere l m) hEc _ hFN_u
      hL2E l _ fun N hN ↦ ?_⟩
  · have hres := inner_multipoleElectricSum_core hr₀ Z₀ hk N aE aM hl hm hN
      (paperVectorHarmonicY l m) (continuous_paperVectorHarmonicY_unitSphere l m) 1 0 0
      (fun l₁ m₁ _ hm₁ ↦
        vectorSphericalInner_paperVectorHarmonicY hmZ (abs_le.mpr ⟨by omega, by omega⟩))
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicY_paperVectorHarmonicZ])
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicY_paperVectorHarmonicX])
    simpa using hres
  · have hres := inner_multipoleElectricSum_core hr₀ Z₀ hk N aE aM hl hm hN
      (paperVectorHarmonicZ l m) (continuous_paperVectorHarmonicZ_unitSphere l m) 0 1 0
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY])
      (fun l₁ m₁ hl₁ hm₁ ↦ vectorSphericalInner_paperVectorHarmonicZ hl hm hl₁ hm₁)
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicX])
    simpa using hres
  · have hres := inner_multipoleElectricSum_core hr₀ Z₀ hk N aE aM hl hm hN
      (paperVectorHarmonicX l m) (continuous_paperVectorHarmonicX_unitSphere l m) 0 0 1
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicY])
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicZ])
      (fun l₁ m₁ hl₁ hm₁ ↦ vectorSphericalInner_paperVectorHarmonicX hl hm hl₁ hm₁)
    simpa using hres

private lemma magnetic_inners_of_expansion {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) :
    vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ H (r₀ • u)) =
        aM l m * (-1 / (k * (r₀ : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (r₀ : ℂ))) ∧
      vectorSphericalInner (paperVectorHarmonicX l m) (fun u ↦ H (r₀ • u)) =
        aE l m * Complex.sphericalHankel1 l (k * (r₀ : ℂ)) ∧
      vectorSphericalInner (paperVectorHarmonicZ l m) (fun u ↦ H (r₀ • u)) =
        -(aM l m * (Complex.I / (k * (r₀ : ℂ)) *
          Complex.riccatiHankel1 l (k * (r₀ : ℂ)))) := by
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp with
    ⟨hr₀, _, hk, _, hHc, _, hL2H⟩
  have hFN_u (N : ℕ) :
      Continuous (fun u : UnitSphere3 ↦ multipoleMagneticSum N k aE aM (r₀ • u.1.ofLp)) :=
    continuous_on_unitSphere_of_continuousOn hr₀ fun y hy ↦
      (contDiffAt_multipoleMagneticSum N hk aE aM
        (ne_zero_of_euclidNormR_pos (hy ▸ hr₀))).continuousAt.continuousWithinAt
  have hmZ : |m| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨inner_eq_const_of_L2 hr₀ (continuous_paperVectorHarmonicY_unitSphere l m) hHc _ hFN_u
      hL2H l _ fun N hN ↦ ?_,
    inner_eq_const_of_L2 hr₀ (continuous_paperVectorHarmonicX_unitSphere l m) hHc _ hFN_u
      hL2H l _ fun N hN ↦ ?_,
    inner_eq_const_of_L2 hr₀ (continuous_paperVectorHarmonicZ_unitSphere l m) hHc _ hFN_u
      hL2H l _ fun N hN ↦ ?_⟩
  · have hres := inner_multipoleMagneticSum_core hr₀ hk N aE aM hl hm hN
      (paperVectorHarmonicY l m) (continuous_paperVectorHarmonicY_unitSphere l m) 1 0 0
      (fun l₁ m₁ _ hm₁ ↦
        vectorSphericalInner_paperVectorHarmonicY hmZ (abs_le.mpr ⟨by omega, by omega⟩))
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicY_paperVectorHarmonicX])
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicY_paperVectorHarmonicZ])
    simpa using hres
  · have hres := inner_multipoleMagneticSum_core hr₀ hk N aE aM hl hm hN
      (paperVectorHarmonicX l m) (continuous_paperVectorHarmonicX_unitSphere l m) 0 1 0
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicY])
      (fun l₁ m₁ hl₁ hm₁ ↦ vectorSphericalInner_paperVectorHarmonicX hl hm hl₁ hm₁)
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicZ])
    simpa using hres
  · have hres := inner_multipoleMagneticSum_core hr₀ hk N aE aM hl hm hN
      (paperVectorHarmonicZ l m) (continuous_paperVectorHarmonicZ_unitSphere l m) 0 0 1
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY])
      (fun l₁ m₁ _ _ ↦ by
        simp [vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicX])
      (fun l₁ m₁ hl₁ hm₁ ↦ vectorSphericalInner_paperVectorHarmonicZ hl hm hl₁ hm₁)
    simpa using hres


/-- Radial electric coefficient extraction formula `(eq:Coeff_radial)` part 1:
$a_E(l, m) = \frac{1}{Z_0 h_l^{(1)}(k r_0)} \frac{k r_0}{\sqrt{l(l+1)}}
\int_{\mathbb{S}^2} \mathbf{Y}_{lm}^* \cdot \mathbf{E}(r_0 \hat{u})\, d\Omega$. -/
theorem coeffAE_eq_radial_integral {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hh : Complex.sphericalHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aE l m =
      (1 / Z₀) * (1 / Complex.sphericalHankel1 l (k * (r₀ : ℂ))) *
        ((k * (r₀ : ℂ)) / (degreeFactor l : ℂ)) *
        vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ E (r₀ • u)) := by
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp with
    ⟨hr₀, hZ, hk, _, _, _, _⟩
  have hrC : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hdeg : (degreeFactor l : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hl
  rw [(electric_inners_of_expansion hexp hl hm).1]
  field_simp [hZ, hk, hrC, hdeg, hh]

/-- Radial magnetic coefficient extraction formula `(eq:Coeff_radial)` part 2:
$a_M(l, m) = \frac{-1}{h_l^{(1)}(k r_0)} \frac{k r_0}{\sqrt{l(l+1)}}
\int_{\mathbb{S}^2} \mathbf{Y}_{lm}^* \cdot \mathbf{H}(r_0 \hat{u})\, d\Omega$. -/
theorem coeffAM_eq_radial_integral {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hh : Complex.sphericalHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aM l m =
      (-1 / Complex.sphericalHankel1 l (k * (r₀ : ℂ))) *
        ((k * (r₀ : ℂ)) / (degreeFactor l : ℂ)) *
        vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ H (r₀ • u)) := by
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp with
    ⟨hr₀, _, hk, _, _, _, _⟩
  have hrC : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hdeg : (degreeFactor l : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hl
  rw [(magnetic_inners_of_expansion hexp hl hm).1]
  field_simp [hk, hrC, hdeg, hh]

/-- Radial magnetic induction coefficient extraction formula in terms of
$\mathbf{B} = \mu_0 \mathbf{H}$ ($\mu_0 \ne 0$). -/
theorem coeffAM_eq_radial_induction_integral {r₀ : ℝ} {Z₀ k : ℂ} {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    {aE aM : ℕ → ℤ → ℂ} {E H : Vec3R → Vec3C}
    (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hh : Complex.sphericalHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aM l m =
      (-1 / ((μ₀ : ℂ) * Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) *
        ((k * (r₀ : ℂ)) / (degreeFactor l : ℂ)) *
        vectorSphericalInner (paperVectorHarmonicY l m)
          (fun u ↦ magneticInductionOf μ₀ H (r₀ • u)) := by
  have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  have hB : vectorSphericalInner (paperVectorHarmonicY l m)
      (fun u ↦ magneticInductionOf μ₀ H (r₀ • u)) =
      (μ₀ : ℂ) * vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ H (r₀ • u)) := by
    simp_rw [magneticInductionOf_apply, ← vectorSphericalInner_smul_right]
  rw [hB, coeffAM_eq_radial_integral hexp hl hm hh]
  field_simp [hμC, hh]

/-- Repaired tangential electric extraction formula `(eq:Coeff_Electric)` part 1 (restoring the
missing factor $-i k = k / i$ in line 259):
$a_E(l, m) = \frac{-i k r_0}{Z_0} \left(\left[\frac{\partial}{\partial r}
(r h_l^{(1)}(kr))\right]_{r=r_0}\right)^{-1}
\int_{\mathbb{S}^2} \mathbf{Z}_{lm}^* \cdot \mathbf{E}(r_0 \hat{u})\, d\Omega$. -/
theorem coeffAE_eq_tangential_electric_integral {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hric : Complex.riccatiHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aE l m =
      (-Complex.I * k * (r₀ : ℂ) / Z₀) *
        (deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) r₀)⁻¹ *
        vectorSphericalInner (paperVectorHarmonicZ l m) (fun u ↦ E (r₀ • u)) := by
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp with
    ⟨hr₀, hZ, hk, _, _, _, _⟩
  have hrC : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  rw [Complex.deriv_mul_sphericalHankel1_scale l hk hr₀.ne',
    (electric_inners_of_expansion hexp hl hm).2.1]
  field_simp [hZ, hk, hrC, hric]
  rw [Complex.I_sq]
  ring

/-- Tangential electric extraction formula `(eq:Coeff_Electric)` part 2:
$a_M(l, m) = \frac{1}{Z_0 h_l^{(1)}(k r_0)}
\int_{\mathbb{S}^2} \mathbf{X}_{lm}^* \cdot \mathbf{E}(r_0 \hat{u})\, d\Omega$. -/
theorem coeffAM_eq_tangential_electric_integral {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hh : Complex.sphericalHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aM l m =
      (1 / (Z₀ * Complex.sphericalHankel1 l (k * (r₀ : ℂ)))) *
        vectorSphericalInner (paperVectorHarmonicX l m) (fun u ↦ E (r₀ • u)) := by
  have hZ := ((isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp).2.1
  rw [(electric_inners_of_expansion hexp hl hm).2.2]
  field_simp [hZ, hh]

/-- Tangential magnetic extraction formula `(eq:Coeff_Magnetic)` part 1:
$a_E(l, m) = \frac{1}{h_l^{(1)}(k r_0)}
\int_{\mathbb{S}^2} \mathbf{X}_{lm}^* \cdot \mathbf{H}(r_0 \hat{u})\, d\Omega$. -/
theorem coeffAE_eq_tangential_magnetic_integral {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hh : Complex.sphericalHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aE l m =
      (1 / Complex.sphericalHankel1 l (k * (r₀ : ℂ))) *
        vectorSphericalInner (paperVectorHarmonicX l m) (fun u ↦ H (r₀ • u)) := by
  rw [(magnetic_inners_of_expansion hexp hl hm).2.1]
  field_simp [hh]

/-- Repaired tangential magnetic extraction formula `(eq:Coeff_Magnetic)` part 2 (restoring the
missing factor $i k = -k / i$ in line 278):
$a_M(l, m) = i k r_0 \left(\left[\frac{\partial}{\partial r}
(r h_l^{(1)}(kr))\right]_{r=r_0}\right)^{-1}
\int_{\mathbb{S}^2} \mathbf{Z}_{lm}^* \cdot \mathbf{H}(r_0 \hat{u})\, d\Omega$. -/
theorem coeffAM_eq_tangential_magnetic_integral {r₀ : ℝ} {Z₀ k : ℂ} {aE aM : ℕ → ℤ → ℂ}
    {E H : Vec3R → Vec3C} (hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE aM E H)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    (hric : Complex.riccatiHankel1 l (k * (r₀ : ℂ)) ≠ 0) :
    aM l m =
      (Complex.I * k * (r₀ : ℂ)) *
        (deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) r₀)⁻¹ *
        vectorSphericalInner (paperVectorHarmonicZ l m) (fun u ↦ H (r₀ • u)) := by
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp with
    ⟨hr₀, _, hk, _, _, _, _⟩
  have hrC : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  rw [Complex.deriv_mul_sphericalHankel1_scale l hk hr₀.ne',
    (magnetic_inners_of_expansion hexp hl hm).2.2]
  field_simp [hk, hrC, hric]
  rw [Complex.I_sq]
  ring

/-! ### Three-Way Boundary and Exterior Characterization Equivalence -/

private lemma inner_paperVectorHarmonicY_eq_of_radial {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F₁ F₂ : Vec3R → Vec3C} (hF : ∀ y : Vec3R, euclidNormR y = r₀ →
      realToComplexVec (unitRadialNormal y) ⬝ᵥ F₁ y =
        realToComplexVec (unitRadialNormal y) ⬝ᵥ F₂ y) (l : ℕ) (m : ℤ) :
    vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ F₁ (r₀ • u)) =
      vectorSphericalInner (paperVectorHarmonicY l m) (fun u ↦ F₂ (r₀ • u)) := by
  rw [vectorSphericalInner_def, vectorSphericalInner_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hy : euclidNormR (r₀ • u.1.ofLp) = r₀ := euclidNormR_smul_ofLp_unitSphere hr₀ u
  have hu : unitRadialNormal u.1.ofLp = unitRadialNormal (r₀ • u.1.ofLp) := by
    rw [unitRadialNormal_smul_pos hr₀]
  simp only [paperVectorHarmonicY_eq_smul_unitRadialNormal, hermitianDot_smul_left,
    hermitianDot_realToComplexVec_left]
  rw [hu, hF _ hy]

private lemma inner_paperVectorHarmonicZ_eq_of_tangential {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F₁ F₂ : Vec3R → Vec3C} (htan : ∀ y : Vec3R, euclidNormR y = r₀ →
      tangentialTrace unitRadialNormal F₁ y = tangentialTrace unitRadialNormal F₂ y)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) :
    vectorSphericalInner (paperVectorHarmonicZ l m) (fun u ↦ F₁ (r₀ • u)) =
      vectorSphericalInner (paperVectorHarmonicZ l m) (fun u ↦ F₂ (r₀ • u)) := by
  rw [vectorSphericalInner_def, vectorSphericalInner_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hy : euclidNormR (r₀ • u.1.ofLp) = r₀ := euclidNormR_smul_ofLp_unitSphere hr₀ u
  have hZ_eq := paperVectorHarmonicZ_smul_pos hl hm hr₀ u.1.ofLp
  calc hermitianDot (paperVectorHarmonicZ l m u.1.ofLp) (F₁ (r₀ • u.1.ofLp))
    _ = hermitianDot (paperVectorHarmonicZ l m (r₀ • u.1.ofLp)) (F₁ (r₀ • u.1.ofLp)) := by
        rw [hZ_eq]
    _ = -hermitianDot (paperVectorHarmonicX l m (r₀ • u.1.ofLp))
          (tangentialTrace unitRadialNormal F₁ (r₀ • u.1.ofLp)) := by
        rw [hermitianDot_paperVectorHarmonicX_tangentialTrace, neg_neg]
    _ = -hermitianDot (paperVectorHarmonicX l m (r₀ • u.1.ofLp))
          (tangentialTrace unitRadialNormal F₂ (r₀ • u.1.ofLp)) := by
        rw [htan _ hy]
    _ = hermitianDot (paperVectorHarmonicZ l m (r₀ • u.1.ofLp)) (F₂ (r₀ • u.1.ofLp)) := by
        rw [hermitianDot_paperVectorHarmonicX_tangentialTrace, neg_neg]
    _ = hermitianDot (paperVectorHarmonicZ l m u.1.ofLp) (F₂ (r₀ • u.1.ofLp)) := by
        rw [hZ_eq]

private lemma inner_paperVectorHarmonicX_eq_of_tangential {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F₁ F₂ : Vec3R → Vec3C} (htan : ∀ y : Vec3R, euclidNormR y = r₀ →
      tangentialTrace unitRadialNormal F₁ y = tangentialTrace unitRadialNormal F₂ y)
    {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) :
    vectorSphericalInner (paperVectorHarmonicX l m) (fun u ↦ F₁ (r₀ • u)) =
      vectorSphericalInner (paperVectorHarmonicX l m) (fun u ↦ F₂ (r₀ • u)) := by
  rw [vectorSphericalInner_def, vectorSphericalInner_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hy : euclidNormR (r₀ • u.1.ofLp) = r₀ := euclidNormR_smul_ofLp_unitSphere hr₀ u
  have hx0 := smul_ofLp_unitSphere_ne_zero hr₀ u
  have hX_eq := paperVectorHarmonicX_smul_pos hl hm hr₀ u.1.ofLp
  calc hermitianDot (paperVectorHarmonicX l m u.1.ofLp) (F₁ (r₀ • u.1.ofLp))
    _ = hermitianDot (paperVectorHarmonicX l m (r₀ • u.1.ofLp)) (F₁ (r₀ • u.1.ofLp)) := by
        rw [hX_eq]
    _ = hermitianDot (paperVectorHarmonicZ l m (r₀ • u.1.ofLp))
          (tangentialTrace unitRadialNormal F₁ (r₀ • u.1.ofLp)) :=
        (hermitianDot_paperVectorHarmonicZ_tangentialTrace l m F₁ hx0).symm
    _ = hermitianDot (paperVectorHarmonicZ l m (r₀ • u.1.ofLp))
          (tangentialTrace unitRadialNormal F₂ (r₀ • u.1.ofLp)) := by
        rw [htan _ hy]
    _ = hermitianDot (paperVectorHarmonicX l m (r₀ • u.1.ofLp)) (F₂ (r₀ • u.1.ofLp)) :=
        hermitianDot_paperVectorHarmonicZ_tangentialTrace l m F₂ hx0
    _ = hermitianDot (paperVectorHarmonicX l m u.1.ofLp) (F₂ (r₀ • u.1.ofLp)) := by
        rw [hX_eq]

/-- If two continuous fields $(E_1, H_1)$ and $(E_2, H_2)$ admit outgoing multipole expansions
with identical coefficients $(a_E(l,m), a_M(l,m))$ for all $1 \le l$, $|m| \le l$ on
$\partial B(0, r_0)$, then $E_1 = E_2$ and $H_1 = H_2$ everywhere on
$\{y \in \mathbb{R}^3 : \|y\|_2 = r_0\}$. -/
theorem eqOn_sphere_of_same_outgoingMultipole {r₀ : ℝ} {Z₀ k : ℂ}
    {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE₂ aM₂ E₂ H₂)
    (hcoeff : ∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) :
    ∀ y : Vec3R, euclidNormR y = r₀ → E₁ y = E₂ y ∧ H₁ y = H₂ y := by
  let σ := (volume : Measure E3).toSphere
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp₁ with
    ⟨hr₀, _, hk, hEc₁, hHc₁, hLAE, hLAH⟩
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp₂ with
    ⟨_, _, _, hEc₂, hHc₂, hLBE₀, hLBH₀⟩
  have hE₁c := continuous_on_unitSphere_of_continuousOn hr₀ hEc₁
  have hH₁c := continuous_on_unitSphere_of_continuousOn hr₀ hHc₁
  have hE₂c := continuous_on_unitSphere_of_continuousOn hr₀ hEc₂
  have hH₂c := continuous_on_unitSphere_of_continuousOn hr₀ hHc₂
  have hsumE : ∀ N x,
      multipoleElectricSum N Z₀ k aE₁ aM₁ x = multipoleElectricSum N Z₀ k aE₂ aM₂ x := by
    intro N x
    simp only [multipoleElectricSum_apply]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rcases hcoeff l m (Finset.mem_Icc.mp hl).1 (order_mem_azimuthalRange.mp hm) with ⟨hEeq, hMeq⟩
    rw [hEeq, hMeq]
  have hsumH : ∀ N x,
      multipoleMagneticSum N k aE₁ aM₁ x = multipoleMagneticSum N k aE₂ aM₂ x := by
    intro N x
    simp only [multipoleMagneticSum_apply]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rcases hcoeff l m (Finset.mem_Icc.mp hl).1 (order_mem_azimuthalRange.mp hm) with ⟨hEeq, hMeq⟩
    rw [hEeq, hMeq]
  have htri (u v : Vec3C) : complexVecNormSq (u + v) ≤
      2 * complexVecNormSq u + 2 * complexVecNormSq v := by
    simp only [complexVecNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hn : ‖u i + v i‖ ^ 2 ≤ (‖u i‖ + ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
  have hneg (u : Vec3C) : complexVecNormSq (-u) = complexVecNormSq u := by
    simp [complexVecNormSq_def]
  have vanish_of_tendsto : ∀ (A B : Vec3R → Vec3C)
      (_ : Continuous (fun u : UnitSphere3 ↦ A (r₀ • u.1.ofLp)))
      (_ : Continuous (fun u : UnitSphere3 ↦ B (r₀ • u.1.ofLp)))
      (SN : ℕ → Vec3R → Vec3C)
      (_ : ∀ N, Continuous (fun u : UnitSphere3 ↦ SN N (r₀ • u.1.ofLp)))
      (_ : Tendsto (fun N ↦ ∫ u : UnitSphere3,
        complexVecNormSq (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) atTop (𝓝 0))
      (_ : Tendsto (fun N ↦ ∫ u : UnitSphere3,
        complexVecNormSq (B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) atTop (𝓝 0)),
      ∀ y : Vec3R, euclidNormR y = r₀ → A y = B y := by
    intro A B hAc hBc SN hSNc hLA hLB y hy
    let f : UnitSphere3 → ℝ := fun u ↦ complexVecNormSq (A (r₀ • u.1.ofLp) - B (r₀ • u.1.ofLp))
    have hf_cont : Continuous f := continuous_complexVecNormSq_comp (hAc.sub hBc)
    have hf_int : Integrable f σ := integrable_unitSphere_of_continuous hf_cont
    have hf_le : ∀ N, (∫ u : UnitSphere3, f u ∂σ) ≤
        2 * (∫ u : UnitSphere3, complexVecNormSq (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) +
        2 * (∫ u : UnitSphere3,
          complexVecNormSq (B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) := by
      intro N
      have hA_int : Integrable (fun u : UnitSphere3 ↦
          complexVecNormSq (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp))) σ :=
        integrable_unitSphere_of_continuous (continuous_complexVecNormSq_comp (hAc.sub (hSNc N)))
      have hB_int : Integrable (fun u : UnitSphere3 ↦
          complexVecNormSq (B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp))) σ :=
        integrable_unitSphere_of_continuous (continuous_complexVecNormSq_comp (hBc.sub (hSNc N)))
      calc (∫ u : UnitSphere3, f u ∂σ)
        _ ≤ ∫ u : UnitSphere3,
              (2 * complexVecNormSq (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) +
                2 * complexVecNormSq (B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp))) ∂σ := by
            refine integral_mono hf_int ((hA_int.const_mul 2).add (hB_int.const_mul 2)) fun u ↦ ?_
            dsimp only [f]
            rw [show A (r₀ • u.1.ofLp) - B (r₀ • u.1.ofLp) =
              (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) +
                (-(B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp))) by abel]
            simpa only [hneg] using
              htri (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp))
                (-(B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)))
        _ = 2 * (∫ u : UnitSphere3,
              complexVecNormSq (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) +
            2 * (∫ u : UnitSphere3,
              complexVecNormSq (B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) := by
            rw [integral_add (hA_int.const_mul 2) (hB_int.const_mul 2), integral_const_mul,
              integral_const_mul]
    have hf_lim : Tendsto (fun N ↦
        2 * (∫ u : UnitSphere3, complexVecNormSq (A (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ) +
        2 * (∫ u : UnitSphere3, complexVecNormSq (B (r₀ • u.1.ofLp) - SN N (r₀ • u.1.ofLp)) ∂σ))
        atTop (𝓝 0) := by
      simpa using (hLA.const_mul 2).add (hLB.const_mul 2)
    have hf_le0 : (∫ u : UnitSphere3, f u ∂σ) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hf_lim hf_le
    have hf_nn : 0 ≤ ∫ u : UnitSphere3, f u ∂σ := integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
    have hf_zero : (∫ u : UnitSphere3, f u ∂σ) = 0 := le_antisymm hf_le0 hf_nn
    have hf_all := eq_zero_of_integral_toSphere_eq_zero_of_continuous_nonneg hf_cont
      (fun _ ↦ complexVecNormSq_nonneg _) hf_zero
    have hy0 : y ≠ 0 := ne_zero_of_euclidNormR_pos (hy ▸ hr₀)
    have hu_norm : ‖vec3RToEuclid3 (unitRadialNormal y)‖ = 1 := by
      rw [norm_vec3RToEuclid3, euclidNormR_unitRadialNormal hy0]
    let u₀ : UnitSphere3 := ⟨vec3RToEuclid3 (unitRadialNormal y),
      mem_sphere_zero_iff_norm.mpr hu_norm⟩
    have huy : r₀ • u₀.1.ofLp = y := by
      have hu_ofLp : u₀.1.ofLp = unitRadialNormal y := by
        dsimp only [u₀]; rw [vec3RToEuclid3_def]
      rw [hu_ofLp, ← hy, euclidNormR_smul_unitRadialNormal]
    have h0 := hf_all u₀
    dsimp only [f] at h0
    rw [huy, complexVecNormSq_eq_zero_iff, sub_eq_zero] at h0
    exact h0
  have hSNEc : ∀ N, Continuous (fun u : UnitSphere3 ↦
      multipoleElectricSum N Z₀ k aE₁ aM₁ (r₀ • u.1.ofLp)) := fun N ↦
    continuous_on_unitSphere_of_continuousOn hr₀ fun y hy ↦
      (contDiffAt_multipoleElectricSum N Z₀ hk aE₁ aM₁
        (ne_zero_of_euclidNormR_pos (hy ▸ hr₀))).continuousAt.continuousWithinAt
  have hSNHc : ∀ N, Continuous (fun u : UnitSphere3 ↦
      multipoleMagneticSum N k aE₁ aM₁ (r₀ • u.1.ofLp)) := fun N ↦
    continuous_on_unitSphere_of_continuousOn hr₀ fun y hy ↦
      (contDiffAt_multipoleMagneticSum N hk aE₁ aM₁
        (ne_zero_of_euclidNormR_pos (hy ▸ hr₀))).continuousAt.continuousWithinAt
  have hLBE : Tendsto (fun N ↦ ∫ u : UnitSphere3,
      complexVecNormSq (E₂ (r₀ • u.1.ofLp) -
        multipoleElectricSum N Z₀ k aE₁ aM₁ (r₀ • u.1.ofLp)) ∂σ) atTop (𝓝 0) := by
    simpa only [hsumE] using hLBE₀
  have hLBH : Tendsto (fun N ↦ ∫ u : UnitSphere3,
      complexVecNormSq (H₂ (r₀ • u.1.ofLp) -
        multipoleMagneticSum N k aE₁ aM₁ (r₀ • u.1.ofLp)) ∂σ) atTop (𝓝 0) := by
    simpa only [hsumH] using hLBH₀
  intro y hy
  exact ⟨vanish_of_tendsto E₁ E₂ hE₁c hE₂c _ hSNEc hLAE hLBE y hy,
    vanish_of_tendsto H₁ H₂ hH₁c hH₂c _ hSNHc hLAH hLBH y hy⟩

/-- **Three-way equivalence on the enclosing sphere $S_e$**: for any real nonzero wavenumber $k$,
$r_0 > 0$, $Z_0 \ne 0$, $\mu_0 \ne 0$, and any two fields $(E_1, H_1)$ and $(E_2, H_2)$ admitting
outgoing multipole expansions on $\partial B(0, r_0)$, specifying $(E_r, B_r)$, tangential $E_t$,
tangential $B_t$, the multipole coefficients $(a_E, a_M)$, or the full fields $(E, H, B)$ on $S_e$
are all equivalent. -/
theorem tfae_boundaryCharacterization_of_isOutgoingMultipoleOnSphere {r₀ μ₀ kR : ℝ} (hμ₀ : μ₀ ≠ 0)
    (hkR : kR ≠ 0) {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂) :
    List.TFAE [
      MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁) E₂ (magneticInductionOf μ₀ H₂),
      MatchesTangentialOn .electric (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂),
      MatchesTangentialOn .magnetic (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂),
      (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m),
      (∀ y : Vec3R, euclidNormR y = r₀ →
        E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
          magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y)
    ] := by
  have hr₀ : 0 < r₀ := ((isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp hexp₁).1
  have hkr : kR * r₀ ≠ 0 := mul_ne_zero hkR hr₀.ne'
  have hk_cast : (kR : ℂ) * (r₀ : ℂ) = ((kR * r₀ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  have hh_ne : ∀ l : ℕ, Complex.sphericalHankel1 l ((kR : ℂ) * (r₀ : ℂ)) ≠ 0 := fun l ↦ by
    rw [hk_cast]; exact Complex.sphericalHankel1_ofReal_ne_zero l hkr
  have hric_ne : ∀ l : ℕ, Complex.riccatiHankel1 l ((kR : ℂ) * (r₀ : ℂ)) ≠ 0 := fun l ↦ by
    rw [hk_cast]; exact Complex.riccatiHankel1_ofReal_ne_zero l hkr
  have h14 : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁) E₂
      (magneticInductionOf μ₀ H₂) →
      (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := by
    intro hrad l m hl hm
    have hrad' := (matchesRadialOnSphere_def _ _ _ _ _).mp hrad
    have hYE := inner_paperVectorHarmonicY_eq_of_radial hr₀ (fun y hy ↦ (hrad' y hy).1) l m
    have hYB := inner_paperVectorHarmonicY_eq_of_radial hr₀ (fun y hy ↦ (hrad' y hy).2) l m
    exact ⟨by rw [coeffAE_eq_radial_integral hexp₁ hl hm (hh_ne l),
        coeffAE_eq_radial_integral hexp₂ hl hm (hh_ne l), hYE],
      by rw [coeffAM_eq_radial_induction_integral hμ₀ hexp₁ hl hm (hh_ne l),
        coeffAM_eq_radial_induction_integral hμ₀ hexp₂ hl hm (hh_ne l), hYB]⟩
  have h24 : MatchesTangentialOn .electric (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂) →
      (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := by
    intro htan l m hl hm
    have htan_E := (matchesTangentialOn_outerSphere_iff hr₀).mp htan
    have hZE := inner_paperVectorHarmonicZ_eq_of_tangential hr₀ htan_E hl hm
    have hXE := inner_paperVectorHarmonicX_eq_of_tangential hr₀ htan_E hl hm
    exact ⟨by rw [coeffAE_eq_tangential_electric_integral hexp₁ hl hm (hric_ne l),
        coeffAE_eq_tangential_electric_integral hexp₂ hl hm (hric_ne l), hZE],
      by rw [coeffAM_eq_tangential_electric_integral hexp₁ hl hm (hh_ne l),
        coeffAM_eq_tangential_electric_integral hexp₂ hl hm (hh_ne l), hXE]⟩
  have h34 : MatchesTangentialOn .magnetic (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂) →
      (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := by
    intro htan l m hl hm
    have htan_H := (matchesTangentialOn_outerSphere_iff hr₀).mp
      ((matchesTangentialOn_magnetic_iff_induction hμ₀).mpr htan)
    have hXH := inner_paperVectorHarmonicX_eq_of_tangential hr₀ htan_H hl hm
    have hZH := inner_paperVectorHarmonicZ_eq_of_tangential hr₀ htan_H hl hm
    exact ⟨by rw [coeffAE_eq_tangential_magnetic_integral hexp₁ hl hm (hh_ne l),
        coeffAE_eq_tangential_magnetic_integral hexp₂ hl hm (hh_ne l), hXH],
      by rw [coeffAM_eq_tangential_magnetic_integral hexp₁ hl hm (hric_ne l),
        coeffAM_eq_tangential_magnetic_integral hexp₂ hl hm (hric_ne l), hZH]⟩
  have h45 : (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) →
      (∀ y : Vec3R, euclidNormR y = r₀ →
        E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
          magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) := by
    intro hcoeff y hy
    rcases eqOn_sphere_of_same_outgoingMultipole hexp₁ hexp₂ hcoeff y hy with ⟨hE, hH⟩
    exact ⟨hE, hH, by simp [magneticInductionOf_apply, hH]⟩
  have h51 : (∀ y : Vec3R, euclidNormR y = r₀ →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) →
      MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂) := by
    rw [matchesRadialOnSphere_def]
    intro h y hy
    rcases h y hy with ⟨hE, _, hB⟩
    exact ⟨by rw [hE], by rw [hB]⟩
  have h52 : (∀ y : Vec3R, euclidNormR y = r₀ →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) →
      MatchesTangentialOn .electric (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂) := fun h ↦
    (matchesTangentialOn_outerSphere_iff hr₀).mpr fun y hy ↦ by
      rw [tangentialTrace_apply, tangentialTrace_apply, (h y hy).1]
  have h53 : (∀ y : Vec3R, euclidNormR y = r₀ →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) →
      MatchesTangentialOn .magnetic (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂) := fun h ↦
    (matchesTangentialOn_outerSphere_iff hr₀).mpr fun y hy ↦ by
      rw [tangentialTrace_apply, tangentialTrace_apply, (h y hy).2.2]
  tfae_finish

/-- **Three-way equivalence on the entire exterior region $\{x \in \mathbb{R}^3 : r_0 \le
\|x\|_2\}$ including $S_e$**: matching $(E_r, B_r)$, tangential $E_t$, or tangential $B_t$ on $S_e$
uniquely determines the multipole coefficients $(a_E, a_M)$ and hence uniquely determines
$(E, H, B)$ everywhere outside and on the enclosing sphere $\partial B(0, r_0)$. -/
theorem tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior {r₀ μ₀ kR : ℝ}
    (hμ₀ : μ₀ ≠ 0) (hkR : kR ≠ 0) {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hexp₁ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂) :
    List.TFAE [
      MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁) E₂ (magneticInductionOf μ₀ H₂),
      MatchesTangentialOn .electric (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂),
      MatchesTangentialOn .magnetic (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂),
      (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m),
      (∀ y : Vec3R, r₀ ≤ euclidNormR y →
        E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
          magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y)
    ] := by
  have h1' := (isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp₁
  have h2' := (isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp₂
  have ht := tfae_boundaryCharacterization_of_isOutgoingMultipoleOnSphere hμ₀ hkR
    (h1'.2 r₀ le_rfl) (h2'.2 r₀ le_rfl)
  have h45 : (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) →
      (∀ y : Vec3R, r₀ ≤ euclidNormR y →
        E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
          magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) := by
    intro hcoeff y hy
    rcases eqOn_sphere_of_same_outgoingMultipole (h1'.2 _ hy) (h2'.2 _ hy) hcoeff y rfl with
      ⟨hE, hH⟩
    exact ⟨hE, hH, by simp [magneticInductionOf_apply, hH]⟩
  have h54 : (∀ y : Vec3R, r₀ ≤ euclidNormR y →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) →
      (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := fun h ↦
    (ht.out 5 4).mp (fun y (hy : euclidNormR y = r₀) ↦ h y hy.symm.le)
  have h51 : _ → MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂) := fun h ↦ (ht.out 4 1).mp (h54 h)
  have h52 : _ → MatchesTangentialOn .electric (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂) := fun h ↦ (ht.out 4 2).mp (h54 h)
  have h53 : _ → MatchesTangentialOn .magnetic (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂) := fun h ↦ (ht.out 4 3).mp (h54 h)
  have h14 := (ht.out 1 4).mp
  have h24 := (ht.out 2 4).mp
  have h34 := (ht.out 3 4).mp
  tfae_finish

/-- Direct boundary bridge used by the proposed uniqueness theorem: matching radial components
$(E_r, B_r)$ on $S_e$ implies matching tangential electric or magnetic trace on $S_e$. -/
theorem matchesTangentialOn_outerSphere_of_matchesRadialOnSphere (comp : TangentialComponent)
    {r₀ μ₀ kR : ℝ} (hμ₀ : μ₀ ≠ 0) (hkR : kR ≠ 0) {Z₀ : ℂ}
    {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    MatchesTangentialOn comp (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂) := by
  have ht := tfae_boundaryCharacterization_of_isOutgoingMultipoleOnSphere hμ₀ hkR hexp₁ hexp₂
  cases comp with
  | electric => exact (ht.out 1 2).mp hrad
  | magnetic => exact (ht.out 1 3).mp hrad

end Papers.arxiv_2512_18486

end
