module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06104.AxialConnections
public import Papers.arxiv_2507_06104.BianchiModuli
public import Papers.arxiv_2507_06104.BianchiSpinModuli
public import Papers.arxiv_2507_06104.IsotropicModuli
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.RepresentationTheory.SU2.Weyl.Basic

/-!
# Gauge-Fixing Sections, Open-Chamber Trivializations, and the Bianchi Obstruction

Formalizes Section 6 (`paper.tex`, lines 508–518) of Matteo Bruno and Gabriele Peluso,
*"Moduli space of spin connections on three-dimensional homogeneous spaces"*
(`arXiv:2507.06104v1`), together with the counterexample and sharp repair for the global
gauge-fixing claim at `paper.tex` line 517, under standard Lean axioms.

## Main declarations

* `isotropicModuliSection`, `continuous_isotropicModuliSection`, `isotropicModuliSection_sec`,
  `exists_continuous_section_isotropic`, `exists_continuous_section_axial`: unobstructed global
  continuous gauge-fixing sections in the isotropic (`SO(3)`) and axial (`U(1)`) cases.
* `not_nonempty_isotropicModuli_homeomorph_su2Moduli`: non-homeomorphism between the isotropic
  metric-compatible moduli space (`ℝ`) and the isotropic `SU(2)` moduli space (a single point),
  formalizing the Loop Quantum Cosmology comparison at `paper.tex` line 508.
* `posSqrtQuotient`, `continuous_posSqrtQuotient`, `quotientDet`, `continuous_quotientDet`,
  `exists_continuous_section_posChamber`, `exists_continuous_section_negChamber`: explicit
  continuous gauge-fixing sections on the open maximal-rank chambers `{det > 0}` and `{det < 0}`
  of the Bianchi moduli space `MatrixQuotientSO3 = M(3, ℝ) / SO(3)`.
* `not_exists_continuous_section_matrixQuotientSO3`,
  `not_exists_global_trivialization_matrixQuotientSO3`: in the Bianchi case, even though
  `MatrixQuotientSO3 ≃ₜ ℝ⁶` is contractible, the orbit projection
  `π : M(3, ℝ) → MatrixQuotientSO3` is not a fiber bundle across the singular locus `{det = 0}`
  and admits **no** global continuous gauge-fixing section.

## Source correspondence

`arXiv:2507.06104v1`, Section 5 (`paper.tex`, line 508) and Section 6 (`paper.tex`, lines
510–518).
In `paper.tex` line 517, the Conclusion states that contractibility of the moduli space
`𝒜^G / 𝒢^G` implies triviality of `𝒜^G → 𝒜^G / 𝒢^G` as a fiber bundle and a global gauge-fixing
section without topological obstructions. While global continuous sections exist in the isotropic
and axial cases and on each open chamber `{det > 0}` and `{det < 0}` of the Bianchi case, in the
Bianchi case `π : M(3, ℝ) → M(3, ℝ) / SO(3)` has jumping stabilizers along `{det = 0}` and its
two open `SO(3)`-chambers glue with opposite orientations, obstructing any global continuous
section (`not_exists_continuous_section_matrixQuotientSO3`). See
`Papers/arxiv_2507_06104/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Complex Function Matrix Set Topology TauCeti

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ### 1. Global Sections in the Isotropic & Axial Cases and Isotropic LQC Comparison -/

/-- Explicit global continuous gauge-fixing section `IsotropicModuliQuotient →
isotropicWangSubmodule`. -/
def isotropicModuliSection (q : IsotropicModuliQuotient) : isotropicWangSubmodule :=
  isotropicWangCLE.symm (isotropicModuliHomeomorphReal q)

/-- Continuity of `isotropicModuliSection`. -/
theorem continuous_isotropicModuliSection : Continuous isotropicModuliSection :=
  isotropicWangCLE.symm.continuous.comp isotropicModuliHomeomorphReal.continuous

/-- `isotropicModuliSection` is a right inverse to the orbit quotient map `⟦·⟧`. -/
@[simp]
theorem isotropicModuliSection_sec (q : IsotropicModuliQuotient) :
    Quotient.mk'' (isotropicModuliSection q) = q :=
  Quotient.inductionOn' q fun M ↦ by
    dsimp only [isotropicModuliSection]
    rw [isotropicModuliHomeomorphReal_mk, isotropicWangCLE.symm_apply_apply]

/-- In the isotropic case (`H ≅ SO(3)`), `𝒜^{iso} → 𝒜^{iso} / 𝒢^{iso}` admits a global
continuous gauge-fixing section. -/
theorem exists_continuous_section_isotropic :
    ∃ s : IsotropicModuliQuotient → isotropicWangSubmodule,
      Continuous s ∧ ∀ q, Quotient.mk'' (s q) = q :=
  ⟨isotropicModuliSection, continuous_isotropicModuliSection, isotropicModuliSection_sec⟩

/-- In the axial case (`H ≅ U(1)`), `𝒜^{ax} → 𝒜^{ax} / 𝒢^{ax}` admits a global continuous
gauge-fixing section (`axialModuliSection`). -/
theorem exists_continuous_section_axial :
    ∃ s : AxialModuliQuotient → axialWangSubmodule,
      Continuous s ∧ ∀ q, Quotient.mk'' (s q) = q :=
  ⟨axialModuliSection, continuous_axialModuliSection, axialModuliSection_sec⟩

/-- Comparison in Section 5 (`paper.tex`, line 508): the isotropic metric-compatible / spin
connection moduli space (`≃ₜ ℝ`) is not homeomorphic to the isotropic `SU(2)` connection moduli
space (a single point). -/
theorem not_nonempty_isotropicModuli_homeomorph_su2Moduli :
    ¬ Nonempty (IsotropicModuliQuotient ≃ₜ
      ContinuousHomogeneousSU2Moduli (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (ContinuousMonoidHom.id (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toMonoidHom) := by
  rintro ⟨h⟩
  have hsub : Subsingleton IsotropicModuliQuotient :=
    @Equiv.subsingleton _ _ h.toEquiv subsingleton_continuousHomogeneousSU2Moduli_isotropic
  have hreal : Subsingleton ℝ :=
    @Equiv.subsingleton _ _ isotropicModuliHomeomorphReal.symm.toEquiv hsub
  exact zero_ne_one (hreal.elim (0 : ℝ) 1)

/-! ### 2. Repaired Open-Chamber Gauge-Fixing Sections in the Bianchi Case -/

/-- Continuous map descending `M ↦ √(Mᵀ M)` to the Bianchi moduli space `MatrixQuotientSO3`. -/
def posSqrtQuotient : MatrixQuotientSO3 → Matrix (Fin 3) (Fin 3) ℝ :=
  Quotient.lift posSqrtMulSelf fun _ _ hrel ↦ by
    obtain ⟨O, h⟩ := hrel
    rw [← h, posSqrtMulSelf_smul]

@[simp]
theorem posSqrtQuotient_mk (M : Matrix (Fin 3) (Fin 3) ℝ) :
    posSqrtQuotient ⟦M⟧ = posSqrtMulSelf M :=
  (rfl)

/-- Continuity of `posSqrtQuotient`. -/
theorem continuous_posSqrtQuotient : Continuous posSqrtQuotient :=
  Continuous.quotient_lift continuous_posSqrtMulSelf fun _ _ hrel ↦ by
    obtain ⟨O, h⟩ := hrel
    dsimp only at h
    rw [← h, posSqrtMulSelf_smul]

/-- Determinant invariant descending `Matrix.det` to `MatrixQuotientSO3`. -/
def quotientDet : MatrixQuotientSO3 → ℝ :=
  Quotient.lift Matrix.det fun _ _ hrel ↦ by
    obtain ⟨O, h⟩ := hrel
    dsimp only at h
    rw [← h, specialOrthogonalGroup_smul_matrix, Matrix.det_mul,
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2, one_mul]

@[simp]
theorem quotientDet_mk (M : Matrix (Fin 3) (Fin 3) ℝ) :
    quotientDet ⟦M⟧ = M.det :=
  (rfl)

/-- Continuity of `quotientDet`. -/
theorem continuous_quotientDet : Continuous quotientDet :=
  Continuous.quotient_lift continuous_id.matrix_det fun _ _ hrel ↦ by
    obtain ⟨O, h⟩ := hrel
    dsimp only [id] at h ⊢
    rw [← h, specialOrthogonalGroup_smul_matrix, Matrix.det_mul,
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2, one_mul]

/-- `posSqrtQuotient` is a right inverse to `⟦·⟧` on `{q | 0 ≤ quotientDet q}`. -/
theorem posSqrtQuotient_sec_of_nonneg {q : MatrixQuotientSO3} (hq : 0 ≤ quotientDet q) :
    (⟦posSqrtQuotient q⟧ : MatrixQuotientSO3) = q := by
  refine Quotient.inductionOn' q (fun M hM ↦ ?_) hq
  obtain ⟨O, hO, hMeq⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf hM
  have hs : (⟦(⟨O, hO⟩ : SO3) • posSqrtMulSelf M⟧ : MatrixQuotientSO3) =
      ⟦posSqrtMulSelf M⟧ := Quotient.sound ⟨⟨O, hO⟩, rfl⟩
  rw [specialOrthogonalGroup_smul_matrix, ← hMeq] at hs
  change (⟦posSqrtQuotient ⟦M⟧⟧ : MatrixQuotientSO3) = ⟦M⟧
  rw [posSqrtQuotient_mk]
  exact hs.symm

/-- `-posSqrtQuotient` is a right inverse to `⟦·⟧` on `{q | quotientDet q ≤ 0}`. -/
theorem neg_posSqrtQuotient_sec_of_nonpos {q : MatrixQuotientSO3} (hq : quotientDet q ≤ 0) :
    (⟦-posSqrtQuotient q⟧ : MatrixQuotientSO3) = q := by
  refine Quotient.inductionOn' q (fun M hM ↦ ?_) hq
  obtain ⟨O, hO, hMeq⟩ := exists_specialOrthogonal_mul_neg_posSqrtMulSelf hM
  have hs : (⟦(⟨O, hO⟩ : SO3) • (-posSqrtMulSelf M)⟧ : MatrixQuotientSO3) =
      ⟦-posSqrtMulSelf M⟧ := Quotient.sound ⟨⟨O, hO⟩, rfl⟩
  rw [specialOrthogonalGroup_smul_matrix, ← hMeq] at hs
  change (⟦-posSqrtQuotient ⟦M⟧⟧ : MatrixQuotientSO3) = ⟦M⟧
  rw [posSqrtQuotient_mk]
  exact hs.symm

/-- On the open positive-determinant chamber `{q | 0 < quotientDet q}` (a dense open `SO(3)`-free
stratum), `posSqrtQuotient` restricts to a global continuous gauge-fixing section. -/
theorem exists_continuous_section_posChamber :
    IsOpen {q : MatrixQuotientSO3 | 0 < quotientDet q} ∧
      ({q : MatrixQuotientSO3 | 0 < quotientDet q}).Nonempty ∧
      ∃ s : {q : MatrixQuotientSO3 | 0 < quotientDet q} → Matrix (Fin 3) (Fin 3) ℝ,
        Continuous s ∧ ∀ q, (⟦s q⟧ : MatrixQuotientSO3) = q.1 :=
  ⟨isOpen_lt continuous_const continuous_quotientDet,
    ⟨⟦1⟧, by simp⟩,
    fun q ↦ posSqrtQuotient q.1,
    continuous_posSqrtQuotient.comp continuous_subtype_val,
    fun q ↦ posSqrtQuotient_sec_of_nonneg (le_of_lt q.2)⟩

/-- On the open negative-determinant chamber `{q | quotientDet q < 0}`, `-posSqrtQuotient`
restricts to a global continuous gauge-fixing section. -/
theorem exists_continuous_section_negChamber :
    IsOpen {q : MatrixQuotientSO3 | quotientDet q < 0} ∧
      ({q : MatrixQuotientSO3 | quotientDet q < 0}).Nonempty ∧
      ∃ s : {q : MatrixQuotientSO3 | quotientDet q < 0} → Matrix (Fin 3) (Fin 3) ℝ,
        Continuous s ∧ ∀ q, (⟦s q⟧ : MatrixQuotientSO3) = q.1 :=
  ⟨isOpen_lt continuous_quotientDet continuous_const,
    ⟨⟦-1⟧, by simp [Matrix.det_neg, Fintype.card_fin]; norm_num⟩,
    fun q ↦ -posSqrtQuotient q.1,
    (continuous_posSqrtQuotient.comp continuous_subtype_val).neg,
    fun q ↦ neg_posSqrtQuotient_sec_of_nonpos (le_of_lt q.2)⟩

/-! ### 3. Topological Obstruction to a Global Continuous Section on `MatrixQuotientSO3` -/

section BianchiSectionObstruction

open unitInterval

private lemma so3_entry_abs_le_one (O : SO3) (i j : Fin 3) : |(O : M3) i j| ≤ 1 := by
  have hO := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2.1) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hO
  have hsum : (∑ k : Fin 3, (O : M3) i k * (O : M3)ᵀ k i) =
      ∑ k : Fin 3, ((O : M3) i k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, sq]
  rw [hsum] at hO
  have hle : ((O : M3) i j) ^ 2 ≤ ∑ k : Fin 3, ((O : M3) i k) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hle1 : ((O : M3) i j) ^ 2 ≤ 1 ^ 2 := by rw [one_pow]; linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hle1 zero_le_one)

private lemma exists_continuous_so3_of_orbit_eq {X : Type*} [TopologicalSpace X]
    {f g : X → M3} (hf : Continuous f) (hg : Continuous g)
    (hex : ∀ x, ∃ O : SO3, (O : M3) * f x = g x)
    (huniq : ∀ (x : X) (O₁ O₂ : SO3), (O₁ : M3) * f x = (O₂ : M3) * f x → O₁ = O₂) :
    ∃ frame : X → SO3, Continuous frame ∧ ∀ x, (frame x : M3) * f x = g x := by
  let frame (x : X) : SO3 := (hex x).choose
  have hframe (x : X) : (frame x : M3) * f x = g x := (hex x).choose_spec
  refine ⟨frame, continuous_iff_continuousAt.mpr fun x₀ ↦ ?_, hframe⟩
  have htend : Filter.Tendsto (fun x : X ↦ (frame x : M3) * f x₀) (𝓝 x₀) (𝓝 (g x₀)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hterm (k : Fin 3) : Filter.Tendsto
        (fun x : X ↦ (frame x : M3) i k * (f x₀ k j - f x k j)) (𝓝 x₀) (𝓝 0) := by
      have hb : Filter.Tendsto (fun x : X ↦ |f x₀ k j - f x k j|) (𝓝 x₀) (𝓝 0) := by
        have hc : Continuous (fun x : X ↦ |f x₀ k j - f x k j|) :=
          (continuous_const.sub (hf.matrix_elem k j)).abs
        have h0 : |f x₀ k j - f x₀ k j| = 0 := by simp
        exact h0 ▸ hc.continuousAt.tendsto
      refine squeeze_zero_norm (fun x ↦ ?_) hb
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (so3_entry_abs_le_one (frame x) i k)
    have hsum3 : Filter.Tendsto
        (fun x : X ↦ ∑ k : Fin 3, (frame x : M3) i k * (f x₀ k j - f x k j)) (𝓝 x₀) (𝓝 0) := by
      have h012 := ((hterm 0).add (hterm 1)).add (hterm 2)
      simp only [add_zero] at h012
      exact h012.congr fun x ↦ by rw [Fin.sum_univ_three]
    have hgj : Filter.Tendsto (fun x : X ↦ g x i j) (𝓝 x₀) (𝓝 (g x₀ i j)) :=
      (hg.matrix_elem i j).continuousAt
    have htot := hgj.add hsum3
    rw [add_zero] at htot
    refine htot.congr fun x ↦ ?_
    have hx := congrFun (congrFun (hframe x) i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at hx ⊢
    linarith
  refine tendsto_nhds_of_unique_mapClusterPt fun Q hcl ↦ ?_
  let F := 𝓝 Q ⊓ Filter.map frame (𝓝 x₀)
  have _ : F.NeBot := hcl.neBot
  have hFQ : Filter.Tendsto id F (𝓝 Q) := Filter.tendsto_id.mono_left inf_le_left
  have h1 : Filter.Tendsto (fun O : SO3 ↦ (O : M3) * f x₀) F (𝓝 ((Q : M3) * f x₀)) :=
    ((continuous_subtype_val.matrix_mul continuous_const).continuousAt).tendsto.comp hFQ
  have h2 : Filter.Tendsto (fun O : SO3 ↦ (O : M3) * f x₀) F (𝓝 (g x₀)) :=
    (Filter.tendsto_map'_iff.mpr htend).mono_left inf_le_right
  exact huniq x₀ Q (frame x₀) ((tendsto_nhds_unique h1 h2).trans (hframe x₀).symm)

private def rotZHalfPi (τ : I) : SO3 :=
  TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp (Real.pi * (τ : ℝ) / 2))

private lemma continuous_rotZHalfPi : Continuous rotZHalfPi :=
  TauCeti.SU2.continuous_toSO3.comp
    (TauCeti.SU2.continuous_torusExp.comp
      ((continuous_const.mul continuous_subtype_val).div_const 2))

private def diagPath (t : I) : M3 :=
  Matrix.diagonal ![1, 1 - (t : ℝ), 1]

private lemma continuous_diagPath : Continuous diagPath := by
  refine Continuous.matrix_diagonal (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_const

private lemma so3_eq_one_of_mul_diagPath (t : I) {O : SO3}
    (h : (O : M3) * diagPath t = diagPath t) : O = 1 := by
  have hc0 (i : Fin 3) : (O : M3) i 0 = diagPath t i 0 := by
    have hi := congrFun (congrFun h i) 0
    simpa [diagPath, Matrix.mul_diagonal] using hi
  have hc2 (i : Fin 3) : (O : M3) i 2 = diagPath t i 2 := by
    have hi := congrFun (congrFun h i) 2
    simpa [diagPath, Matrix.mul_diagonal] using hi
  have h00 : (O : M3) 0 0 = 1 := by simpa [diagPath] using hc0 0
  have h10 : (O : M3) 1 0 = 0 := by simpa [diagPath] using hc0 1
  have h20 : (O : M3) 2 0 = 0 := by simpa [diagPath] using hc0 2
  have h02 : (O : M3) 0 2 = 0 := by simpa [diagPath] using hc2 0
  have h12 : (O : M3) 1 2 = 0 := by simpa [diagPath] using hc2 1
  have h22 : (O : M3) 2 2 = 1 := by simpa [diagPath] using hc2 2
  have horth := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2.1
  have h01 : (O : M3) 0 1 = 0 := by
    have hr0 := congrFun (congrFun horth 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.one_apply_eq, h00, h02] at hr0
    nlinarith
  have h21 : (O : M3) 2 1 = 0 := by
    have hr2 := congrFun (congrFun horth 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.one_apply_eq, h20, h22] at hr2
    nlinarith
  have h11 : (O : M3) 1 1 = 1 := by
    have hdet : (O : M3).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2
    rw [Matrix.det_fin_three] at hdet
    simp only [h00, h01, h02, h10, h12, h20, h21, h22] at hdet
    linarith
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

private def quadSheet (p : I × I) : M3 :=
  (rotZHalfPi p.2 : M3) * diagPath p.1 * ((rotZHalfPi p.2)⁻¹ : SO3)

private lemma continuous_quadSheet : Continuous quadSheet := by
  have hR : Continuous (fun p : I × I ↦ (rotZHalfPi p.2 : M3)) :=
    continuous_subtype_val.comp (continuous_rotZHalfPi.comp continuous_snd)
  have hRinv : Continuous (fun p : I × I ↦ (((rotZHalfPi p.2)⁻¹ : SO3) : M3)) :=
    continuous_subtype_val.comp ((continuous_inv (G := SO3)).comp
      (continuous_rotZHalfPi.comp continuous_snd))
  have hD : Continuous (fun p : I × I ↦ diagPath p.1) :=
    continuous_diagPath.comp continuous_fst
  exact (hR.matrix_mul hD).matrix_mul hRinv

private lemma quadSheet_mul_cancel (p : I × I) {O₁ O₂ : SO3}
    (h : (O₁ : M3) * quadSheet p = (O₂ : M3) * quadSheet p) : O₁ = O₂ := by
  let R : SO3 := rotZHalfPi p.2
  have hRmul : (R : M3) * ((R⁻¹ : SO3) : M3) = 1 :=
    congrArg Subtype.val (mul_inv_cancel R)
  have hRinv : ((R⁻¹ : SO3) : M3) * (R : M3) = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  have hconj : ((R⁻¹ * O₂⁻¹ * O₁ * R : SO3) : M3) * diagPath p.1 = diagPath p.1 := by
    have h1 := congrArg (fun A : M3 ↦ ((R⁻¹ * O₂⁻¹ : SO3) : M3) * A * (R : M3)) h
    dsimp only [quadSheet] at h1
    change ((R⁻¹ * O₂⁻¹ : SO3) : M3) * ((O₁ : M3) * ((R : M3) * diagPath p.1 *
        ((R⁻¹ : SO3) : M3))) * (R : M3) =
      ((R⁻¹ * O₂⁻¹ : SO3) : M3) * ((O₂ : M3) * ((R : M3) * diagPath p.1 *
        ((R⁻¹ : SO3) : M3))) * (R : M3) at h1
    have lhs_eq : ((R⁻¹ * O₂⁻¹ : SO3) : M3) * ((O₁ : M3) * ((R : M3) * diagPath p.1 *
          ((R⁻¹ : SO3) : M3))) * (R : M3) =
        ((R⁻¹ * O₂⁻¹ * O₁ * R : SO3) : M3) * diagPath p.1 := by
      simp only [Submonoid.coe_mul, Matrix.mul_assoc, hRinv, Matrix.mul_one]
    have hO₂inv : ((O₂⁻¹ : SO3) : M3) * (O₂ : M3) = 1 :=
      congrArg Subtype.val (inv_mul_cancel O₂)
    have rhs_eq : ((R⁻¹ * O₂⁻¹ : SO3) : M3) * ((O₂ : M3) * ((R : M3) * diagPath p.1 *
          ((R⁻¹ : SO3) : M3))) * (R : M3) = diagPath p.1 := by
      calc ((R⁻¹ * O₂⁻¹ : SO3) : M3) * ((O₂ : M3) * ((R : M3) * diagPath p.1 *
              ((R⁻¹ : SO3) : M3))) * (R : M3)
          = ((R⁻¹ : SO3) : M3) * (((O₂⁻¹ : SO3) : M3) * (O₂ : M3)) *
              ((R : M3) * diagPath p.1) * (((R⁻¹ : SO3) : M3) * (R : M3)) := by
            simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        _ = diagPath p.1 := by
            rw [hO₂inv, hRinv, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hRinv,
              Matrix.one_mul]
    exact lhs_eq.symm.trans (h1.trans rhs_eq)
  have hone := so3_eq_one_of_mul_diagPath p.1 hconj
  calc O₁ = O₂ * R * (R⁻¹ * O₂⁻¹ * O₁ * R) * R⁻¹ := by group
    _ = O₂ := by rw [hone]; group

private lemma neg_quadSheet_mul_cancel (p : I × I) {O₁ O₂ : SO3}
    (h : (O₁ : M3) * (-quadSheet p) = (O₂ : M3) * (-quadSheet p)) : O₁ = O₂ := by
  rw [Matrix.mul_neg, Matrix.mul_neg, neg_inj] at h
  exact quadSheet_mul_cancel p h

private lemma quadSheet_zero_left (τ : I) : quadSheet (0, τ) = 1 := by
  have hd0 : diagPath 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagPath]
  dsimp only [quadSheet]
  rw [hd0, Matrix.mul_one]
  exact congrArg Subtype.val (mul_inv_cancel (rotZHalfPi τ))

private lemma rotZHalfPi_zero : rotZHalfPi 0 = 1 := by
  dsimp only [rotZHalfPi]
  rw [show Real.pi * ((0 : I) : ℝ) / 2 = 0 by simp, TauCeti.SU2.torusExp_zero, map_one]

private lemma coe_rotZHalfPi_one : (rotZHalfPi 1 : M3) = Matrix.diagonal ![-1, -1, 1] := by
  dsimp only [rotZHalfPi]
  rw [show Real.pi * ((1 : I) : ℝ) / 2 = Real.pi / 2 by simp, TauCeti.SU2.torusExp_def,
    TauCeti.SU2.coe_toSO3_torusHom]
  have hsq : ((Circle.exp (Real.pi / 2) : ℂ) ^ 2) = -1 := by
    rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  rw [hsq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma quadSheet_one_right (t : I) : quadSheet (t, 1) = quadSheet (t, 0) := by
  have h0 : quadSheet (t, 0) = diagPath t := by
    dsimp only [quadSheet]; rw [rotZHalfPi_zero, inv_one]; simp
  have hinv1 : (((rotZHalfPi 1)⁻¹ : SO3) : M3) = Matrix.diagonal ![-1, -1, 1] := by
    have hmul : (rotZHalfPi 1 : M3) * (((rotZHalfPi 1)⁻¹ : SO3) : M3) = 1 :=
      congrArg Subtype.val (mul_inv_cancel (rotZHalfPi 1))
    have hsq : Matrix.diagonal ![-1, -1, 1] * Matrix.diagonal ![-1, -1, 1] = (1 : M3) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc (((rotZHalfPi 1)⁻¹ : SO3) : M3)
        = (Matrix.diagonal ![-1, -1, 1] * (rotZHalfPi 1 : M3)) *
            (((rotZHalfPi 1)⁻¹ : SO3) : M3) := by
          rw [coe_rotZHalfPi_one, hsq, Matrix.one_mul]
      _ = Matrix.diagonal ![-1, -1, 1] := by
          rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  rw [h0]
  dsimp only [quadSheet]
  rw [coe_rotZHalfPi_one, hinv1, diagPath, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

private lemma coe_toSO3_weylElement :
    (TauCeti.SU2.toSO3 TauCeti.SU2.weylElement : M3) = Matrix.diagonal ![-1, 1, -1] := by
  rw [TauCeti.SU2.coe_toSO3]
  refine (TauCeti.pauliRotation_eq_iff _).mpr fun x ↦ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, TauCeti.SU2.weylMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private def weylLoopSU2 (τ : I) : TauCeti.SU2 :=
  TauCeti.SU2.torusExp (Real.pi * (τ : ℝ) / 2) * TauCeti.SU2.weylElement *
    (TauCeti.SU2.torusExp (Real.pi * (τ : ℝ) / 2))⁻¹

private lemma continuous_weylLoopSU2 : Continuous weylLoopSU2 := by
  have ht : Continuous (fun τ : I ↦ TauCeti.SU2.torusExp (Real.pi * (τ : ℝ) / 2)) :=
    TauCeti.SU2.continuous_torusExp.comp
      ((continuous_const.mul continuous_subtype_val).div_const 2)
  exact (ht.mul continuous_const).mul ((continuous_inv (G := TauCeti.SU2)).comp ht)

private lemma toSO3_weylLoopSU2_mul_quadSheet_one (τ : I) :
    (TauCeti.SU2.toSO3 (weylLoopSU2 τ) : M3) * quadSheet (1, τ) = -quadSheet (1, τ) := by
  have hd : Matrix.diagonal ![-1, 1, -1] * diagPath 1 = -diagPath 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagPath]
  have hto : TauCeti.SU2.toSO3 (weylLoopSU2 τ) =
      rotZHalfPi τ * TauCeti.SU2.toSO3 TauCeti.SU2.weylElement * (rotZHalfPi τ)⁻¹ := by
    simp only [weylLoopSU2, rotZHalfPi, map_mul, map_inv]
  have hRinv : (((rotZHalfPi τ)⁻¹ : SO3) : M3) * (rotZHalfPi τ : M3) = 1 :=
    congrArg Subtype.val (inv_mul_cancel (rotZHalfPi τ))
  rw [hto]
  dsimp only [quadSheet]
  calc ((rotZHalfPi τ * TauCeti.SU2.toSO3 TauCeti.SU2.weylElement * (rotZHalfPi τ)⁻¹ : SO3) : M3) *
        ((rotZHalfPi τ : M3) * diagPath 1 * (((rotZHalfPi τ)⁻¹ : SO3) : M3))
      = (rotZHalfPi τ : M3) * (TauCeti.SU2.toSO3 TauCeti.SU2.weylElement : M3) *
          ((((rotZHalfPi τ)⁻¹ : SO3) : M3) * (rotZHalfPi τ : M3)) *
          diagPath 1 * (((rotZHalfPi τ)⁻¹ : SO3) : M3) := by
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = -((rotZHalfPi τ : M3) * diagPath 1 * (((rotZHalfPi τ)⁻¹ : SO3) : M3)) := by
        rw [hRinv, Matrix.mul_one, coe_toSO3_weylElement, Matrix.mul_assoc (rotZHalfPi τ : M3),
          hd, Matrix.mul_neg, Matrix.neg_mul]

private lemma weylLoopSU2_monodromy_ne_one :
    (weylLoopSU2 0)⁻¹ * weylLoopSU2 1 ≠ 1 := by
  intro h
  have hg0 : weylLoopSU2 0 = TauCeti.SU2.weylElement := by
    simp [weylLoopSU2]
  have hexp : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp
  have hg1_01 : ((weylLoopSU2 1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by
    dsimp only [weylLoopSU2]
    rw [show Real.pi * ((1 : I) : ℝ) / 2 = Real.pi / 2 by simp, ← TauCeti.SU2.torusExp_neg,
      TauCeti.SU2.torusExp_def, TauCeti.SU2.torusExp_def]
    simp only [Submonoid.coe_mul, TauCeti.SU2.coe_torusHom, TauCeti.SU2.coe_weylElement,
      TauCeti.SU2.weylMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
      TauCeti.SU2.torusMatrix_apply_one_one, Circle.exp_neg, Circle.coe_inv, hexp]
    norm_num [Complex.I_sq]
  have h01 := congrArg (fun u : TauCeti.SU2 ↦ (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (inv_mul_eq_one.mp (hg0 ▸ h))
  rw [TauCeti.SU2.coe_weylElement, TauCeti.SU2.weylMatrix_def, hg1_01] at h01
  norm_num at h01

/-- **Topological Obstruction Theorem (Erratum 4 — `paper.tex`, line 517)**:
Despite `MatrixQuotientSO3 ≃ₜ ℝ⁶` being contractible, there is **no** global continuous
gauge-fixing section `s : MatrixQuotientSO3 → Matrix (Fin 3) (Fin 3) ℝ` satisfying
`∀ q, ⟦s q⟧ = q`. -/
theorem not_exists_continuous_section_matrixQuotientSO3 :
    ¬ ∃ s : MatrixQuotientSO3 → Matrix (Fin 3) (Fin 3) ℝ,
        Continuous s ∧ ∀ q : MatrixQuotientSO3, (⟦s q⟧ : MatrixQuotientSO3) = q := by
  rintro ⟨s, hs_cont, hs_sec⟩
  have hpos_ex : ∀ p : I × I, ∃ O : SO3, (O : M3) * quadSheet p = s ⟦quadSheet p⟧ := fun p ↦ by
    obtain ⟨O, hO⟩ := Quotient.exact (hs_sec ⟦quadSheet p⟧)
    dsimp only at hO
    exact ⟨O, by rwa [specialOrthogonalGroup_smul_matrix] at hO⟩
  have hneg_ex : ∀ p : I × I, ∃ O : SO3, (O : M3) * (-quadSheet p) = s ⟦-quadSheet p⟧ := fun p ↦ by
    obtain ⟨O, hO⟩ := Quotient.exact (hs_sec ⟦-quadSheet p⟧)
    dsimp only at hO
    exact ⟨O, by rwa [specialOrthogonalGroup_smul_matrix] at hO⟩
  obtain ⟨Opos, hOpos_cont, hOpos_eq⟩ := exists_continuous_so3_of_orbit_eq
    continuous_quadSheet (hs_cont.comp (continuous_quot_mk.comp continuous_quadSheet))
    hpos_ex quadSheet_mul_cancel
  obtain ⟨Oneg, hOneg_cont, hOneg_eq⟩ := exists_continuous_so3_of_orbit_eq
    continuous_quadSheet.neg (hs_cont.comp (continuous_quot_mk.comp continuous_quadSheet.neg))
    hneg_ex neg_quadSheet_mul_cancel
  let H : I × I → SO3 := fun p ↦ (Oneg p)⁻¹ * Opos p
  have hH_cont : Continuous H :=
    ((continuous_inv (G := SO3)).comp hOneg_cont).mul hOpos_cont
  let G : C(I × I, SO3) :=
    ⟨fun p ↦ (H (p.1, 0))⁻¹ * H p,
      (((continuous_inv (G := SO3)).comp
        (hH_cont.comp (continuous_fst.prodMk continuous_const))).mul hH_cont)⟩
  have hG_zero_left (τ : I) : G (0, τ) = 1 := by
    have hOpos0 : Opos (0, τ) = Opos (0, 0) := quadSheet_mul_cancel (0, 0) <| by
      calc (Opos (0, τ) : M3) * quadSheet (0, 0)
          = (Opos (0, τ) : M3) * quadSheet (0, τ) := by
            rw [quadSheet_zero_left, quadSheet_zero_left]
        _ = s ⟦quadSheet (0, τ)⟧ := hOpos_eq (0, τ)
        _ = s ⟦quadSheet (0, 0)⟧ := by rw [quadSheet_zero_left, quadSheet_zero_left]
        _ = (Opos (0, 0) : M3) * quadSheet (0, 0) := (hOpos_eq (0, 0)).symm
    have hOneg0 : Oneg (0, τ) = Oneg (0, 0) := neg_quadSheet_mul_cancel (0, 0) <| by
      calc (Oneg (0, τ) : M3) * (-quadSheet (0, 0))
          = (Oneg (0, τ) : M3) * (-quadSheet (0, τ)) := by
            rw [quadSheet_zero_left, quadSheet_zero_left]
        _ = s ⟦-quadSheet (0, τ)⟧ := hOneg_eq (0, τ)
        _ = s ⟦-quadSheet (0, 0)⟧ := by rw [quadSheet_zero_left, quadSheet_zero_left]
        _ = (Oneg (0, 0) : M3) * (-quadSheet (0, 0)) := (hOneg_eq (0, 0)).symm
    change ((Oneg (0, 0))⁻¹ * Opos (0, 0))⁻¹ * ((Oneg (0, τ))⁻¹ * Opos (0, τ)) = 1
    rw [hOpos0, hOneg0, inv_mul_cancel]
  have hG_zero_right (t : I) : G (t, 0) = 1 := inv_mul_cancel (H (t, 0))
  have hG_one_right (t : I) : G (t, 1) = 1 := by
    have hOpos1 : Opos (t, 1) = Opos (t, 0) := quadSheet_mul_cancel (t, 0) <| by
      calc (Opos (t, 1) : M3) * quadSheet (t, 0)
          = (Opos (t, 1) : M3) * quadSheet (t, 1) := by rw [quadSheet_one_right]
        _ = s ⟦quadSheet (t, 1)⟧ := hOpos_eq (t, 1)
        _ = s ⟦quadSheet (t, 0)⟧ := by rw [quadSheet_one_right]
        _ = (Opos (t, 0) : M3) * quadSheet (t, 0) := (hOpos_eq (t, 0)).symm
    have hOneg1 : Oneg (t, 1) = Oneg (t, 0) := neg_quadSheet_mul_cancel (t, 0) <| by
      calc (Oneg (t, 1) : M3) * (-quadSheet (t, 0))
          = (Oneg (t, 1) : M3) * (-quadSheet (t, 1)) := by rw [quadSheet_one_right]
        _ = s ⟦-quadSheet (t, 1)⟧ := hOneg_eq (t, 1)
        _ = s ⟦-quadSheet (t, 0)⟧ := by rw [quadSheet_one_right]
        _ = (Oneg (t, 0) : M3) * (-quadSheet (t, 0)) := (hOneg_eq (t, 0)).symm
    change ((Oneg (t, 0))⁻¹ * Opos (t, 0))⁻¹ * ((Oneg (t, 1))⁻¹ * Opos (t, 1)) = 1
    rw [hOpos1, hOneg1, inv_mul_cancel]
  have hH_one_left (τ : I) : H (1, τ) = TauCeti.SU2.toSO3 (weylLoopSU2 τ) := by
    have hquot : (⟦-quadSheet (1, τ)⟧ : MatrixQuotientSO3) = ⟦quadSheet (1, τ)⟧ := by
      apply Quotient.sound
      refine ⟨TauCeti.SU2.toSO3 (weylLoopSU2 τ), ?_⟩
      dsimp only
      rw [specialOrthogonalGroup_smul_matrix, toSO3_weylLoopSU2_mul_quadSheet_one]
    have hmul : Oneg (1, τ) * TauCeti.SU2.toSO3 (weylLoopSU2 τ) = Opos (1, τ) :=
      quadSheet_mul_cancel (1, τ) <| by
        calc ((Oneg (1, τ) * TauCeti.SU2.toSO3 (weylLoopSU2 τ) : SO3) : M3) * quadSheet (1, τ)
            = (Oneg (1, τ) : M3) *
                ((TauCeti.SU2.toSO3 (weylLoopSU2 τ) : M3) * quadSheet (1, τ)) := by
              simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          _ = (Oneg (1, τ) : M3) * (-quadSheet (1, τ)) := by
              rw [toSO3_weylLoopSU2_mul_quadSheet_one]
          _ = s ⟦-quadSheet (1, τ)⟧ := hOneg_eq (1, τ)
          _ = s ⟦quadSheet (1, τ)⟧ := by rw [hquot]
          _ = (Opos (1, τ) : M3) * quadSheet (1, τ) := (hOpos_eq (1, τ)).symm
    change (Oneg (1, τ))⁻¹ * Opos (1, τ) = TauCeti.SU2.toSO3 (weylLoopSU2 τ)
    rw [← hmul, inv_mul_cancel_left]
  let cov := TauCeti.SU2.isCoveringMap_toSO3
  let Γ := cov.liftHomotopy G (.const I 1) fun τ ↦ (hG_zero_left τ).trans (map_one _).symm
  have hΓ_lifts : ∀ p : I × I, TauCeti.SU2.toSO3 (Γ p) = G p :=
    congrFun (cov.liftHomotopy_lifts G (.const I 1) _)
  have hΓ_zero (τ : I) : Γ (0, τ) = 1 := cov.liftHomotopy_zero G (.const I 1) _ τ
  have hΓ_edge0 : Γ (1, 0) = 1 := by
    have heq := cov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const (funext fun t ↦ (hΓ_lifts (t, 0)).trans ((hG_zero_right t).trans
        (map_one _).symm)) (0 : I) (hΓ_zero 0)
    exact congrFun heq 1
  have hΓ_edge1 : Γ (1, 1) = 1 := by
    have heq := cov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const (funext fun t ↦ (hΓ_lifts (t, 1)).trans ((hG_one_right t).trans
        (map_one _).symm)) (0 : I) (hΓ_zero 1)
    exact congrFun heq 1
  have htop : ∀ τ : I, (weylLoopSU2 0)⁻¹ * weylLoopSU2 τ = Γ (1, τ) := by
    have heq := cov.eq_of_comp_eq
      (continuous_const.mul continuous_weylLoopSU2)
      (Γ.continuous.comp (continuous_const.prodMk continuous_id))
      (funext fun τ ↦ by
        change TauCeti.SU2.toSO3 ((weylLoopSU2 0)⁻¹ * weylLoopSU2 τ) =
          TauCeti.SU2.toSO3 (Γ (1, τ))
        rw [hΓ_lifts (1, τ)]
        change TauCeti.SU2.toSO3 ((weylLoopSU2 0)⁻¹ * weylLoopSU2 τ) =
          (H (1, 0))⁻¹ * H (1, τ)
        rw [hH_one_left 0, hH_one_left τ, map_mul, map_inv])
      (0 : I)
      (by change (weylLoopSU2 0)⁻¹ * weylLoopSU2 0 = Γ (1, 0); rw [inv_mul_cancel, hΓ_edge0])
    exact congrFun heq
  exact weylLoopSU2_monodromy_ne_one ((htop 1).trans hΓ_edge1)

/-- Corollary: `π : M(3, ℝ) → MatrixQuotientSO3` does **not** admit any global product
trivialization `M(3, ℝ) ≃ₜ MatrixQuotientSO3 × F` over `MatrixQuotientSO3` (`paper.tex`, line
517). -/
theorem not_exists_global_trivialization_matrixQuotientSO3 :
    ¬ ∃ (F : Type) (_ : TopologicalSpace F) (Φ : Matrix (Fin 3) (Fin 3) ℝ ≃ₜ
        MatrixQuotientSO3 × F), ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (Φ M).1 = ⟦M⟧ := by
  rintro ⟨F, _, Φ, hΦ⟩
  let f₀ : F := (Φ 0).2
  refine not_exists_continuous_section_matrixQuotientSO3
    ⟨fun q ↦ Φ.symm (q, f₀), Φ.symm.continuous.comp (continuous_id.prodMk continuous_const),
      fun q ↦ ?_⟩
  have h1 := hΦ (Φ.symm (q, f₀))
  rw [Φ.apply_symm_apply] at h1
  exact h1.symm

end BianchiSectionObstruction

end Papers.arxiv_2507_06104
