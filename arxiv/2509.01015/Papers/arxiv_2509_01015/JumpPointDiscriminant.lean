module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01015.ApproximationMethods

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Jump Points and the Discriminant Criterion

Formalization of the Section 3.3 Lemma of Dragan Stankov's *Approximation of the number of
nonunimodular zeros of a self-reciprocal polynomial* (`arXiv:2509.01015`), together with
reusable root-involution, local-constancy, and Rouché external-root helpers:

* **Conjugation and bivariate reciprocity symmetries**: complex conjugation of `evalX Pℂ (e(t))`,
  the root involution `y ↦ (conj y)⁻¹` on the unit circle, symmetry of `externalRootCountAt`
  under `t ↦ -t` and `t ↦ 1 - t`, and the root-count duality `I(P(e(t), ·)) = O(P(e(t), ·))`
  whenever `P(e(t), 0) ≠ 0`.
* **Jump points and local constancy (Section 3.3 Lemma)**: `IsJumpPoint`,
  `eventually_externalRootCountAt_eq_of_discY_ne_zero`, `discY_eval_eq_zero_of_isJumpPoint`,
  `externalRootCountAt_eq_on_Ioo_of_discY_ne_zero`, and
  `discY_eval_eq_zero_of_root_branch_tendsto`.
* **Rouché root-detection helpers**: `exists_root_in_ball_of_rouche_linear` and
  `externalRootCount_pos_of_root_gt_one`.

All results are proved under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Filter Polynomial Topology

section ConjugationAndReciprocity

/-- Mapping coefficients along an injective ring hom preserves `MvPolynomial.degreeOf`. -/
private lemma degreeOf_map_of_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (P : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map f P).degreeOf i = P.degreeOf i := by
  have hsupp : (MvPolynomial.map f P).support = P.support := by
    ext α
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, map_ne_zero_iff f hf]
  simp only [MvPolynomial.degreeOf_eq_sup, hsupp]

/-- Mapping coefficients along an injective ring homomorphism preserves `IsBivarReciprocal`. -/
theorem isBivarReciprocal_map_of_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) {P : MvPolynomial (Fin 2) R}
    (hrec : IsBivarReciprocal P) : IsBivarReciprocal (MvPolynomial.map f P) := by
  rw [isBivarReciprocal_iff, degreeOf_map_of_injective hf P 0,
    degreeOf_map_of_injective hf P 1]
  intro i hi j hj
  simp only [MvPolynomial.coeff_map]
  exact congr_arg f ((isBivarReciprocal_iff P).mp hrec i hi j hj)

/-- Complex conjugation of `evalX Pℂ x` equals `evalX Pℂ (conj x)` for real bivariate `P`. -/
theorem map_conj_evalX_of_real (P : MvPolynomial (Fin 2) ℝ) (x : ℂ) :
    (evalX (MvPolynomial.map Complex.ofRealHom P) x).map (starRingEnd ℂ) =
      evalX (MvPolynomial.map Complex.ofRealHom P) (starRingEnd ℂ x) := by
  rw [evalX_def, evalX_def, toPolyY_def]
  have h :
      ((Polynomial.mapRingHom (starRingEnd ℂ)).comp
        ((Polynomial.mapRingHom (Polynomial.evalRingHom x)).comp
          ((MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
            ![Polynomial.C Polynomial.X, Polynomial.X] :
              MvPolynomial (Fin 2) ℂ →+* ℂ[X][X]).comp
            (MvPolynomial.map Complex.ofRealHom)))) =
      ((Polynomial.mapRingHom (Polynomial.evalRingHom (starRingEnd ℂ x))).comp
        ((MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
          ![Polynomial.C Polynomial.X, Polynomial.X] :
            MvPolynomial (Fin 2) ℂ →+* ℂ[X][X]).comp
          (MvPolynomial.map Complex.ofRealHom))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun h P

/-- Complex conjugation of `evalX Pℂ (e(t))` equals `evalX Pℂ (e(-t))` for real bivariate `P`. -/
theorem map_conj_evalX_unitCircleParam (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).map (starRingEnd ℂ) =
      evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam (-t)) := by
  rw [map_conj_evalX_of_real, starRingEnd_unitCircleParam]

/-- Complex conjugation sends roots of `P(e(t), ·)` to roots of `P(e(-t), ·)` for real `P`. -/
theorem isRoot_evalX_conj_of_real (P : MvPolynomial (Fin 2) ℝ) {t : ℝ} {y : ℂ}
    (hy : (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).IsRoot y) :
    (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam (-t))).IsRoot
      (starRingEnd ℂ y) := by
  rw [Polynomial.IsRoot.def, ← map_conj_evalX_unitCircleParam, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, hy.eq_zero, map_zero]

/-- For reciprocal real `P`, `y ↦ (conj y)⁻¹` preserves nonzero roots of `P(e(t), ·)`. -/
theorem isRoot_evalX_inv_conj_of_isBivarReciprocal {P : MvPolynomial (Fin 2) ℝ}
    (hrec : IsBivarReciprocal P) {t : ℝ} {y : ℂ} (hy0 : y ≠ 0)
    (hy : (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).IsRoot y) :
    (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).IsRoot
      (starRingEnd ℂ y)⁻¹ := by
  set Pℂ := MvPolynomial.map Complex.ofRealHom P
  have hrecC : IsBivarReciprocal Pℂ :=
    isBivarReciprocal_map_of_injective Complex.ofReal_injective hrec
  have hconj : (evalX Pℂ (unitCircleParam (-t))).IsRoot (starRingEnd ℂ y) :=
    isRoot_evalX_conj_of_real P hy
  have hinv_ne : (starRingEnd ℂ y)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hy0)
  have hfe := hrecC.eval_inv_eq (unitCircleParam_ne_zero t) hinv_ne
  rw [inv_unitCircleParam, inv_inv, ← eval_evalX, hconj.eq_zero, mul_zero] at hfe
  rw [Polynomial.IsRoot.def, eval_evalX, ← hfe]

/-- Mapping a complex polynomial by complex conjugation preserves `externalRootCount`. -/
private lemma externalRootCount_map_conj (Q : ℂ[X]) :
    externalRootCount (Q.map (starRingEnd ℂ)) = externalRootCount Q := by
  classical
  have hroots : Q.roots.map (starRingEnd ℂ) = (Q.map (starRingEnd ℂ)).roots :=
    Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  rw [externalRootCount_def, externalRootCount_def, ← hroots, Multiset.countP_map,
    Multiset.countP_eq_card_filter]
  simp only [Complex.norm_conj]

/-- Symmetry `ν(e(-t)) = ν(e(t))` of the external root count for real bivariate `P`. -/
theorem externalRootCountAt_unitCircleParam_neg (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam (-t)) =
      externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t) := by
  rw [externalRootCountAt_def, externalRootCountAt_def, ← map_conj_evalX_unitCircleParam,
    externalRootCount_map_conj]

/-- Symmetry `ν(e(1 - t)) = ν(e(t))` of the external root count for real bivariate `P`. -/
theorem externalRootCountAt_unitCircleParam_one_sub (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam (1 - t)) =
      externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t) := by
  have harg : unitCircleParam (1 - t) = unitCircleParam (-t) := by
    rw [show (1 : ℝ) - t = -t + 1 by ring, unitCircleParam_add_one]
  rw [harg, externalRootCountAt_unitCircleParam_neg]

/-- Coefficient formula for `evalX P x` in terms of `bivarExp` coefficients. -/
private lemma coeff_evalX_eq_sum {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (x : R) (j : ℕ) :
    (evalX P x).coeff j =
      ∑ i ∈ Finset.range (P.degreeOf 0 + 1), P.coeff (bivarExp i j) * x ^ i := by
  classical
  have hsingle : ∀ (α : Fin 2 →₀ ℕ) (a : R),
      (evalX (MvPolynomial.monomial α a) x).coeff j =
        if α 1 = j then a * x ^ (α 0) else 0 := by
    intro α a
    have hexp : Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) = α := by
      ext k; fin_cases k <;> simp
    have hmon : MvPolynomial.monomial α a =
        MvPolynomial.C a * MvPolynomial.X 0 ^ (α 0) * MvPolynomial.X 1 ^ (α 1) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one, hexp]
    rw [hmon, evalX_def]
    simp only [toPolyY_mul, toPolyY_C, toPolyY_pow, toPolyY_X_zero, toPolyY_X_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coe_evalRingHom, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : α 1 = j
    · subst h1; simp
    · have h2 : j ≠ α 1 := fun h ↦ h1 h.symm
      simp [h1, h2]
  have hlhs : (evalX P x).coeff j =
      ∑ α ∈ P.support, if α 1 = j then P.coeff α * x ^ (α 0) else 0 := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [evalX_def, toPolyY_def, map_sum, Polynomial.map_sum]
    change (Polynomial.lcoeff R j) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.lcoeff_apply, ← toPolyY_def, ← evalX_def]
    exact hsingle α (P.coeff α)
  rw [hlhs]
  have hsub : P.support.filter (fun α ↦ α 1 = j) ⊆
      (Finset.range (P.degreeOf 0 + 1)).image (fun i ↦ bivarExp i j) := by
    intro α hα
    obtain ⟨hsupp, h1⟩ := Finset.mem_filter.mp hα
    refine Finset.mem_image.mpr ⟨α 0, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (MvPolynomial.le_degreeOf_of_mem_support 0 hsupp)), ?_⟩
    ext k; fin_cases k
    · simp
    · simp [h1]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subset hsub (fun α hα hnot ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    have h0 : bivarExp i j ∉ P.support := fun hs ↦
      hnot (Finset.mem_filter.mpr ⟨hs, bivarExp_one i j⟩)
    rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul])]
  rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ by
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simpa using h0)]
  refine Finset.sum_congr rfl fun i _ ↦ by simp only [bivarExp_zero]

/-- Coefficients of `evalX Pℂ (e(t))` vanish above `P.degreeOf 1`. -/
private lemma coeff_evalX_eq_zero_of_gt {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (x : R) {j : ℕ} (hj : P.degreeOf 1 < j) : (evalX P x).coeff j = 0 := by
  rw [coeff_evalX_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : bivarExp i j ∉ P.support := fun hmem ↦ by
    have hle := MvPolynomial.le_degreeOf_of_mem_support 1 hmem
    simp only [bivarExp_one] at hle
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-- For reciprocal real `P`, `evalX Pℂ (e(t))` satisfies the coefficient reflection law
`c_j = e(t)^dx * conj(c_{dy - j})` for every `j ≤ dy`. -/
private lemma coeff_evalX_bivarReciprocal {P : MvPolynomial (Fin 2) ℝ}
    (hrec : IsBivarReciprocal P) (t : ℝ) {j : ℕ} (hj : j ≤ P.degreeOf 1) :
    (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).coeff j =
      unitCircleParam t ^ P.degreeOf 0 *
        starRingEnd ℂ
          ((evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).coeff
            (P.degreeOf 1 - j)) := by
  set Pℂ := MvPolynomial.map Complex.ofRealHom P
  set dx := P.degreeOf 0
  set dy := P.degreeOf 1
  set x := unitCircleParam t
  have hdx : Pℂ.degreeOf 0 = dx := degreeOf_map_of_injective Complex.ofReal_injective P 0
  rw [coeff_evalX_eq_sum, coeff_evalX_eq_sum, hdx, map_sum, Finset.mul_sum]
  have hxne : x ≠ 0 := unitCircleParam_ne_zero t
  have hstep :
      ∑ i ∈ Finset.range (dx + 1),
        x ^ dx * starRingEnd ℂ (Pℂ.coeff (bivarExp i (dy - j)) * x ^ i) =
      ∑ i ∈ Finset.range (dx + 1),
        Pℂ.coeff (bivarExp (dx - i) j) * x ^ (dx - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : starRingEnd ℂ (Pℂ.coeff (bivarExp i (dy - j))) =
        Pℂ.coeff (bivarExp (dx - i) j) := by
      simp only [Pℂ, MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
      congr 1
      have h := (isBivarReciprocal_iff P).mp hrec i hi' (dy - j) (Nat.sub_le dy j)
      rwa [Nat.sub_sub_self hj] at h
    have hxpow : x ^ dx * (starRingEnd ℂ x) ^ i = x ^ (dx - i) := by
      rw [starRingEnd_unitCircleParam, ← inv_unitCircleParam, inv_pow]
      conv_lhs => rw [← Nat.sub_add_cancel hi', pow_add]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hxne), mul_one]
    rw [map_mul, map_pow, hcoeff]
    calc x ^ dx * (Pℂ.coeff (bivarExp (dx - i) j) * (starRingEnd ℂ x) ^ i)
        = Pℂ.coeff (bivarExp (dx - i) j) * (x ^ dx * (starRingEnd ℂ x) ^ i) := by ring
      _ = Pℂ.coeff (bivarExp (dx - i) j) * x ^ (dx - i) := by rw [hxpow]
  rw [hstep, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp

/-- For any nonzero complex polynomial `R`, `I(R.reverse) = O(R)`. -/
private lemma internalRootCount_reverse_eq_externalRootCount {R : ℂ[X]} (hR : R ≠ 0) :
    internalRootCount R.reverse = externalRootCount R := by
  classical
  have hrev0 : R.reverse ≠ 0 := fun h ↦
    Polynomial.eval_zero_reverse_ne_zero hR (by rw [h, Polynomial.eval_zero])
  rw [internalRootCount_eq_sum_rootMultiplicity, externalRootCount_eq_sum_rootMultiplicity]
  refine (Finset.sum_nbij (fun z ↦ z⁻¹) ?_ ?_ ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hR,
      Polynomial.mem_roots hrev0] at hz ⊢
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith [hz.2]
    refine ⟨?_, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz.2⟩
    have hmul := Polynomial.rootMultiplicity_reverse R hz0
    have hpos : 0 < R.reverse.rootMultiplicity z⁻¹ := by
      rw [hmul]; exact (Polynomial.rootMultiplicity_pos hR).mpr hz.1
    exact (Polynomial.rootMultiplicity_pos hrev0).mp hpos
  · intro z₁ _ z₂ _ h
    exact inv_injective h
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hrev0] at hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hw; exact Polynomial.eval_zero_reverse_ne_zero hR hw.1
    refine ⟨w⁻¹, ?_, inv_inv w⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hR]
    have hmul := Polynomial.rootMultiplicity_reverse R (inv_ne_zero hw0)
    rw [inv_inv] at hmul
    have hpos : 0 < R.rootMultiplicity w⁻¹ := by
      rw [← hmul]; exact (Polynomial.rootMultiplicity_pos hrev0).mpr hw.1
    refine ⟨(Polynomial.rootMultiplicity_pos hR).mp hpos, ?_⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw.2
  · intro z hz
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hR] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith [hz.2]
    exact (Polynomial.rootMultiplicity_reverse R hz0).symm

/-- For reciprocal real `P` and `t ∈ ℝ` with `P(e(t), 0) ≠ 0`, the internal and external root
counts of `y ↦ P(e(t), y)` are equal: `I(P(e(t), ·)) = O(P(e(t), ·))`. -/
theorem internalRootCount_evalX_eq_externalRootCount_evalX {P : MvPolynomial (Fin 2) ℝ}
    (hrec : IsBivarReciprocal P) {t : ℝ}
    (h0 : (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)).eval 0 ≠ 0) :
    internalRootCount (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)) =
      externalRootCount (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t)) := by
  set Pℂ := MvPolynomial.map Complex.ofRealHom P
  set Q := evalX Pℂ (unitCircleParam t)
  set Qbar := Q.map (starRingEnd ℂ)
  set dx := P.degreeOf 0
  set dy := P.degreeOf 1
  have hQ0 : Q ≠ 0 := fun h ↦ h0 (by rw [h, Polynomial.eval_zero])
  have hQbar0 : Qbar ≠ 0 := (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hQ0
  have hc0 : Q.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hcdy : Q.coeff dy ≠ 0 := by
    intro h
    have hrel := coeff_evalX_bivarReciprocal hrec t (Nat.zero_le dy)
    rw [Nat.sub_zero, h, map_zero (starRingEnd ℂ), mul_zero] at hrel
    exact hc0 hrel
  have hdeg : Q.natDegree = dy := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have h1 : Pℂ.degreeOf 1 = dy := degreeOf_map_of_injective Complex.ofReal_injective P 1
      exact coeff_evalX_eq_zero_of_gt Pℂ (unitCircleParam t) (h1 ▸ hn)
    · exact Polynomial.le_natDegree_of_ne_zero hcdy
  have hdegbar : Qbar.natDegree = dy := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hdeg]
  have hQeq : Q = Polynomial.C (unitCircleParam t ^ dx) * Qbar.reverse := by
    ext k
    rw [Polynomial.coeff_C_mul]
    by_cases hk : k ≤ dy
    · rw [Polynomial.coeff_reverse, hdegbar, Polynomial.revAt_le hk, Polynomial.coeff_map]
      exact coeff_evalX_bivarReciprocal hrec t hk
    · push Not at hk
      have h1 : Pℂ.degreeOf 1 = dy := degreeOf_map_of_injective Complex.ofReal_injective P 1
      rw [coeff_evalX_eq_zero_of_gt Pℂ (unitCircleParam t) (h1 ▸ hk),
        Polynomial.coeff_reverse, hdegbar, Polynomial.revAt_eq_self_of_lt hk,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdegbar.symm ▸ hk), mul_zero]
  conv_lhs => rw [hQeq]
  rw [internalRootCount_C_mul (pow_ne_zero dx (unitCircleParam_ne_zero t)),
    internalRootCount_reverse_eq_externalRootCount hQbar0, externalRootCount_map_conj]

end ConjugationAndReciprocity

section JumpPoints

/-- A parameter `t₀ : ℝ` is a jump point of `ν(e(t)) = externalRootCountAt P (unitCircleParam t)`
if every open interval `(t₀ - ε, t₀ + ε)` contains some `t` where `ν(e(t)) ≠ ν(e(t₀))`. -/
def IsJumpPoint (P : MvPolynomial (Fin 2) ℂ) (t₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
    externalRootCountAt P (unitCircleParam t) ≠ externalRootCountAt P (unitCircleParam t₀)

/-- Unfolding characterization of `IsJumpPoint`. -/
@[simp]
theorem isJumpPoint_iff (P : MvPolynomial (Fin 2) ℂ) (t₀ : ℝ) :
    IsJumpPoint P t₀ ↔
      ∀ ε > 0, ∃ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        externalRootCountAt P (unitCircleParam t) ≠ externalRootCountAt P (unitCircleParam t₀) :=
  Iff.rfl

/-- The two-sided jump-point criterion from Section 2.3 (MBM method) implies `IsJumpPoint`. -/
theorem isJumpPoint_of_two_sided {P : MvPolynomial (Fin 2) ℂ} {t₀ : ℝ}
    (h : ∀ ε > 0,
      externalRootCountAt P (unitCircleParam (t₀ - ε)) ≠
        externalRootCountAt P (unitCircleParam (t₀ + ε))) :
    IsJumpPoint P t₀ := by
  rw [isJumpPoint_iff]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hne := h (ε / 2) hδ
  by_cases hl :
      externalRootCountAt P (unitCircleParam (t₀ - ε / 2)) =
        externalRootCountAt P (unitCircleParam t₀)
  · refine ⟨t₀ + ε / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro hr
    exact hne (hl.trans hr.symm)
  · exact ⟨t₀ - ε / 2, ⟨by linarith, by linarith⟩, hl⟩

/-- Evaluation of any complex polynomial is analytic on every set. -/
private lemma polynomial_analyticOnNhd (Q : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun y ↦ Q.eval y) s :=
  fun z _ ↦ Q.differentiable.analyticAt z

/-- Distance bound for the reflection `y ↦ (conj y)⁻¹` around a unimodular point `α`. -/
private lemma inv_conj_mem_ball_of_norm_eq_one {α y : ℂ} {ρ ρ' : ℝ}
    (hα : ‖α‖ = 1) (hρ'1 : ρ' ≤ 1 / 2) (hρ'2 : 2 * ρ' ≤ ρ)
    (hy : y ∈ Metric.ball α ρ') :
    y ≠ 0 ∧ (starRingEnd ℂ y)⁻¹ ∈ Metric.ball α ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  have hy_norm : 1 / 2 < ‖y‖ := by
    have htri : ‖α‖ - ‖y‖ ≤ ‖y - α‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le α y
    linarith
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy_norm; linarith
  refine ⟨hy0, ?_⟩
  have hstar_y : starRingEnd ℂ y ≠ 0 := by simpa using hy0
  have hα_mul : α * starRingEnd ℂ α = 1 := by
    rw [Complex.mul_conj', hα]; norm_num
  have hdiff : (starRingEnd ℂ y)⁻¹ - α =
      α * starRingEnd ℂ (α - y) / starRingEnd ℂ y := by
    field_simp [hstar_y]
    rw [map_sub, mul_sub, hα_mul]
    ring
  rw [hdiff, norm_div, norm_mul, hα, one_mul, Complex.norm_conj, Complex.norm_conj,
    norm_sub_rev]
  calc ‖y - α‖ / ‖y‖ < ρ' / (1 / 2) := by
        have hpos : (0 : ℝ) < 1 / 2 := by norm_num
        have h1 : ‖y - α‖ / ‖y‖ ≤ ‖y - α‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hpos hy_norm.le
        have h2 : ‖y - α‖ / (1 / 2) < ρ' / (1 / 2) := div_lt_div_of_pos_right hy hpos
        exact lt_of_le_of_lt h1 h2
    _ = 2 * ρ' := by ring
    _ ≤ ρ := hρ'2

/-- Continuity of a finite range sum of continuous functions. -/
private lemma continuous_sum_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (n : ℕ) (f : ℕ → X → Y)
    (hf : ∀ k ∈ Finset.range n, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ m ih =>
    have heq : (fun x ↦ ∑ k ∈ Finset.range (m + 1), f k x) =
        fun x ↦ (∑ k ∈ Finset.range m, f k x) + f m x := by
      ext x; exact Finset.sum_range_succ (fun k ↦ f k x) m
    rw [heq]
    have hprev : Continuous (fun x ↦ ∑ k ∈ Finset.range m, f k x) :=
      ih fun k hk ↦ hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    exact hprev.add (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- Core local root-tracking lemma near a non-degenerate, non-discriminant point `t₀`:
for `t` near `t₀`, `Q_t := evalX Pℂ (e(t))` is nonzero with simple roots standing in a
ball-respecting bijection with the roots of `Q₀`, preserving external/internal/unimodular type. -/
private lemma eventually_roots_local_bijection_of_discY_ne_zero
    {P : MvPolynomial (Fin 2) ℝ} (hrec : IsBivarReciprocal P) {t₀ : ℝ}
    (hlc : (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff.eval
      (unitCircleParam t₀) ≠ 0)
    (hdisc : (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam t₀) ≠ 0) :
    let Pℂ := MvPolynomial.map Complex.ofRealHom P
    let Q₀ := evalX Pℂ (unitCircleParam t₀)
    ∃ ρ > 0,
      (∀ α ∈ Q₀.roots.toFinset, ∀ α' ∈ Q₀.roots.toFinset, α ≠ α' →
        Disjoint (Metric.ball α ρ) (Metric.ball α' ρ)) ∧
      Q₀ ≠ 0 ∧ Q₀.roots.Nodup ∧
      ∀ᶠ t in 𝓝 t₀,
        let Q := evalX Pℂ (unitCircleParam t)
        Q ≠ 0 ∧ Q.roots.Nodup ∧
        ∃ β : ℂ → ℂ,
          Q.roots.toFinset = Q₀.roots.toFinset.image β ∧
          (∀ α ∈ Q₀.roots.toFinset, β α ∈ Metric.ball α ρ) ∧
          (∀ α ∈ Q₀.roots.toFinset, ∀ w ∈ Q.roots, w ∈ Metric.ball α ρ → w = β α) ∧
          (∀ α ∈ Q₀.roots.toFinset, 1 < ‖β α‖ ↔ 1 < ‖α‖) ∧
          (∀ α ∈ Q₀.roots.toFinset, ‖α‖ = 1 → ‖β α‖ = 1) := by
  classical
  intro Pℂ Q₀
  set F := toPolyY Pℂ
  set g := F.natDegree
  set x₀ := unitCircleParam t₀
  have hQ₀_eq : Q₀ = F.map (Polynomial.evalRingHom x₀) := evalX_def Pℂ x₀
  have hlc₀ : (Polynomial.evalRingHom x₀) F.leadingCoeff ≠ 0 := hlc
  have hQ₀_deg : Q₀.natDegree = g := by
    rw [hQ₀_eq]; exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc₀
  have hQ₀_ne : Q₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp <| by
    rw [hQ₀_eq, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc₀]
    exact hlc₀
  have hQ₀_sep : Q₀.Separable := by
    rw [hQ₀_eq, Polynomial.separable_map_iff_map_discr_ne_zero F (Polynomial.evalRingHom x₀) hlc₀]
    simpa [discY_def] using hdisc
  have hQ₀_nodup : Q₀.roots.Nodup := Polynomial.nodup_roots hQ₀_sep
  set S₀ : Finset ℂ := Q₀.roots.toFinset
  have hS₀_card : S₀.card = g := by
    rw [Multiset.toFinset_card_of_nodup hQ₀_nodup,
      (IsAlgClosed.splits Q₀).natDegree_eq_card_roots.symm, hQ₀_deg]
  let D₁ : Finset ℝ := S₀.offDiag.image (fun p ↦ dist p.1 p.2 / 2)
  let D₂ : Finset ℝ := (S₀.filter (fun α ↦ ‖α‖ ≠ 1)).image (fun α ↦ |‖α‖ - 1|)
  let D : Finset ℝ := insert 1 (D₁ ∪ D₂)
  have hDne : D.Nonempty := Finset.insert_nonempty 1 _
  set ρ : ℝ := D.min' hDne
  have hρ_pos : 0 < ρ := (Finset.lt_min'_iff D hDne).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hr' with hr1 | hr2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr1
        exact half_pos (dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2)
      · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr2
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hα).2)
  have hρ_sep : ∀ α ∈ S₀, ∀ α' ∈ S₀, α ≠ α' → 2 * ρ ≤ dist α α' := by
    intro α hα α' hα' hne
    have hmem : dist α α' / 2 ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(α, α'), Finset.mem_offDiag.mpr ⟨hα, hα', hne⟩, rfl⟩))
    linarith [Finset.min'_le D _ hmem]
  have hρ_norm : ∀ α ∈ S₀, ‖α‖ ≠ 1 → ρ ≤ |‖α‖ - 1| := by
    intro α hα hne
    have hmem : |‖α‖ - 1| ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hne⟩, rfl⟩))
    exact Finset.min'_le D _ hmem
  have hdisj : ∀ α ∈ S₀, ∀ α' ∈ S₀, α ≠ α' →
      Disjoint (Metric.ball α ρ) (Metric.ball α' ρ) := by
    intro α hα α' hα' hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : dist α z < ρ := by simpa [Metric.mem_ball, dist_comm] using hz1
    have h2 : dist z α' < ρ := by simpa [Metric.mem_ball] using hz2
    linarith [dist_triangle α z α', hρ_sep α hα α' hα' hne]
  set ρ' : ℝ := min (ρ / 2) (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_min (half_pos hρ_pos) (by norm_num)
  have hρ'_le_half : ρ' ≤ 1 / 2 := min_le_right _ _
  have h2ρ'_le : 2 * ρ' ≤ ρ := by linarith [min_le_left (ρ / 2) (1 / 2)]
  have hρ'_le : ρ' ≤ ρ := by linarith
  have hQ₀_sphere_ne : ∀ α ∈ S₀, ∀ y ∈ Metric.sphere α ρ', Q₀.eval y ≠ 0 := by
    intro α hα y hy hev
    have hyS : y ∈ S₀ := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀_ne).mpr hev)
    have hyd : dist y α = ρ' := Metric.mem_sphere.mp hy
    have hne : y ≠ α := by intro h; rw [h, dist_self] at hyd; linarith
    linarith [hρ_sep y hyS α hα hne]
  have hlc_cont : Continuous (fun t ↦ F.leadingCoeff.eval (unitCircleParam t)) :=
    (Polynomial.continuous F.leadingCoeff).comp continuous_unitCircleParam
  have hlc_ev : ∀ᶠ t in 𝓝 t₀, F.leadingCoeff.eval (unitCircleParam t) ≠ 0 :=
    hlc_cont.continuousAt.eventually_ne hlc
  have hrouche_one : ∀ α ∈ S₀, ∀ᶠ t in 𝓝 t₀,
      ∀ y ∈ Metric.sphere α ρ',
        ‖Q₀.eval y - (evalX Pℂ (unitCircleParam t)).eval y‖ < ‖Q₀.eval y‖ := by
    intro α hα
    have hne_sph : (Metric.sphere α ρ').Nonempty :=
      ⟨α + (ρ' : ℂ), by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ'_pos]⟩
    obtain ⟨ymin, hymin_mem, hymin_le⟩ :=
      (isCompact_sphere α ρ').exists_isMinOn hne_sph
        (Polynomial.continuous Q₀).norm.continuousOn
    set m : ℝ := ‖Q₀.eval ymin‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hQ₀_sphere_ne α hα ymin hymin_mem)
    set R : ℝ := ‖α‖ + ρ' + 1
    have hR_nonneg : 0 ≤ R := by positivity
    let E : ℝ → ℝ := fun t ↦
      ∑ k ∈ Finset.range (g + 1),
        ‖(F.coeff k).eval x₀ - (F.coeff k).eval (unitCircleParam t)‖ * R ^ k
    have hE_cont : Continuous E := by
      refine continuous_sum_range _ _ fun k _ ↦ ?_
      refine Continuous.mul ?_ continuous_const
      exact (continuous_const.sub
        ((Polynomial.continuous (F.coeff k)).comp continuous_unitCircleParam)).norm
    have hE_zero : E t₀ = 0 := by simp [E, x₀]
    have hE_ev : ∀ᶠ t in 𝓝 t₀, E t < m :=
      hE_cont.continuousAt.eventually_lt continuousAt_const (by rw [hE_zero]; exact hm_pos)
    filter_upwards [hE_ev] with t ht y hy
    have hy_le : ‖y‖ ≤ R := by
      have h1 : ‖y‖ - ‖α‖ ≤ ‖y - α‖ := norm_sub_norm_le y α
      have h2 : ‖y - α‖ = ρ' := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
      linarith
    have hdiff : Q₀.eval y - (evalX Pℂ (unitCircleParam t)).eval y =
        ∑ k ∈ Finset.range (g + 1),
          ((F.coeff k).eval x₀ - (F.coeff k).eval (unitCircleParam t)) * y ^ k := by
      have hQ₀_sum : Q₀.eval y =
          ∑ k ∈ Finset.range (g + 1), (F.coeff k).eval x₀ * y ^ k := by
        rw [Polynomial.eval_eq_sum_range' (n := g + 1) (by omega), hQ₀_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hQt_deg : (evalX Pℂ (unitCircleParam t)).natDegree ≤ g := by
        rw [evalX_def]; exact Polynomial.natDegree_map_le
      have hQt_sum : (evalX Pℂ (unitCircleParam t)).eval y =
          ∑ k ∈ Finset.range (g + 1), (F.coeff k).eval (unitCircleParam t) * y ^ k := by
        rw [Polynomial.eval_eq_sum_range' (n := g + 1) (by omega), evalX_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      rw [hQ₀_sum, hQt_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hbound : ‖Q₀.eval y - (evalX Pℂ (unitCircleParam t)).eval y‖ ≤ E t := by
      rw [hdiff]
      calc ‖∑ k ∈ Finset.range (g + 1),
              ((F.coeff k).eval x₀ - (F.coeff k).eval (unitCircleParam t)) * y ^ k‖
          ≤ ∑ k ∈ Finset.range (g + 1),
              ‖((F.coeff k).eval x₀ - (F.coeff k).eval (unitCircleParam t)) * y ^ k‖ :=
            norm_sum_le _ _
        _ ≤ E t := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg y) hy_le k) (norm_nonneg _)
    exact lt_of_le_of_lt hbound (lt_of_lt_of_le ht (hymin_le hy))
  have hrouche_all : ∀ᶠ t in 𝓝 t₀, ∀ α ∈ S₀, ∀ y ∈ Metric.sphere α ρ',
      ‖Q₀.eval y - (evalX Pℂ (unitCircleParam t)).eval y‖ < ‖Q₀.eval y‖ :=
    Filter.eventually_all_finset S₀ |>.mpr hrouche_one
  refine ⟨ρ, hρ_pos, hdisj, hQ₀_ne, hQ₀_nodup, ?_⟩
  filter_upwards [hlc_ev, hrouche_all] with t hlc_t hrouche_t
  set Q := evalX Pℂ (unitCircleParam t)
  have hQ_eq : Q = F.map (Polynomial.evalRingHom (unitCircleParam t)) := evalX_def Pℂ _
  have hQ_deg : Q.natDegree = g := by
    rw [hQ_eq]; exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_t
  have hQ_ne : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp <| by
    rw [hQ_eq, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_t]
    exact hlc_t
  have hQ_card : Q.roots.card = g := by
    rw [(IsAlgClosed.splits Q).natDegree_eq_card_roots.symm, hQ_deg]
  have hex : ∀ α ∈ S₀, ∃ w ∈ Metric.ball α ρ', Q.eval w = 0 := by
    intro α hα
    have hiff := TauCeti.rouche_exists_eq_zero_iff
      (polynomial_analyticOnNhd Q₀ (Metric.closedBall α ρ'))
      (polynomial_analyticOnNhd Q (Metric.closedBall α ρ'))
      (hrouche_t α hα)
    exact hiff.mp ⟨α, Metric.mem_ball_self hρ'_pos,
      (Polynomial.mem_roots hQ₀_ne).mp (Multiset.mem_toFinset.mp hα)⟩
  let β : ℂ → ℂ := fun α ↦ if h : α ∈ S₀ then (hex α h).choose else 0
  have hβ_eq : ∀ α (hα : α ∈ S₀), β α = (hex α hα).choose := fun α hα ↦ by
    dsimp only [β]
    split_ifs
    rfl
  have hβ_ball' : ∀ α ∈ S₀, β α ∈ Metric.ball α ρ' := fun α hα ↦
    hβ_eq α hα ▸ (hex α hα).choose_spec.1
  have hβ_ball : ∀ α ∈ S₀, β α ∈ Metric.ball α ρ := fun α hα ↦
    Metric.ball_subset_ball hρ'_le (hβ_ball' α hα)
  have hβ_root : ∀ α ∈ S₀, Q.IsRoot (β α) := fun α hα ↦
    hβ_eq α hα ▸ (hex α hα).choose_spec.2
  have hβ_inj : Set.InjOn β (S₀ : Set ℂ) := by
    intro α₁ hα₁ α₂ hα₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj α₁ hα₁ α₂ hα₂ hne)
      (hβ_ball α₁ hα₁) (heq ▸ hβ_ball α₂ hα₂)
  have himg_sub : S₀.image β ⊆ Q.roots.toFinset := by
    intro w hw
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hβ_root α hα))
  have himg_card : (S₀.image β).card = g := by
    rw [Finset.card_image_of_injOn hβ_inj, hS₀_card]
  have hcard_le : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
  have hcard_ge : g ≤ Q.roots.toFinset.card :=
    himg_card ▸ Finset.card_le_card himg_sub
  have htoFinset_card : Q.roots.toFinset.card = Q.roots.card := by omega
  have hQ_nodup : Q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp htoFinset_card
  have himg_eq : Q.roots.toFinset = S₀.image β :=
    (Finset.eq_of_subset_of_card_le himg_sub (by omega)).symm
  have huniq : ∀ α ∈ S₀, ∀ w ∈ Q.roots, w ∈ Metric.ball α ρ → w = β α := by
    intro α hα w hw hball
    have hw_img : w ∈ S₀.image β := himg_eq ▸ Multiset.mem_toFinset.mpr hw
    obtain ⟨α', hα', rfl⟩ := Finset.mem_image.mp hw_img
    by_cases heq : α' = α
    · rw [heq]
    · exact (Set.disjoint_left.mp (hdisj α' hα' α hα heq)
        (hβ_ball α' hα') hball).elim
  have hunimod : ∀ α ∈ S₀, ‖α‖ = 1 → ‖β α‖ = 1 := by
    intro α hα hnorm1
    obtain ⟨hβ0, hinv_ball⟩ :=
      inv_conj_mem_ball_of_norm_eq_one hnorm1 hρ'_le_half h2ρ'_le (hβ_ball' α hα)
    have hinv_root : (starRingEnd ℂ (β α))⁻¹ ∈ Q.roots :=
      (Polynomial.mem_roots hQ_ne).mpr
        (isRoot_evalX_inv_conj_of_isBivarReciprocal hrec hβ0 (hβ_root α hα))
    have heq := huniq α hα _ hinv_root hinv_ball
    have hnorm_eq : ‖β α‖⁻¹ = ‖β α‖ := by
      have h := congr_arg norm heq
      simpa [norm_inv, Complex.norm_conj] using h
    have hpos : 0 < ‖β α‖ := norm_pos_iff.mpr hβ0
    have hsq : ‖β α‖ * ‖β α‖ = 1 := by
      have h := congr_arg (fun r : ℝ ↦ ‖β α‖ * r) hnorm_eq
      rw [mul_inv_cancel₀ hpos.ne'] at h
      exact h.symm
    nlinarith
  have hext_iff : ∀ α ∈ S₀, 1 < ‖β α‖ ↔ 1 < ‖α‖ := by
    intro α hα
    rcases lt_trichotomy ‖α‖ 1 with hlt | heq | hgt
    · have hle : ρ ≤ 1 - ‖α‖ := by
        have h := hρ_norm α hα (ne_of_lt hlt)
        rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at h
      have hdist : ‖β α - α‖ < ρ := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp (hβ_ball α hα)
      have htri : ‖β α‖ - ‖α‖ ≤ ‖β α - α‖ := norm_sub_norm_le (β α) α
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [hunimod α hα heq, heq]
    · have hle : ρ ≤ ‖α‖ - 1 := by
        have h := hρ_norm α hα (ne_of_gt hgt)
        rwa [abs_of_pos (sub_pos.mpr hgt)] at h
      have hdist : ‖α - β α‖ < ρ := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp (hβ_ball α hα)
      have htri : ‖α‖ - ‖β α‖ ≤ ‖α - β α‖ := norm_sub_norm_le α (β α)
      exact ⟨fun _ ↦ hgt, fun _ ↦ by linarith⟩
  exact ⟨hQ_ne, hQ_nodup, β, himg_eq, hβ_ball, huniq, hext_iff, hunimod⟩

/-- **Local constancy away from the discriminant**: if `P` is a reciprocal real bivariate
polynomial and neither the leading `y`-coefficient nor `disc_y P` vanishes at `e(t₀)`, then
`t ↦ ν(e(t))` is locally constant in a neighborhood of `t₀`. -/
theorem eventually_externalRootCountAt_eq_of_discY_ne_zero
    {P : MvPolynomial (Fin 2) ℝ} (hrec : IsBivarReciprocal P) {t₀ : ℝ}
    (hlc : (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff.eval
      (unitCircleParam t₀) ≠ 0)
    (hdisc : (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam t₀) ≠ 0) :
    ∀ᶠ t in 𝓝 t₀,
      externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t) =
        externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t₀) := by
  classical
  set Pℂ := MvPolynomial.map Complex.ofRealHom P
  set Q₀ := evalX Pℂ (unitCircleParam t₀)
  obtain ⟨ρ, _, hdisj, _, hQ₀_nodup, hev⟩ :=
    eventually_roots_local_bijection_of_discY_ne_zero hrec hlc hdisc
  filter_upwards [hev] with t ⟨_, hQ_nodup, β, himg_eq, hβ_ball, _, hext_iff, _⟩
  set Q := evalX Pℂ (unitCircleParam t)
  rw [externalRootCountAt_def, externalRootCountAt_def,
    externalRootCount_eq_sum_rootMultiplicity, externalRootCount_eq_sum_rootMultiplicity]
  refine (Finset.sum_nbij β ?_ ?_ ?_ ?_).symm
  · intro α hα
    obtain ⟨hαS, hαgt⟩ := Finset.mem_filter.mp hα
    exact Finset.mem_filter.mpr ⟨himg_eq ▸ Finset.mem_image_of_mem β hαS,
      (hext_iff α hαS).mpr hαgt⟩
  · intro α₁ hα₁ α₂ hα₂ heq
    by_contra hne
    have h1 := (Finset.mem_filter.mp hα₁).1
    have h2 := (Finset.mem_filter.mp hα₂).1
    exact Set.disjoint_left.mp (hdisj α₁ h1 α₂ h2 hne)
      (hβ_ball α₁ h1) (heq ▸ hβ_ball α₂ h2)
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨α, hαS, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ hw.1)
    exact ⟨α, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hαS, (hext_iff α hαS).mp hw.2⟩), rfl⟩
  · intro α hα
    have hαS := (Finset.mem_filter.mp hα).1
    have hα_mem : α ∈ Q₀.roots := Multiset.mem_toFinset.mp hαS
    have hβα_mem : β α ∈ Q.roots :=
      Multiset.mem_toFinset.mp (himg_eq ▸ Finset.mem_image_of_mem β hαS)
    rw [← Polynomial.count_roots, ← Polynomial.count_roots,
      Multiset.count_eq_one_of_mem hQ₀_nodup hα_mem,
      Multiset.count_eq_one_of_mem hQ_nodup hβα_mem]

/-- **Section 3.3, Lemma**: for a reciprocal real bivariate polynomial `P`, every jump point `t₀`
where the leading `y`-coefficient does not vanish is a root of the discriminant polynomial
`disc_y P(e(t₀), ·) = 0`. -/
theorem discY_eval_eq_zero_of_isJumpPoint
    {P : MvPolynomial (Fin 2) ℝ} (hrec : IsBivarReciprocal P) {t₀ : ℝ}
    (hlc : (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff.eval
      (unitCircleParam t₀) ≠ 0)
    (hjump : IsJumpPoint (MvPolynomial.map Complex.ofRealHom P) t₀) :
    (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam t₀) = 0 := by
  by_contra hdisc
  have hev := eventually_externalRootCountAt_eq_of_discY_ne_zero hrec hlc hdisc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨t, ht, hne⟩ := (isJumpPoint_iff _ _).mp hjump ε hε
  have hdist : dist t t₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hne (hball hdist)

/-- **Connected-interval constancy**: if neither the leading `y`-coefficient nor `disc_y P`
vanishes on `e((a, b))`, then `t ↦ ν(e(t))` is constant on `(a, b)`. -/
theorem externalRootCountAt_eq_on_Ioo_of_discY_ne_zero
    {P : MvPolynomial (Fin 2) ℝ} (hrec : IsBivarReciprocal P) {a b : ℝ}
    (hlc : ∀ t ∈ Set.Ioo a b,
      (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff.eval
        (unitCircleParam t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo a b,
      (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam t) ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b) :
    externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t₁) =
      externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t₂) := by
  set Pℂ := MvPolynomial.map Complex.ofRealHom P
  let ν : ℝ → ℕ := fun t ↦ externalRootCountAt Pℂ (unitCircleParam t)
  let U : Set ℝ := Set.Ioo a b ∩ {t | ν t = ν t₁}
  let V : Set ℝ := Set.Ioo a b ∩ {t | ν t ≠ ν t₁}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ⟨ht, hν⟩ ↦ by
    have hev := eventually_externalRootCountAt_eq_of_discY_ne_zero hrec (hlc t ht) (hdisc t ht)
    filter_upwards [isOpen_Ioo.mem_nhds ht, hev] with s hs hst
    exact ⟨hs, hst.trans hν⟩
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun t ⟨ht, hν⟩ ↦ by
    have hev := eventually_externalRootCountAt_eq_of_discY_ne_zero hrec (hlc t ht) (hdisc t ht)
    filter_upwards [isOpen_Ioo.mem_nhds ht, hev] with s hs hst
    exact ⟨hs, fun h ↦ hν (hst.symm.trans h)⟩
  by_contra hne
  have hcov : Set.Ioo a b ⊆ U ∪ V := fun t ht ↦ by
    by_cases h : ν t = ν t₁
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hneU : (Set.Ioo a b ∩ U).Nonempty := ⟨t₁, ht₁, ht₁, rfl⟩
  have hneV : (Set.Ioo a b ∩ V).Nonempty := ⟨t₂, ht₂, ht₂, Ne.symm hne⟩
  obtain ⟨t, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := isPreconnected_Ioo U V hU_open hV_open hcov hneU hneV
  exact h2 h1

/-- **Branch-limit formulation of Section 3.3, Lemma**: if an external root branch `y_n` of
`P(e(t_n), ·)` (with `‖y_n‖ > 1`) converges to a unimodular point `y₀` (`‖y₀‖ = 1`) as
`t_n → t₀`, and the leading `y`-coefficient does not vanish at `e(t₀)`, then
`disc_y P(e(t₀), ·) = 0`. -/
theorem discY_eval_eq_zero_of_root_branch_tendsto
    {P : MvPolynomial (Fin 2) ℝ} (hrec : IsBivarReciprocal P) {t₀ : ℝ} {y₀ : ℂ}
    {t : ℕ → ℝ} {y : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 t₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hy₀ : ‖y₀‖ = 1) (hy_gt : ∀ n, 1 < ‖y n‖)
    (hroot : ∀ n, (evalX (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam (t n))).IsRoot
      (y n))
    (hlc : (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff.eval
      (unitCircleParam t₀) ≠ 0) :
    (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam t₀) = 0 := by
  by_contra hdisc
  set Pℂ := MvPolynomial.map Complex.ofRealHom P
  set Q₀ := evalX Pℂ (unitCircleParam t₀)
  obtain ⟨ρ, hρ_pos, _, hQ₀_ne, _, hev⟩ :=
    eventually_roots_local_bijection_of_discY_ne_zero hrec hlc hdisc
  have hy₀_root : Q₀.IsRoot y₀ := by
    have heval_cont : Continuous (fun p : ℝ × ℂ ↦ (evalX Pℂ (unitCircleParam p.1)).eval p.2) := by
      have heq : (fun p : ℝ × ℂ ↦ (evalX Pℂ (unitCircleParam p.1)).eval p.2) =
          fun p : ℝ × ℂ ↦
            ∑ k ∈ Finset.range ((toPolyY Pℂ).natDegree + 1),
              ((toPolyY Pℂ).coeff k).eval (unitCircleParam p.1) * p.2 ^ k := by
        ext ⟨s, z⟩
        dsimp only
        have hdeg : (evalX Pℂ (unitCircleParam s)).natDegree ≤ (toPolyY Pℂ).natDegree := by
          rw [evalX_def]; exact Polynomial.natDegree_map_le
        rw [Polynomial.eval_eq_sum_range' (n := (toPolyY Pℂ).natDegree + 1) (by omega), evalX_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      rw [heq]
      refine continuous_sum_range _ _ fun k _ ↦ Continuous.mul ?_ (continuous_snd.pow k)
      exact ((Polynomial.continuous ((toPolyY Pℂ).coeff k)).comp continuous_unitCircleParam).comp
        continuous_fst
    have htend : Tendsto (fun n ↦ (evalX Pℂ (unitCircleParam (t n))).eval (y n))
        atTop (𝓝 (Q₀.eval y₀)) :=
      (heval_cont.continuousAt (x := (t₀, y₀))).tendsto.comp (ht.prodMk_nhds hy)
    have hconst0 : Tendsto (fun n ↦ (evalX Pℂ (unitCircleParam (t n))).eval (y n))
        atTop (𝓝 0) := by
      simpa only [fun n ↦ (hroot n).eq_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique htend hconst0
  have hy₀_mem : y₀ ∈ Q₀.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀_ne).mpr hy₀_root)
  have hev_t : ∀ᶠ n in atTop,
      let Q := evalX Pℂ (unitCircleParam (t n))
      Q ≠ 0 ∧ Q.roots.Nodup ∧
      ∃ β : ℂ → ℂ,
        Q.roots.toFinset = Q₀.roots.toFinset.image β ∧
        (∀ α ∈ Q₀.roots.toFinset, β α ∈ Metric.ball α ρ) ∧
        (∀ α ∈ Q₀.roots.toFinset, ∀ w ∈ Q.roots, w ∈ Metric.ball α ρ → w = β α) ∧
        (∀ α ∈ Q₀.roots.toFinset, 1 < ‖β α‖ ↔ 1 < ‖α‖) ∧
        (∀ α ∈ Q₀.roots.toFinset, ‖α‖ = 1 → ‖β α‖ = 1) :=
    ht.eventually hev
  have hev_y : ∀ᶠ n in atTop, y n ∈ Metric.ball y₀ ρ :=
    hy.eventually (Metric.ball_mem_nhds y₀ hρ_pos)
  obtain ⟨n, ⟨hQn_ne, _, β, _, _, huniq, _, hunimod⟩, hyn_ball⟩ := (hev_t.and hev_y).exists
  have hyn_mem : y n ∈ (evalX Pℂ (unitCircleParam (t n))).roots :=
    (Polynomial.mem_roots hQn_ne).mpr (hroot n)
  have hyn_eq : y n = β y₀ := huniq y₀ hy₀_mem (y n) hyn_mem hyn_ball
  have hyn_norm : ‖y n‖ = 1 := hyn_eq ▸ hunimod y₀ hy₀_mem hy₀
  linarith [hy_gt n]

end JumpPoints

section RoucheHelpers

/-- Rouché linear-approximation root existence: if `‖Q(y) - Q'(y₀)(y - y₀)‖ < ‖Q'(y₀)(y - y₀)‖`
on the circle `|y - y₀| = r` (`r > 0`), then `Q` has a root in the open ball `|y - y₀| < r`. -/
theorem exists_root_in_ball_of_rouche_linear {Q : ℂ[X]} {y₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hbound : ∀ y ∈ Metric.sphere y₀ r,
      ‖Q.eval y - Q.derivative.eval y₀ * (y - y₀)‖ < ‖Q.derivative.eval y₀ * (y - y₀)‖) :
    ∃ y ∈ Metric.ball y₀ r, Q.IsRoot y := by
  let f : ℂ → ℂ := fun y ↦ Q.derivative.eval y₀ * (y - y₀)
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall y₀ r) := fun z _ ↦
    ((differentiable_id.sub_const y₀).const_mul (Q.derivative.eval y₀)).analyticAt z
  have hg : AnalyticOnNhd ℂ (fun y ↦ Q.eval y) (Metric.closedBall y₀ r) :=
    polynomial_analyticOnNhd Q (Metric.closedBall y₀ r)
  have hiff := TauCeti.rouche_exists_eq_zero_iff hf hg fun y hy ↦ by
    rw [norm_sub_rev]; exact hbound y hy
  exact hiff.mp ⟨y₀, Metric.mem_ball_self hr, by simp [f]⟩

/-- Any nonzero complex polynomial with a root of modulus strictly greater than `1` has at least
one external root. -/
theorem externalRootCount_pos_of_root_gt_one {Q : ℂ[X]} (hQ : Q ≠ 0) {y : ℂ}
    (hy : Q.IsRoot y) (hnorm : 1 < ‖y‖) : 1 ≤ externalRootCount Q := by
  classical
  rw [externalRootCount_eq_sum_rootMultiplicity]
  have hy_mem : y ∈ Q.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hy), hnorm⟩
  have hpos : 1 ≤ Q.rootMultiplicity y :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQ).mpr hy)
  exact le_trans hpos
    (Finset.single_le_sum (f := fun z ↦ Q.rootMultiplicity z) (fun _ _ ↦ Nat.zero_le _) hy_mem)

end RoucheHelpers

end Papers.arxiv_2509_01015
