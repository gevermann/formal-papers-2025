module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledScheme
public import Papers.arxiv_2511_04561.ConicModuli

import Mathlib.Tactic.LinearCombination

/-!
# Birational Map `φ : ℙ² ⤍ ℙ¹ × ℙ¹` and Isomorphism `ℂ ≅ M` (`Section 4.1`, `Lemma 4.3`)

Formalization of the product ruled surface `ℙ¹ × ℙ¹` (via `AlgebraicGeometry.hirzebruchZero ℂ`),
the open moduli locus `M = (ℙ¹ \ {0, ∞}) × (ℙ¹ \ {0, 1, ∞})`, the birational map
`φ([X₀ : X₁ : X₂]) = ([X₀(X₂ - X₁) : X₁ X₂], [X₂ : X₁])`, its scheme-theoretic isomorphism
`openModuliConicCScheme ≅ openModuliCurveMScheme` (Lemma 4.3, `\label{lemma1}`), and exact
images of the four boundary lines `BC`, `AB`, `AC`, `AD` in Lean with standard axioms.

## Main declarations

- `P1ProdP1`, `p1Zero`, `p1One`, `p1Inf`, `curveA0`, `curveAInf`, `curveQ0`, `curveQ1`, `curveQInf`
- `OpenModuliCurveM`, `openModuliCurveMRing`, `openModuliCurveMScheme`
- `phiHom`, `phiRatMap`, `phiRatMap_mk`, `phiInvHom`, `phiInvRatMap`, `phiInvRatMap_mk`
- `phiRestrict_iso_M`, `phiAlgEquiv`, `phiSchemeIso`
- `phiRatMap_lineBC`, `phiRatMap_lineAB`, `phiRatMap_lineAC`, `phiRatMap_lineAD`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 4.1 (`\label{subs:compM}`, Lemma 4.3 `\label{lemma1}`, lines 847–863):
    `OpenModuliCurveM`, `openModuliCurveMScheme`, `phiRatMap`, `phiInvRatMap`,
    `phiRestrict_iso_M`, `phiSchemeIso`, and boundary image lemmas.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-- The product surface `ℙ¹_ℂ ×_{Spec ℂ} ℙ¹_ℂ`, identified with the Hirzebruch surface `𝔽₀`. -/
abbrev P1ProdP1 : Scheme.{0} :=
  AlgebraicGeometry.hirzebruchZero ℂ

/-- The point `0 = [0 : 1] ∈ ℙ¹_ℂ`. -/
def p1Zero : P1Point := mkP1 ![0, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)

theorem p1Zero_def : p1Zero = mkP1 ![0, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩) := by rfl

/-- The point `1 = [1 : 1] ∈ ℙ¹_ℂ`. -/
def p1One : P1Point := mkP1 ![1, 1] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)

theorem p1One_def : p1One = mkP1 ![1, 1] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) := by rfl

/-- The point `∞ = [1 : 0] ∈ ℙ¹_ℂ`. -/
def p1Inf : P1Point := mkP1 ![1, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)

theorem p1Inf_def : p1Inf = mkP1 ![1, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) := by rfl

theorem p1Zero_ne_p1One : p1Zero ≠ p1One := by
  intro h; rw [p1Zero_def, p1One_def, mkP1_eq_iff_cross] at h; norm_num at h

theorem p1Zero_ne_p1Inf : p1Zero ≠ p1Inf := by
  intro h; rw [p1Zero_def, p1Inf_def, mkP1_eq_iff_cross] at h; norm_num at h

theorem p1One_ne_p1Inf : p1One ≠ p1Inf := by
  intro h; rw [p1One_def, p1Inf_def, mkP1_eq_iff_cross] at h; norm_num at h

/-- The fiber `A₀ = {t = 0} ⊂ ℙ¹ × ℙ¹`. -/
def curveA0 : Set (P1Point × P1Point) := {p | p.1 = p1Zero}

/-- The fiber `A_∞ = {t = ∞} ⊂ ℙ¹ × ℙ¹`. -/
def curveAInf : Set (P1Point × P1Point) := {p | p.1 = p1Inf}

/-- The fiber `Q⁰ = {q = 0} ⊂ ℙ¹ × ℙ¹`. -/
def curveQ0 : Set (P1Point × P1Point) := {p | p.2 = p1Zero}

/-- The fiber `Q¹ = {q = 1} ⊂ ℙ¹ × ℙ¹`. -/
def curveQ1 : Set (P1Point × P1Point) := {p | p.2 = p1One}

/-- The fiber `Q^∞ = {q = ∞} ⊂ ℙ¹ × ℙ¹`. -/
def curveQInf : Set (P1Point × P1Point) := {p | p.2 = p1Inf}

/-- The open moduli locus `M = (ℙ¹ \ {0, ∞}) × (ℙ¹ \ {0, 1, ∞})`. -/
def OpenModuliCurveM : Set (P1Point × P1Point) :=
  {p | p.1 ≠ p1Zero ∧ p.1 ≠ p1Inf ∧ p.2 ≠ p1Zero ∧ p.2 ≠ p1One ∧ p.2 ≠ p1Inf}

theorem openModuliCurveM_def :
    OpenModuliCurveM =
      {p | p.1 ≠ p1Zero ∧ p.1 ≠ p1Inf ∧ p.2 ≠ p1Zero ∧ p.2 ≠ p1One ∧ p.2 ≠ p1Inf} := by rfl

@[simp, grind =]
theorem mkP1_mem_openModuliCurveM_iff (t q : Fin 2 → ℂ) (ht : t ≠ 0) (hq : q ≠ 0) :
    (mkP1 t ht, mkP1 q hq) ∈ OpenModuliCurveM ↔
      t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ q 0 ≠ q 1 := by
  simp only [openModuliCurveM_def, Set.mem_ofPred_eq, p1Zero_def, p1One_def, p1Inf_def,
    mkP1_eq_iff_cross, ne_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    mul_zero]
  rw [eq_comm (a := (0 : ℂ)) (b := t 1), eq_comm (a := (0 : ℂ)) (b := q 1)]
  tauto

/-- Coordinate ring `ℂ[t±¹, q±¹, (q - 1)⁻¹]` of the affine open moduli scheme `M`. -/
abbrev openModuliCurveMRing : Type :=
  Localization.Away
    ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) : MvPolynomial (Fin 2) ℂ)

/-- Affine open scheme `Spec ℂ[t±¹, q±¹, (q - 1)⁻¹]` realizing `M ⊂ ℙ¹ × ℙ¹`. -/
def openModuliCurveMScheme : Scheme.{0} :=
  Spec (.of openModuliCurveMRing)

theorem openModuliCurveMScheme_def :
    openModuliCurveMScheme = Spec (.of openModuliCurveMRing) := by rfl

/-- Bihomogeneous representatives `([X₀(X₂ - X₁) : X₁ X₂], [X₂ : X₁])` of `φ : ℙ² ⤍ ℙ¹ × ℙ¹`. -/
def phiHom (v : Fin 3 → ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (![v 0 * (v 2 - v 1), v 1 * v 2], ![v 2, v 1])

theorem phiHom_def (v : Fin 3 → ℂ) :
    phiHom v = (![v 0 * (v 2 - v 1), v 1 * v 2], ![v 2, v 1]) := by rfl

theorem phiHom_fst_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hA : mkP2 v hv ≠ pointA) (hB : mkP2 v hv ≠ pointB) (hC : mkP2 v hv ≠ pointC) :
    (phiHom v).1 ≠ 0 := by
  intro h0
  have h1 : v 0 * (v 2 - v 1) = 0 := congrFun h0 0
  have h2 : v 1 * v 2 = 0 := congrFun h0 1
  rcases mul_eq_zero.mp h2 with hv1 | hv2
  · rw [hv1, sub_zero] at h1
    rcases mul_eq_zero.mp h1 with hv0 | hv2
    · exact hC (mkP2_eq_pointC_of_zero hv hv0 hv1)
    · exact hA (mkP2_eq_pointA_of_zero hv hv1 hv2)
  · rw [hv2, zero_sub, mul_neg, neg_eq_zero] at h1
    rcases mul_eq_zero.mp h1 with hv0 | hv1
    · exact hB (mkP2_eq_pointB_of_zero hv hv0 hv2)
    · exact hA (mkP2_eq_pointA_of_zero hv hv1 hv2)

theorem phiHom_snd_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) (hA : mkP2 v hv ≠ pointA) :
    (phiHom v).2 ≠ 0 := fun h0 ↦
  hA (mkP2_eq_pointA_of_zero hv (congrFun h0 1) (congrFun h0 0))

/-- The rational map `φ : ℙ² \ {A, B, C} → ℙ¹ × ℙ¹`. -/
def phiRatMap (P : P2Point) (hP : P ∉ ({pointA, pointB, pointC} : Set P2Point)) :
    P1Point × P1Point :=
  let v := P.rep
  have hv : v ≠ 0 := P.rep_ne_zero
  have hABC : mkP2 v hv ≠ pointA ∧ mkP2 v hv ≠ pointB ∧ mkP2 v hv ≠ pointC := by
    rw [mkP2_def, P.mk_rep]; simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hP
  (mkP1 (phiHom v).1 (phiHom_fst_ne_zero hv hABC.1 hABC.2.1 hABC.2.2),
   mkP1 (phiHom v).2 (phiHom_snd_ne_zero hv hABC.1))

theorem phiRatMap_mk (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (hABC : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point)) :
    phiRatMap (mkP2 v hv) hABC =
      (mkP1 (phiHom v).1 (phiHom_fst_ne_zero hv
        (fun h ↦ hABC (by simp [h])) (fun h ↦ hABC (by simp [h]))
        (fun h ↦ hABC (by simp [h]))),
       mkP1 (phiHom v).2 (phiHom_snd_ne_zero hv (fun h ↦ hABC (by simp [h])))) := by
  have hmk : mkP2 (mkP2 v hv).rep (mkP2 v hv).rep_ne_zero = mkP2 v hv := by
    rw [mkP2_def]; exact (mkP2 v hv).mk_rep
  obtain ⟨c, -, hrep⟩ := mkP2_eq_mkP2_iff.mp hmk
  have h0 := congrFun hrep 0; have h1 := congrFun hrep 1; have h2 := congrFun hrep 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  ext1
  · simp only [phiRatMap, mkP1_eq_iff_cross, phiHom_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; rw [h0, h1, h2]; ring
  · simp only [phiRatMap, mkP1_eq_iff_cross, phiHom_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; rw [h1, h2]; ring

/-- Homogeneous coordinates `[t₁ q₁ q₂ : t₂ q₂ (q₁ - q₂) : t₂ q₁ (q₁ - q₂)]` of `φ⁻¹`. -/
def phiInvHom (t q : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![t 0 * q 0 * q 1, t 1 * q 1 * (q 0 - q 1), t 1 * q 0 * (q 0 - q 1)]

theorem phiInvHom_def (t q : Fin 2 → ℂ) :
    phiInvHom t q = ![t 0 * q 0 * q 1, t 1 * q 1 * (q 0 - q 1), t 1 * q 0 * (q 0 - q 1)] := by rfl

theorem phiInvHom_ne_zero {t q : Fin 2 → ℂ} (ht : t ≠ 0) (hq : q ≠ 0)
    (h1 : (mkP1 t ht, mkP1 q hq) ≠ (p1Zero, p1One))
    (h2 : (mkP1 t ht, mkP1 q hq) ≠ (p1Inf, p1Zero))
    (h3 : (mkP1 t ht, mkP1 q hq) ≠ (p1Inf, p1Inf)) :
    phiInvHom t q ≠ 0 := by
  intro h0
  have hX0 : t 0 * q 0 * q 1 = 0 := congrFun h0 0
  have hX1 : t 1 * q 1 * (q 0 - q 1) = 0 := congrFun h0 1
  have hX2 : t 1 * q 0 * (q 0 - q 1) = 0 := congrFun h0 2
  by_cases ht1 : t 1 = 0
  · have ht0 : t 0 ≠ 0 := fun h ↦ ht (funext fun i ↦ by fin_cases i <;> assumption)
    rw [mul_assoc] at hX0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hX0).resolve_left ht0) with hq0 | hq1
    · exact h2 (Prod.ext (by rw [p1Inf_def, mkP1_eq_iff_cross]; simp [ht1])
        (by rw [p1Zero_def, mkP1_eq_iff_cross]; simp [hq0]))
    · exact h3 (Prod.ext (by rw [p1Inf_def, mkP1_eq_iff_cross]; simp [ht1])
        (by rw [p1Inf_def, mkP1_eq_iff_cross]; simp [hq1]))
  · by_cases hq01 : q 0 = q 1
    · rw [mul_assoc] at hX0
      have ht0 : t 0 ≠ 0 := fun ht0 ↦
        h1 (Prod.ext (by rw [p1Zero_def, mkP1_eq_iff_cross]; simp [ht0])
          (by rw [p1One_def, mkP1_eq_iff_cross]; simp [hq01]))
      have hq00 : q 0 * q 0 = 0 := by simpa [hq01] using (mul_eq_zero.mp hX0).resolve_left ht0
      have hq0 : q 0 = 0 := mul_self_eq_zero.mp hq00
      exact hq (funext fun i ↦ by
        fin_cases i
        · exact hq0
        · exact hq01.symm.trans hq0)
    · have hdiff : q 0 - q 1 ≠ 0 := sub_ne_zero.mpr hq01
      have hq1 : q 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hX1).resolve_right hdiff)).resolve_left ht1
      have hq0 : q 0 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hX2).resolve_right hdiff)).resolve_left ht1
      exact hq (funext fun i ↦ by fin_cases i <;> assumption)

/-- Rational inverse `φ⁻¹ : (ℙ¹ × ℙ¹) \ {(0, 1), (∞, 0), (∞, ∞)} → ℙ²_ℂ`. -/
def phiInvRatMap (p : P1Point × P1Point)
    (hp : p ∉ ({(p1Zero, p1One), (p1Inf, p1Zero), (p1Inf, p1Inf)} : Set (P1Point × P1Point))) :
    P2Point :=
  let t := p.1.rep
  let q := p.2.rep
  have h1 : mkP1 t p.1.rep_ne_zero = p.1 := by rw [mkP1_def]; exact p.1.mk_rep
  have h2 : mkP1 q p.2.rep_ne_zero = p.2 := by rw [mkP1_def]; exact p.2.mk_rep
  have hbad : (mkP1 t p.1.rep_ne_zero, mkP1 q p.2.rep_ne_zero) ≠ (p1Zero, p1One) ∧
      (mkP1 t p.1.rep_ne_zero, mkP1 q p.2.rep_ne_zero) ≠ (p1Inf, p1Zero) ∧
      (mkP1 t p.1.rep_ne_zero, mkP1 q p.2.rep_ne_zero) ≠ (p1Inf, p1Inf) := by
    rw [h1, h2]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hp
  mkP2 (phiInvHom t q)
    (phiInvHom_ne_zero p.1.rep_ne_zero p.2.rep_ne_zero hbad.1 hbad.2.1 hbad.2.2)

theorem phiInvRatMap_mk (t q : Fin 2 → ℂ) (ht : t ≠ 0) (hq : q ≠ 0)
    (hp : (mkP1 t ht, mkP1 q hq) ∉
      ({(p1Zero, p1One), (p1Inf, p1Zero), (p1Inf, p1Inf)} : Set (P1Point × P1Point))) :
    phiInvRatMap (mkP1 t ht, mkP1 q hq) hp =
      mkP2 (phiInvHom t q) (phiInvHom_ne_zero ht hq
        (fun h ↦ hp (by simp [h])) (fun h ↦ hp (by simp [h])) (fun h ↦ hp (by simp [h]))) := by
  have hmkt : mkP1 (mkP1 t ht).rep (mkP1 t ht).rep_ne_zero = mkP1 t ht := by
    rw [mkP1_def]; exact (mkP1 t ht).mk_rep
  have hmkq : mkP1 (mkP1 q hq).rep (mkP1 q hq).rep_ne_zero = mkP1 q hq := by
    rw [mkP1_def]; exact (mkP1 q hq).mk_rep
  obtain ⟨c₁, hc₁, hrep₁⟩ := mkP1_eq_mkP1_iff.mp hmkt
  obtain ⟨c₂, hc₂, hrep₂⟩ := mkP1_eq_mkP1_iff.mp hmkq
  simp only [phiInvRatMap, mkP2_eq_mkP2_iff]
  refine ⟨c₁ * c₂ ^ 2, mul_ne_zero hc₁ (pow_ne_zero 2 hc₂), funext fun i ↦ ?_⟩
  have ht0 := congrFun hrep₁ 0; have ht1 := congrFun hrep₁ 1
  have hq0 := congrFun hrep₂ 0; have hq1 := congrFun hrep₂ 1
  simp only [Pi.smul_apply, smul_eq_mul] at ht0 ht1 hq0 hq1
  fin_cases i <;> simp [phiInvHom_def, ht0, ht1, hq0, hq1] <;> ring

/-- **Lemma 4.3 (`\label{lemma1}`):** `φ` restricts to an isomorphism `ℂ ≃ M`. -/
def phiRestrict_iso_M : OpenModuliConicC ≃ OpenModuliCurveM where
  toFun P :=
    have hP2 : P.1 ∉ lineAB ∧ P.1 ∉ lineAC ∧ P.1 ∉ lineBC ∧ P.1 ∉ lineAD := by
      simpa [openModuliConicC_def] using P.2
    have hnot : P.1 ∉ ({pointA, pointB, pointC} : Set P2Point) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hP2.1 (h ▸ pointA_mem_lineAB),
        fun h ↦ hP2.2.2.1 (h ▸ pointB_mem_lineBC),
        fun h ↦ hP2.2.2.1 (h ▸ pointC_mem_lineBC)⟩
    ⟨phiRatMap P.1 hnot, by
      let v := P.1.rep; have hv : v ≠ 0 := P.1.rep_ne_zero
      have hmk : mkP2 v hv = P.1 := by rw [mkP2_def]; exact P.1.mk_rep
      have hvC := (mkP2_mem_openModuliConicC_iff v hv).mp (hmk ▸ P.2)
      have hnot' : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hnot
      have heq : phiRatMap P.1 hnot = phiRatMap (mkP2 v hv) hnot' := by congr 1; exact hmk.symm
      rw [heq, phiRatMap_mk, mkP1_mem_openModuliCurveM_iff]
      simp only [phiHom_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨mul_ne_zero hvC.1 (sub_ne_zero.mpr hvC.2.2.2.symm),
        mul_ne_zero hvC.2.1 hvC.2.2.1, hvC.2.2.1, hvC.2.1, hvC.2.2.2.symm⟩⟩
  invFun p :=
    have hp2 : p.1.1 ≠ p1Zero ∧ p.1.1 ≠ p1Inf ∧ p.1.2 ≠ p1Zero ∧ p.1.2 ≠ p1One ∧
        p.1.2 ≠ p1Inf := by
      simpa [openModuliCurveM_def] using p.2
    have hnot : p.1 ∉ ({(p1Zero, p1One), (p1Inf, p1Zero), (p1Inf, p1Inf)} :
        Set (P1Point × P1Point)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Prod.ext_iff]
      exact ⟨fun h ↦ hp2.1 h.1, fun h ↦ hp2.2.1 h.1, fun h ↦ hp2.2.1 h.1⟩
    ⟨phiInvRatMap p.1 hnot, by
      let t := p.1.1.rep; have ht : t ≠ 0 := p.1.1.rep_ne_zero
      have hmkt : mkP1 t ht = p.1.1 := by rw [mkP1_def]; exact p.1.1.mk_rep
      let q := p.1.2.rep; have hq : q ≠ 0 := p.1.2.rep_ne_zero
      have hmkq : mkP1 q hq = p.1.2 := by rw [mkP1_def]; exact p.1.2.mk_rep
      have hM := (mkP1_mem_openModuliCurveM_iff t q ht hq).mp (by rw [hmkt, hmkq]; exact p.2)
      have hnot' : (mkP1 t ht, mkP1 q hq) ∉
          ({(p1Zero, p1One), (p1Inf, p1Zero), (p1Inf, p1Inf)} : Set (P1Point × P1Point)) := by
        rw [hmkt, hmkq]; exact hnot
      have heq : phiInvRatMap p.1 hnot = phiInvRatMap (mkP1 t ht, mkP1 q hq) hnot' := by
        congr 1; exact Prod.ext hmkt.symm hmkq.symm
      rw [heq, phiInvRatMap_mk, mkP2_mem_openModuliConicC_iff]
      simp only [phiInvHom_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      refine ⟨mul_ne_zero (mul_ne_zero hM.1 hM.2.2.1) hM.2.2.2.1,
        mul_ne_zero (mul_ne_zero hM.2.1 hM.2.2.2.1) (sub_ne_zero.mpr hM.2.2.2.2),
        mul_ne_zero (mul_ne_zero hM.2.1 hM.2.2.1) (sub_ne_zero.mpr hM.2.2.2.2), fun h12 ↦ ?_⟩
      rcases mul_eq_zero.mp (by linear_combination -h12 : t 1 * (q 0 - q 1) ^ 2 = 0) with ht1 | hq01
      · exact hM.2.1 ht1
      · exact hM.2.2.2.2 (sub_eq_zero.mp (sq_eq_zero_iff.mp hq01))⟩
  left_inv P := by
    ext1
    have hP2 : P.1 ∉ lineAB ∧ P.1 ∉ lineAC ∧ P.1 ∉ lineBC ∧ P.1 ∉ lineAD := by
      simpa [openModuliConicC_def] using P.2
    let v := P.1.rep; have hv : v ≠ 0 := P.1.rep_ne_zero
    have hmk : mkP2 v hv = P.1 := by rw [mkP2_def]; exact P.1.mk_rep
    have hvC := (mkP2_mem_openModuliConicC_iff v hv).mp (hmk ▸ P.2)
    dsimp only
    have hnot1 : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hP2.1 (hmk ▸ h ▸ pointA_mem_lineAB),
        fun h ↦ hP2.2.2.1 (hmk ▸ h ▸ pointB_mem_lineBC),
        fun h ↦ hP2.2.2.1 (hmk ▸ h ▸ pointC_mem_lineBC)⟩
    have hnot0 : P.1 ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hnot1
    have hval : phiRatMap P.1 hnot0 =
        (mkP1 (phiHom v).1 (phiHom_fst_ne_zero hv
          (fun h ↦ hnot1 (by simp [h])) (fun h ↦ hnot1 (by simp [h]))
          (fun h ↦ hnot1 (by simp [h]))),
         mkP1 (phiHom v).2 (phiHom_snd_ne_zero hv (fun h ↦ hnot1 (by simp [h])))) :=
      (show phiRatMap P.1 hnot0 = phiRatMap (mkP2 v hv) hnot1 by
        congr 1; exact hmk.symm).trans (phiRatMap_mk v hv hnot1)
    have heq2 : ∀ h h', phiInvRatMap (phiRatMap P.1 h) h' =
        phiInvRatMap (mkP1 (phiHom v).1 (phiHom_fst_ne_zero hv
          (fun h ↦ hnot1 (by simp [h])) (fun h ↦ hnot1 (by simp [h]))
          (fun h ↦ hnot1 (by simp [h]))),
          mkP1 (phiHom v).2 (phiHom_snd_ne_zero hv (fun h ↦ hnot1 (by simp [h]))))
          (hval ▸ h') := fun _ _ ↦ by congr 1
    rw [heq2, phiInvRatMap_mk]
    refine Eq.trans ?_ hmk
    simp only [phiHom_def, phiInvHom_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      mkP2_eq_mkP2_iff]
    refine ⟨v 1 * v 2 * (v 2 - v 1),
      mul_ne_zero (mul_ne_zero hvC.2.1 hvC.2.2.1) (sub_ne_zero.mpr hvC.2.2.2.symm),
      funext fun i ↦ ?_⟩
    fin_cases i <;> simp <;> ring
  right_inv p := by
    ext1
    have hp2 : p.1.1 ≠ p1Zero ∧ p.1.1 ≠ p1Inf ∧ p.1.2 ≠ p1Zero ∧ p.1.2 ≠ p1One ∧
        p.1.2 ≠ p1Inf := by
      simpa [openModuliCurveM_def] using p.2
    let t := p.1.1.rep; have ht : t ≠ 0 := p.1.1.rep_ne_zero
    have hmkt : mkP1 t ht = p.1.1 := by rw [mkP1_def]; exact p.1.1.mk_rep
    let q := p.1.2.rep; have hq : q ≠ 0 := p.1.2.rep_ne_zero
    have hmkq : mkP1 q hq = p.1.2 := by rw [mkP1_def]; exact p.1.2.mk_rep
    have hmkp : (mkP1 t ht, mkP1 q hq) = p.1 := Prod.ext hmkt hmkq
    dsimp only
    have hnot1 : (mkP1 t ht, mkP1 q hq) ∉
        ({(p1Zero, p1One), (p1Inf, p1Zero), (p1Inf, p1Inf)} : Set (P1Point × P1Point)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Prod.ext_iff]
      exact ⟨fun h ↦ hp2.1 (hmkt ▸ h.1), fun h ↦ hp2.2.1 (hmkt ▸ h.1), fun h ↦ hp2.2.1 (hmkt ▸ h.1)⟩
    have hnot0 : p.1 ∉
        ({(p1Zero, p1One), (p1Inf, p1Zero), (p1Inf, p1Inf)} : Set (P1Point × P1Point)) :=
      hmkp ▸ hnot1
    have hval : phiInvRatMap p.1 hnot0 =
        mkP2 (phiInvHom t q) (phiInvHom_ne_zero ht hq
          (fun h ↦ hnot1 (by simp [h])) (fun h ↦ hnot1 (by simp [h]))
          (fun h ↦ hnot1 (by simp [h]))) :=
      (show phiInvRatMap p.1 hnot0 = phiInvRatMap (mkP1 t ht, mkP1 q hq) hnot1 by
        congr 1; exact hmkp.symm).trans (phiInvRatMap_mk t q ht hq hnot1)
    have heq2 : ∀ h h', phiRatMap (phiInvRatMap p.1 h) h' =
        phiRatMap (mkP2 (phiInvHom t q) (phiInvHom_ne_zero ht hq
          (fun h ↦ hnot1 (by simp [h])) (fun h ↦ hnot1 (by simp [h]))
          (fun h ↦ hnot1 (by simp [h])))) (hval ▸ h') := fun _ _ ↦ by congr 1
    rw [heq2, phiRatMap_mk]
    refine Eq.trans ?_ hmkp
    ext1
    · rw [mkP1_eq_iff_cross]; simp [phiHom_def, phiInvHom_def]; ring
    · rw [mkP1_eq_iff_cross]; simp [phiHom_def, phiInvHom_def]; ring

private theorem ringHom_inv_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a b : R} {c : S} (hab : a * b = 1) (hbc : f b * c = 1) : f a = c := by
  calc f a = (f a * f b) * c := by rw [mul_assoc, hbc, mul_one]
    _ = f (a * b) * c := by rw [map_mul]
    _ = c := by rw [hab, map_one, one_mul]

/-- `ℂ`-algebra isomorphism `ℂ[t±¹, q±¹, (q - 1)⁻¹] ≃ₐ[ℂ] ℂ[x₁±¹, x₂±¹, (x₂ - x₁)⁻¹]`
realizing `φ|_ℂ : ℂ ≅ M` on affine coordinate rings. -/
def phiAlgEquiv : openModuliCurveMRing ≃ₐ[ℂ] openModuliConicCRing :=
  let x₁ : openModuliConicCRing := algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X 0)
  let x₂ : openModuliConicCRing := algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X 1)
  let sC : Submonoid.powers
      ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)) :
        MvPolynomial (Fin 2) ℂ) :=
    ⟨_, Submonoid.mem_powers _⟩
  let sM : Submonoid.powers
      ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) : MvPolynomial (Fin 2) ℂ) :=
    ⟨_, Submonoid.mem_powers _⟩
  let invX₁ : openModuliConicCRing :=
    Localization.mk (MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)) sC
  let invX₂ : openModuliConicCRing :=
    Localization.mk (MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.X 0)) sC
  let invX₂1 : openModuliConicCRing :=
    Localization.mk (MvPolynomial.X 0 * MvPolynomial.X 1) sC
  let t : openModuliCurveMRing := algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X 0)
  let q : openModuliCurveMRing := algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X 1)
  let invT : openModuliCurveMRing :=
    Localization.mk (MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) sM
  let invQ : openModuliCurveMRing :=
    Localization.mk (MvPolynomial.X 0 * (MvPolynomial.X 1 - 1)) sM
  let invQ1 : openModuliCurveMRing :=
    Localization.mk (MvPolynomial.X 0 * MvPolynomial.X 1) sM
  have hx₁ : x₁ * invX₁ = 1 := by
    dsimp only [x₁, invX₁]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [sC]; ring⟩
  have hx₂ : x₂ * invX₂ = 1 := by
    dsimp only [x₂, invX₂]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [sC]; ring⟩
  have hx₂1 : (x₂ - x₁) * invX₂1 = 1 := by
    dsimp only [x₁, x₂, invX₂1]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.sub_mk, Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]; exact ⟨1, by simp [sC]; ring⟩
  have ht : t * invT = 1 := by
    dsimp only [t, invT]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [sM]; ring⟩
  have hq : q * invQ = 1 := by
    dsimp only [q, invQ]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [sM]; ring⟩
  have hq1 : (q - 1) * invQ1 = 1 := by
    dsimp only [q, invQ1]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one, Localization.sub_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]; exact ⟨1, by simp [sM]; ring⟩
  let tImg : openModuliConicCRing := (x₂ - x₁) * invX₁ * invX₂
  let qImg : openModuliConicCRing := x₂ * invX₁
  let toAlg : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] openModuliConicCRing := aeval ![tImg, qImg]
  have hto_u : IsUnit (toAlg (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1))) := by
    have hsub : qImg - 1 = (x₂ - x₁) * invX₁ := by
      calc x₂ * invX₁ - 1 = x₂ * invX₁ - x₁ * invX₁ := by rw [hx₁]
        _ = (x₂ - x₁) * invX₁ := by ring
    have hprod : toAlg (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) *
        (x₁ ^ 3 * invX₂1 ^ 2) = 1 := by
      simp only [toAlg, map_mul, map_sub, map_one, aeval_X, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hsub]
      calc ((x₂ - x₁) * invX₁ * invX₂) * (x₂ * invX₁) * ((x₂ - x₁) * invX₁) *
            (x₁ ^ 3 * invX₂1 ^ 2)
          = (x₁ * invX₁) ^ 3 * (x₂ * invX₂) * ((x₂ - x₁) * invX₂1) ^ 2 := by ring
        _ = 1 := by rw [hx₁, hx₂, hx₂1]; ring
    exact isUnit_iff_exists_inv.mpr ⟨_, hprod⟩
  let toFunHom : openModuliCurveMRing →+* openModuliConicCRing :=
    IsLocalization.Away.lift
      (x := ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) :
        MvPolynomial (Fin 2) ℂ)) (g := toAlg.toRingHom) hto_u
  let x₁Img : openModuliCurveMRing := (q - 1) * invT * invQ
  let x₂Img : openModuliCurveMRing := (q - 1) * invT
  let invAlg : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] openModuliCurveMRing := aeval ![x₁Img, x₂Img]
  have hinv_u : IsUnit (invAlg (MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.X 1 - MvPolynomial.X 0))) := by
    have hsub : x₂Img - x₁Img = (q - 1) ^ 2 * invT * invQ := by
      calc (q - 1) * invT - (q - 1) * invT * invQ
          = (q - 1) * invT * (q * invQ) - (q - 1) * invT * invQ := by rw [hq, mul_one]
        _ = (q - 1) ^ 2 * invT * invQ := by ring
    have hprod : invAlg (MvPolynomial.X 0 * MvPolynomial.X 1 *
        (MvPolynomial.X 1 - MvPolynomial.X 0)) * (t ^ 3 * q ^ 2 * invQ1 ^ 4) = 1 := by
      simp only [invAlg, map_mul, map_sub, aeval_X, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hsub]
      calc ((q - 1) * invT * invQ) * ((q - 1) * invT) * ((q - 1) ^ 2 * invT * invQ) *
            (t ^ 3 * q ^ 2 * invQ1 ^ 4)
          = (t * invT) ^ 3 * (q * invQ) ^ 2 * ((q - 1) * invQ1) ^ 4 := by ring
        _ = 1 := by rw [ht, hq, hq1]; ring
    exact isUnit_iff_exists_inv.mpr ⟨_, hprod⟩
  let invFunHom : openModuliConicCRing →+* openModuliCurveMRing :=
    IsLocalization.Away.lift
      (x := ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)) :
        MvPolynomial (Fin 2) ℂ)) (g := invAlg.toRingHom) hinv_u
  { toFun := toFunHom
    invFun := invFunHom
    left_inv := fun z ↦ DFunLike.congr_fun (by
      have hloc : IsLocalization (Submonoid.powers
          ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) :
            MvPolynomial (Fin 2) ℂ)) openModuliCurveMRing := Localization.isLocalization
      refine IsLocalization.ringHom_ext (Submonoid.powers
        ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - 1)) :
          MvPolynomial (Fin 2) ℂ)) (S := openModuliCurveMRing)
        (j := invFunHom.comp toFunHom) (k := RingHom.id openModuliCurveMRing) ?_
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, toFunHom, invFunHom,
          IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toAlg, aeval_C]
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) openModuliConicCRing,
          IsLocalization.Away.lift_eq]
        change invAlg (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) c) =
          algebraMap (MvPolynomial (Fin 2) ℂ) openModuliCurveMRing (C c)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
          openModuliCurveMRing, MvPolynomial.algebraMap_eq]
      · intro i
        have hx₁_eq : invFunHom x₁ = x₁Img := by
          simp [invFunHom, x₁, IsLocalization.Away.lift_eq, invAlg]
        have hx₂_eq : invFunHom x₂ = x₂Img := by
          simp [invFunHom, x₂, IsLocalization.Away.lift_eq, invAlg]
        have hinvX₁ : invFunHom invX₁ = q * t * invQ1 :=
          ringHom_inv_eq invFunHom (mul_comm x₁ invX₁ ▸ hx₁) (by
            rw [hx₁_eq]; dsimp [x₁Img]
            calc (q - 1) * invT * invQ * (q * t * invQ1)
                = (t * invT) * (q * invQ) * ((q - 1) * invQ1) := by ring
              _ = 1 := by rw [ht, hq, hq1]; ring)
        have hinvX₂ : invFunHom invX₂ = t * invQ1 :=
          ringHom_inv_eq invFunHom (mul_comm x₂ invX₂ ▸ hx₂) (by
            rw [hx₂_eq]; dsimp [x₂Img]
            calc (q - 1) * invT * (t * invQ1) = (t * invT) * ((q - 1) * invQ1) := by ring
              _ = 1 := by rw [ht, hq1]; ring)
        fin_cases i
        · simp only [RingHom.comp_apply, RingHom.id_apply, toFunHom, IsLocalization.Away.lift_eq,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toAlg, aeval_X, Fin.isValue]
          change invFunHom ((x₂ - x₁) * invX₁ * invX₂) = t
          rw [map_mul, map_mul, map_sub, hx₁_eq, hx₂_eq, hinvX₁, hinvX₂]
          calc ((q - 1) * invT - (q - 1) * invT * invQ) * (q * t * invQ1) * (t * invQ1)
              = (t * invT) * ((q - 1) * invQ1) * ((q - q * invQ) * invQ1) * t := by ring
            _ = t := by rw [ht, hq, hq1]; ring
        · simp only [RingHom.comp_apply, RingHom.id_apply, toFunHom, IsLocalization.Away.lift_eq,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toAlg, aeval_X, Fin.isValue]
          change invFunHom (x₂ * invX₁) = q
          rw [map_mul, hx₂_eq, hinvX₁]
          calc (q - 1) * invT * (q * t * invQ1) = ((q - 1) * invQ1) * (t * invT) * q := by ring
            _ = q := by rw [hq1, ht, one_mul, one_mul]) z
    right_inv := fun z ↦ DFunLike.congr_fun (by
      have hloc : IsLocalization (Submonoid.powers
          ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)) :
            MvPolynomial (Fin 2) ℂ)) openModuliConicCRing := Localization.isLocalization
      refine IsLocalization.ringHom_ext (Submonoid.powers
        ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)) :
          MvPolynomial (Fin 2) ℂ)) (S := openModuliConicCRing)
        (j := toFunHom.comp invFunHom) (k := RingHom.id openModuliConicCRing) ?_
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, toFunHom, invFunHom,
          IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, invAlg, aeval_C]
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) openModuliCurveMRing,
          IsLocalization.Away.lift_eq]
        change toAlg (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) c) =
          algebraMap (MvPolynomial (Fin 2) ℂ) openModuliConicCRing (C c)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
          openModuliConicCRing, MvPolynomial.algebraMap_eq]
      · intro i
        have ht_eq : toFunHom t = tImg := by
          simp [toFunHom, t, IsLocalization.Away.lift_eq, toAlg]
        have hq_eq : toFunHom q = qImg := by
          simp [toFunHom, q, IsLocalization.Away.lift_eq, toAlg]
        have hinvT : toFunHom invT = x₁ * x₂ * invX₂1 :=
          ringHom_inv_eq toFunHom (mul_comm t invT ▸ ht) (by
            rw [ht_eq]; dsimp [tImg]
            calc (x₂ - x₁) * invX₁ * invX₂ * (x₁ * x₂ * invX₂1)
                = (x₁ * invX₁) * (x₂ * invX₂) * ((x₂ - x₁) * invX₂1) := by ring
              _ = 1 := by rw [hx₁, hx₂, hx₂1]; ring)
        have hinvQ : toFunHom invQ = x₁ * invX₂ :=
          ringHom_inv_eq toFunHom (mul_comm q invQ ▸ hq) (by
            rw [hq_eq]; dsimp [qImg]
            calc x₂ * invX₁ * (x₁ * invX₂) = (x₁ * invX₁) * (x₂ * invX₂) := by ring
              _ = 1 := by rw [hx₁, hx₂]; ring)
        fin_cases i
        · simp only [RingHom.comp_apply, RingHom.id_apply, invFunHom, IsLocalization.Away.lift_eq,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, invAlg, aeval_X, Fin.isValue]
          change toFunHom ((q - 1) * invT * invQ) = x₁
          rw [map_mul, map_mul, map_sub, map_one, hq_eq, hinvT, hinvQ]
          calc (x₂ * invX₁ - 1) * (x₁ * x₂ * invX₂1) * (x₁ * invX₂)
              = (x₂ * invX₁ - x₁ * invX₁) * (x₁ * x₂ * invX₂1) * (x₁ * invX₂) := by rw [hx₁]
            _ = (x₁ * invX₁) * (x₂ * invX₂) * ((x₂ - x₁) * invX₂1) * x₁ := by ring
            _ = x₁ := by rw [hx₁, hx₂, hx₂1, one_mul, one_mul, one_mul]
        · simp only [RingHom.comp_apply, RingHom.id_apply, invFunHom, IsLocalization.Away.lift_eq,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, invAlg, aeval_X, Fin.isValue]
          change toFunHom ((q - 1) * invT) = x₂
          rw [map_mul, map_sub, map_one, hq_eq, hinvT]
          calc (x₂ * invX₁ - 1) * (x₁ * x₂ * invX₂1)
              = (x₂ * invX₁ - x₁ * invX₁) * (x₁ * x₂ * invX₂1) := by rw [hx₁]
            _ = (x₁ * invX₁) * ((x₂ - x₁) * invX₂1) * x₂ := by ring
            _ = x₂ := by rw [hx₁, hx₂1, one_mul, one_mul]) z
    map_mul' := map_mul toFunHom
    map_add' := map_add toFunHom
    commutes' c := by
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) openModuliCurveMRing]
      simp [toFunHom, IsLocalization.Away.lift_eq, toAlg] }

/-- Scheme-theoretic isomorphism `openModuliConicCScheme ≅ openModuliCurveMScheme` over `Spec ℂ`. -/
def phiSchemeIso : openModuliConicCScheme ≅ openModuliCurveMScheme :=
  eqToIso openModuliConicCScheme_def ≪≫
    Scheme.Spec.mapIso
      ({ hom := CommRingCat.ofHom phiAlgEquiv.toRingEquiv.toRingHom
         inv := CommRingCat.ofHom phiAlgEquiv.symm.toRingEquiv.toRingHom
         hom_inv_id := by ext x; simp
         inv_hom_id := by ext x; simp } :
        CommRingCat.of openModuliCurveMRing ≅ CommRingCat.of openModuliConicCRing).op ≪≫
    eqToIso openModuliCurveMScheme_def.symm

/-- Image of `lineBC \ {B, C}` under `φ` is `A₀ \ {(0, 0), (0, ∞)}`. -/
theorem phiRatMap_lineBC (P : P2Point) (hP : P ∈ lineBC)
    (hABC : P ∉ ({pointA, pointB, pointC} : Set P2Point)) :
    phiRatMap P hABC ∈ curveA0 \ {(p1Zero, p1Zero), (p1Zero, p1Inf)} := by
  let v := P.rep; have hv : v ≠ 0 := P.rep_ne_zero
  have hmk : mkP2 v hv = P := by rw [mkP2_def]; exact P.mk_rep
  have hv0 : v 0 = 0 := (mkP2_mem_lineBC_iff v hv).mp (hmk ▸ hP)
  have hnot' : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hABC
  have hv1 : v 1 ≠ 0 := fun h ↦ hnot' (by simp [mkP2_eq_pointC_of_zero hv hv0 h])
  have hv2 : v 2 ≠ 0 := fun h ↦ hnot' (by simp [mkP2_eq_pointB_of_zero hv hv0 h])
  have heq : phiRatMap P hABC = phiRatMap (mkP2 v hv) hnot' := by congr 1; exact hmk.symm
  rw [heq, phiRatMap_mk]
  simp only [Set.mem_sdiff, curveA0, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or, Prod.ext_iff, phiHom_def, p1Zero_def, p1Inf_def, mkP1_eq_iff_cross]
  refine ⟨by simp [hv0], fun h ↦ hv2 (by simpa using h.2), fun h ↦ hv1 (by simpa using h.2.symm)⟩

/-- `φ` contracts `lineAB \ {A, B}` to the point `(∞, 0) ∈ ℙ¹ × ℙ¹`. -/
theorem phiRatMap_lineAB (P : P2Point) (hP : P ∈ lineAB)
    (hABC : P ∉ ({pointA, pointB, pointC} : Set P2Point)) :
    phiRatMap P hABC = (p1Inf, p1Zero) := by
  let v := P.rep; have hv : v ≠ 0 := P.rep_ne_zero
  have hmk : mkP2 v hv = P := by rw [mkP2_def]; exact P.mk_rep
  have hv2 : v 2 = 0 := (mkP2_mem_lineAB_iff v hv).mp (hmk ▸ hP)
  have hnot' : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hABC
  have heq : phiRatMap P hABC = phiRatMap (mkP2 v hv) hnot' := by congr 1; exact hmk.symm
  rw [heq, phiRatMap_mk]
  ext1
  · rw [p1Inf_def, mkP1_eq_iff_cross]; simp [phiHom_def, hv2]
  · rw [p1Zero_def, mkP1_eq_iff_cross]; simp [phiHom_def, hv2]

/-- `φ` contracts `lineAC \ {A, C}` to the point `(∞, ∞) ∈ ℙ¹ × ℙ¹`. -/
theorem phiRatMap_lineAC (P : P2Point) (hP : P ∈ lineAC)
    (hABC : P ∉ ({pointA, pointB, pointC} : Set P2Point)) :
    phiRatMap P hABC = (p1Inf, p1Inf) := by
  let v := P.rep; have hv : v ≠ 0 := P.rep_ne_zero
  have hmk : mkP2 v hv = P := by rw [mkP2_def]; exact P.mk_rep
  have hv1 : v 1 = 0 := (mkP2_mem_lineAC_iff v hv).mp (hmk ▸ hP)
  have hnot' : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hABC
  have heq : phiRatMap P hABC = phiRatMap (mkP2 v hv) hnot' := by congr 1; exact hmk.symm
  rw [heq, phiRatMap_mk]
  ext1
  · rw [p1Inf_def, mkP1_eq_iff_cross]; simp [phiHom_def, hv1]
  · rw [p1Inf_def, mkP1_eq_iff_cross]; simp [phiHom_def, hv1]

/-- `φ` contracts `lineAD \ {A, B, C}` to the point `(0, 1) ∈ ℙ¹ × ℙ¹`. -/
theorem phiRatMap_lineAD (P : P2Point) (hP : P ∈ lineAD)
    (hABC : P ∉ ({pointA, pointB, pointC} : Set P2Point)) :
    phiRatMap P hABC = (p1Zero, p1One) := by
  let v := P.rep; have hv : v ≠ 0 := P.rep_ne_zero
  have hmk : mkP2 v hv = P := by rw [mkP2_def]; exact P.mk_rep
  have hv12 : v 1 = v 2 := (mkP2_mem_lineAD_iff v hv).mp (hmk ▸ hP)
  have hnot' : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hABC
  have heq : phiRatMap P hABC = phiRatMap (mkP2 v hv) hnot' := by congr 1; exact hmk.symm
  rw [heq, phiRatMap_mk]
  ext1
  · rw [p1Zero_def, mkP1_eq_iff_cross]; simp [phiHom_def, hv12]
  · rw [p1One_def, mkP1_eq_iff_cross]; simp [phiHom_def, hv12]

end

end Papers.arxiv_2511_04561
