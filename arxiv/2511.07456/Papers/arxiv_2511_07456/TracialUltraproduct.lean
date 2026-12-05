module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct
public import PaperLib.Analysis.CStarModelTheory.ContinuousSyntax
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import Papers.arxiv_2511_07456.MatrixNorms
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Tracial Matrix Ultraproduct, Trace Uniqueness, and Continuous Łoś's Theorem

This module formalizes the tracial matrix ultraproduct construction, trace uniqueness,
operator-norm unit-ball lifting, and Continuous Łoś's Theorem from Section 4.1
(`\subsection{Ultraproducts}`, lines 470--490) of Ilijas Farah, *Games in the matrix:
Director's cut* (`arXiv:2511.07456v1`).

## Main declarations

- **Tracial matrix ultraproduct & trace uniqueness**: `MatrixSeqAlg`, `seqMat`, `ofSeqMat`,
  `hsUltralimit`, `tracialVanishingIdeal`, `TracialMatrixUltraproduct`, `tracialQuotMk`,
  `tracialUltraproductTrace`, `tracialL2NormCStar`,
  `tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit`,
  `eq_tracialUltraproductTrace_of_isTracialState`.
- **Unit-ball lifting & Continuous Łoś's Theorem**: `exists_seqMat_opNorm_le_one`,
  `TracialMatrixFormula`, `TracialMatrixSentence`, `TracialMatrixFormula.evalMatrix`,
  `TracialMatrixFormula.evalTracial`, `TracialMatrixFormula.tendsto_eval_tracialUltraproduct`,
  `TracialMatrixSentence.eval_tracialUltraproduct`.
-/

public section

noncomputable section

open Filter CStarAlgebra
open scoped Topology Matrix ComplexOrder MatrixOrder CStarAlgebra

namespace Papers.arxiv_2511_07456

/-! ### 1. Bounded Matrix Sequence Algebra, Tracial Ideal, and Trace Uniqueness -/

section TracialUltraproduct

/-- The unital C*-algebra `M = ∏^{ℓ^∞}_{m ∈ ℕ} M_{m+1}(ℂ)` of operator-norm-bounded sequences of
square complex matrices. -/
abbrev MatrixSeqAlg : Type :=
  CStarLpProduct (fun m : ℕ ↦ CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ)

/-- Extract the `(m + 1) × (m + 1)` matrix at coordinate `m` of `a : MatrixSeqAlg`. -/
@[expose] def seqMat (a : MatrixSeqAlg) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  CStarMatrix.ofMatrix.symm (a m)

/-- Construct an element of `MatrixSeqAlg` from a uniformly `opNorm`-bounded matrix sequence. -/
@[expose] def ofSeqMat (f : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hf : ∃ C : ℝ, ∀ m : ℕ, opNorm (f m) ≤ C) : MatrixSeqAlg :=
  CStarLpProduct.ofFun (fun m ↦ CStarMatrix.ofMatrix (f m))
    ⟨hf.choose, fun m ↦ by rw [← opNorm_eq_cstarMatrix]; exact hf.choose_spec m⟩

@[simp] lemma seqMat_ofSeqMat (f : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hf : ∃ C : ℝ, ∀ m : ℕ, opNorm (f m) ≤ C) (m : ℕ) :
    seqMat (ofSeqMat f hf) m = f m :=
  Equiv.symm_apply_apply CStarMatrix.ofMatrix (f m)

@[simp] lemma norm_apply_eq_opNorm_seqMat (a : MatrixSeqAlg) (m : ℕ) :
    ‖a m‖ = opNorm (seqMat a m) := by
  rw [opNorm_eq_cstarMatrix, seqMat, Equiv.apply_symm_apply]

@[simp] lemma seqMat_zero (m : ℕ) : seqMat (0 : MatrixSeqAlg) m = 0 := rfl
@[simp] lemma seqMat_one (m : ℕ) : seqMat (1 : MatrixSeqAlg) m = 1 := rfl
@[simp] lemma seqMat_add (a b : MatrixSeqAlg) (m : ℕ) :
    seqMat (a + b) m = seqMat a m + seqMat b m := rfl
@[simp] lemma seqMat_sub (a b : MatrixSeqAlg) (m : ℕ) :
    seqMat (a - b) m = seqMat a m - seqMat b m := rfl
@[simp] lemma seqMat_neg (a : MatrixSeqAlg) (m : ℕ) : seqMat (-a) m = -seqMat a m := rfl
@[simp] lemma seqMat_mul (a b : MatrixSeqAlg) (m : ℕ) :
    seqMat (a * b) m = seqMat a m * seqMat b m := rfl
@[simp] lemma seqMat_smul (c : ℂ) (a : MatrixSeqAlg) (m : ℕ) :
    seqMat (c • a) m = c • seqMat a m := rfl
@[simp] lemma seqMat_star (a : MatrixSeqAlg) (m : ℕ) :
    seqMat (star a) m = (seqMat a m)ᴴ := rfl

lemma opNorm_seqMat_le_norm (a : MatrixSeqAlg) (m : ℕ) : opNorm (seqMat a m) ≤ ‖a‖ := by
  rw [← norm_apply_eq_opNorm_seqMat]; exact CStarLpProduct.norm_apply_le a m

private lemma hsNorm_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hsNorm A := by
  rw [hsNorm_def]
  open scoped Matrix.Norms.Frobenius in exact div_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)

private lemma hsNorm_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : hsNorm (-A) = hsNorm A := by
  rw [hsNorm_def, hsNorm_def]; open scoped Matrix.Norms.Frobenius in rw [norm_neg]

/-- The normalized Hilbert–Schmidt ultralimit `lim_{m → U} ‖a_m‖_HS` on `MatrixSeqAlg`. -/
def hsUltralimit (U : Ultrafilter ℕ) (a : MatrixSeqAlg) : ℝ :=
  limUnder (U : Filter ℕ) (fun m ↦ hsNorm (seqMat a m))

private lemma hsNorm_seqMat_mem_Icc (a : MatrixSeqAlg) (m : ℕ) :
    hsNorm (seqMat a m) ∈ Set.Icc 0 ‖a‖ :=
  ⟨hsNorm_nonneg _, (hsNorm_le_opNorm (seqMat a m)).trans (opNorm_seqMat_le_norm a m)⟩

/-- Coordinate normalized Hilbert–Schmidt norms converge along `U` to `hsUltralimit U a`. -/
theorem tendsto_hsUltralimit (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    Tendsto (fun m ↦ hsNorm (seqMat a m)) U (nhds (hsUltralimit U a)) := by
  obtain ⟨y, -, hy⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := ‖a‖)).ultrafilter_le_nhds'
      (U.map (fun m : ℕ ↦ hsNorm (seqMat a m)))
      (Filter.eventually_map.mpr (Eventually.of_forall fun m : ℕ ↦
        Set.mem_Icc.mp (hsNorm_seqMat_mem_Icc a m)))
  exact tendsto_nhds_limUnder ⟨y, hy⟩

lemma hsUltralimit_eq_iff_tendsto (U : Ultrafilter ℕ) (a : MatrixSeqAlg) (r : ℝ) :
    hsUltralimit U a = r ↔ Tendsto (fun m ↦ hsNorm (seqMat a m)) U (nhds r) :=
  ⟨fun h ↦ h ▸ tendsto_hsUltralimit U a, fun h ↦ h.limUnder_eq⟩

lemma hsUltralimit_nonneg (U : Ultrafilter ℕ) (a : MatrixSeqAlg) : 0 ≤ hsUltralimit U a :=
  (isClosed_Icc.mem_of_tendsto (tendsto_hsUltralimit U a)
    (Eventually.of_forall fun m ↦ hsNorm_seqMat_mem_Icc a m)).1

lemma hsUltralimit_le_norm (U : Ultrafilter ℕ) (a : MatrixSeqAlg) : hsUltralimit U a ≤ ‖a‖ :=
  (isClosed_Icc.mem_of_tendsto (tendsto_hsUltralimit U a)
    (Eventually.of_forall fun m ↦ hsNorm_seqMat_mem_Icc a m)).2

@[simp] lemma hsUltralimit_zero (U : Ultrafilter ℕ) : hsUltralimit U 0 = 0 := by
  rw [hsUltralimit_eq_iff_tendsto]
  have h : (fun m ↦ hsNorm (seqMat (0 : MatrixSeqAlg) m)) = fun _ ↦ 0 := by
    ext m; rw [seqMat_zero, hsNorm_def]; open scoped Matrix.Norms.Frobenius in simp
  rw [h]; exact tendsto_const_nhds

@[simp] lemma hsUltralimit_one (U : Ultrafilter ℕ) : hsUltralimit U 1 = 1 := by
  rw [hsUltralimit_eq_iff_tendsto]
  simp only [seqMat_one, hsNorm_one (Nat.succ_pos _)]; exact tendsto_const_nhds

@[simp] lemma hsUltralimit_neg (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    hsUltralimit U (-a) = hsUltralimit U a := by
  simp only [hsUltralimit, seqMat_neg]; congr 1; ext m; exact hsNorm_neg (seqMat a m)

@[simp] lemma hsUltralimit_star (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    hsUltralimit U (star a) = hsUltralimit U a := by
  simp only [hsUltralimit, seqMat_star, hsNorm_star]

lemma hsUltralimit_add_le (U : Ultrafilter ℕ) (a b : MatrixSeqAlg) :
    hsUltralimit U (a + b) ≤ hsUltralimit U a + hsUltralimit U b :=
  le_of_tendsto_of_tendsto (tendsto_hsUltralimit U (a + b))
    ((tendsto_hsUltralimit U a).add (tendsto_hsUltralimit U b))
    (Eventually.of_forall fun m ↦ hsNorm_add_le (seqMat a m) (seqMat b m))

lemma hsUltralimit_mul_left_le (U : Ultrafilter ℕ) (a b : MatrixSeqAlg) :
    hsUltralimit U (a * b) ≤ ‖a‖ * hsUltralimit U b :=
  le_of_tendsto_of_tendsto (tendsto_hsUltralimit U (a * b))
    ((tendsto_hsUltralimit U b).const_mul ‖a‖)
    (Eventually.of_forall fun m ↦ (hsNorm_mul_left_le (seqMat a m) (seqMat b m)).trans
      (mul_le_mul_of_nonneg_right (opNorm_seqMat_le_norm a m) (hsNorm_nonneg _)))

lemma hsUltralimit_mul_right_le (U : Ultrafilter ℕ) (a b : MatrixSeqAlg) :
    hsUltralimit U (a * b) ≤ hsUltralimit U a * ‖b‖ :=
  le_of_tendsto_of_tendsto (tendsto_hsUltralimit U (a * b))
    ((tendsto_hsUltralimit U a).mul_const ‖b‖)
    (Eventually.of_forall fun m ↦ (hsNorm_mul_right_le (seqMat a m) (seqMat b m)).trans
      (mul_le_mul_of_nonneg_left (opNorm_seqMat_le_norm b m) (hsNorm_nonneg _)))

lemma abs_hsUltralimit_sub_le (U : Ultrafilter ℕ) (a b : MatrixSeqAlg) :
    |hsUltralimit U a - hsUltralimit U b| ≤ hsUltralimit U (a - b) := by
  rw [abs_sub_le_iff]; constructor
  · have h := hsUltralimit_add_le U (a - b) b; rwa [sub_add_cancel, ← sub_le_iff_le_add] at h
  · have h := hsUltralimit_add_le U (b - a) a
    rw [sub_add_cancel, ← neg_sub a b, hsUltralimit_neg] at h; linarith

lemma continuous_hsUltralimit (U : Ultrafilter ℕ) : Continuous (hsUltralimit U) :=
  (LipschitzWith.mk_one fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_hsUltralimit_sub_le U a b).trans (hsUltralimit_le_norm U (a - b))).continuous

/-- The closed two-sided tracial vanishing ideal
`c_U(M) = {a ∈ M | lim_{m → U} ‖a_m‖_HS = 0}` inside `MatrixSeqAlg`. -/
def tracialVanishingIdeal (U : Ultrafilter ℕ) : TwoSidedIdeal MatrixSeqAlg :=
  TwoSidedIdeal.mk' {a : MatrixSeqAlg | hsUltralimit U a = 0} (hsUltralimit_zero U)
    (fun {a b} ha hb ↦ le_antisymm
      ((hsUltralimit_add_le U a b).trans (by rw [ha, hb, add_zero])) (hsUltralimit_nonneg U _))
    (fun {a} ha ↦ (hsUltralimit_neg U a).trans ha)
    (fun {a b} hb ↦ le_antisymm
      ((hsUltralimit_mul_left_le U a b).trans (by rw [hb, mul_zero])) (hsUltralimit_nonneg U _))
    (fun {a b} ha ↦ le_antisymm
      ((hsUltralimit_mul_right_le U a b).trans (by rw [ha, zero_mul])) (hsUltralimit_nonneg U _))

@[simp] lemma mem_tracialVanishingIdeal_iff (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    a ∈ tracialVanishingIdeal U ↔ hsUltralimit U a = 0 := by
  rw [tracialVanishingIdeal, TwoSidedIdeal.mem_mk']; rfl

scoped instance isClosed_tracialVanishingIdeal (U : Ultrafilter ℕ) :
    IsClosed (tracialVanishingIdeal U : Set MatrixSeqAlg) := by
  rw [tracialVanishingIdeal, TwoSidedIdeal.coe_mk']
  exact isClosed_singleton.preimage (continuous_hsUltralimit U)

/-- The tracial matrix ultraproduct `∏^U M_{m+1}(ℂ) = M / c_U(M)`, equipped with its canonical
unital C*-algebra structure (`TwoSidedIdeal.Quotient.cstarAlgebra`). -/
@[expose] def TracialMatrixUltraproduct (U : Ultrafilter ℕ) : Type :=
  MatrixSeqAlg ⧸ tracialVanishingIdeal U

/-- Scoped `CStarAlgebra` instance on `TracialMatrixUltraproduct U`. -/
scoped instance instCStarAlgebraTracialMatrixUltraproduct (U : Ultrafilter ℕ) :
    CStarAlgebra (TracialMatrixUltraproduct U) :=
  inferInstanceAs (CStarAlgebra (MatrixSeqAlg ⧸ tracialVanishingIdeal U))

/-- Scoped spectral `PartialOrder` instance on `TracialMatrixUltraproduct U`. -/
scoped instance instPartialOrderTracialMatrixUltraproduct (U : Ultrafilter ℕ) :
    PartialOrder (TracialMatrixUltraproduct U) :=
  CStarAlgebra.spectralOrder (TracialMatrixUltraproduct U)

scoped instance instStarOrderedRingTracialMatrixUltraproduct (U : Ultrafilter ℕ) :
    StarOrderedRing (TracialMatrixUltraproduct U) :=
  CStarAlgebra.spectralOrderedRing (TracialMatrixUltraproduct U)

/-- Canonical quotient unital `*`-homomorphism `MatrixSeqAlg →⋆ₐ[ℂ] TracialMatrixUltraproduct U`. -/
def tracialQuotMk (U : Ultrafilter ℕ) : MatrixSeqAlg →⋆ₐ[ℂ] TracialMatrixUltraproduct U :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (tracialVanishingIdeal U)

lemma tracialQuotMk_apply (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    tracialQuotMk U a =
      (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) a : TracialMatrixUltraproduct U) :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply (tracialVanishingIdeal U) a

lemma tracialQuotMk_surjective (U : Ultrafilter ℕ) : Function.Surjective (tracialQuotMk U) :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective (tracialVanishingIdeal U)

@[simp] lemma tracialQuotMk_eq_zero_iff (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    tracialQuotMk U a = 0 ↔ hsUltralimit U a = 0 := by
  rw [tracialQuotMk_apply]
  change TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) a = 0 ↔ hsUltralimit U a = 0
  rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_tracialVanishingIdeal_iff]

private lemma norm_normalizedTrace_le_hsNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖Matrix.normalizedTrace m A‖ ≤ hsNorm A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.normalizedTrace_apply, Nat.cast_zero, inv_zero, zero_mul, norm_zero]
    exact hsNorm_nonneg _
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcs : ‖A.trace‖ ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖A i i‖ ^ 2 := by
      have htri : ‖A.trace‖ ≤ ∑ i : Fin m, (1 : ℝ) * ‖A i i‖ :=
        (norm_sum_le (Finset.univ : Finset (Fin m)) (fun i ↦ A i i)).trans_eq
          (by simp only [one_mul])
      exact ((sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr htri).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin m ↦ (1 : ℝ)) (fun i ↦ ‖A i i‖)).trans_eq (by simp))
    have hdiag : ∑ i : Fin m, ‖A i i‖ ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j : Fin m ↦ ‖A i j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [Matrix.normalizedTrace_apply, norm_mul, norm_inv, Complex.norm_natCast, hsNorm_eq_sqrt_sum]
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div,
      div_le_iff₀ (sq_pos_of_pos hm_pos)]
    have hmul : ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2) * (m : ℝ) ^ 2 =
        (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by field_simp
    rw [hmul]; nlinarith

/-- The canonical tracial state `τ_U([a]) = lim_{m → U} (m+1)⁻¹ tr(a_m)` on
`TracialMatrixUltraproduct U`. -/
def tracialUltraproductTrace (U : Ultrafilter ℕ) : TracialMatrixUltraproduct U →ₚ[ℂ] ℂ :=
  let tlim : MatrixSeqAlg → ℂ :=
    fun a ↦ limUnder (U : Filter ℕ) (fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat a m))
  have htlim : ∀ a : MatrixSeqAlg,
      Tendsto (fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat a m)) U (nhds (tlim a)) :=
    fun a ↦ by
      obtain ⟨y, -, hy⟩ :=
        (isCompact_closedBall (0 : ℂ) (‖a‖ : ℝ)).ultrafilter_le_nhds'
          (U.map fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat a m))
          (Filter.eventually_map.mpr (Eventually.of_forall fun m : ℕ ↦ by
            rw [dist_zero_right]
            exact (norm_normalizedTrace_le_hsNorm (seqMat a m)).trans
              ((hsNorm_le_opNorm _).trans (opNorm_seqMat_le_norm a m))))
      exact tendsto_nhds_limUnder ⟨y, hy⟩
  let qFun : MatrixSeqAlg ⧸ tracialVanishingIdeal U → ℂ :=
    fun x ↦ Quotient.liftOn' x tlim fun a b hab ↦ by
      rw [TwoSidedIdeal.quotientRel_def, mem_tracialVanishingIdeal_iff,
        hsUltralimit_eq_iff_tendsto] at hab
      have hsub0 : tlim (a - b) = 0 :=
        tendsto_nhds_unique (htlim (a - b)) (tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun m ↦ norm_normalizedTrace_le_hsNorm (seqMat (a - b) m)) hab))
      have hsub : tlim (a - b) = tlim a - tlim b :=
        tendsto_nhds_unique (htlim (a - b)) (by simpa [map_sub] using (htlim a).sub (htlim b))
      exact sub_eq_zero.mp (hsub.symm.trans hsub0)
  have hqFun_mk : ∀ a : MatrixSeqAlg,
      qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) a) = tlim a := fun a ↦ by
    rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]; rfl
  let lin : TracialMatrixUltraproduct U →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ qFun x
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := tracialQuotMk_surjective U x
        obtain ⟨b, rfl⟩ := tracialQuotMk_surjective U y
        rw [← map_add, tracialQuotMk_apply, tracialQuotMk_apply, tracialQuotMk_apply]
        change qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) (a + b)) =
          qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) a) +
            qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) b)
        rw [hqFun_mk, hqFun_mk, hqFun_mk]
        exact tendsto_nhds_unique (htlim (a + b)) (by simpa [map_add] using (htlim a).add (htlim b))
      map_smul' := fun c x ↦ by
        obtain ⟨a, rfl⟩ := tracialQuotMk_surjective U x
        rw [← map_smul, RingHom.id_apply, tracialQuotMk_apply, tracialQuotMk_apply]
        change qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) (c • a)) =
          c * qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) a)
        rw [hqFun_mk, hqFun_mk]
        exact tendsto_nhds_unique (htlim (c • a))
          (by simpa [map_smul] using (htlim a).const_smul c) }
  PositiveLinearMap.mk₀ lin fun x hx ↦ by
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    obtain ⟨b, rfl⟩ := tracialQuotMk_surjective U y
    rw [hy, ← map_star, ← map_mul, tracialQuotMk_apply]
    change 0 ≤ qFun (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) (star b * b))
    rw [hqFun_mk]
    refine isClosed_Ici.mem_of_tendsto (htlim (star b * b)) (Eventually.of_forall fun m ↦ ?_)
    rw [seqMat_mul, seqMat_star]
    exact (Matrix.normalizedTrace (m + 1)).map_nonneg
      (Matrix.posSemidef_conjTranspose_mul_self (seqMat b m)).nonneg

@[simp] lemma tracialUltraproductTrace_mk (U : Ultrafilter ℕ) (a : MatrixSeqAlg) :
    tracialUltraproductTrace U (tracialQuotMk U a) =
      limUnder (U : Filter ℕ) (fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat a m)) := by
  rw [tracialQuotMk_apply]
  change Quotient.liftOn' (TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) a) _ _ = _
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]; rfl

/-- `tracialUltraproductTrace U` is a tracial state on `TracialMatrixUltraproduct U`. -/
theorem isTracialState_tracialUltraproductTrace (U : Ultrafilter ℕ) :
    (tracialUltraproductTrace U).IsTracialState := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [← map_one (tracialQuotMk U), tracialUltraproductTrace_mk]
    have h1 : (fun m : ℕ ↦ Matrix.normalizedTrace (m + 1) (seqMat (1 : MatrixSeqAlg) m)) =
        fun _ ↦ (1 : ℂ) := by
      ext m; rw [seqMat_one]; exact (Matrix.isTracialState_normalizedTrace (m + 1)).map_one
    rw [h1]; exact (tendsto_const_nhds (x := (1 : ℂ)) (f := (U : Filter ℕ))).limUnder_eq
  · obtain ⟨a, rfl⟩ := tracialQuotMk_surjective U x
    obtain ⟨b, rfl⟩ := tracialQuotMk_surjective U y
    rw [← map_mul, ← map_mul, tracialUltraproductTrace_mk, tracialUltraproductTrace_mk]
    congr 1; ext m; rw [seqMat_mul, seqMat_mul]
    exact (Matrix.isTracialState_normalizedTrace (m + 1)).map_mul_comm (seqMat a m) (seqMat b m)

/-- The tracial `L^2`-seminorm `‖x‖_{2, τ} = √(Re τ(x^* x))` on any unital C*-algebra `A`. -/
def tracialL2NormCStar {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (x : A) : ℝ :=
  Real.sqrt (τ (star x * x)).re

lemma tracialL2NormCStar_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (x : A) :
    tracialL2NormCStar τ x = Real.sqrt (τ (star x * x)).re := by rw [tracialL2NormCStar]

@[simp] lemma tracialL2NormCStar_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (x : A) :
    0 ≤ tracialL2NormCStar τ x := Real.sqrt_nonneg _

@[simp] lemma tracialL2NormCStar_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) :
    tracialL2NormCStar τ 0 = 0 := by simp [tracialL2NormCStar]

/-- On `TracialMatrixUltraproduct U`, `tracialL2NormCStar (tracialUltraproductTrace U) [a]`
coincides with the normalized Hilbert–Schmidt ultralimit `hsUltralimit U a`. -/
@[simp] theorem tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit (U : Ultrafilter ℕ)
    (a : MatrixSeqAlg) :
    tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U a) = hsUltralimit U a := by
  rw [tracialL2NormCStar, ← map_star, ← map_mul, tracialUltraproductTrace_mk]
  have htlim : Tendsto (fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat (star a * a) m)) U
      (nhds (limUnder (U : Filter ℕ)
        (fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat (star a * a) m)))) := by
    obtain ⟨y, -, hy⟩ :=
      (isCompact_closedBall (0 : ℂ) (‖star a * a‖ : ℝ)).ultrafilter_le_nhds'
        (U.map fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat (star a * a) m))
        (Filter.eventually_map.mpr (Eventually.of_forall fun m : ℕ ↦ by
          rw [dist_zero_right]
          exact (norm_normalizedTrace_le_hsNorm (seqMat (star a * a) m)).trans
            ((hsNorm_le_opNorm _).trans (opNorm_seqMat_le_norm (star a * a) m))))
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hre : Tendsto (fun m ↦ (Matrix.normalizedTrace (m + 1) (seqMat (star a * a) m)).re) U
      (nhds (hsUltralimit U a ^ 2)) := by
    have hsq : (fun m : ℕ ↦ (Matrix.normalizedTrace (m + 1) (seqMat (star a * a) m)).re) =
        fun m ↦ hsNorm (seqMat a m) ^ 2 := by
      ext m
      have hnn : 0 ≤ (Matrix.normalizedTrace (m + 1) ((seqMat a m)ᴴ * seqMat a m)).re :=
        ((Complex.le_def.mp ((Matrix.normalizedTrace (m + 1)).map_nonneg
          (Matrix.posSemidef_conjTranspose_mul_self (seqMat a m)).nonneg)).1)
      have hre_eq : ((Matrix.normalizedTrace (m + 1)) ((seqMat a m)ᴴ * seqMat a m)).re =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ((seqMat a m)ᴴ * seqMat a m).trace.re := by
        simp only [Matrix.normalizedTrace_apply, Nat.cast_add, Nat.cast_one, Complex.mul_re,
          Complex.inv_re, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.inv_im,
          Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, neg_zero, zero_div,
          zero_mul, sub_zero]
        congr 1; rw [Complex.normSq_apply]; simp
      rw [seqMat_mul, seqMat_star, hsNorm_eq_sqrt_re_normalizedTrace, ← Real.sq_sqrt hnn, hre_eq]
    rw [hsq]; exact (tendsto_hsUltralimit U a).pow 2
  have hlim : (limUnder (U : Filter ℕ)
      (fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat (star a * a) m))).re =
      hsUltralimit U a ^ 2 :=
    tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp htlim) hre
  rw [hlim, Real.sqrt_sq (hsUltralimit_nonneg U a)]

/-- `tracialUltraproductTrace U` is faithful on `TracialMatrixUltraproduct U`. -/
theorem isFaithful_tracialUltraproductTrace (U : Ultrafilter ℕ) :
    (tracialUltraproductTrace U).IsFaithful := by
  intro x hx
  obtain ⟨a, rfl⟩ := tracialQuotMk_surjective U x
  have h0 : tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U a) = 0 := by
    rw [tracialL2NormCStar, hx]; simp
  rw [tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit] at h0
  exact (tracialQuotMk_eq_zero_iff U a).mpr h0

/-- **Trace Uniqueness**: every tracial state on `TracialMatrixUltraproduct U` equals
`tracialUltraproductTrace U` via the uniform two-commutator decomposition of traceless matrices. -/
theorem eq_tracialUltraproductTrace_of_isTracialState (U : Ultrafilter ℕ)
    (τ : TracialMatrixUltraproduct U →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    τ = tracialUltraproductTrace U := by
  ext x
  obtain ⟨a, rfl⟩ := tracialQuotMk_surjective U x
  let c : ℕ → ℂ := fun m ↦ Matrix.normalizedTrace (m + 1) (seqMat a m)
  have hc_bd : ∀ m, ‖c m‖ ≤ ‖a‖ := fun m ↦
    (norm_normalizedTrace_le_hsNorm (seqMat a m)).trans
      ((hsNorm_le_opNorm _).trans (opNorm_seqMat_le_norm a m))
  have ha₀_bd : ∀ m, opNorm (seqMat a m - c m • 1) ≤ 2 * ‖a‖ := fun m ↦ by
    rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in
    calc ‖seqMat a m - c m • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)‖
        ≤ opNorm (seqMat a m) + ‖c m • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ ‖a‖ + ‖c m‖ * 1 := add_le_add (opNorm_seqMat_le_norm a m)
          ((norm_smul_le _ _).trans (by rw [← opNorm_def, opNorm_one (Nat.succ_pos _)]))
      _ ≤ 2 * ‖a‖ := by linarith [hc_bd m]
  let a₀ : MatrixSeqAlg := ofSeqMat (fun m ↦ seqMat a m - c m • 1) ⟨2 * ‖a‖, ha₀_bd⟩
  have ha₀_op : ∀ m, opNorm (seqMat a₀ m) ≤ 2 * ‖a‖ := fun m ↦ by
    rw [seqMat_ofSeqMat]; exact ha₀_bd m
  have htr0 : ∀ m, (seqMat a₀ m).trace = 0 := fun m ↦ by
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [a₀, seqMat_ofSeqMat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, c, Matrix.normalizedTrace_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hm, one_mul, sub_self]
  choose X₁ Y₁ X₂ Y₂ hX₁ hX₂ hY₁ hY₂ hcomm using
    fun m ↦ exists_commutator_sum_of_trace_eq_zero (seqMat a₀ m) (htr0 m)
  let x₁ := ofSeqMat X₁ ⟨1, hX₁⟩
  let x₂ := ofSeqMat X₂ ⟨1, hX₂⟩
  let y₁ := ofSeqMat Y₁ ⟨2 * ‖a‖, fun m ↦ (hY₁ m).trans (ha₀_op m)⟩
  let y₂ := ofSeqMat Y₂ ⟨2 * ‖a‖, fun m ↦ (hY₂ m).trans (ha₀_op m)⟩
  have hτ_a₀ : τ (tracialQuotMk U a₀) = 0 := by
    have ha₀_eq : a₀ = (x₁ * y₁ - y₁ * x₁) + (x₂ * y₂ - y₂ * x₂) := by
      ext m i j; exact congrFun₂ (hcomm m) i j
    rw [ha₀_eq]; simp only [map_add, map_sub, map_mul]
    rw [hτ.map_mul_comm (tracialQuotMk U x₁) (tracialQuotMk U y₁),
      hτ.map_mul_comm (tracialQuotMk U x₂) (tracialQuotMk U y₂), sub_self, sub_self, add_zero]
  let z₀ := tracialUltraproductTrace U (tracialQuotMk U a)
  have hz₀ : z₀ = limUnder (U : Filter ℕ) c := tracialUltraproductTrace_mk U a
  have htlim : Tendsto c U (nhds z₀) := by
    obtain ⟨y, -, hy⟩ :=
      (isCompact_closedBall (0 : ℂ) (‖a‖ : ℝ)).ultrafilter_le_nhds' (U.map c)
        (Filter.eventually_map.mpr (Eventually.of_forall fun m ↦ by
          rw [dist_zero_right]; exact hc_bd m))
    rw [hz₀]; exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hdiff : tracialQuotMk U (a - z₀ • 1) = tracialQuotMk U a₀ := by
    rw [← sub_eq_zero, ← map_sub, tracialQuotMk_apply]
    change TwoSidedIdeal.Quotient.mk (tracialVanishingIdeal U) (a - z₀ • 1 - a₀) = 0
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_tracialVanishingIdeal_iff,
      hsUltralimit_eq_iff_tendsto]
    have heq : (fun m ↦ hsNorm (seqMat (a - z₀ • 1 - a₀) m)) = fun m ↦ ‖c m - z₀‖ := by
      ext m
      have hmat : seqMat (a - z₀ • 1 - a₀) m = (c m - z₀) • (1 : Matrix _ _ ℂ) := by
        simp [a₀, sub_smul]
      rw [hmat, hsNorm_smul, hsNorm_one (Nat.succ_pos _), mul_one]
    rw [heq]
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa using htlim.sub (tendsto_const_nhds (x := z₀)))
  have h1 := congrArg τ hdiff
  rw [map_sub, map_smul, map_one (tracialQuotMk U), map_sub, map_smul, hτ.map_one,
    smul_eq_mul, mul_one, hτ_a₀] at h1
  exact sub_eq_zero.mp h1

end TracialUltraproduct

/-! ### 2. Unit-Ball Lifting and Continuous Łoś's Theorem -/

section ContinuousLos

lemma tracialL2NormCStar_le_norm {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (x : A) :
    tracialL2NormCStar τ x ≤ ‖x‖ := by
  rw [tracialL2NormCStar]
  refine (Real.sqrt_le_sqrt ?_).trans (le_of_eq (Real.sqrt_sq (norm_nonneg x)))
  have hle : star x * x ≤ algebraMap ℝ A ‖star x * x‖ :=
    (IsSelfAdjoint.star_mul_self x).le_algebraMap_norm_self
  have hmon := τ.map_nonneg (sub_nonneg.mpr hle)
  rw [map_sub, sub_nonneg] at hmon
  rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one, map_smul,
    hτ.map_one, smul_eq_mul, mul_one] at hmon
  exact ((Complex.le_def.mp hmon).1).trans (by simp [CStarRing.norm_star_mul_self, sq])

lemma opNorm_le_sqrt_mul_hsNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm A ≤ Real.sqrt (m : ℝ) * hsNorm A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim A 0, opNorm_def]; open scoped Matrix.Norms.L2Operator in simp
  · rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg A)) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤
        (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri : ‖∑ j : Fin m, A i j * x.ofLp j‖ ≤ ∑ j : Fin m, ‖A i j‖ * ‖x.ofLp j‖ :=
        (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      exact ((sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr htri).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg A)) (norm_nonneg x))).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), hsNorm_eq_sqrt_sum,
      Real.sq_sqrt (by positivity), ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      one_mul]
    exact hsq

private lemma eq_zero_of_tracialL2NormCStar_eq_zero {U : Ultrafilter ℕ}
    {x : TracialMatrixUltraproduct U}
    (h0 : tracialL2NormCStar (tracialUltraproductTrace U) x = 0) : x = 0 := by
  apply isFaithful_tracialUltraproductTrace U
  have hnn := ((tracialUltraproductTrace U).map_nonneg (star_mul_self_nonneg x)).1
  have hsq := congrArg (· ^ 2) h0
  rw [tracialL2NormCStar, Real.sq_sqrt hnn, sq, mul_zero] at hsq
  exact Complex.ext hsq ((tracialUltraproductTrace U).map_nonneg (star_mul_self_nonneg x)).2.symm

/-- **Unit-Ball Lifting Lemma for `TracialMatrixUltraproduct`**: every element `x` in the closed
operator-norm unit ball `{x : TracialMatrixUltraproduct U | ‖x‖ ≤ 1}` admits a lift
`b : MatrixSeqAlg` with `tracialQuotMk U b = x` and `∀ m : ℕ, opNorm (seqMat b m) ≤ 1`. -/
theorem exists_seqMat_opNorm_le_one (U : Ultrafilter ℕ) {x : TracialMatrixUltraproduct U}
    (hx : ‖x‖ ≤ 1) :
    ∃ b : MatrixSeqAlg, (∀ m : ℕ, opNorm (seqMat b m) ≤ 1) ∧ tracialQuotMk U b = x := by
  have hex : ∀ n : ℕ, ∃ a : MatrixSeqAlg,
      tracialQuotMk U a = x ∧ ‖a‖ < 1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    obtain ⟨a, ha_mk, ha_lt⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt
      (I := tracialVanishingIdeal U) x hpos
    exact ⟨a, by rw [tracialQuotMk_apply]; exact ha_mk, ha_lt.trans_le (add_le_add_left hx _)⟩
  choose a ha_mk ha_norm using hex
  let bseq : ℕ → MatrixSeqAlg := fun n ↦ ((max ‖a n‖ 1)⁻¹ : ℝ) • a n
  have hb_norm : ∀ n : ℕ, ‖bseq n‖ ≤ 1 := fun n ↦
    CStarUltraproduct.norm_inv_max_norm_one_smul_le MatrixSeqAlg (a n)
  have hb_sub_a : ∀ n : ℕ, ‖bseq n - a n‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h0le : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le _)
    rw [norm_sub_rev]
    rcases le_or_gt ‖a n‖ 1 with hle | hgt
    · simp only [bseq, max_eq_right hle, inv_one, one_smul, sub_self, norm_zero]; exact h0le
    · have h1 : a n - ((max ‖a n‖ 1)⁻¹ : ℝ) • a n = (1 - ‖a n‖⁻¹ : ℝ) • a n := by
        rw [max_eq_left hgt.le, sub_smul, one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (zero_lt_one.trans hgt).ne']
      linarith [ha_norm n]
  have hb_mk_dist : ∀ n : ℕ, ‖tracialQuotMk U (bseq n) - x‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [← ha_mk n, ← map_sub, tracialQuotMk_apply]
    exact (TwoSidedIdeal.Quotient.norm_mk_le (tracialVanishingIdeal U) _).trans (hb_sub_a n)
  have hb_hs_dist : ∀ n k : ℕ,
      hsUltralimit U (bseq n - bseq k) ≤ 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := fun n k ↦ by
    rw [← tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit, map_sub]
    have htri : tracialQuotMk U (bseq n) - tracialQuotMk U (bseq k) =
        (tracialQuotMk U (bseq n) - x) - (tracialQuotMk U (bseq k) - x) := by abel
    calc tracialL2NormCStar (tracialUltraproductTrace U)
            (tracialQuotMk U (bseq n) - tracialQuotMk U (bseq k))
        ≤ ‖tracialQuotMk U (bseq n) - tracialQuotMk U (bseq k)‖ :=
          tracialL2NormCStar_le_norm _ (isTracialState_tracialUltraproductTrace U) _
      _ ≤ ‖tracialQuotMk U (bseq n) - x‖ + ‖tracialQuotMk U (bseq k) - x‖ := by
          rw [htri]; exact norm_sub_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add (hb_mk_dist n) (hb_mk_dist k)
  by_cases hU : IsNonprincipal U
  · let A : ℕ → Set ℕ := fun n ↦
      {m : ℕ | n ≤ m ∧ ∀ k ≤ n, hsNorm (seqMat (bseq n - bseq k) m) < 3 / ((k : ℝ) + 1)}
    have hA_mem : ∀ n : ℕ, A n ∈ U := fun n ↦ by
      have hge : {m : ℕ | n ≤ m} ∈ U :=
        isNonprincipal_iff_le_cofinite.mp hU
          (Filter.mem_cofinite.mpr (by convert Set.finite_Iio n; ext m; simp))
      have hfin :
          {m : ℕ | ∀ k ≤ n, hsNorm (seqMat (bseq n - bseq k) m) < 3 / ((k : ℝ) + 1)} ∈ U := by
        have hbi := (Filter.biInter_finset_mem (Finset.range (n + 1))).mpr fun k hk ↦ by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.add_le_add_right hkn 1)
          have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hk_pos
          have h3 : (3 : ℝ) / ((k : ℝ) + 1) =
              1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
          exact (tendsto_hsUltralimit U (bseq n - bseq k)).eventually
            (Iio_mem_nhds (by linarith [hb_hs_dist n k, h1, h2, h3]))
        exact Filter.mem_of_superset hbi fun m hm k hk ↦
          Set.mem_iInter₂.mp hm k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      exact Filter.inter_mem hge hfin
    have hA0 : ∀ m : ℕ, m ∈ A 0 := fun m ↦ ⟨Nat.zero_le m, fun k hk ↦ by
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [seqMat_sub, sub_self, hsNorm_def]; open scoped Matrix.Norms.Frobenius in simp⟩
    let N : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup (fun n ↦ if m ∈ A n then n else 0)
    have hN_mem : ∀ m : ℕ, m ∈ A (N m) := fun m ↦ by
      by_cases h0 : N m = 0
      · rw [h0]; exact hA0 m
      · obtain ⟨n, _, hn_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun n ↦ if m ∈ A n then n else 0)
        change N m = if m ∈ A n then n else 0 at hn_eq
        split_ifs at hn_eq with hmA
        · rw [hn_eq]; exact hmA
        · exact absurd hn_eq h0
    let b : MatrixSeqAlg := ofSeqMat (fun m ↦ seqMat (bseq (N m)) m)
      ⟨1, fun m ↦ (opNorm_seqMat_le_norm (bseq (N m)) m).trans (hb_norm (N m))⟩
    refine ⟨b, fun m ↦ by rw [seqMat_ofSeqMat]; exact (opNorm_seqMat_le_norm _ m).trans (hb_norm _),
      sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (tracialL2NormCStar_nonneg _ _)
    obtain ⟨k, hk⟩ := exists_nat_gt ((4 : ℝ) / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
    have h4 : 4 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]; have := (div_lt_iff₀ hε).mp hk; nlinarith
    have hb_hs_k : hsUltralimit U (b - bseq k) ≤ 3 / ((k : ℝ) + 1) := by
      refine le_of_tendsto_of_tendsto (tendsto_hsUltralimit U (b - bseq k)) tendsto_const_nhds ?_
      filter_upwards [hA_mem k] with m hmA
      have hge : k ≤ N m := by
        simpa [hmA] using (Finset.le_sup (f := fun n ↦ if m ∈ A n then n else 0)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hmA.1)))
      have heq : seqMat (b - bseq k) m = seqMat (bseq (N m) - bseq k) m := by simp [b]
      rw [heq]; exact ((hN_mem m).2 k hge).le
    obtain ⟨u₀, hu₀⟩ := tracialQuotMk_surjective U (tracialQuotMk U (bseq k) - x)
    have hsplit : tracialQuotMk U b - x = tracialQuotMk U (b - bseq k) + tracialQuotMk U u₀ := by
      rw [hu₀, map_sub]; abel
    have htri : tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U b - x) ≤
        hsUltralimit U (b - bseq k) +
          tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U (bseq k) - x) := by
      rw [hsplit, ← map_add, tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit, ← hu₀,
        tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit]
      exact hsUltralimit_add_le U (b - bseq k) u₀
    have h2 := (tracialL2NormCStar_le_norm _ (isTracialState_tracialUltraproductTrace U) _).trans
      (hb_mk_dist k)
    have h31 : 3 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 4 / ((k : ℝ) + 1) := by ring
    linarith
  · rw [isNonprincipal_iff_le_cofinite, Filter.not_le] at hU
    obtain ⟨S, hScof, hSU⟩ := hU
    have hSfin : Sᶜ.Finite := Filter.mem_cofinite.mp hScof
    have hS' : Sᶜ ∈ U := U.compl_mem_iff_notMem.mpr hSU
    have hex_pure : ∃ m₀ : ℕ, (U : Filter ℕ) = pure m₀ := by
      generalize hT : Sᶜ = T at hSfin hS'
      clear hScof hSU hT S
      induction T, hSfin using Set.Finite.induction_on with
      | empty => exact absurd hS' U.empty_notMem
      | @insert m₀ T hm₀ _hT ih =>
        rcases Ultrafilter.mem_or_compl_mem U {m₀} with hmem | hnotmem
        · have hm₀_mem : ∀ s ∈ U, m₀ ∈ s := fun s hs ↦ by
            obtain ⟨k, hks, hkm⟩ := U.nonempty_of_mem (Filter.inter_mem hs hmem)
            rwa [Set.mem_singleton_iff.mp hkm] at hks
          have hle_pure : (U : Filter ℕ) ≤ pure m₀ := fun t (ht : m₀ ∈ t) ↦ by
            rcases Ultrafilter.mem_or_compl_mem U t with htU | htcU
            · exact htU
            · exact absurd ht (hm₀_mem tᶜ htcU)
          exact ⟨m₀, le_antisymm hle_pure (Filter.pure_le_iff.mpr hm₀_mem)⟩
        · exact ih (by
            have hdiff : insert m₀ T ∩ {m₀}ᶜ = T := by
              rw [Set.inter_comm, ← Set.sdiff_eq_compl_inter]
              exact Set.insert_sdiff_self_of_notMem hm₀
            rw [← hdiff]; exact Filter.inter_mem hS' hnotmem)
    obtain ⟨m₀, hUpure⟩ := hex_pure
    have hs_pure : ∀ y : MatrixSeqAlg, hsUltralimit U y = hsNorm (seqMat y m₀) := fun y ↦ by
      rw [hsUltralimit_eq_iff_tendsto, hUpure]; exact tendsto_pure_nhds _ m₀
    let C₀ : ℝ := Real.sqrt ((m₀ + 1 : ℕ) : ℝ)
    open scoped Matrix.Norms.L2Operator in
    have hcauchy_op : CauchySeq (fun n ↦ seqMat (bseq n) m₀) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C₀ + 1) / ε)
      refine ⟨N, fun n hn k hk ↦ ?_⟩
      rw [dist_eq_norm]; change opNorm (seqMat (bseq n) m₀ - seqMat (bseq k) m₀) < ε
      have hhs : hsNorm (seqMat (bseq n) m₀ - seqMat (bseq k) m₀) ≤
          1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
        have h := hb_hs_dist n k; rw [hs_pure, seqMat_sub] at h; exact h
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_pos N
      have hn' : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hNpos (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hNpos (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hC0 : (0 : ℝ) ≤ C₀ := Real.sqrt_nonneg _
      have hlt : 2 * (C₀ + 1) / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hNpos]; have := (div_lt_iff₀ hε).mp hN; nlinarith
      calc opNorm (seqMat (bseq n) m₀ - seqMat (bseq k) m₀)
          ≤ C₀ * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) :=
            (opNorm_le_sqrt_mul_hsNorm _).trans (mul_le_mul_of_nonneg_left hhs hC0)
        _ ≤ C₀ * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) := by gcongr
        _ ≤ 2 * (C₀ + 1) / ((N : ℝ) + 1) := by
            have : C₀ * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) = 2 * C₀ / ((N : ℝ) + 1) := by ring
            rw [this]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        _ < ε := hlt
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨B₀, hB₀⟩ := cauchySeq_tendsto_of_complete hcauchy_op
    have hB₀_op : opNorm B₀ ≤ 1 := by
      open scoped Matrix.Norms.L2Operator in
      exact isClosed_le (continuous_norm (E := Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) ℂ))
        continuous_const |>.mem_of_tendsto hB₀
        (Eventually.of_forall fun n ↦ (opNorm_seqMat_le_norm (bseq n) m₀).trans (hb_norm n))
    let b : MatrixSeqAlg := ofSeqMat (fun m ↦ if h : m = m₀ then h ▸ B₀ else 0)
      ⟨1, fun m ↦ by
        split_ifs with h
        · subst h; exact hB₀_op
        · rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in simp⟩
    refine ⟨b, fun m ↦ by
      rw [seqMat_ofSeqMat]; split_ifs with h
      · subst h; exact hB₀_op
      · rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in simp,
      sub_eq_zero.mp (eq_zero_of_tracialL2NormCStar_eq_zero ?_)⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (tracialL2NormCStar_nonneg _ _)
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hB₀ (ε / 2) (half_pos hε)
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    let N := max n k
    have hd1 : opNorm (seqMat (bseq N) m₀ - B₀) < ε / 2 := by
      rw [opNorm_def, ← dist_eq_norm]; exact hn N (le_max_left n k)
    have hd1' : hsNorm (B₀ - seqMat (bseq N) m₀) < ε / 2 := by
      rw [← hsNorm_neg, neg_sub]; exact (hsNorm_le_opNorm _).trans_lt hd1
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_pos N
    have hd2 : (1 : ℝ) / ((N : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ hε).mp hk
      have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right n k)
      nlinarith
    obtain ⟨u₀, hu₀⟩ := tracialQuotMk_surjective U (tracialQuotMk U (bseq N) - x)
    have hsplit : tracialQuotMk U b - x = tracialQuotMk U (b - bseq N) + tracialQuotMk U u₀ := by
      rw [hu₀, map_sub]; abel
    have htri : tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U b - x) ≤
        hsUltralimit U (b - bseq N) +
          tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U (bseq N) - x) := by
      rw [hsplit, ← map_add, tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit, ← hu₀,
        tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit]
      exact hsUltralimit_add_le U (b - bseq N) u₀
    have h1 : hsUltralimit U (b - bseq N) < ε / 2 := by
      rw [hs_pure, seqMat_sub, seqMat_ofSeqMat]; simpa using hd1'
    have h2 : tracialL2NormCStar (tracialUltraproductTrace U) (tracialQuotMk U (bseq N) - x) <
        ε / 2 :=
      (tracialL2NormCStar_le_norm _ (isTracialState_tracialUltraproductTrace U) _).trans_lt
        ((hb_mk_dist N).trans_lt hd2)
    linarith

/-- Continuous first-order formulas in the tracial matrix language. -/
inductive TracialMatrixFormula : ℕ → Type
  | hsNorm {n : ℕ} (t : CStarTerm n) : TracialMatrixFormula n
  | connective {n m : ℕ} (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
      (φ : Fin m → TracialMatrixFormula n) : TracialMatrixFormula n
  | sSup {n : ℕ} (φ : TracialMatrixFormula (n + 1)) : TracialMatrixFormula n
  | sInf {n : ℕ} (φ : TracialMatrixFormula (n + 1)) : TracialMatrixFormula n

/-- Continuous first-order tracial sentences (`TracialMatrixFormula 0`). -/
abbrev TracialMatrixSentence : Type := TracialMatrixFormula 0

namespace TracialMatrixFormula

/-- Evaluate `φ : TracialMatrixFormula n` on `Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ`. -/
@[expose] def evalMatrix {n : ℕ} (φ : TracialMatrixFormula n) (m : ℕ)
    (ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : ℝ :=
  match φ with
  | hsNorm t => Papers.arxiv_2511_07456.hsNorm (CStarMatrix.ofMatrix.symm
      (t.eval (CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (fun k ↦ CStarMatrix.ofMatrix (ρ k))))
  | connective f _ ψ => f (fun i ↦ (ψ i).evalMatrix m ρ)
  | sSup ψ => SupSet.sSup
      ((fun a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦ ψ.evalMatrix m (Fin.cons a ρ)) ''
        {a | opNorm a ≤ 1})
  | sInf ψ => InfSet.sInf
      ((fun a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦ ψ.evalMatrix m (Fin.cons a ρ)) ''
        {a | opNorm a ≤ 1})

/-- Evaluate `φ : TracialMatrixFormula n` on `TracialMatrixUltraproduct U`. -/
@[expose] def evalTracial {n : ℕ} (φ : TracialMatrixFormula n) (U : Ultrafilter ℕ)
    (ρ : Fin n → TracialMatrixUltraproduct U) : ℝ :=
  match φ with
  | hsNorm t => tracialL2NormCStar (tracialUltraproductTrace U)
      (t.eval (TracialMatrixUltraproduct U) ρ)
  | connective f _ ψ => f (fun i ↦ (ψ i).evalTracial U ρ)
  | sSup ψ => SupSet.sSup
      ((fun q : TracialMatrixUltraproduct U ↦ ψ.evalTracial U (Fin.cons q ρ)) '' {q | ‖q‖ ≤ 1})
  | sInf ψ => InfSet.sInf
      ((fun q : TracialMatrixUltraproduct U ↦ ψ.evalTracial U (Fin.cons q ρ)) '' {q | ‖q‖ ≤ 1})

@[simp] lemma evalMatrix_hsNorm {n : ℕ} (t : CStarTerm n) (m : ℕ)
    (ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (hsNorm t).evalMatrix m ρ = Papers.arxiv_2511_07456.hsNorm (CStarMatrix.ofMatrix.symm
      (t.eval (CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (fun k ↦ CStarMatrix.ofMatrix (ρ k)))) :=
  rfl

@[simp] lemma evalMatrix_connective {n k : ℕ} (f : (Fin k → ℝ) → ℝ) (hf : Continuous f)
    (ψ : Fin k → TracialMatrixFormula n) (m : ℕ)
    (ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (connective f hf ψ).evalMatrix m ρ = f (fun i ↦ (ψ i).evalMatrix m ρ) := rfl

@[simp] lemma evalMatrix_sSup {n : ℕ} (ψ : TracialMatrixFormula (n + 1)) (m : ℕ)
    (ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (sSup ψ).evalMatrix m ρ = SupSet.sSup
      ((fun a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦ ψ.evalMatrix m (Fin.cons a ρ)) ''
        {a | opNorm a ≤ 1}) := rfl

@[simp] lemma evalMatrix_sInf {n : ℕ} (ψ : TracialMatrixFormula (n + 1)) (m : ℕ)
    (ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (sInf ψ).evalMatrix m ρ = InfSet.sInf
      ((fun a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦ ψ.evalMatrix m (Fin.cons a ρ)) ''
        {a | opNorm a ≤ 1}) := rfl

@[simp] lemma evalTracial_hsNorm {n : ℕ} (t : CStarTerm n) (U : Ultrafilter ℕ)
    (ρ : Fin n → TracialMatrixUltraproduct U) :
    (hsNorm t).evalTracial U ρ = tracialL2NormCStar (tracialUltraproductTrace U)
      (t.eval (TracialMatrixUltraproduct U) ρ) := rfl

@[simp] lemma evalTracial_connective {n k : ℕ} (f : (Fin k → ℝ) → ℝ) (hf : Continuous f)
    (ψ : Fin k → TracialMatrixFormula n) (U : Ultrafilter ℕ)
    (ρ : Fin n → TracialMatrixUltraproduct U) :
    (connective f hf ψ).evalTracial U ρ = f (fun i ↦ (ψ i).evalTracial U ρ) := rfl

@[simp] lemma evalTracial_sSup {n : ℕ} (ψ : TracialMatrixFormula (n + 1)) (U : Ultrafilter ℕ)
    (ρ : Fin n → TracialMatrixUltraproduct U) :
    (sSup ψ).evalTracial U ρ = SupSet.sSup
      ((fun q : TracialMatrixUltraproduct U ↦ ψ.evalTracial U (Fin.cons q ρ)) '' {q | ‖q‖ ≤ 1}) :=
  rfl

@[simp] lemma evalTracial_sInf {n : ℕ} (ψ : TracialMatrixFormula (n + 1)) (U : Ultrafilter ℕ)
    (ρ : Fin n → TracialMatrixUltraproduct U) :
    (sInf ψ).evalTracial U ρ = InfSet.sInf
      ((fun q : TracialMatrixUltraproduct U ↦ ψ.evalTracial U (Fin.cons q ρ)) '' {q | ‖q‖ ≤ 1}) :=
  rfl

/-- Uniform upper bound on `|φ.evalMatrix m ρ|` and `|φ.evalTracial U ρ|` over unit-ball
assignments. -/
def evalBound {n : ℕ} (φ : TracialMatrixFormula n) : ℝ :=
  match φ with
  | hsNorm t => t.bound
  | connective f _ ψ => max (SupSet.sSup ((fun x ↦ |f x|) ''
      Set.pi Set.univ (fun i ↦ Set.Icc (-(ψ i).evalBound) (ψ i).evalBound))) 0
  | sSup ψ => ψ.evalBound
  | sInf ψ => ψ.evalBound

lemma evalBound_nonneg {n : ℕ} (φ : TracialMatrixFormula n) : 0 ≤ φ.evalBound := by
  induction φ with
  | hsNorm t => exact t.bound_nonneg
  | connective _ _ _ => exact le_max_right _ 0
  | sSup _ ih | sInf _ ih => exact ih

private lemma opNorm_finCons_le {m n : ℕ} {ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hρ : ∀ k, opNorm (ρ k) ≤ 1) {a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (ha : opNorm a ≤ 1) :
    ∀ k : Fin (n + 1), opNorm ((Fin.cons a ρ : Fin (n + 1) → _) k) ≤ 1 := fun k ↦
  Fin.cases (by simpa using ha) (fun j ↦ by simpa using hρ j) k

private lemma norm_finCons_le {U : Ultrafilter ℕ} {n : ℕ}
    {ρ : Fin n → TracialMatrixUltraproduct U} (hρ : ∀ k, ‖ρ k‖ ≤ 1)
    {q : TracialMatrixUltraproduct U} (hq : ‖q‖ ≤ 1) :
    ∀ k : Fin (n + 1), ‖(Fin.cons q ρ : Fin (n + 1) → _) k‖ ≤ 1 := fun k ↦
  Fin.cases (by simpa using hq) (fun j ↦ by simpa using hρ j) k

private lemma abs_sSup_unitBall_le {E : Type*} [Zero E] {S : Set E} (h0 : (0 : E) ∈ S)
    {g : E → ℝ} {C : ℝ} (hg : ∀ x ∈ S, |g x| ≤ C) : |SupSet.sSup (g '' S)| ≤ C := by
  have hne : (g '' S).Nonempty := ⟨g 0, 0, h0, rfl⟩
  have hbdd : BddAbove (g '' S) := ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hg x hx)).2⟩
  rw [abs_le]
  exact ⟨(abs_le.mp (hg 0 h0)).1.trans (le_csSup hbdd (Set.mem_image_of_mem _ h0)),
    csSup_le hne fun _ ⟨x, hx, h⟩ ↦ h ▸ (abs_le.mp (hg x hx)).2⟩

private lemma abs_sInf_unitBall_le {E : Type*} [Zero E] {S : Set E} (h0 : (0 : E) ∈ S)
    {g : E → ℝ} {C : ℝ} (hg : ∀ x ∈ S, |g x| ≤ C) : |InfSet.sInf (g '' S)| ≤ C := by
  have hne : (g '' S).Nonempty := ⟨g 0, 0, h0, rfl⟩
  have hbdd : BddBelow (g '' S) := ⟨-C, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hg x hx)).1⟩
  rw [abs_le]
  exact ⟨le_csInf hne fun _ ⟨x, hx, h⟩ ↦ h ▸ (abs_le.mp (hg x hx)).1,
    (csInf_le hbdd (Set.mem_image_of_mem _ h0)).trans (abs_le.mp (hg 0 h0)).2⟩

private lemma zero_mem_opUnitBall (m : ℕ) :
    (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∈ {a | opNorm a ≤ 1} := by
  rw [Set.mem_ofPred_eq, opNorm_def]; open scoped Matrix.Norms.L2Operator in simp

private lemma zero_mem_cstarUnitBall (U : Ultrafilter ℕ) :
    (0 : TracialMatrixUltraproduct U) ∈ {q | ‖q‖ ≤ 1} :=
  Set.mem_ofPred_eq.mpr ((norm_zero (E := TracialMatrixUltraproduct U)).trans_le zero_le_one)

/-- Uniform bound on `|φ.evalMatrix m ρ|` for `opNorm`-unit-ball assignments `ρ`. -/
theorem abs_evalMatrix_le_evalBound {n : ℕ} (φ : TracialMatrixFormula n) (m : ℕ)
    {ρ : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hρ : ∀ k, opNorm (ρ k) ≤ 1) :
    |φ.evalMatrix m ρ| ≤ φ.evalBound := by
  induction φ with
  | hsNorm t =>
    rw [evalMatrix, evalBound, abs_of_nonneg (hsNorm_nonneg _)]
    have hnorm : ∀ k, ‖CStarMatrix.ofMatrix (ρ k)‖ ≤ 1 := fun k ↦ by
      rw [← opNorm_eq_cstarMatrix]; exact hρ k
    refine (hsNorm_le_opNorm _).trans ?_
    rw [opNorm_eq_cstarMatrix, Equiv.apply_symm_apply]
    exact t.norm_eval_le_bound _ hnorm
  | connective f hf ψ ih =>
    rw [evalMatrix, evalBound]
    let K := Set.pi Set.univ fun i ↦ Set.Icc (-(ψ i).evalBound) (ψ i).evalBound
    have hbdd : BddAbove ((fun x ↦ |f x|) '' K) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_abs.comp hf)).bddAbove
    exact (le_csSup hbdd (Set.mem_image_of_mem _ fun i _ ↦ abs_le.mp (ih i hρ))).trans
      (le_max_left _ 0)
  | sSup _ ih =>
    exact abs_sSup_unitBall_le (zero_mem_opUnitBall m) fun _ ha ↦ ih (opNorm_finCons_le hρ ha)
  | sInf _ ih =>
    exact abs_sInf_unitBall_le (zero_mem_opUnitBall m) fun _ ha ↦ ih (opNorm_finCons_le hρ ha)

/-- Uniform bound on `|φ.evalTracial U ρ|` for operator-norm unit-ball assignments `ρ`. -/
theorem abs_evalTracial_le_evalBound {n : ℕ} (φ : TracialMatrixFormula n) (U : Ultrafilter ℕ)
    {ρ : Fin n → TracialMatrixUltraproduct U} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    |φ.evalTracial U ρ| ≤ φ.evalBound := by
  induction φ with
  | hsNorm t =>
    rw [evalTracial, evalBound, abs_of_nonneg (tracialL2NormCStar_nonneg _ _)]
    exact (tracialL2NormCStar_le_norm _ (isTracialState_tracialUltraproductTrace U) _).trans
      (t.norm_eval_le_bound _ hρ)
  | connective f hf ψ ih =>
    rw [evalTracial, evalBound]
    let K := Set.pi Set.univ fun i ↦ Set.Icc (-(ψ i).evalBound) (ψ i).evalBound
    have hbdd : BddAbove ((fun x ↦ |f x|) '' K) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_abs.comp hf)).bddAbove
    exact (le_csSup hbdd (Set.mem_image_of_mem _ fun i _ ↦ abs_le.mp (ih i hρ))).trans
      (le_max_left _ 0)
  | sSup _ ih =>
    exact abs_sSup_unitBall_le (zero_mem_cstarUnitBall U) fun _ hq ↦ ih (norm_finCons_le hρ hq)
  | sInf _ ih =>
    exact abs_sInf_unitBall_le (zero_mem_cstarUnitBall U) fun _ hq ↦ ih (norm_finCons_le hρ hq)

private lemma norm_tracialQuotMk_le_one (U : Ultrafilter ℕ) {n : ℕ}
    (x : Fin n → MatrixSeqAlg) (hx : ∀ k m, opNorm (seqMat (x k) m) ≤ 1) (k : Fin n) :
    ‖tracialQuotMk U (x k)‖ ≤ 1 := by
  rw [tracialQuotMk_apply]
  exact (TwoSidedIdeal.Quotient.norm_mk_le (tracialVanishingIdeal U) (x k)).trans
    (CStarLpProduct.norm_le_of_forall_le zero_le_one fun m ↦ by
      rw [norm_apply_eq_opNorm_seqMat]; exact hx k m)

private lemma finCons_tracialQuotMk (U : Ultrafilter ℕ) {n : ℕ}
    (y : MatrixSeqAlg) (x : Fin n → MatrixSeqAlg) :
    Fin.cons (tracialQuotMk U y) (fun k ↦ tracialQuotMk U (x k)) =
      fun k ↦ tracialQuotMk U ((Fin.cons y x : Fin (n + 1) → MatrixSeqAlg) k) := by
  ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

private lemma finCons_seqMat {n : ℕ} (y : MatrixSeqAlg) (x : Fin n → MatrixSeqAlg) (m : ℕ) :
    (fun k ↦ seqMat ((Fin.cons y x : Fin (n + 1) → MatrixSeqAlg) k) m) =
      Fin.cons (seqMat y m) (fun k ↦ seqMat (x k) m) := by
  ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

/-- **Continuous Łoś's Theorem for `TracialMatrixUltraproduct` (convergence form)**. -/
theorem tendsto_eval_tracialUltraproduct (U : Ultrafilter ℕ) {n : ℕ}
    (φ : TracialMatrixFormula n) (x : Fin n → MatrixSeqAlg)
    (hx : ∀ k m, opNorm (seqMat (x k) m) ≤ 1) :
    Tendsto (fun m ↦ φ.evalMatrix m (fun k ↦ seqMat (x k) m)) U
      (nhds (φ.evalTracial U (fun k ↦ tracialQuotMk U (x k)))) := by
  induction φ with
  | hsNorm t =>
    have hmap : t.eval (TracialMatrixUltraproduct U) (fun k ↦ tracialQuotMk U (x k)) =
        tracialQuotMk U (t.eval MatrixSeqAlg x) :=
      (CStarTerm.map_eval (tracialQuotMk U) x t).symm
    rw [evalTracial, hmap, tracialL2NormCStar_tracialQuotMk_eq_hsUltralimit]
    have heq : (fun m ↦ (hsNorm t).evalMatrix m (fun k ↦ seqMat (x k) m)) =
        fun m ↦ Papers.arxiv_2511_07456.hsNorm (seqMat (t.eval MatrixSeqAlg x) m) := by
      ext m; simp only [evalMatrix, CStarTerm.lp_eval_apply, seqMat, Equiv.apply_symm_apply]
    rw [heq]; exact tendsto_hsUltralimit U (t.eval MatrixSeqAlg x)
  | connective f hf ψ ih =>
    simp only [evalMatrix, evalTracial]
    exact (hf.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ih i x hx)
  | @sSup m' ψ ih =>
    have hbdd_M : ∀ m, BddAbove ((fun a ↦ ψ.evalMatrix m (Fin.cons a fun k ↦ seqMat (x k) m)) ''
        {a | opNorm a ≤ 1}) := fun m ↦ ⟨ψ.evalBound, by rintro _ ⟨a, ha, rfl⟩; exact
      (abs_le.mp (ψ.abs_evalMatrix_le_evalBound m (opNorm_finCons_le (fun k ↦ hx k m) ha))).2⟩
    have hbdd_U : BddAbove ((fun q ↦ ψ.evalTracial U
        (Fin.cons q fun k ↦ tracialQuotMk U (x k))) '' {q | ‖q‖ ≤ 1}) :=
      ⟨ψ.evalBound, by rintro _ ⟨q, hq, rfl⟩; exact (abs_le.mp
        (ψ.abs_evalTracial_le_evalBound U
          (norm_finCons_le (norm_tracialQuotMk_le_one U x hx) hq))).2⟩
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [evalTracial] at ha
      obtain ⟨_, ⟨q, hq, rfl⟩, ha_lt⟩ :=
        exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨0, zero_mem_cstarUnitBall U⟩) ha
      obtain ⟨y, hy_op, rfl⟩ := exists_seqMat_opNorm_le_one U hq
      have h_ih := ih (Fin.cons y x) (fun k m ↦ Fin.cases (by simpa using hy_op m)
        (fun j ↦ by simpa using hx j m) k)
      rw [← finCons_tracialQuotMk] at h_ih
      filter_upwards [h_ih.eventually (Ioi_mem_nhds ha_lt)] with m hm
      rw [finCons_seqMat] at hm
      exact hm.trans_le (le_csSup (hbdd_M m) (Set.mem_image_of_mem _ (hy_op m)))
    · rw [evalTracial] at hb
      let ε := (b - SupSet.sSup ((fun q ↦ ψ.evalTracial U
        (Fin.cons q fun k ↦ tracialQuotMk U (x k))) '' {q | ‖q‖ ≤ 1})) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hb)
      have h_ex : ∀ m : ℕ, ∃ a_m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, opNorm a_m ≤ 1 ∧
          (sSup ψ).evalMatrix m (fun k ↦ seqMat (x k) m) - ε ≤
            ψ.evalMatrix m (Fin.cons a_m (fun k ↦ seqMat (x k) m)) := fun m ↦ by
        obtain ⟨_, ⟨a_m, ha_m, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
          (Set.Nonempty.image _ ⟨0, zero_mem_opUnitBall m⟩) (sub_lt_self _ hε)
        exact ⟨a_m, ha_m, hlt.le⟩
      choose a_m ha_op ha_le using h_ex
      let y : MatrixSeqAlg := ofSeqMat a_m ⟨1, ha_op⟩
      have hy_op : ∀ m, opNorm (seqMat y m) ≤ 1 := fun m ↦ by rw [seqMat_ofSeqMat]; exact ha_op m
      have hy_norm : ‖tracialQuotMk U y‖ ≤ 1 :=
        norm_tracialQuotMk_le_one U (fun _ : Fin 1 ↦ y) (fun _ m ↦ hy_op m) 0
      have h_ih := ih (Fin.cons y x) (fun k m ↦ Fin.cases (by simpa using hy_op m)
        (fun j ↦ by simpa using hx j m) k)
      rw [← finCons_tracialQuotMk] at h_ih
      have h_ub := le_csSup hbdd_U (Set.mem_image_of_mem _ hy_norm)
      have h_lt : ψ.evalTracial U (Fin.cons (tracialQuotMk U y)
          (fun k ↦ tracialQuotMk U (x k))) < b - ε := by dsimp [ε] at *; linarith
      filter_upwards [h_ih.eventually (Iio_mem_nhds h_lt)] with m hm
      rw [finCons_seqMat, seqMat_ofSeqMat] at hm; have := ha_le m; linarith
  | @sInf m' ψ ih =>
    have hbdd_M : ∀ m, BddBelow ((fun a ↦ ψ.evalMatrix m (Fin.cons a fun k ↦ seqMat (x k) m)) ''
        {a | opNorm a ≤ 1}) := fun m ↦ ⟨-ψ.evalBound, by rintro _ ⟨a, ha, rfl⟩; exact
      (abs_le.mp (ψ.abs_evalMatrix_le_evalBound m (opNorm_finCons_le (fun k ↦ hx k m) ha))).1⟩
    have hbdd_U : BddBelow ((fun q ↦ ψ.evalTracial U
        (Fin.cons q fun k ↦ tracialQuotMk U (x k))) '' {q | ‖q‖ ≤ 1}) :=
      ⟨-ψ.evalBound, by rintro _ ⟨q, hq, rfl⟩; exact (abs_le.mp
        (ψ.abs_evalTracial_le_evalBound U
          (norm_finCons_le (norm_tracialQuotMk_le_one U x hx) hq))).1⟩
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [evalTracial] at ha
      let ε := (InfSet.sInf ((fun q ↦ ψ.evalTracial U
        (Fin.cons q fun k ↦ tracialQuotMk U (x k))) '' {q | ‖q‖ ≤ 1}) - a) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr ha)
      have h_ex : ∀ m : ℕ, ∃ a_m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, opNorm a_m ≤ 1 ∧
          ψ.evalMatrix m (Fin.cons a_m (fun k ↦ seqMat (x k) m)) ≤
            (sInf ψ).evalMatrix m (fun k ↦ seqMat (x k) m) + ε := fun m ↦ by
        obtain ⟨_, ⟨a_m, ha_m, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
          (Set.Nonempty.image _ ⟨0, zero_mem_opUnitBall m⟩) (lt_add_of_pos_right _ hε)
        exact ⟨a_m, ha_m, hlt.le⟩
      choose a_m ha_op ha_le using h_ex
      let y : MatrixSeqAlg := ofSeqMat a_m ⟨1, ha_op⟩
      have hy_op : ∀ m, opNorm (seqMat y m) ≤ 1 := fun m ↦ by rw [seqMat_ofSeqMat]; exact ha_op m
      have hy_norm : ‖tracialQuotMk U y‖ ≤ 1 :=
        norm_tracialQuotMk_le_one U (fun _ : Fin 1 ↦ y) (fun _ m ↦ hy_op m) 0
      have h_ih := ih (Fin.cons y x) (fun k m ↦ Fin.cases (by simpa using hy_op m)
        (fun j ↦ by simpa using hx j m) k)
      rw [← finCons_tracialQuotMk] at h_ih
      have h_lb := csInf_le hbdd_U (Set.mem_image_of_mem _ hy_norm)
      have h_gt : a + ε < ψ.evalTracial U (Fin.cons (tracialQuotMk U y)
          (fun k ↦ tracialQuotMk U (x k))) := by dsimp [ε] at *; linarith
      filter_upwards [h_ih.eventually (Ioi_mem_nhds h_gt)] with m hm
      rw [finCons_seqMat, seqMat_ofSeqMat] at hm; have := ha_le m; linarith
    · rw [evalTracial] at hb
      obtain ⟨_, ⟨q, hq, rfl⟩, hb_gt⟩ :=
        exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨0, zero_mem_cstarUnitBall U⟩) hb
      obtain ⟨y, hy_op, rfl⟩ := exists_seqMat_opNorm_le_one U hq
      have h_ih := ih (Fin.cons y x) (fun k m ↦ Fin.cases (by simpa using hy_op m)
        (fun j ↦ by simpa using hx j m) k)
      rw [← finCons_tracialQuotMk] at h_ih
      filter_upwards [h_ih.eventually (Iio_mem_nhds hb_gt)] with m hm
      rw [finCons_seqMat] at hm
      exact (csInf_le (hbdd_M m) (Set.mem_image_of_mem _ (hy_op m))).trans_lt hm

/-- **Continuous Łoś's Theorem for `TracialMatrixUltraproduct` (formula equality form)**. -/
theorem eval_tracialUltraproduct (U : Ultrafilter ℕ) {n : ℕ}
    (φ : TracialMatrixFormula n) (x : Fin n → MatrixSeqAlg)
    (hx : ∀ k m, opNorm (seqMat (x k) m) ≤ 1) :
    φ.evalTracial U (fun k ↦ tracialQuotMk U (x k)) =
      limUnder (U : Filter ℕ) (fun m ↦ φ.evalMatrix m (fun k ↦ seqMat (x k) m)) :=
  (φ.tendsto_eval_tracialUltraproduct U x hx).limUnder_eq.symm

end TracialMatrixFormula

namespace TracialMatrixSentence

/-- Evaluate a continuous tracial sentence `σ` on `Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ`. -/
@[expose] def evalMatrix (σ : TracialMatrixSentence) (m : ℕ) : ℝ :=
  TracialMatrixFormula.evalMatrix σ m Fin.elim0

/-- Evaluate a continuous tracial sentence `σ` on `TracialMatrixUltraproduct U`. -/
@[expose] def evalTracial (σ : TracialMatrixSentence) (U : Ultrafilter ℕ) : ℝ :=
  TracialMatrixFormula.evalTracial σ U Fin.elim0

/-- **Continuous Łoś's Theorem for tracial matrix sentences (convergence form)**. -/
theorem tendsto_eval_tracialUltraproduct (U : Ultrafilter ℕ) (σ : TracialMatrixSentence) :
    Tendsto (fun m ↦ σ.evalMatrix m) U (nhds (σ.evalTracial U)) := by
  have h1 : (fun k : Fin 0 ↦ tracialQuotMk U (Fin.elim0 k)) =
      (Fin.elim0 : Fin 0 → TracialMatrixUltraproduct U) := funext fun k ↦ k.elim0
  have h2 : (fun m ↦ TracialMatrixFormula.evalMatrix σ m
      (fun k : Fin 0 ↦ seqMat ((Fin.elim0 : Fin 0 → MatrixSeqAlg) k) m)) =
      fun m ↦ σ.evalMatrix m := by
    ext m; rw [evalMatrix]; congr 1; funext k; exact k.elim0
  simpa only [evalTracial, h1, h2] using
    TracialMatrixFormula.tendsto_eval_tracialUltraproduct U σ Fin.elim0 (fun k ↦ k.elim0)

/-- **Continuous Łoś's Theorem for tracial matrix sentences**:
`σ.evalTracial U = lim_{m → U} σ.evalMatrix m`. -/
theorem eval_tracialUltraproduct (U : Ultrafilter ℕ) (σ : TracialMatrixSentence) :
    σ.evalTracial U = limUnder (U : Filter ℕ) (fun m ↦ σ.evalMatrix m) :=
  (σ.tendsto_eval_tracialUltraproduct U).limUnder_eq.symm

end TracialMatrixSentence

end ContinuousLos

end Papers.arxiv_2511_07456
