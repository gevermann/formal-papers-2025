module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.JordanNormalForm.Canonical
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2506_15336.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Normal Forms, Bounded Trace Criterion, and Degree `≠ 3` `c`-Reversibility in `SL(4, ℂ)`

This module formalizes the characteristic polynomial coefficient formulas, the bounded trace
sequence criterion, and Parts (1) and (2) of Theorem `\label{CT}` (`main.tex` lines 169–188 and
685–737) of Krishnendu Gongopadhyay and Rahul Mondal, *Conjugate Reversibility in Complex Special
Linear Groups* (`arXiv:2506.15336`, `main.tex`), together with the
Jordan partition identities and block-diagonal normal-form constructors used for the degree-`3`
classification in `SL4Characterization.lean`. All declarations are isolated inside
`namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Characteristic polynomial coefficients and `c`-reciprocity in `SL(4, ℂ)`**:
  - `charpolyCoeff3`, `charpolyCoeff3_def`, `charpolyCoeff2`, `charpolyCoeff2_def`,
    `charpolyCoeff1`, `charpolyCoeff1_def`, `charpolyCoeff3_eq_trace`,
    `sl4_charpoly_eq`, `isCReversible_iff_jordanBlocks_map`, `IsCReversible.charpoly_isCReciprocal`,
    `sl4_charpoly_isCReciprocal_iff`, `not_charpoly_isCReciprocal_of_coeff_ne`,
    `not_isCReversible_of_coeff_ne`.
- **Bounded trace sequence and eigenvalue modulus characterization**:
  - `HasBoundedTraceSeq`, `hasBoundedTraceSeq_def`,
    `hasBoundedTraceSeq_iff_forall_root_norm_eq_one`.
- **Theorem `\label{CT}` Parts (1) and (2) and Jordan normal form builders**:
  - `sl4_isCReversible_of_hasBoundedTraceSeq` (part 1: bounded trace sequence),
  - `minpoly_natDegree_eq_sum_fold_max`, `sum_jordanPartitionAt_eq_four`,
    `rootMultiplicity_charpoly_eq_sum_jordanPartitionAt`,
  - `sl4_isCReversible_of_not_hasBoundedTraceSeq_of_minpoly_natDegree_ne_three` (part 2:
    unbounded trace sequence and minimal polynomial degree `≠ 3`),
  - `sl4FromBlocks`, `jordanBlocks_sl4FromBlocks`.

## Source correspondence

- Section 1 & Section 4, Theorem `\label{CT}` (`lines 169–188, 685–737`):
  - Characteristic polynomial expansion (`lines 170–173`): `charpolyCoeff3`, `charpolyCoeff2`,
    `charpolyCoeff1`, `charpolyCoeff3_eq_trace`, `sl4_charpoly_eq`.
  - Necessary condition (`lines 174–178, 686`): `not_charpoly_isCReciprocal_of_coeff_ne`,
    `not_isCReversible_of_coeff_ne`.
  - Part (1) (`lines 184, 689–690`): `HasBoundedTraceSeq`,
    `hasBoundedTraceSeq_iff_forall_root_norm_eq_one`, `sl4_isCReversible_of_hasBoundedTraceSeq`.
  - Part (2) (`lines 186, 691–737`):
    `sl4_isCReversible_of_not_hasBoundedTraceSeq_of_minpoly_natDegree_ne_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Polynomial Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups Polynomial

/-! ### 1. Characteristic polynomial coefficients and `c`-reciprocity in `SL(4, ℂ)` -/

/-- The negated degree-`3` coefficient `c₃` of the characteristic polynomial
`x⁴ - c₃ x³ + c₂ x² - c₁ x + 1` of `A : SL(4, ℂ)`. -/
noncomputable def charpolyCoeff3 (A : SL(4, ℂ)) : ℂ :=
  -((A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 3)

/-- Definitional expansion of `charpolyCoeff3`. -/
theorem charpolyCoeff3_def (A : SL(4, ℂ)) :
    charpolyCoeff3 A = -((A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 3) :=
  rfl

/-- The degree-`2` coefficient `c₂` of the characteristic polynomial
`x⁴ - c₃ x³ + c₂ x² - c₁ x + 1` of `A : SL(4, ℂ)`. -/
noncomputable def charpolyCoeff2 (A : SL(4, ℂ)) : ℂ :=
  (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 2

/-- Definitional expansion of `charpolyCoeff2`. -/
theorem charpolyCoeff2_def (A : SL(4, ℂ)) :
    charpolyCoeff2 A = (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 2 :=
  rfl

/-- The negated degree-`1` coefficient `c₁` of the characteristic polynomial
`x⁴ - c₃ x³ + c₂ x² - c₁ x + 1` of `A : SL(4, ℂ)`. -/
noncomputable def charpolyCoeff1 (A : SL(4, ℂ)) : ℂ :=
  -((A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 1)

/-- Definitional expansion of `charpolyCoeff1`. -/
theorem charpolyCoeff1_def (A : SL(4, ℂ)) :
    charpolyCoeff1 A = -((A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 1) :=
  rfl

/-- For `A : SL(4, ℂ)`, `charpolyCoeff3 A` equals `A.trace`. -/
theorem charpolyCoeff3_eq_trace (A : SL(4, ℂ)) :
    charpolyCoeff3 A = (A : Matrix (Fin 4) (Fin 4) ℂ).trace := by
  rw [charpolyCoeff3, Matrix.trace_eq_neg_charpoly_coeff]
  rfl

private lemma charpoly_coeff_zero_sl4 (A : SL(4, ℂ)) :
    (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 0 = 1 := by
  have hdet := Matrix.det_eq_sign_charpoly_coeff (A : Matrix (Fin 4) (Fin 4) ℂ)
  rw [A.det_coe, Fintype.card_fin] at hdet
  norm_num at hdet
  exact hdet.symm

/-- Expansion of the characteristic polynomial of `A : SL(4, ℂ)` as
`X ^ 4 - C (charpolyCoeff3 A) * X ^ 3 + C (charpolyCoeff2 A) * X ^ 2 -
C (charpolyCoeff1 A) * X + 1`. -/
theorem sl4_charpoly_eq (A : SL(4, ℂ)) :
    (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly =
      X ^ 4 - C (charpolyCoeff3 A) * X ^ 3 + C (charpolyCoeff2 A) * X ^ 2 -
        C (charpolyCoeff1 A) * X + 1 := by
  have hdeg : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc4 : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 4 = 1 := by
    have h := (Matrix.charpoly_monic (A : Matrix (Fin 4) (Fin 4) ℂ)).coeff_natDegree
    rwa [hdeg] at h
  ext k
  rcases lt_or_ge k 5 with hk | hk
  · interval_cases k
    · simp [charpoly_coeff_zero_sl4 A]
    · simp [Polynomial.coeff_one, charpolyCoeff1]
    · simp [Polynomial.coeff_one, charpolyCoeff2]
    · simp [Polynomial.coeff_one, charpolyCoeff3]
    · simp [Polynomial.coeff_one, hc4]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk)]
    have hdegR :
        (X ^ 4 - C (charpolyCoeff3 A) * X ^ 3 + C (charpolyCoeff2 A) * X ^ 2 -
          C (charpolyCoeff1 A) * X + (1 : ℂ[X])).natDegree ≤ 4 := by compute_degree!
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegR.trans_lt hk)]

private lemma coe_inv_map_starRingEnd {n : ℕ} (A : SL(n, ℂ)) :
    (((map (starRingEnd ℂ) A)⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
      ((A : Matrix (Fin n) (Fin n) ℂ).map star)⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv (A := (A : Matrix (Fin n) (Fin n) ℂ).map star)
    (B := (((map (starRingEnd ℂ) A)⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ)) ?_
  have hmul : (((map (starRingEnd ℂ) A)⁻¹ * map (starRingEnd ℂ) A : SL(n, ℂ)) :
      Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [inv_mul_cancel]
    rfl
  exact hmul

/-- An element `A : SL(n, ℂ)` is `c`-reversible if and only if its canonical Jordan block
multiset is invariant under `(μ, m) ↦ ((star μ)⁻¹, m)`. -/
theorem isCReversible_iff_jordanBlocks_map {n : ℕ} (A : SL(n, ℂ)) :
    IsCReversible A ↔
      (Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ))).map
        (fun p ↦ ((star p.1)⁻¹, p.2)) =
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) := by
  have hdet : IsUnit (A : Matrix (Fin n) (Fin n) ℂ).det := by rw [A.det_coe]; exact isUnit_one
  rw [isCReversible_def]
  have hex_iff :
      (∃ h : SL(n, ℂ), h * A * h⁻¹ = (map (starRingEnd ℂ) A)⁻¹) ↔
        ∃ h : SL(n, ℂ),
          (h : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) *
            ((h⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
            ((A : Matrix (Fin n) (Fin n) ℂ).map star)⁻¹ := by
    refine exists_congr fun h ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have h1 := congrArg (fun g : SL(n, ℂ) ↦ (g : Matrix (Fin n) (Fin n) ℂ)) heq
      rwa [coe_inv_map_starRingEnd] at h1
    · rw [← coe_inv_map_starRingEnd] at heq
      exact Subtype.ext heq
  rw [hex_iff, Matrix.exists_sl_conj_eq_iff_jordanBlocks_eq,
    Matrix.jordanBlocks_toLin'_inv_star_map hdet, eq_comm]

private lemma roots_X_sub_C_pow' (a : ℂ) (m : ℕ) :
    ((X - C a) ^ m).roots = Multiset.replicate m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',
      Polynomial.roots_mul (((monic_X_sub_C a).mul ((monic_X_sub_C a).pow m)).ne_zero),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add, Multiset.replicate_succ]

/-- The characteristic polynomial of any `c`-reversible element of `SL(n, ℂ)` is `c`-reciprocal. -/
theorem IsCReversible.charpoly_isCReciprocal {n : ℕ} {A : SL(n, ℂ)} (hA : IsCReversible A) :
    IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly := by
  classical
  let M : Matrix (Fin n) (Fin n) ℂ := (A : Matrix (Fin n) (Fin n) ℂ)
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  have hchar_ne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have heval0 : M.charpoly.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hdet := Matrix.det_eq_sign_charpoly_coeff M
    rw [A.det_coe] at hdet; intro h0; rw [h0, mul_zero] at hdet; exact one_ne_zero hdet
  have hjb_eq : f.jordanBlocks.map (fun p : ℂ × ℕ ↦ ((star p.1)⁻¹, p.2)) = f.jordanBlocks :=
    (isCReversible_iff_jordanBlocks_map A).mp hA
  have hchar_prod :
      M.charpoly = (f.jordanBlocks.map fun p : ℂ × ℕ ↦ (X - C p.1) ^ p.2).prod := by
    rw [← Matrix.charpoly_toLin']
    exact Module.End.charpoly_eq_prod_jordanBlocks (Module.End.iSup_maxGenEigenspace_eq_top f)
  have hroots_eq :
      M.charpoly.roots = f.jordanBlocks.bind fun p : ℂ × ℕ ↦ Multiset.replicate p.2 p.1 := by
    rw [hchar_prod]
    induction f.jordanBlocks using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      have hp_ne : (X - C p.1) ^ p.2 ≠ 0 := ((monic_X_sub_C p.1).pow p.2).ne_zero
      have hs_ne : (s.map fun q : ℂ × ℕ ↦ (X - C q.1) ^ q.2).prod ≠ 0 := by
        refine Multiset.prod_ne_zero fun hq ↦ ?_
        obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hq
        exact ((monic_X_sub_C r.1).pow r.2).ne_zero hr
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul (mul_ne_zero hp_ne hs_ne),
        roots_X_sub_C_pow', ih, Multiset.cons_bind]
  rw [isCReciprocal_iff_roots hchar_ne]
  refine ⟨heval0, ?_⟩
  conv_lhs => rw [hroots_eq, ← hjb_eq]
  rw [hroots_eq, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun p _ ↦ by simp [Multiset.map_replicate]

/-- For `A : SL(4, ℂ)`, `A.charpoly` is `c`-reciprocal if and only if `c₃ = star c₁` and
`c₂.im = 0`. -/
theorem sl4_charpoly_isCReciprocal_iff (A : SL(4, ℂ)) :
    IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly ↔
      charpolyCoeff3 A = star (charpolyCoeff1 A) ∧ (charpolyCoeff2 A).im = 0 := by
  rw [charpoly_isCReciprocal_iff_coeff A]
  have hdeg : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc4 : (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 4 = 1 := by
    have h := (Matrix.charpoly_monic (A : Matrix (Fin 4) (Fin 4) ℂ)).coeff_natDegree
    rwa [hdeg] at h
  have h13 :
      (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 3 =
          star ((A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 1) ↔
        charpolyCoeff3 A = star (charpolyCoeff1 A) := by
    simp only [charpolyCoeff3, charpolyCoeff1, star_neg, neg_inj]
  have h2 :
      (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 2 =
          star ((A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.coeff 2) ↔
        (charpolyCoeff2 A).im = 0 := by
    rw [eq_comm, ← starRingEnd_apply, Complex.conj_eq_iff_im]; rfl
  constructor
  · intro h
    have h3 := h 3 (by decide)
    have h2' := h 2 (by decide)
    norm_num at h3 h2'
    exact ⟨h13.mp h3, h2.mp h2'⟩
  · rintro ⟨h31, h20⟩ i hi
    interval_cases i
    · rw [charpoly_coeff_zero_sl4 A, hc4]; norm_num
    · have h1 := congrArg star (h13.mpr h31)
      rw [star_star] at h1
      norm_num
      exact h1.symm
    · norm_num
      exact h2.mpr h20
    · norm_num
      exact h13.mpr h31
    · rw [hc4, charpoly_coeff_zero_sl4 A]; norm_num

/-- If `c₃ ≠ star c₁` or `c₂.im ≠ 0`, then `A.charpoly` is not `c`-reciprocal. -/
theorem not_charpoly_isCReciprocal_of_coeff_ne (A : SL(4, ℂ))
    (h : charpolyCoeff3 A ≠ star (charpolyCoeff1 A) ∨ (charpolyCoeff2 A).im ≠ 0) :
    ¬ IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly := by
  rw [sl4_charpoly_isCReciprocal_iff]
  rintro ⟨h31, h20⟩; rcases h with hne | hne; exacts [hne h31, hne h20]

/-- If `c₃ ≠ star c₁` or `c₂.im ≠ 0`, then `A : SL(4, ℂ)` is not `c`-reversible. -/
theorem not_isCReversible_of_coeff_ne (A : SL(4, ℂ))
    (h : charpolyCoeff3 A ≠ star (charpolyCoeff1 A) ∨ (charpolyCoeff2 A).im ≠ 0) :
    ¬ IsCReversible A :=
  fun hrev ↦ not_charpoly_isCReciprocal_of_coeff_ne A h hrev.charpoly_isCReciprocal

/-! ### 2. Bounded trace sequence and unit-modulus eigenvalues -/

/-- The trace sequence `{tr(Aⁿ)}_{n ∈ ℕ}` of `A : SL(4, ℂ)` is bounded in `ℂ`. -/
def HasBoundedTraceSeq (A : SL(4, ℂ)) : Prop :=
  Bornology.IsBounded
    (Set.range fun n : ℕ ↦ ((A ^ n : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ).trace)

/-- Definitional characterization of `HasBoundedTraceSeq`. -/
theorem hasBoundedTraceSeq_def (A : SL(4, ℂ)) :
    HasBoundedTraceSeq A ↔
      Bornology.IsBounded
        (Set.range fun n : ℕ ↦ ((A ^ n : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ).trace) :=
  Iff.rfl

private lemma blockTriangular_jordanBlockDirectSum_reindex {blocks : List (ℂ × ℕ)}
    (hsum : (blocks.map Prod.snd).sum = 4) :
    ((Matrix.jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum)).BlockTriangular
      id := by
  intro i j hij
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.jordanBlockDirectSum_apply]
  obtain ⟨⟨k, a⟩, hp⟩ := (Matrix.jordanListEquiv blocks).surjective ((finCongr hsum).symm i)
  obtain ⟨⟨k', b⟩, hq⟩ := (Matrix.jordanListEquiv blocks).surjective ((finCongr hsum).symm j)
  have hsymm_i : (Matrix.jordanListEquiv blocks).symm ((finCongr hsum).symm i) = ⟨k, a⟩ :=
    (Matrix.jordanListEquiv blocks).symm_apply_eq.mpr hp.symm
  have hsymm_j : (Matrix.jordanListEquiv blocks).symm ((finCongr hsum).symm j) = ⟨k', b⟩ :=
    (Matrix.jordanListEquiv blocks).symm_apply_eq.mpr hq.symm
  rw [hsymm_i, hsymm_j]
  by_cases hkk' : k = k'
  · subst hkk'
    rw [Matrix.blockDiagonal'_apply_eq]
    refine Matrix.blockTriangular_jordanFormBlock _ _ ?_
    have hi : (i : ℕ) = (∑ r : Fin k, blocks[r.1].2) + a := by
      have h1 := congrArg Fin.val hp
      rw [Matrix.jordanListEquiv_apply] at h1
      simpa using h1.symm
    have hj : (j : ℕ) = (∑ r : Fin k, blocks[r.1].2) + b := by
      have h1 := congrArg Fin.val hq
      rw [Matrix.jordanListEquiv_apply] at h1
      simpa using h1.symm
    have hlt : (j : ℕ) < (i : ℕ) := hij
    change (b : ℕ) < (a : ℕ)
    omega
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hkk'

private lemma blockTriangular_pow_diag {T : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : T.BlockTriangular id) (n : ℕ) :
    (T ^ n).BlockTriangular id ∧ ∀ i : Fin 4, (T ^ n) i i = (T i i) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun i j hij ↦ ?_, fun _ ↦ by simp⟩
    have hne : i ≠ j := ne_of_gt hij
    rw [pow_zero, Matrix.one_apply_ne hne]
  | succ n ih =>
    obtain ⟨hTn_tri, hTn_diag⟩ := ih
    rw [pow_succ]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k < i
      · rw [hTn_tri hki, zero_mul]
      · rw [hT (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hTn_diag, pow_succ]
      · intro k _ hki
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · rw [hTn_tri hlt, zero_mul]
        · exact absurd rfl hki
        · rw [hT hgt, mul_zero]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma exists_eigenvalue_tuple_trace_pow (A : SL(4, ℂ)) :
    ∃ ev : Fin 4 → ℂ,
      (∏ i : Fin 4, ev i) = 1 ∧
      (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.roots = Finset.univ.val.map ev ∧
      ∀ n : ℕ, ((A ^ n : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ).trace = ∑ i : Fin 4, (ev i) ^ n := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := (A : Matrix (Fin 4) (Fin 4) ℂ)
  obtain ⟨blocks, -, -, hsum, g, hconj⟩ := Matrix.exists_jordanBlockDirectSum_conj_of_isAlgClosed M
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    (Matrix.jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum)
  let P : Matrix (Fin 4) (Fin 4) ℂ := (g : Matrix (Fin 4) (Fin 4) ℂ)
  let Pinv : Matrix (Fin 4) (Fin 4) ℂ := ((g⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ)
  have hPPinv : P * Pinv = 1 := congrArg Units.val (mul_inv_cancel g)
  have hPinvP : Pinv * P = 1 := congrArg Units.val (inv_mul_cancel g)
  have hconj' : P * M * Pinv = D := by
    dsimp only [P, Pinv, D]
    rwa [Matrix.GeneralLinearGroup.coe_inv]
  have hM_eq : M = Pinv * D * P := by
    calc M = (Pinv * P) * M * (Pinv * P) := by rw [hPinvP, Matrix.one_mul, Matrix.mul_one]
      _ = Pinv * (P * M * Pinv) * P := by simp only [Matrix.mul_assoc]
      _ = Pinv * D * P := by rw [hconj']
  have hD_tri : D.BlockTriangular id := blockTriangular_jordanBlockDirectSum_reindex hsum
  refine ⟨fun i ↦ D i i, ?_, ?_, fun n ↦ ?_⟩
  · rw [← Matrix.det_of_isUpperTriangular hD_tri]
    have hdetD : D.det = M.det := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_mul, mul_comm (Pinv.det * D.det), ← mul_assoc,
        ← Matrix.det_mul, hPPinv, Matrix.det_one, one_mul]
    rw [hdetD, A.det_coe]
  · have hchar : M.charpoly = D.charpoly := by
      rw [hM_eq, Matrix.charpoly_mul_comm (Pinv * D) P, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    rw [hchar, Matrix.charpoly_of_isUpperTriangular D hD_tri,
      Polynomial.roots_prod_X_sub_C_map Finset.univ (fun i : Fin 4 ↦ D i i)]
  · have hcoe_pow : ∀ k : ℕ, ((A ^ k : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ) = M ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (· * M) ih
    have hMn : M ^ n = Pinv * D ^ n * P := by
      induction n with
      | zero => simp [hPinvP]
      | succ n ih =>
        calc M ^ (n + 1) = M ^ n * M := pow_succ M n
          _ = (Pinv * D ^ n * P) * (Pinv * D * P) := by rw [ih, hM_eq]
          _ = Pinv * D ^ n * (P * Pinv) * D * P := by simp only [Matrix.mul_assoc]
          _ = Pinv * (D ^ n * D) * P := by rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Pinv * D ^ (n + 1) * P := by rw [← pow_succ]
    rw [hcoe_pow n, hMn, Matrix.trace_mul_cycle Pinv (D ^ n) P, hPPinv, Matrix.one_mul,
      Matrix.trace]
    simp only [Matrix.diag_apply, (blockTriangular_pow_diag hD_tri n).2]

private lemma unbounded_power_sum_of_exists_norm_gt_one {ev : Fin 4 → ℂ}
    (hgt : ∃ i₀ : Fin 4, 1 < ‖ev i₀‖) :
    ¬ Bornology.IsBounded (Set.range fun n : ℕ ↦ ∑ i : Fin 4, (ev i) ^ n) := by
  classical
  intro hbdd
  obtain ⟨B, hB0, hB⟩ := hbdd.exists_pos_norm_le
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ ‖ev i‖)
  obtain ⟨i₀, hi₀⟩ := hgt
  have hR_gt : 1 < R :=
    lt_of_lt_of_le hi₀ (Finset.le_sup' (fun i : Fin 4 ↦ ‖ev i‖) (Finset.mem_univ i₀))
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt
  let S : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ ‖ev i‖ = R)
  obtain ⟨imax, _, himax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 4 ↦ ‖ev i‖)
  have hS_ne : S.Nonempty := ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ imax, himax.symm⟩⟩
  let u : Fin 4 → ℂ := fun i ↦ ev i / (R : ℂ)
  have hu_norm : ∀ i ∈ S, ‖u i‖ = 1 := fun i hi ↦ by
    have hnorm : ‖ev i‖ = R := (Finset.mem_filter.mp hi).2
    simp only [u, norm_div, hnorm, Complex.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
  let p : ℕ → ℂ := fun m ↦ ∑ i ∈ S, (u i) ^ m
  have hex_tail : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i ∈ Finset.univ \ S, ‖u i‖ ^ n ≤ 1 / 16 := by
    have hq_lt : ∀ i ∈ Finset.univ \ S, ‖u i‖ < 1 := fun i hi ↦ by
      have hnotS : ‖ev i‖ ≠ R := fun heq ↦
        (Finset.mem_filter.not.mp (Finset.mem_sdiff.mp hi).2) ⟨Finset.mem_univ i, heq⟩
      have hlt : ‖ev i‖ < R :=
        lt_of_le_of_ne (Finset.le_sup' (fun j : Fin 4 ↦ ‖ev j‖) (Finset.mem_univ i)) hnotS
      simp only [u, norm_div, Complex.norm_of_nonneg hR_pos.le]
      exact (div_lt_one hR_pos).mpr hlt
    have hex_i :
        ∀ i : Fin 4, ∃ N : ℕ, i ∈ Finset.univ \ S → ∀ n ≥ N, ‖u i‖ ^ n ≤ 1 / 16 := fun i ↦ by
      by_cases hi : i ∈ Finset.univ \ S
      · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 16) (hq_lt i hi)
        exact ⟨N, fun _ n hn ↦
          (pow_le_pow_of_le_one (norm_nonneg _) (hq_lt i hi).le hn).trans hN.le⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose Ni hNi using hex_i
    exact ⟨Finset.univ.sup Ni, fun n hn i hi ↦
      hNi i hi n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩
  obtain ⟨N₀, hN₀⟩ := hex_tail
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0 : ℝ) < 1 / (16 * (B + 1))) (inv_lt_one_of_one_lt₀ hR_gt)
  let M₀ : ℕ := max N₀ N₁
  have hp_small : ∀ n ≥ M₀, ‖p n‖ ^ 2 ≤ 1 / 4 := fun n hn ↦ by
    have hsplit :
        p n = (∑ i : Fin 4, (ev i) ^ n) / ((R : ℂ) ^ n) - ∑ i ∈ Finset.univ \ S, (u i) ^ n := by
      have hsum_all :
          (∑ i : Fin 4, (u i) ^ n) = (∑ i : Fin 4, (ev i) ^ n) / ((R : ℂ) ^ n) := by
        simp only [u, div_pow, ← Finset.sum_div]
      rw [← hsum_all, ← Finset.sum_sdiff (Finset.subset_univ S)]; ring
    have hterm1 : ‖(∑ i : Fin 4, (ev i) ^ n) / ((R : ℂ) ^ n)‖ ≤ 1 / 16 := by
      rw [norm_div, norm_pow, Complex.norm_of_nonneg hR_pos.le, div_eq_mul_inv, ← inv_pow]
      have hpow_le : (R⁻¹) ^ n ≤ (R⁻¹) ^ N₁ :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hR_pos.le) (inv_lt_one_of_one_lt₀ hR_gt).le
          ((le_max_right N₀ N₁).trans hn)
      calc ‖∑ i : Fin 4, (ev i) ^ n‖ * (R⁻¹) ^ n ≤ B * (R⁻¹) ^ N₁ :=
            mul_le_mul (hB _ ⟨n, rfl⟩) hpow_le (pow_nonneg (inv_nonneg.mpr hR_pos.le) _) hB0.le
        _ ≤ (B + 1) * (1 / (16 * (B + 1))) :=
            mul_le_mul (by linarith) hN₁.le (pow_nonneg (inv_nonneg.mpr hR_pos.le) _) (by linarith)
        _ = 1 / 16 := by field_simp
    have hterm2 : ‖∑ i ∈ Finset.univ \ S, (u i) ^ n‖ ≤ 4 / 16 := by
      calc ‖∑ i ∈ Finset.univ \ S, (u i) ^ n‖ ≤ ∑ i ∈ Finset.univ \ S, ‖(u i) ^ n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.univ \ S, (1 / 16 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
            rw [norm_pow]; exact hN₀ n ((le_max_left N₀ N₁).trans hn) i hi
        _ = ((Finset.univ \ S).card : ℝ) * (1 / 16) := by simp
        _ ≤ 4 * (1 / 16) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp)))
            (by norm_num)
        _ = 4 / 16 := by ring
    have hpn : ‖p n‖ ≤ 5 / 16 :=
      hsplit ▸ (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (p n)]
  let C : ℝ :=
    ∑ i ∈ S, ∑ j ∈ S.erase i, if u i * star (u j) = 1 then 0 else 2 / ‖1 - u i * star (u j)‖
  have hC0 : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  have hlow : ∀ N : ℕ, (N : ℝ) - C ≤ ∑ m ∈ Finset.range N, ‖p m‖ ^ 2 := fun N ↦ by
    have hsq : ∀ m : ℕ, ‖p m‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, ((u i * star (u j)) ^ m).re := fun m ↦ by
      have h1 : ((‖p m‖ ^ 2 : ℝ) : ℂ) = p m * star (p m) := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at h2
      rw [h2]
      dsimp only [p]
      simp only [star_sum, star_pow, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, ← mul_pow]
      exact Finset.sum_comm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : (∑ i ∈ S, ∑ m ∈ Finset.range N, ∑ j ∈ S, ((u i * star (u j)) ^ m).re) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ m ∈ Finset.range N, ((u i * star (u j)) ^ m).re :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap]
    have hper_i : ∀ i ∈ S, (N : ℝ) - (∑ j ∈ S.erase i,
        if u i * star (u j) = 1 then 0 else 2 / ‖1 - u i * star (u j)‖) ≤
        ∑ j ∈ S, ∑ m ∈ Finset.range N, ((u i * star (u j)) ^ m).re := fun i hi ↦ by
      rw [← Finset.add_sum_erase S _ hi]
      have hui : u i * star (u i) = 1 := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i hi]; simp
      have hdiag : (∑ m ∈ Finset.range N, ((u i * star (u i)) ^ m).re) = N := by
        simp only [← starRingEnd_apply] at hui; simp [hui]
      rw [hdiag, sub_eq_add_neg, add_le_add_iff_left, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      set w : ℂ := u i * star (u j)
      have hw_norm : ‖w‖ = 1 := by
        simp [w, hu_norm i hi, hu_norm j (Finset.mem_of_mem_erase hj)]
      by_cases hw1 : w = 1
      · simp [hw1]
      · rw [ite_eq_right hw1]
        have hgeom : ‖∑ m ∈ Finset.range N, w ^ m‖ ≤ 2 / ‖1 - w‖ := by
          have hmul : (1 - w) * ∑ m ∈ Finset.range N, w ^ m = 1 - w ^ N := by
            rw [mul_comm]; exact geom_sum_mul_neg w N
          have h1w : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
          rw [le_div_iff₀' (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1w)), ← norm_mul, hmul]
          calc ‖1 - w ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ N‖ := norm_sub_le _ _
            _ = 2 := by simp [hw_norm]; norm_num
        rw [← Complex.re_sum]
        linarith [neg_abs_le (∑ m ∈ Finset.range N, w ^ m).re,
          Complex.abs_re_le_norm (∑ m ∈ Finset.range N, w ^ m)]
    calc (N : ℝ) - C ≤ (S.card : ℝ) * N - ∑ i ∈ S, ∑ j ∈ S.erase i,
          if u i * star (u j) = 1 then 0 else 2 / ‖1 - u i * star (u j)‖ := by
          have hcard1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hS_ne.card_pos; nlinarith
      _ = ∑ i ∈ S, ((N : ℝ) - ∑ j ∈ S.erase i,
          if u i * star (u j) = 1 then 0 else 2 / ‖1 - u i * star (u j)‖) := by
          simp [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ m ∈ Finset.range N, ((u i * star (u j)) ^ m).re :=
          Finset.sum_le_sum hper_i
  let K : ℝ := ∑ m ∈ Finset.range M₀, ‖p m‖ ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (M₀ + 4 * (C + K))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hN_real : (M₀ : ℝ) ≤ (N : ℝ) := by linarith
  have hN_ge : M₀ ≤ N := by exact_mod_cast hN_real
  have hup : ∑ m ∈ Finset.range N, ‖p m‖ ^ 2 ≤ K + (N : ℝ) * (1 / 4) := by
    rw [← Finset.sum_range_add_sum_Ico _ hN_ge]
    have htail : ∑ m ∈ Finset.Ico M₀ N, ‖p m‖ ^ 2 ≤ (N : ℝ) * (1 / 4) := by
      calc ∑ m ∈ Finset.Ico M₀ N, ‖p m‖ ^ 2 ≤ ∑ _m ∈ Finset.Ico M₀ N, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun m hm ↦ hp_small m (Finset.mem_Ico.mp hm).1
        _ = ((N - M₀ : ℕ) : ℝ) * (1 / 4) := by simp
        _ ≤ (N : ℝ) * (1 / 4) := by gcongr; exact Nat.sub_le N M₀
    linarith
  have hlowN := hlow N
  linarith

/-- For `A : SL(4, ℂ)`, the trace sequence `{tr(Aⁿ)}_{n ∈ ℕ}` is bounded if and only if every
eigenvalue of `A` lies on the unit circle. -/
theorem hasBoundedTraceSeq_iff_forall_root_norm_eq_one (A : SL(4, ℂ)) :
    HasBoundedTraceSeq A ↔
      ∀ μ ∈ (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.roots, ‖μ‖ = 1 := by
  obtain ⟨ev, hprod, hroots, htr⟩ := exists_eigenvalue_tuple_trace_pow A
  rw [hasBoundedTraceSeq_def, hroots]
  simp_rw [htr, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hbdd
    by_contra! hnot; obtain ⟨i₁, hi₁⟩ := hnot
    refine unbounded_power_sum_of_exists_norm_gt_one ?_ hbdd
    by_contra! hle
    have hprod_norm : (∏ i : Fin 4, ‖ev i‖) = 1 := by rw [← norm_prod, hprod, norm_one]
    have hlt_one : ∏ i : Fin 4, ‖ev i‖ < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
      have hrest_le : ∏ i ∈ Finset.univ.erase i₁, ‖ev i‖ ≤ 1 := by
        induction (Finset.univ.erase i₁) using Finset.induction_on with
        | empty => simp
        | @insert j T hj ih =>
          rw [Finset.prod_insert hj]
          have hposT : 0 ≤ ∏ k ∈ T, ‖ev k‖ := Finset.prod_nonneg fun k _ ↦ norm_nonneg _
          have hj1 := hle j
          nlinarith [norm_nonneg (ev j)]
      have hi₁_lt : ‖ev i₁‖ < 1 := lt_of_le_of_ne (hle i₁) hi₁
      have hprod_nonneg : 0 ≤ ∏ x ∈ Finset.univ.erase i₁, ‖ev x‖ :=
        Finset.prod_nonneg fun x _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (ev i₁), hi₁_lt, hrest_le, hprod_nonneg]
    linarith
  · intro hun
    refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖∑ i : Fin 4, (ev i) ^ n‖ ≤ ∑ i : Fin 4, ‖(ev i) ^ n‖ := norm_sum_le _ _
      _ = 4 := by simp [hun]

/-! ### 3. Theorem `\label{CT}` (1)–(2) and Jordan block normal form helpers -/

private lemma star_inv_eq_self_of_norm_eq_one {z : ℂ} (hn : ‖z‖ = 1) :
    (star z)⁻¹ = z := by
  have h1 : star z * z = 1 := by
    rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  exact (eq_inv_of_mul_eq_one_right h1).symm

private lemma norm_eq_one_of_star_inv_eq_self {z : ℂ} (hz : z ≠ 0) (h : (star z)⁻¹ = z) :
    ‖z‖ = 1 := by
  have h1 : z * star z = 1 := by nth_rw 1 [← h]; exact inv_mul_cancel₀ (star_ne_zero.mpr hz)
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have hsq : (‖z‖ : ℝ) ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg z]

private lemma star_inv_invol (z : ℂ) : (star (star z)⁻¹)⁻¹ = z := by simp [star_inv₀]

/-- **Theorem `\label{CT}` (1)** (`main.tex` lines 184, 689–690): if `c₃ = star c₁`, `c₂ ∈ ℝ`,
and the trace sequence `{tr(Aⁿ)}` is bounded, then `A : SL(4, ℂ)` is `c`-reversible. -/
theorem sl4_isCReversible_of_hasBoundedTraceSeq (A : SL(4, ℂ))
    (_hc31 : charpolyCoeff3 A = star (charpolyCoeff1 A))
    (_hc2 : (charpolyCoeff2 A).im = 0)
    (hbdd : HasBoundedTraceSeq A) :
    IsCReversible A := by
  have hun : ∀ μ ∈ (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.roots, ‖μ‖ = 1 :=
    (hasBoundedTraceSeq_iff_forall_root_norm_eq_one A).mp hbdd
  rw [isCReversible_iff_jordanBlocks_map]
  refine (Multiset.map_congr rfl fun p hp ↦ ?_).trans (Multiset.map_id' _)
  have hmem_rt : p.1 ∈ (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Matrix.charpoly_toLin',
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_mem_jordanBlocks hp
  exact Prod.ext (star_inv_eq_self_of_norm_eq_one (hun p.1 hmem_rt)) rfl

private lemma fold_max_mem_of_ne_zero' {s : Multiset ℕ} (hs : s ≠ 0) : s.fold max 0 ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rcases le_total a (s.fold max 0) with h | h
      · rw [max_eq_right h]; exact Multiset.mem_cons_of_mem (ih hs0)
      · rw [max_eq_left h]; exact Multiset.mem_cons_self a s

private lemma le_fold_max_of_mem' {s : Multiset ℕ} {m : ℕ} (hm : m ∈ s) : m ≤ s.fold max 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at hm
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp hm with rfl | hms
    · exact le_max_left m _
    · exact (ih hms).trans (le_max_right a _)

private lemma multiset_eq_pair_one_of_sum_eq_two {s : Multiset ℕ}
    (hpos : ∀ m ∈ s, 0 < m) (hmax : ∀ m ∈ s, m ≤ 1) (hsum : s.sum = 2) :
    s = {1, 1} := by
  induction s using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s₁ _ =>
    have ha : a = 1 := by
      have := hpos a (Multiset.mem_cons_self a s₁)
      have := hmax a (Multiset.mem_cons_self a s₁); omega
    rw [Multiset.sum_cons, ha] at hsum
    induction s₁ using Multiset.induction_on with
    | empty => simp at hsum
    | cons b s₂ _ =>
      have hb : b = 1 := by
        have := hpos b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b s₂))
        have := hmax b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b s₂)); omega
      rw [Multiset.sum_cons, hb] at hsum
      have hs₂0 : s₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have := hpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
        have := Multiset.le_sum_of_mem hx; omega
      rw [ha, hb, hs₂0, Multiset.cons_zero]; rfl

private lemma jordanPartitionAt_eq_singleton_of_fold_max_eq_sum {f : Module.End ℂ (Fin 4 → ℂ)}
    {μ : ℂ} (hμ : f.HasEigenvalue μ)
    (heq : (Module.End.jordanPartitionAt f μ).fold max 0 = (Module.End.jordanPartitionAt f μ).sum) :
    Module.End.jordanPartitionAt f μ = {(Module.End.jordanPartitionAt f μ).fold max 0} := by
  have hne : Module.End.jordanPartitionAt f μ ≠ 0 := by
    rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]; exact hμ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (fold_max_mem_of_ne_zero' hne)
  have heq' : (Module.End.jordanPartitionAt f μ).fold max 0 =
      (Module.End.jordanPartitionAt f μ).fold max 0 + t.sum := by
    calc (Module.End.jordanPartitionAt f μ).fold max 0 =
          (Module.End.jordanPartitionAt f μ).sum := heq
      _ = ((Module.End.jordanPartitionAt f μ).fold max 0 ::ₘ t).sum := by rw [← ht]
      _ = (Module.End.jordanPartitionAt f μ).fold max 0 + t.sum := Multiset.sum_cons _ _
  have ht0 : t = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
    have := Module.End.jordanPartitionAt_pos (ht ▸ Multiset.mem_cons_of_mem hx)
    have := Multiset.le_sum_of_mem hx; omega
  calc Module.End.jordanPartitionAt f μ = (Module.End.jordanPartitionAt f μ).fold max 0 ::ₘ t := ht
    _ = {(Module.End.jordanPartitionAt f μ).fold max 0} := by rw [ht0, Multiset.cons_zero]

/-- The degree of the minimal polynomial of `M : Matrix (Fin 4) (Fin 4) ℂ` equals the sum over
eigenvalues of the largest Jordan block size at each eigenvalue. -/
theorem minpoly_natDegree_eq_sum_fold_max (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (minpoly ℂ M).natDegree =
      ∑ μ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset,
        (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).fold max 0 := by
  classical
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' M
  rw [← Matrix.minpoly_toLin']
  change (minpoly ℂ f).natDegree = _
  rw [Module.End.minpoly_eq_prod_hasEigenvalue (Module.End.iSup_maxGenEigenspace_eq_top f),
    Polynomial.natDegree_prod_of_monic _ _ fun μ _ ↦ (monic_X_sub_C μ).pow _]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma sum_snd_sum_map_pair (S : Finset ℂ) (g : ℂ → Multiset ℕ) :
    ((∑ μ ∈ S, (g μ).map (μ, ·)).map Prod.snd).sum = ∑ μ ∈ S, (g μ).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert μ S hμ ih =>
    rw [Finset.sum_insert hμ, Multiset.map_add, Multiset.sum_add, Finset.sum_insert hμ, ih]
    simp [Multiset.map_map]

/-- The sum over eigenvalues of the Jordan partition sums of `M : Matrix (Fin 4) (Fin 4) ℂ`
equals `4`. -/
theorem sum_jordanPartitionAt_eq_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ μ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset,
        (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).sum = 4 := by
  classical
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' M
  have h4 := Module.End.sum_snd_jordanBlocks_eq_finrank (Module.End.iSup_maxGenEigenspace_eq_top f)
  rw [Module.finrank_fin_fun, Module.End.jordanBlocks_def, sum_snd_sum_map_pair] at h4
  exact h4

private lemma rootMultiplicity_finset_prod {ι : Type*} (S : Finset ι) (p : ι → ℂ[X])
    (hp : ∀ i ∈ S, p i ≠ 0) (μ : ℂ) :
    (∏ i ∈ S, p i).rootMultiplicity μ = ∑ i ∈ S, (p i).rootMultiplicity μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hp a (Finset.mem_insert_self a S))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)]

/-- The root multiplicity of `μ` in `M.charpoly` equals `(jordanPartitionAt (toLin' M) μ).sum`. -/
theorem rootMultiplicity_charpoly_eq_sum_jordanPartitionAt (M : Matrix (Fin 4) (Fin 4) ℂ)
    (μ : ℂ) :
    M.charpoly.rootMultiplicity μ = (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).sum := by
  classical
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' M
  rw [← Matrix.charpoly_toLin', Module.End.charpoly_eq_prod_hasEigenvalue
    (Module.End.iSup_maxGenEigenspace_eq_top f),
    rootMultiplicity_finset_prod _ _ fun ν _ ↦ ((monic_X_sub_C ν).pow _).ne_zero,
    Module.End.sum_jordanPartitionAt]
  change ∑ ν ∈ (Module.End.finite_hasEigenvalue f).toFinset,
      ((X - C ν) ^ Module.finrank ℂ (f.maxGenEigenspace ν)).rootMultiplicity μ =
    Module.finrank ℂ (f.maxGenEigenspace μ)
  by_cases hμ : Module.End.HasEigenvalue f μ
  · rw [Finset.sum_eq_single_of_mem μ ((Module.End.finite_hasEigenvalue f).mem_toFinset.mpr hμ),
      Polynomial.rootMultiplicity_X_sub_C_pow]
    intro ν _ hνμ
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot.def, sub_eq_zero, hνμ.symm]
  · have hbot : f.maxGenEigenspace μ = ⊥ := by
      by_contra hne
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne
      exact hμ (Module.End.hasEigenvalue_of_hasGenEigenvalue hne)
    rw [hbot, finrank_bot]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hνμ : ν ≠ μ := fun h ↦ hμ (h ▸ (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hν)
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot.def, sub_eq_zero, hνμ.symm]

private lemma mem_hasEigenvalue_finset_of_mem_roots {M : Matrix (Fin 4) (Fin 4) ℂ} {μ : ℂ}
    (hμ : μ ∈ M.charpoly.roots) :
    μ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset := by
  rw [(Module.End.finite_hasEigenvalue _).mem_toFinset, Set.mem_ofPred_eq,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  exact (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hμ

private lemma sl4_isCReversible_of_minpoly_natDegree_eq_four (A : SL(4, ℂ))
    (hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree = 4) :
    IsCReversible A := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℂ := (A : Matrix (Fin 4) (Fin 4) ℂ)
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' M
  let S := (Module.End.finite_hasEigenvalue f).toFinset
  have hsum_max : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).fold max 0 = 4 := by
    change ∑ μ ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset,
      (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).fold max 0 = 4
    rw [← minpoly_natDegree_eq_sum_fold_max M, hdeg]
  have hsum_tot : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).sum = 4 :=
    sum_jordanPartitionAt_eq_four M
  have hle_each : ∀ μ ∈ S,
      (Module.End.jordanPartitionAt f μ).fold max 0 ≤ (Module.End.jordanPartitionAt f μ).sum :=
    fun μ hμ ↦ Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero' (by
      rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
      exact (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ))
  have heq_each : ∀ μ ∈ S,
      (Module.End.jordanPartitionAt f μ).fold max 0 = (Module.End.jordanPartitionAt f μ).sum :=
    fun μ hμ ↦ by
      by_contra hlt
      have := Finset.sum_lt_sum hle_each ⟨μ, hμ, lt_of_le_of_ne (hle_each μ hμ) hlt⟩
      omega
  have hpart_single : ∀ μ : ℂ, Module.End.jordanPartitionAt f μ =
      if M.charpoly.rootMultiplicity μ = 0 then 0 else {M.charpoly.rootMultiplicity μ} := by
    intro μ
    by_cases hμ : Module.End.HasEigenvalue f μ
    · have hμS : μ ∈ S := (Module.End.finite_hasEigenvalue f).mem_toFinset.mpr hμ
      have hsing := jordanPartitionAt_eq_singleton_of_fold_max_eq_sum hμ (heq_each μ hμS)
      have hm_eq :
          (Module.End.jordanPartitionAt f μ).fold max 0 = M.charpoly.rootMultiplicity μ := by
        rw [heq_each μ hμS, rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]
      have hm_pos : 0 < M.charpoly.rootMultiplicity μ := by
        rw [← hm_eq]
        exact Module.End.jordanPartitionAt_pos (fold_max_mem_of_ne_zero' (by
          rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]; exact hμ))
      rw [ite_eq_right hm_pos.ne', hsing, hm_eq]
    · rw [Module.End.jordanPartitionAt_of_not_hasEigenvalue hμ,
        rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
        Module.End.jordanPartitionAt_of_not_hasEigenvalue hμ, Multiset.sum_zero, ite_eq_left rfl]
  rw [isCReversible_iff_jordanBlocks_map]
  refine Multiset.ext.mpr fun ⟨μ, m⟩ ↦ ?_
  have hmap_count :
      ((Module.End.jordanBlocks f).map fun p : ℂ × ℕ ↦ ((star p.1)⁻¹, p.2)).count (μ, m) =
        (Module.End.jordanBlocks f).count ((star μ)⁻¹, m) := by
    have hinv : Function.Involutive (fun p : ℂ × ℕ ↦ ((star p.1)⁻¹, p.2)) :=
      fun ⟨z, k⟩ ↦ Prod.ext (star_inv_invol z) rfl
    nth_rw 1 [← hinv (μ, m)]
    exact Multiset.count_map_eq_count' _ _ hinv.injective ((star μ)⁻¹, m)
  rw [hmap_count, Module.End.count_jordanBlocks, Module.End.count_jordanBlocks, hpart_single,
    hpart_single, ((isCReciprocal_def M.charpoly).mp hrec).2.2 μ]

private lemma sl4_isCReversible_of_not_hasBoundedTraceSeq_of_minpoly_natDegree_le_two
    (A : SL(4, ℂ))
    (hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly)
    (hunb : ¬ HasBoundedTraceSeq A)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree ≤ 2) :
    IsCReversible A := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℂ := (A : Matrix (Fin 4) (Fin 4) ℂ)
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' M
  let S := (Module.End.finite_hasEigenvalue f).toFinset
  have hnot_all : ¬ ∀ μ ∈ M.charpoly.roots, ‖μ‖ = 1 :=
    mt (hasBoundedTraceSeq_iff_forall_root_norm_eq_one A).mpr hunb
  push Not at hnot_all; obtain ⟨μ₀, hμ₀_rt, hμ₀_norm⟩ := hnot_all
  have hchar_ne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦
    ((isCReciprocal_def M.charpoly).mp hrec).2.1 ((Polynomial.mem_roots hchar_ne).mp (h0 ▸ hμ₀_rt))
  let ν₀ : ℂ := (star μ₀)⁻¹
  have hν₀_ne : ν₀ ≠ μ₀ := mt (norm_eq_one_of_star_inv_eq_self hμ₀_ne) hμ₀_norm
  have hμ₀S : μ₀ ∈ S := mem_hasEigenvalue_finset_of_mem_roots hμ₀_rt
  have hν₀_rt : ν₀ ∈ M.charpoly.roots := by
    have hmult := ((isCReciprocal_def M.charpoly).mp hrec).2.2 μ₀
    rw [← Polynomial.count_roots, ← Polynomial.count_roots] at hmult
    rw [← Multiset.count_pos, ← hmult, Multiset.count_pos]; exact hμ₀_rt
  have hν₀S : ν₀ ∈ S := mem_hasEigenvalue_finset_of_mem_roots hν₀_rt
  have hpos_max : ∀ μ ∈ S, 1 ≤ (Module.End.jordanPartitionAt f μ).fold max 0 := fun μ hμ ↦
    Module.End.jordanPartitionAt_pos (fold_max_mem_of_ne_zero' (by
      rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
      exact (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ))
  have hsum_max : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).fold max 0 ≤ 2 := by
    have h1 : (minpoly ℂ M).natDegree =
        ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).fold max 0 :=
      minpoly_natDegree_eq_sum_fold_max M
    rw [← h1]
    exact hdeg
  have hS_eq : S = {μ₀, ν₀} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hμ₀S (Finset.singleton_subset_iff.mpr hν₀S)) ?_).symm
    calc S.card = ∑ _μ ∈ S, 1 := by simp
      _ ≤ ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).fold max 0 := Finset.sum_le_sum hpos_max
      _ ≤ ({μ₀, ν₀} : Finset ℂ).card := by rw [Finset.card_pair hν₀_ne.symm]; omega
  have hm_eq1 : (Module.End.jordanPartitionAt f μ₀).fold max 0 = 1 ∧
      (Module.End.jordanPartitionAt f ν₀).fold max 0 = 1 := by
    have := hpos_max μ₀ hμ₀S; have := hpos_max ν₀ hν₀S
    rw [hS_eq, Finset.sum_pair hν₀_ne.symm] at hsum_max; omega
  have hss : ∀ μ ∈ S, ∀ m ∈ Module.End.jordanPartitionAt f μ, m ≤ 1 := fun μ hμ m hm ↦ by
    have hle := le_fold_max_of_mem' hm
    rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl <;> omega
  have hmult_eq : M.charpoly.rootMultiplicity μ₀ = M.charpoly.rootMultiplicity ν₀ :=
    ((isCReciprocal_def M.charpoly).mp hrec).2.2 μ₀
  have hsum4 : ∑ μ ∈ S, (Module.End.jordanPartitionAt f μ).sum = 4 :=
    sum_jordanPartitionAt_eq_four M
  rw [hS_eq, Finset.sum_pair hν₀_ne.symm, ← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
    ← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt] at hsum4
  have hpart_μ₀ : Module.End.jordanPartitionAt f μ₀ = {1, 1} :=
    multiset_eq_pair_one_of_sum_eq_two (fun _ hm ↦ Module.End.jordanPartitionAt_pos hm)
      (hss μ₀ hμ₀S) (by rw [← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]; omega)
  have hpart_ν₀ : Module.End.jordanPartitionAt f ν₀ = {1, 1} :=
    multiset_eq_pair_one_of_sum_eq_two (fun _ hm ↦ Module.End.jordanPartitionAt_pos hm)
      (hss ν₀ hν₀S) (by rw [← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]; omega)
  have hjb : Module.End.jordanBlocks f = 2 • {(μ₀, 1)} + 2 • {(ν₀, 1)} := by
    rw [Module.End.jordanBlocks_def]
    change ∑ μ ∈ S, (f.jordanPartitionAt μ).map (μ, ·) = _
    rw [hS_eq, Finset.sum_pair hν₀_ne.symm, hpart_μ₀, hpart_ν₀]
    simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, two_nsmul]
  rw [isCReversible_iff_jordanBlocks_map]
  change (Module.End.jordanBlocks f).map (fun p : ℂ × ℕ ↦ ((star p.1)⁻¹, p.2)) =
    Module.End.jordanBlocks f
  have hν_inv : (star ν₀)⁻¹ = μ₀ := star_inv_invol μ₀
  rw [hjb]
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, hν_inv, add_comm]
  rfl

/-- **Theorem `\label{CT}` (2)** (`main.tex` lines 186, 691–737): if `c₃ = star c₁`, `c₂ ∈ ℝ`,
the trace sequence is unbounded, and `deg(minpoly ℂ A) ≠ 3`, then `A : SL(4, ℂ)` is
`c`-reversible. -/
theorem sl4_isCReversible_of_not_hasBoundedTraceSeq_of_minpoly_natDegree_ne_three (A : SL(4, ℂ))
    (hc31 : charpolyCoeff3 A = star (charpolyCoeff1 A))
    (hc2 : (charpolyCoeff2 A).im = 0)
    (hunb : ¬ HasBoundedTraceSeq A)
    (hdeg : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree ≠ 3) :
    IsCReversible A := by
  have hrec : IsCReciprocal (A : Matrix (Fin 4) (Fin 4) ℂ).charpoly :=
    (sl4_charpoly_isCReciprocal_iff A).mpr ⟨hc31, hc2⟩
  have hle4 : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree ≤ 4 := by
    rw [minpoly_natDegree_eq_sum_fold_max]
    calc ∑ μ ∈ (Module.End.finite_hasEigenvalue
          (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ))).toFinset,
          (Module.End.jordanPartitionAt
            (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) μ).fold max 0 ≤
        ∑ μ ∈ (Module.End.finite_hasEigenvalue
            (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ))).toFinset,
          (Module.End.jordanPartitionAt
            (Matrix.toLin' (A : Matrix (Fin 4) (Fin 4) ℂ)) μ).sum :=
        Finset.sum_le_sum fun μ hμ ↦ Multiset.le_sum_of_mem (fold_max_mem_of_ne_zero' (by
          rw [ne_eq, Module.End.jordanPartitionAt_eq_zero_iff, not_not]
          exact (Module.End.finite_hasEigenvalue _).mem_toFinset.mp hμ))
      _ = 4 := sum_jordanPartitionAt_eq_four _
  have hcases : (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree ≤ 2 ∨
      (minpoly ℂ (A : Matrix (Fin 4) (Fin 4) ℂ)).natDegree = 4 := by omega
  rcases hcases with hle2 | heq4
  · exact sl4_isCReversible_of_not_hasBoundedTraceSeq_of_minpoly_natDegree_le_two A hrec hunb hle2
  · exact sl4_isCReversible_of_minpoly_natDegree_eq_four A hrec heq4

/-- Construct an element of `SL(4, ℂ)` from a list of complex Jordan blocks whose sizes sum to
`4` and whose eigenvalue powers multiply to `1`. -/
noncomputable def sl4FromBlocks (blocks : List (ℂ × ℕ))
    (hsum : (blocks.map Prod.snd).sum = 4)
    (hdet : (blocks.map fun b ↦ b.1 ^ b.2).prod = 1) : SL(4, ℂ) :=
  ⟨(Matrix.jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum), by
    rw [Matrix.det_reindex_self, Matrix.det_jordanBlockDirectSum, hdet]⟩

private lemma toLin'_reindex_eq_conj' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) :
    Matrix.toLin' (M.reindex e e) =
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm).conj (Matrix.toLin' M) := by
  rw [Matrix.toLin'_reindex]; ext x i; rfl

/-- The canonical Jordan block multiset of `sl4FromBlocks blocks hsum hdet` is `(blocks : Multiset)`
whenever every block in `blocks` has positive size. -/
theorem jordanBlocks_sl4FromBlocks (blocks : List (ℂ × ℕ))
    (hsum : (blocks.map Prod.snd).sum = 4)
    (hdet : (blocks.map fun b ↦ b.1 ^ b.2).prod = 1)
    (hpos : ∀ p ∈ blocks, 0 < p.2) :
    Module.End.jordanBlocks
        (Matrix.toLin' ((sl4FromBlocks blocks hsum hdet : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ)) =
      (blocks : Multiset (ℂ × ℕ)) := by
  have hcoe : ((sl4FromBlocks blocks hsum hdet : SL(4, ℂ)) : Matrix (Fin 4) (Fin 4) ℂ) =
      (Matrix.jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum) := rfl
  rw [hcoe, toLin'_reindex_eq_conj', Module.End.jordanBlocks_conj,
    Matrix.jordanBlocks_toLin'_jordanBlockDirectSum hpos]

end Papers.arxiv_2506_15336
