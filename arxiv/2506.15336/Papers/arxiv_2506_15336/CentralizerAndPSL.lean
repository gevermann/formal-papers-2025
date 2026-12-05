module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2506_15336.Defs

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct

/-!
# Extended Centralizers and Projective `PSL(n, ℂ)` Lifts for Conjugate Reversibility

This module formalizes the extended centralizer theory in Section 2 and the projective
`PSL(n, ℂ)` lift criterion in Section 1 of Krishnendu Gongopadhyay and Rahul Mondal, *Conjugate
Reversibility in Complex Special Linear Groups* (`arXiv:2506.15336`,
`main.tex`), including exact criteria and explicit counterexamples
for two misstatements in Sections 1–2. All declarations are isolated inside
`namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Extended centralizers in `SL(n, ℂ)`**:
  - `centralizerSet`, `centralizerSet_def`, `mem_centralizerSet_iff`,
    `centralizerSubgroup`, `mem_centralizerSubgroup_iff`, `coe_centralizerSubgroup`,
    `cReverserSet`, `cReverserSet_def`, `mem_cReverserSet_iff`,
    `extendedCentralizerSet`, `extendedCentralizerSet_def`, `mem_extendedCentralizerSet_iff`.
  - `extendedCentralizer_not_mul_closed`, `centralizer_not_conj_invariant_by_cReverser`,
    `cReverserSet_eq_leftCoset`, `extendedCentralizerSet_isSubgroup_iff`,
    `centralizerSubgroup_normal_and_index_le_two`.
  - `conjMulAct`, `conjMulAct_apply`, `conjMulAct_ofAdd_one`,
    `twistedExtendedCentralizer`, `mem_twistedExtendedCentralizer_iff`,
    `centralizerSubgroup_map_inl_le_twistedExtendedCentralizer`,
    `centralizerSubgroup_normal_in_twistedExtendedCentralizer`,
    `centralizerSubgroup_index_le_two_in_twistedExtendedCentralizer`.
- **Projective `PSL(n, ℂ)` lifts**:
  - `IsCReversiblePSL`, `isCReversiblePSL_def`, `isCReversiblePSL_mk_of_isCReversible`,
    `isCReversiblePSL_mk_iff`, `pslLiftCounterexample`,
    `isCReversiblePSL_pslLiftCounterexample`, `not_isCReversible_of_mk_eq_pslLiftCounterexample`.

## Source correspondence

- Section 1 (`lines 132–133`): projective `PSL(n, ℂ)` lift criterion (`IsCReversiblePSL`,
  `isCReversiblePSL_mk_of_isCReversible`, `isCReversiblePSL_mk_iff`, `pslLiftCounterexample`).
- Section 2 (`\label{sec:prelim}`, `lines 246–281`): centralizer `Z(g)`, `c`-reverser set `R(g)`,
  and extended centralizer `\mathcal{E}(g)` (`centralizerSet`, `cReverserSet`,
  `extendedCentralizerSet`, `cReverserSet_eq_leftCoset`, `extendedCentralizerSet_isSubgroup_iff`,
  `conjMulAct`, `twistedExtendedCentralizer`).

## Formalization Notes

- **Projective lift claim (`main.tex` lines 132–133)**: The paper asserts that every
  $c$-reversible element of $\mathrm{PSL}(n, \mathbb{C})$ admits a $c$-reversible lift in
  $\mathrm{SL}(n, \mathbb{C})$. Since scaling a lift by an $n$-th root of unity multiplies both
  sides of the conjugacy relation by the same factor, a projective $c$-reversibility relation
  with a nontrivial root-of-unity obstruction cannot always be removed by changing lifts.
  `pslLiftCounterexample` (`diag(2i, -i/2)`) is $c$-reversible in $\mathrm{PSL}(2, \mathbb{C})$,
  while neither lift in $\mathrm{SL}(2, \mathbb{C})$ is $c$-reversible (`isCReversiblePSL_mk_iff`
  gives the exact obstruction).
- **Extended centralizer subgroup claim (`main.tex` lines 261, 266, and 269–281)**: The paper
  asserts that $\mathcal{E}(g) = Z(g) \cup R(g)$ is unconditionally a subgroup of
  $\mathrm{SL}(n, \mathbb{C})$ containing $Z(g)$ as a normal subgroup of index at most $2$, and
  writes $h_2 h_1^{-1} \in Z(g)$ on line 266. In fact $R(g)$ is a left coset $h_0 Z(g)$
  (`h_1^{-1} h_2 \in Z(g)`, proved in `cReverserSet_eq_leftCoset`), and $\mathcal{E}(g)$ need not
  be closed under multiplication or inversion (`extendedCentralizer_not_mul_closed`) nor
  normalize $Z(g)$ (`centralizer_not_conj_invariant_by_cReverser`). Exact closure criteria are
  given in `extendedCentralizerSet_isSubgroup_iff`, and the unconditional subgroup structure holds
  for `twistedExtendedCentralizer` inside the semidirect product
  `SL(n, ℂ) ⋊[conjMulAct n] Multiplicative (ZMod 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups

/-! ### Section 1: Extended centralizer of a `c`-reversible element in `SL(n, ℂ)` -/

/-- The centralizer set of `g` in `SL(n, ℂ)`. -/
def centralizerSet {n : ℕ} (g : SL(n, ℂ)) : Set (SL(n, ℂ)) :=
  {h | g * h = h * g}

/-- Definitional characterization of `centralizerSet`. -/
theorem centralizerSet_def {n : ℕ} (g : SL(n, ℂ)) :
    centralizerSet g = {h | g * h = h * g} :=
  rfl

/-- Membership in `centralizerSet`. -/
@[simp, grind =]
theorem mem_centralizerSet_iff {n : ℕ} {g h : SL(n, ℂ)} :
    h ∈ centralizerSet g ↔ g * h = h * g :=
  Iff.rfl

/-- The centralizer subgroup of `g` in `SL(n, ℂ)`. -/
def centralizerSubgroup {n : ℕ} (g : SL(n, ℂ)) : Subgroup (SL(n, ℂ)) :=
  Subgroup.centralizer {g}

/-- Membership in `centralizerSubgroup`. -/
@[simp, grind =]
theorem mem_centralizerSubgroup_iff {n : ℕ} {g h : SL(n, ℂ)} :
    h ∈ centralizerSubgroup g ↔ g * h = h * g := by
  simp [centralizerSubgroup, Subgroup.mem_centralizer_iff]

/-- The underlying set of `centralizerSubgroup g` is `centralizerSet g`. -/
theorem coe_centralizerSubgroup {n : ℕ} (g : SL(n, ℂ)) :
    (centralizerSubgroup g : Set (SL(n, ℂ))) = centralizerSet g := by
  ext h
  simp

/-- The set of `c`-reversers of `g` in `SL(n, ℂ)`. -/
def cReverserSet {n : ℕ} (g : SL(n, ℂ)) : Set (SL(n, ℂ)) :=
  {h | h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹}

/-- Definitional characterization of `cReverserSet`. -/
theorem cReverserSet_def {n : ℕ} (g : SL(n, ℂ)) :
    cReverserSet g = {h | h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹} :=
  rfl

/-- Membership in `cReverserSet`. -/
@[simp, grind =]
theorem mem_cReverserSet_iff {n : ℕ} {g h : SL(n, ℂ)} :
    h ∈ cReverserSet g ↔ h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ :=
  Iff.rfl

/-- The extended centralizer set `Z(g) ∪ R(g)` in `SL(n, ℂ)`. -/
def extendedCentralizerSet {n : ℕ} (g : SL(n, ℂ)) : Set (SL(n, ℂ)) :=
  centralizerSet g ∪ cReverserSet g

/-- Definitional characterization of `extendedCentralizerSet`. -/
theorem extendedCentralizerSet_def {n : ℕ} (g : SL(n, ℂ)) :
    extendedCentralizerSet g = centralizerSet g ∪ cReverserSet g :=
  rfl

/-- Membership in `extendedCentralizerSet`. -/
@[simp, grind =]
theorem mem_extendedCentralizerSet_iff {n : ℕ} {g h : SL(n, ℂ)} :
    h ∈ extendedCentralizerSet g ↔ h ∈ centralizerSet g ∨ h ∈ cReverserSet g :=
  Iff.rfl

private lemma diag_mul_upper_01 (d₁ d₂ a : ℂ) :
    (Matrix.diagonal ![d₁, d₂] * Matrix.of ![![(1 : ℂ), a], ![0, 1]]) 0 1 = d₁ * a := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma upper_mul_diag_01 (a d₁ d₂ : ℂ) :
    (Matrix.of ![![(1 : ℂ), a], ![0, 1]] * Matrix.diagonal ![d₁, d₂]) 0 1 = a * d₂ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_map_star_inv (M : SL(2, ℂ)) :
    (((map (starRingEnd ℂ) M)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![star ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1),
        -star ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1)],
        ![-star ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
          star ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]] := by
  rw [coe_inv, coe_map_starRingEnd, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Counterexample showing `extendedCentralizerSet g` need not be closed under multiplication or
inversion (and hence need not form a subgroup of `SL(2, ℂ)`): for
`g = [[1, 1 + I], [0, 1]]` and `h = diag(exp (I * π / 4), exp (-I * π / 4))`, `h` is an
involutory `c`-symmetry in `cReverserSet g`, yet `h * h ∉ extendedCentralizerSet g` and
`h⁻¹ ∉ extendedCentralizerSet g`. -/
theorem extendedCentralizer_not_mul_closed :
    let g : SL(2, ℂ) :=
      ⟨Matrix.of ![![1, 1 + Complex.I], ![0, 1]], by rw [Matrix.det_fin_two_of]; ring⟩
    let h : SL(2, ℂ) :=
      ⟨Matrix.diagonal
          ![Complex.exp (Complex.I * Real.pi / 4), Complex.exp (-Complex.I * Real.pi / 4)],
        by
          simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, ← Complex.exp_add]
          rw [show Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 = 0 by ring,
            Complex.exp_zero]⟩
    h ∈ cReverserSet g ∧ IsInvolutoryCSymmetry h ∧
      h * h ∉ extendedCentralizerSet g ∧ h⁻¹ ∉ extendedCentralizerSet g ∧
      ¬ ∃ H : Subgroup (SL(2, ℂ)), (H : Set (SL(2, ℂ))) = extendedCentralizerSet g := by
  intro g h
  set ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  set ω' : ℂ := Complex.exp (-Complex.I * Real.pi / 4)
  have hωω' : ω * ω' = 1 := by
    dsimp [ω, ω']; rw [← Complex.exp_add]
    rw [show Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 = 0 by ring, Complex.exp_zero]
  have hωsq : ω * ω = Complex.I := by
    dsimp [ω]; rw [← Complex.exp_add]
    rw [show Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hω'sq : ω' * ω' = -Complex.I := by
    dsimp [ω']; rw [← Complex.exp_add]
    rw [show -Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / 4 =
      -(↑Real.pi / 2 * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  have hωstar : star ω = ω' := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * ↑Real.pi / 4)) = ω'
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have hω'star : star ω' = ω := by
    change (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑Real.pi / 4)) = ω
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg]
  have hg_coe : (g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 1 + Complex.I], ![0, 1]] := rfl
  have hh_coe : (h : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![ω, ω'] := rfl
  have hg_star_inv :
      (((map (starRingEnd ℂ) g)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![1, -1 + Complex.I], ![0, 1]] := by
    rw [sl2_map_star_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [g]; ring
  have hrev : h ∈ cReverserSet g := by
    rw [mem_cReverserSet_iff, mul_inv_eq_iff_eq_mul]; apply Subtype.ext
    rw [coe_mul, coe_mul, hh_coe, hg_coe, hg_star_inv]
    ext a b; fin_cases a <;> fin_cases b
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change (Matrix.diagonal ![ω, ω'] * Matrix.of ![![1, 1 + Complex.I], ![0, 1]]) 0 1 =
        (Matrix.of ![![1, -1 + Complex.I], ![0, 1]] * Matrix.diagonal ![ω, ω']) 0 1
      rw [diag_mul_upper_01, upper_mul_diag_01]
      calc ω * (1 + Complex.I) = (ω * ω) * (1 + Complex.I) * ω' := by
              calc ω * (1 + Complex.I) = ω * (1 + Complex.I) * (ω * ω') := by rw [hωω', mul_one]
                _ = _ := by ring
        _ = (-1 + Complex.I) * ω' := by rw [hωsq]; ring_nf; simp [Complex.I_sq]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsym : IsInvolutoryCSymmetry h := by
    rw [isInvolutoryCSymmetry_def]; apply Subtype.ext; rw [coe_mul, coe_one]
    have hstar_coe : ((map (starRingEnd ℂ) h : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![ω', ω] := by
      rw [coe_map_starRingEnd, hh_coe]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [starRingEnd_apply, hωstar, hω'star]
    rw [hh_coe, hstar_coe, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hωω', mul_comm ω' ω]
  have hsq_coe : ((h * h : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.I, -Complex.I] := by
    rw [coe_mul, hh_coe, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hωsq, hω'sq]
  have hinv_coe : ((h⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![ω', ω] := by
    rw [coe_inv, Matrix.adjugate_fin_two, hh_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq_not : h * h ∉ extendedCentralizerSet g := by
    rw [mem_extendedCentralizerSet_iff, not_or]; constructor
    · intro hz
      have h01 := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hz
      rw [coe_mul (A := g) (B := h * h), coe_mul (A := h * h) (B := g),
        hsq_coe, hg_coe, upper_mul_diag_01, diag_mul_upper_01] at h01
      have him := congrArg Complex.im h01; simp at him; norm_num at him
    · intro hr; rw [mem_cReverserSet_iff, mul_inv_eq_iff_eq_mul] at hr
      have h01 := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hr
      rw [coe_mul (A := h * h) (B := g), coe_mul (A := (map (starRingEnd ℂ) g)⁻¹) (B := h * h),
        hsq_coe, hg_coe, hg_star_inv, diag_mul_upper_01, upper_mul_diag_01] at h01
      have hre := congrArg Complex.re h01; simp at hre; norm_num at hre
  have hinv_not : h⁻¹ ∉ extendedCentralizerSet g := by
    rw [mem_extendedCentralizerSet_iff, not_or]; constructor
    · intro hz
      have h01 := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hz
      rw [coe_mul (A := g) (B := h⁻¹), coe_mul (A := h⁻¹) (B := g),
        hinv_coe, hg_coe, upper_mul_diag_01, diag_mul_upper_01] at h01
      have hmul : (1 + Complex.I) * Complex.I = 1 + Complex.I := by
        calc (1 + Complex.I) * Complex.I = ((1 + Complex.I) * ω) * ω := by rw [← hωsq]; ring
          _ = (ω' * (1 + Complex.I)) * ω := by rw [h01]
          _ = (1 + Complex.I) * (ω' * ω) := by ring
          _ = 1 + Complex.I := by rw [mul_comm ω' ω, hωω', mul_one]
      have hre := congrArg Complex.re hmul; simp at hre; norm_num at hre
    · intro hr; rw [mem_cReverserSet_iff, inv_inv] at hr
      have hr' := congrArg (fun k : SL(2, ℂ) ↦ h * k) hr
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at hr'
      have h01 := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hr'
      rw [coe_mul (A := g) (B := h), coe_mul (A := h) (B := (map (starRingEnd ℂ) g)⁻¹),
        hh_coe, hg_coe, hg_star_inv, upper_mul_diag_01, diag_mul_upper_01] at h01
      have hmul : 1 + Complex.I = (-1 + Complex.I) * Complex.I := by
        calc 1 + Complex.I = (1 + Complex.I) * (ω' * ω) := by rw [mul_comm ω' ω, hωω', mul_one]
          _ = ((1 + Complex.I) * ω') * ω := by ring
          _ = (ω * (-1 + Complex.I)) * ω := by rw [h01]
          _ = (-1 + Complex.I) * Complex.I := by rw [← hωsq]; ring
      have hre := congrArg Complex.re hmul; simp at hre; norm_num at hre
  refine ⟨hrev, hsym, hsq_not, hinv_not, fun ⟨H, hH⟩ ↦ ?_⟩
  have hhH : h ∈ H := by change h ∈ (H : Set (SL(2, ℂ))); rw [hH]; exact Or.inr hrev
  have hhsq : h * h ∈ (H : Set (SL(2, ℂ))) := H.mul_mem hhH hhH
  rw [hH] at hhsq; exact hsq_not hhsq

/-- Counterexample showing `centralizerSet g` need not be invariant under conjugation by elements
of `cReverserSet g`: for `g = [[2, -3 * I / 2], [0, 1 / 2]]`, there exist `h ∈ cReverserSet g`
and `z ∈ centralizerSet g` such that `h * z * h⁻¹ ∉ centralizerSet g`. -/
theorem centralizer_not_conj_invariant_by_cReverser :
    let g : SL(2, ℂ) :=
      ⟨Matrix.of ![![2, -3 * Complex.I / 2], ![0, 1 / 2]], by rw [Matrix.det_fin_two_of]; ring⟩
    ∃ h ∈ cReverserSet g, ∃ z ∈ centralizerSet g, h * z * h⁻¹ ∉ centralizerSet g := by
  intro g
  let h : SL(2, ℂ) := ⟨Matrix.of ![![1, 0], ![Complex.I, 1]], by rw [Matrix.det_fin_two_of]; ring⟩
  have hg_star_inv :
      (((map (starRingEnd ℂ) g)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![1 / 2, -3 * Complex.I / 2], ![0, 2]] := by
    rw [sl2_map_star_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [g]; ring
  have hhg : h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext; rw [coe_mul, coe_mul, hg_star_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, h, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    all_goals simp [Complex.I_sq]
    all_goals norm_num
  refine ⟨h, hhg, g, rfl, ?_⟩
  rw [hhg, mem_centralizerSet_iff]; intro hcomm
  have h01 := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hcomm
  rw [coe_mul, coe_mul, hg_star_inv] at h01
  simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  have him := congrArg Complex.im h01; simp at him; norm_num at him

/-- Whenever `h₀ ∈ cReverserSet g`, the set `cReverserSet g` equals the left coset
`h₀ * centralizerSet g`. -/
theorem cReverserSet_eq_leftCoset {n : ℕ} {g h₀ : SL(n, ℂ)} (hh₀ : h₀ ∈ cReverserSet g) :
    cReverserSet g = {h | ∃ z ∈ centralizerSet g, h = h₀ * z} := by
  ext h; rw [mem_cReverserSet_iff, Set.mem_ofPred_eq]; rw [mem_cReverserSet_iff] at hh₀
  constructor
  · intro hh; refine ⟨h₀⁻¹ * h, ?_, by group⟩; rw [mem_centralizerSet_iff]
    have hconj : (h₀⁻¹ * h) * g * (h₀⁻¹ * h)⁻¹ = g := by
      calc (h₀⁻¹ * h) * g * (h₀⁻¹ * h)⁻¹ = h₀⁻¹ * (h * g * h⁻¹) * h₀ := by group
        _ = h₀⁻¹ * (h₀ * g * h₀⁻¹) * h₀ := by rw [hh, ← hh₀]
        _ = g := by group
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  · rintro ⟨z, hz, rfl⟩; rw [mem_centralizerSet_iff] at hz
    calc (h₀ * z) * g * (h₀ * z)⁻¹ = h₀ * (z * g * z⁻¹) * h₀⁻¹ := by group
      _ = h₀ * g * h₀⁻¹ := by rw [← hz]; group
      _ = (map (starRingEnd ℂ) g)⁻¹ := hh₀

private lemma centralizerSet_mul_mem {n : ℕ} {g a b : SL(n, ℂ)}
    (ha : a ∈ centralizerSet g) (hb : b ∈ centralizerSet g) : a * b ∈ centralizerSet g :=
  mem_centralizerSubgroup_iff.mp
    ((centralizerSubgroup g).mul_mem (mem_centralizerSubgroup_iff.mpr ha)
      (mem_centralizerSubgroup_iff.mpr hb))

private lemma centralizerSet_inv_mem {n : ℕ} {g a : SL(n, ℂ)}
    (ha : a ∈ centralizerSet g) : a⁻¹ ∈ centralizerSet g :=
  mem_centralizerSubgroup_iff.mp
    ((centralizerSubgroup g).inv_mem (mem_centralizerSubgroup_iff.mpr ha))

private lemma centralizerSet_conj_inv_mem {n : ℕ} {g h₀ : SL(n, ℂ)}
    (hsq : h₀ * h₀ ∈ centralizerSet g)
    (hnorm : ∀ z ∈ centralizerSet g, h₀ * z * h₀⁻¹ ∈ centralizerSet g)
    {z : SL(n, ℂ)} (hz : z ∈ centralizerSet g) : h₀⁻¹ * z * h₀ ∈ centralizerSet g := by
  have hmem := centralizerSet_mul_mem (centralizerSet_mul_mem (centralizerSet_inv_mem hsq)
    (hnorm z hz)) hsq
  have heq : (h₀ * h₀)⁻¹ * (h₀ * z * h₀⁻¹) * (h₀ * h₀) = h₀⁻¹ * z * h₀ := by group
  rwa [heq] at hmem

/-- The extended centralizer set `extendedCentralizerSet g` is the underlying set of a subgroup of
`SL(n, ℂ)` if and only if either `cReverserSet g = ∅` or some `h ∈ cReverserSet g` satisfies
`h * h ∈ centralizerSet g` and normalizes `centralizerSet g`. -/
theorem extendedCentralizerSet_isSubgroup_iff {n : ℕ} (g : SL(n, ℂ)) :
    (∃ H : Subgroup (SL(n, ℂ)), (H : Set (SL(n, ℂ))) = extendedCentralizerSet g) ↔
      cReverserSet g = ∅ ∨
        ∃ h ∈ cReverserSet g,
          h * h ∈ centralizerSet g ∧ ∀ z ∈ centralizerSet g, h * z * h⁻¹ ∈ centralizerSet g := by
  constructor
  · rintro ⟨H, hH⟩
    by_cases hemp : cReverserSet g = ∅
    · exact Or.inl hemp
    · obtain ⟨h, hh⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hhH : h ∈ H := by change h ∈ (H : Set (SL(n, ℂ))); rw [hH]; exact Or.inr hh
      refine Or.inr ⟨h, hh, ?_, ?_⟩
      · have hsqH : h * h ∈ (H : Set (SL(n, ℂ))) := H.mul_mem hhH hhH
        rw [hH, mem_extendedCentralizerSet_iff] at hsqH
        rcases hsqH with hsqZ | hsqR
        · exact hsqZ
        · rw [cReverserSet_eq_leftCoset hh] at hsqR; obtain ⟨z, hz, hzeq⟩ := hsqR
          have hhz : h = z := by simpa [mul_assoc] using congrArg (fun x ↦ h⁻¹ * x) hzeq
          rw [hhz]; exact centralizerSet_mul_mem hz hz
      · intro z hz
        have hzH : z ∈ H := by change z ∈ (H : Set (SL(n, ℂ))); rw [hH]; exact Or.inl hz
        have hconjH : h * z * h⁻¹ ∈ (H : Set (SL(n, ℂ))) :=
          H.mul_mem (H.mul_mem hhH hzH) (H.inv_mem hhH)
        rw [hH, mem_extendedCentralizerSet_iff] at hconjH
        rcases hconjH with hZ | hR
        · exact hZ
        · rw [cReverserSet_eq_leftCoset hh] at hR; obtain ⟨z', hz', heq⟩ := hR
          have hh_inv : z * h⁻¹ = z' := by simpa [mul_assoc] using congrArg (fun x ↦ h⁻¹ * x) heq
          have hinvZ : h⁻¹ ∈ centralizerSet g := by
            have : z⁻¹ * (z * h⁻¹) = h⁻¹ := by group
            rw [← this, hh_inv]; exact centralizerSet_mul_mem (centralizerSet_inv_mem hz) hz'
          have hhZ : h ∈ centralizerSet g := by simpa using centralizerSet_inv_mem hinvZ
          exact centralizerSet_mul_mem (centralizerSet_mul_mem hhZ hz) hinvZ
  · rintro (hemp | ⟨h₀, hh₀, hsq, hnorm⟩)
    · refine ⟨centralizerSubgroup g, ?_⟩
      ext x; simp [coe_centralizerSubgroup, extendedCentralizerSet, hemp]
    · have hcos := cReverserSet_eq_leftCoset hh₀
      refine ⟨{
        carrier := extendedCentralizerSet g
        one_mem' := Or.inl (by simp)
        mul_mem' := by
          rintro x y (hx | hx) (hy | hy)
          · exact Or.inl (centralizerSet_mul_mem hx hy)
          · rw [hcos] at hy; obtain ⟨z, hz, rfl⟩ := hy; refine Or.inr ?_; rw [hcos]
            exact ⟨(h₀⁻¹ * x * h₀) * z,
              centralizerSet_mul_mem (centralizerSet_conj_inv_mem hsq hnorm hx) hz, by group⟩
          · rw [hcos] at hx; obtain ⟨z, hz, rfl⟩ := hx; refine Or.inr ?_; rw [hcos]
            exact ⟨z * y, centralizerSet_mul_mem hz hy, by group⟩
          · rw [hcos] at hx hy; obtain ⟨z₁, hz₁, rfl⟩ := hx; obtain ⟨z₂, hz₂, rfl⟩ := hy
            refine Or.inl ?_
            have hprod := centralizerSet_mul_mem
              (centralizerSet_mul_mem hsq (centralizerSet_conj_inv_mem hsq hnorm hz₁)) hz₂
            have heq : (h₀ * h₀) * (h₀⁻¹ * z₁ * h₀) * z₂ = (h₀ * z₁) * (h₀ * z₂) := by group
            rwa [← heq]
        inv_mem' := by
          rintro x (hx | hx)
          · exact Or.inl (centralizerSet_inv_mem hx)
          · rw [hcos] at hx; obtain ⟨z, hz, rfl⟩ := hx; refine Or.inr ?_; rw [hcos]
            have hz1 := centralizerSet_mul_mem (centralizerSet_inv_mem hz)
              (centralizerSet_inv_mem hsq)
            exact ⟨h₀⁻¹ * (z⁻¹ * (h₀ * h₀)⁻¹) * h₀,
              centralizerSet_conj_inv_mem hsq hnorm hz1, by group⟩
      }, rfl⟩

/-- Whenever `extendedCentralizerSet g` is the carrier of a subgroup `H ≤ SL(n, ℂ)`,
`centralizerSubgroup g` embeds as a normal subgroup of `H` of index at most `2`. -/
theorem centralizerSubgroup_normal_and_index_le_two {n : ℕ}
    {g : SL(n, ℂ)} {H : Subgroup (SL(n, ℂ))}
    (hH : (H : Set (SL(n, ℂ))) = extendedCentralizerSet g) :
    ((centralizerSubgroup g).subgroupOf H).Normal ∧
      ((centralizerSubgroup g).subgroupOf H).index ≤ 2 := by
  obtain hemp | ⟨h₀, hh₀, hsq, hnorm⟩ := (extendedCentralizerSet_isSubgroup_iff g).mp ⟨H, hH⟩
  · have htop : (centralizerSubgroup g).subgroupOf H = ⊤ := by
      rw [eq_top_iff]; intro x _; have hx : (x : SL(n, ℂ)) ∈ (H : Set (SL(n, ℂ))) := x.2
      rw [hH, extendedCentralizerSet, hemp, Set.union_empty] at hx
      exact Subgroup.mem_subgroupOf.mpr (mem_centralizerSubgroup_iff.mpr hx)
    refine ⟨htop ▸ Subgroup.normal_top, ?_⟩; rw [htop, Subgroup.index_top]; omega
  · have hcos := cReverserSet_eq_leftCoset hh₀
    have hh₀H : h₀ ∈ H := by change h₀ ∈ (H : Set (SL(n, ℂ))); rw [hH]; exact Or.inr hh₀
    have hnorm' : ((centralizerSubgroup g).subgroupOf H).Normal := by
      refine ⟨fun ⟨z, hzH⟩ hz ⟨x, hxH⟩ ↦ ?_⟩; change x * z * x⁻¹ ∈ centralizerSubgroup g
      have hz' : z ∈ centralizerSet g :=
        mem_centralizerSubgroup_iff.mp (Subgroup.mem_subgroupOf.mp hz)
      have hx : x ∈ (H : Set (SL(n, ℂ))) := hxH; rw [hH, mem_extendedCentralizerSet_iff] at hx
      rcases hx with hxZ | hxR
      · exact mem_centralizerSubgroup_iff.mpr
          (centralizerSet_mul_mem (centralizerSet_mul_mem hxZ hz') (centralizerSet_inv_mem hxZ))
      · rw [hcos] at hxR; obtain ⟨z₀, hz₀, rfl⟩ := hxR
        have heq : (h₀ * z₀) * z * (h₀ * z₀)⁻¹ = h₀ * (z₀ * z * z₀⁻¹) * h₀⁻¹ := by group
        rw [heq]; exact mem_centralizerSubgroup_iff.mpr
          (hnorm _ (centralizerSet_mul_mem (centralizerSet_mul_mem hz₀ hz')
            (centralizerSet_inv_mem hz₀)))
    refine ⟨hnorm', ?_⟩; let K := (centralizerSubgroup g).subgroupOf H
    have hquot : ∀ q : H ⧸ K, q = 1 ∨ q = QuotientGroup.mk ⟨h₀, hh₀H⟩ := by
      intro q; induction q using QuotientGroup.induction_on with | H x =>
      have hx : (x : SL(n, ℂ)) ∈ (H : Set (SL(n, ℂ))) := x.2
      rw [hH, mem_extendedCentralizerSet_iff] at hx
      rcases hx with hxZ | hxR
      · exact Or.inl ((QuotientGroup.eq_one_iff _).mpr
          (Subgroup.mem_subgroupOf.mpr (mem_centralizerSubgroup_iff.mpr hxZ)))
      · rw [hcos] at hxR; obtain ⟨z, hz, hzx⟩ := hxR; refine Or.inr (QuotientGroup.eq.mpr ?_)
        have heq : (x⁻¹ * ⟨h₀, hh₀H⟩ : H).1 = z⁻¹ := by
          change (x : SL(n, ℂ))⁻¹ * h₀ = z⁻¹; rw [hzx]; group
        exact Subgroup.mem_subgroupOf.mpr
          (by rw [heq]; exact (centralizerSubgroup g).inv_mem (mem_centralizerSubgroup_iff.mpr hz))
    have hcard : Nat.card (H ⧸ K) ≤ 2 := by
      let S : Set (H ⧸ K) := {1, QuotientGroup.mk ⟨h₀, hh₀H⟩}
      have huniv : (Set.univ : Set (H ⧸ K)) = S := by ext q; simp [S, hquot q]
      rw [← Nat.card_congr (Equiv.Set.univ (H ⧸ K)), huniv, Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    simpa [Subgroup.index_eq_card] using hcard

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

/-- The group action of `Multiplicative (ZMod 2)` on `SL(n, ℂ)` where the nontrivial element
acts by entrywise complex conjugation `map (starRingEnd ℂ)`. -/
def conjMulAct (n : ℕ) : Multiplicative (ZMod 2) →* MulAut (SL(n, ℂ)) where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else
    { toFun := map (starRingEnd ℂ)
      invFun := map (starRingEnd ℂ)
      left_inv := map_starRingEnd_invol
      right_inv := map_starRingEnd_invol
      map_mul' := map_mul _ }
  map_one' := by simp
  map_mul' x y := by
    rcases zmod_two_cases (Multiplicative.toAdd x) with hx | hx <;>
    rcases zmod_two_cases (Multiplicative.toAdd y) with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · have hxy : Multiplicative.toAdd (x * y) = 0 := by rw [toAdd_mul, hx, hy]; decide
      simp only [hxy, ↓reduceIte, hx, hy, one_ne_zero]; ext g; simp

/-- Evaluating `conjMulAct n x` on `g : SL(n, ℂ)` gives `g` when `x = 1` and
`map (starRingEnd ℂ) g` otherwise. -/
@[simp, grind =]
theorem conjMulAct_apply (n : ℕ) (x : Multiplicative (ZMod 2)) (g : SL(n, ℂ)) :
    conjMulAct n x g = if Multiplicative.toAdd x = 0 then g else map (starRingEnd ℂ) g := by
  dsimp [conjMulAct]; split_ifs <;> rfl

/-- Evaluating `conjMulAct n (Multiplicative.ofAdd 1)` on `g : SL(n, ℂ)` gives entrywise
complex conjugation `map (starRingEnd ℂ) g`. -/
theorem conjMulAct_ofAdd_one (n : ℕ) (g : SL(n, ℂ)) :
    conjMulAct n (Multiplicative.ofAdd 1) g = map (starRingEnd ℂ) g := by
  simp

private lemma mult_zmod_two_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  rcases zmod_two_cases (Multiplicative.toAdd a) with h | h
  · left; exact Multiplicative.toAdd.injective h
  · right; exact Multiplicative.toAdd.injective h

private lemma mult_zmod_two_inv (a : Multiplicative (ZMod 2)) : a⁻¹ = a := by
  rcases mult_zmod_two_cases a with rfl | rfl
  · simp
  · exact Multiplicative.toAdd.injective (by decide)

private lemma mult_zmod_two_mul_self (a : Multiplicative (ZMod 2)) : a * a = 1 := by
  rcases mult_zmod_two_cases a with rfl | rfl
  · simp
  · exact Multiplicative.toAdd.injective (by decide)

/-- The twisted extended centralizer of `g : SL(n, ℂ)` inside the semidirect product
`SL(n, ℂ) ⋊[conjMulAct n] Multiplicative (ZMod 2)`, consisting of pairs `⟨z, 1⟩` with
`z ∈ centralizerSet g` and `⟨h, ofAdd 1⟩` with `map (starRingEnd ℂ) h ∈ cReverserSet g`. -/
def twistedExtendedCentralizer {n : ℕ} (g : SL(n, ℂ)) :
    Subgroup (SL(n, ℂ) ⋊[conjMulAct n] Multiplicative (ZMod 2)) where
  carrier :=
    {x | x * SemidirectProduct.inl g * x⁻¹ =
      if x.right = 1 then SemidirectProduct.inl g else (SemidirectProduct.inl g)⁻¹}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hne1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have hstep : x * (y * SemidirectProduct.inl g * y⁻¹) * x⁻¹ =
        (x * y) * SemidirectProduct.inl g * (x * y)⁻¹ := by group
    rw [← hstep]
    rcases mult_zmod_two_cases x.right with hx0 | hx1 <;>
    rcases mult_zmod_two_cases y.right with hy0 | hy1
    · have hxy : (x * y).right = 1 := by simp [hx0, hy0]
      simp only [hx0, hy0, hxy, ↓reduceIte] at hx hy ⊢; rw [hy, hx]
    · have hxy : (x * y).right = Multiplicative.ofAdd 1 := by simp [hx0, hy1]
      simp only [hx0, hy1, hxy, hne1, ↓reduceIte] at hx hy ⊢; rw [hy]
      calc x * (SemidirectProduct.inl g)⁻¹ * x⁻¹ = (x * SemidirectProduct.inl g * x⁻¹)⁻¹ := by group
        _ = (SemidirectProduct.inl g)⁻¹ := by rw [hx]
    · have hxy : (x * y).right = Multiplicative.ofAdd 1 := by simp [hx1, hy0]
      simp only [hx1, hy0, hxy, hne1, ↓reduceIte] at hx hy ⊢; rw [hy, hx]
    · have hxy : (x * y).right = 1 := by
        simp only [SemidirectProduct.mul_right, hx1, hy1]; exact mult_zmod_two_mul_self _
      simp only [hx1, hy1, hxy, hne1, ↓reduceIte] at hx hy ⊢; rw [hy]
      calc x * (SemidirectProduct.inl g)⁻¹ * x⁻¹ = (x * SemidirectProduct.inl g * x⁻¹)⁻¹ := by group
        _ = SemidirectProduct.inl g := by rw [hx, inv_inv]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hne1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases mult_zmod_two_cases x.right with hx0 | hx1
    · have hxi : (x⁻¹).right = 1 := by simp [hx0]
      simp only [hx0, hxi, ↓reduceIte, inv_inv] at hx ⊢
      calc x⁻¹ * SemidirectProduct.inl g * x
          = x⁻¹ * (x * SemidirectProduct.inl g * x⁻¹) * x := by rw [hx]
        _ = SemidirectProduct.inl g := by group
    · have hxi : (x⁻¹).right = Multiplicative.ofAdd 1 := by simp [hx1, mult_zmod_two_inv]
      simp only [hx1, hxi, hne1, ↓reduceIte, inv_inv] at hx ⊢
      have hinv : x * (SemidirectProduct.inl g)⁻¹ * x⁻¹ = SemidirectProduct.inl g := by
        calc x * (SemidirectProduct.inl g)⁻¹ * x⁻¹
            = (x * SemidirectProduct.inl g * x⁻¹)⁻¹ := by group
          _ = SemidirectProduct.inl g := by rw [hx, inv_inv]
      calc x⁻¹ * SemidirectProduct.inl g * x
          = x⁻¹ * (x * (SemidirectProduct.inl g)⁻¹ * x⁻¹) * x := by rw [hinv]
        _ = (SemidirectProduct.inl g)⁻¹ := by group

/-- Explicit characterization of membership in `twistedExtendedCentralizer g`. -/
@[simp, grind =]
theorem mem_twistedExtendedCentralizer_iff {n : ℕ} {g : SL(n, ℂ)}
    {x : SL(n, ℂ) ⋊[conjMulAct n] Multiplicative (ZMod 2)} :
    x ∈ twistedExtendedCentralizer g ↔
      (x.right = 1 ∧ x.left ∈ centralizerSet g) ∨
        (x.right = Multiplicative.ofAdd 1 ∧ map (starRingEnd ℂ) x.left ∈ cReverserSet g) := by
  change (x * SemidirectProduct.inl g * x⁻¹ =
    if x.right = 1 then SemidirectProduct.inl g else (SemidirectProduct.inl g)⁻¹) ↔ _
  have hne1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rcases mult_zmod_two_cases x.right with hx0 | hx1
  · simp only [hx0, ↓reduceIte]
    have hconj : x * SemidirectProduct.inl g * x⁻¹ =
        SemidirectProduct.inl (x.left * g * x.left⁻¹) := by ext <;> simp [hx0]
    rw [hconj, SemidirectProduct.inl_inj]
    refine ⟨fun h ↦ Or.inl ⟨trivial, ?_⟩, fun h ↦ ?_⟩
    · exact mem_centralizerSet_iff.mpr (mul_inv_eq_iff_eq_mul.mp h).symm
    · rcases h with ⟨-, hmem⟩ | ⟨h0, -⟩
      · exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizerSet_iff.mp hmem).symm
      · exact absurd h0 hne1.symm
  · simp only [hx1, hne1, ↓reduceIte, false_and, false_or, true_and]
    have hconj : x * SemidirectProduct.inl g * x⁻¹ =
        SemidirectProduct.inl (x.left * map (starRingEnd ℂ) g * x.left⁻¹) := by
      ext
      · simp [hx1, mult_zmod_two_inv, mul_assoc]
      · simp [hx1, mult_zmod_two_inv, show (1 : ZMod 2) + 1 = 0 by decide]
    rw [hconj, ← map_inv, SemidirectProduct.inl_inj, mem_cReverserSet_iff]
    constructor
    · intro h; simpa [map_mul, map_inv, mul_assoc] using congrArg (map (starRingEnd ℂ)) h
    · intro h; simpa [map_mul, map_inv, mul_assoc] using congrArg (map (starRingEnd ℂ)) h

/-- The image of `centralizerSubgroup g` under `SemidirectProduct.inl` is contained in
`twistedExtendedCentralizer g`. -/
theorem centralizerSubgroup_map_inl_le_twistedExtendedCentralizer {n : ℕ} (g : SL(n, ℂ)) :
    (centralizerSubgroup g).map SemidirectProduct.inl ≤ twistedExtendedCentralizer g := by
  rintro x ⟨z, hz, rfl⟩
  rw [mem_twistedExtendedCentralizer_iff]
  exact Or.inl ⟨rfl, mem_centralizerSubgroup_iff.mp hz⟩

private lemma centralizerSubgroup_subgroupOf_eq_ker_rightHom {n : ℕ} (g : SL(n, ℂ)) :
    ((centralizerSubgroup g).map SemidirectProduct.inl).subgroupOf
      (twistedExtendedCentralizer g) =
      (SemidirectProduct.rightHom.comp (twistedExtendedCentralizer g).subtype).ker := by
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, MonoidHom.mem_ker,
    MonoidHom.comp_apply, Subgroup.coe_subtype, SemidirectProduct.rightHom_eq_right]
  constructor
  · rintro ⟨z, -, rfl⟩
    rfl
  · intro hr
    rw [mem_twistedExtendedCentralizer_iff] at hx
    rcases hx with ⟨-, hxz⟩ | ⟨hx1, -⟩
    · exact ⟨x.left, mem_centralizerSubgroup_iff.mpr hxz, by ext <;> simp [hr]⟩
    · exact absurd (hx1.symm.trans hr) (by decide)

/-- The embedded centralizer subgroup is always normal in `twistedExtendedCentralizer g`. -/
theorem centralizerSubgroup_normal_in_twistedExtendedCentralizer {n : ℕ} (g : SL(n, ℂ)) :
    (((centralizerSubgroup g).map SemidirectProduct.inl).subgroupOf
      (twistedExtendedCentralizer g)).Normal :=
  centralizerSubgroup_subgroupOf_eq_ker_rightHom g ▸ MonoidHom.normal_ker _

/-- The embedded centralizer subgroup always has index at most `2` in
`twistedExtendedCentralizer g`. -/
theorem centralizerSubgroup_index_le_two_in_twistedExtendedCentralizer {n : ℕ} (g : SL(n, ℂ)) :
    (((centralizerSubgroup g).map SemidirectProduct.inl).subgroupOf
      (twistedExtendedCentralizer g)).index ≤ 2 := by
  rw [centralizerSubgroup_subgroupOf_eq_ker_rightHom, Subgroup.index_ker]
  have hle :
      Nat.card (SemidirectProduct.rightHom.comp (twistedExtendedCentralizer g).subtype).range ≤
        Nat.card (Multiplicative (ZMod 2)) := Subgroup.card_le_card_group _
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  omega

/-! ### Section 2: Projective `PSL(n, ℂ)` lifts -/

/-- An element `g : PSL(n, ℂ)` is `c`-reversible if there exists `h : PSL(n, ℂ)` such that
`h * g * h⁻¹ = (TauCeti.SpecialLinear.projectiveMap n (starRingEnd ℂ) g)⁻¹`. -/
def IsCReversiblePSL {n : ℕ} (g : PSL(n, ℂ)) : Prop :=
  ∃ h : PSL(n, ℂ),
    h * g * h⁻¹ = (TauCeti.SpecialLinear.projectiveMap n (starRingEnd ℂ) g)⁻¹

/-- Definitional characterization of `IsCReversiblePSL`. -/
theorem isCReversiblePSL_def {n : ℕ} (g : PSL(n, ℂ)) :
    IsCReversiblePSL g ↔
      ∃ h : PSL(n, ℂ),
        h * g * h⁻¹ = (TauCeti.SpecialLinear.projectiveMap n (starRingEnd ℂ) g)⁻¹ :=
  Iff.rfl

/-- If `g : SL(n, ℂ)` is `c`-reversible, then its image `QuotientGroup.mk g` in `PSL(n, ℂ)` is
`c`-reversible. -/
theorem isCReversiblePSL_mk_of_isCReversible {n : ℕ} {g : SL(n, ℂ)} (hg : IsCReversible g) :
    IsCReversiblePSL (QuotientGroup.mk g) := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨QuotientGroup.mk h, ?_⟩
  rw [TauCeti.SpecialLinear.projectiveMap_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hh]

private lemma scalar_sl_det {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) :
    (Matrix.scalar (Fin n) ζ).det = 1 := by
  simp [Matrix.scalar_apply, hζ]

/-- For `0 < n`, `QuotientGroup.mk g` is `c`-reversible in `PSL(n, ℂ)` if and only if there exists
an `n`-th root of unity `ζ : ℂ` and `h : SL(n, ℂ)` such that
`h * g * h⁻¹ = ζ • (map (starRingEnd ℂ) g)⁻¹` as matrices. -/
theorem isCReversiblePSL_mk_iff {n : ℕ} (hn : 0 < n) (g : SL(n, ℂ)) :
    IsCReversiblePSL (QuotientGroup.mk g) ↔
      ∃ ζ : ℂ, ζ ^ n = 1 ∧ ∃ h : SL(n, ℂ),
        (h : Matrix (Fin n) (Fin n) ℂ) * g * ((h⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
          ζ • (((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)⁻¹ : SL(n, ℂ)) :
            Matrix (Fin n) (Fin n) ℂ) := by
  rw [isCReversiblePSL_def]
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with | H h =>
    rw [TauCeti.SpecialLinear.projectiveMap_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hq
    have hcent1 :
        (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) * (h * g * h⁻¹) ∈
          Subgroup.center (SL(n, ℂ)) := by
      simpa [mul_assoc] using (Subgroup.center (SL(n, ℂ))).inv_mem hq
    have hcent :
        (h * g * h⁻¹) * (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) ∈
          Subgroup.center (SL(n, ℂ)) := by
      have hcomm :
          (h * g * h⁻¹) * (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) =
            (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) * (h * g * h⁻¹) := by
        have heq := (Subgroup.mem_center_iff.mp hcent1)
          (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)
        exact (mul_left_cancel (by simpa only [mul_assoc] using heq)).symm
      rw [hcomm]; exact hcent1
    rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin] at hcent
    obtain ⟨ζ, hζn, hζeq⟩ := hcent
    refine ⟨ζ, hζn, h, ?_⟩
    let z_pos : SL(n, ℂ) := ⟨Matrix.scalar (Fin n) ζ, scalar_sl_det hζn⟩
    have hmul :
        h * g * h⁻¹ = z_pos * (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact Subtype.ext hζeq.symm
    have hcoe := congrArg (fun M : SL(n, ℂ) ↦ (M : Matrix (Fin n) (Fin n) ℂ)) hmul
    rw [coe_mul, coe_mul, coe_mul] at hcoe
    simpa [z_pos, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul] using hcoe
  · rintro ⟨ζ, hζn, h, hmat⟩
    refine ⟨QuotientGroup.mk h, ?_⟩
    rw [TauCeti.SpecialLinear.projectiveMap_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by
      have h0' : (0 : ℂ) ^ n = 1 := h0 ▸ hζn
      rw [zero_pow hn.ne'] at h0'; exact zero_ne_one h0'
    have hζn_inv : ζ⁻¹ ^ n = 1 := by rw [inv_pow, hζn, inv_one]
    let z_pos : SL(n, ℂ) := ⟨Matrix.scalar (Fin n) ζ, scalar_sl_det hζn⟩
    let z : SL(n, ℂ) := ⟨Matrix.scalar (Fin n) ζ⁻¹, scalar_sl_det hζn_inv⟩
    have hz : z ∈ Subgroup.center (SL(n, ℂ)) :=
      Matrix.SpecialLinearGroup.mem_center_iff.mpr
        ⟨ζ⁻¹, by rw [Fintype.card_fin]; exact hζn_inv, rfl⟩
    have hmul_sl :
        h * g * h⁻¹ = z_pos * (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)⁻¹ := by
      apply Subtype.ext; rw [coe_mul, coe_mul, coe_mul]
      simpa [z_pos, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul] using hmat
    have hz_inv : z_pos⁻¹ = z := by
      apply inv_eq_of_mul_eq_one_right; apply Subtype.ext; rw [coe_mul, coe_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [z_pos, z, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ hζ0]
      · simp [z_pos, z, Matrix.scalar_apply, hij]
    have hcomm :
        (h * g * h⁻¹)⁻¹ * (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)⁻¹ = z := by
      have hinv1 : (h * g * h⁻¹)⁻¹ = (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) * z := by
        simp [hmul_sl, hz_inv]
      rw [hinv1]
      have := (Subgroup.mem_center_iff.mp hz) (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)
      have heq := congrArg (fun k ↦ k * (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g)⁻¹) this
      simpa [mul_assoc] using heq
    rwa [hcomm]

/-- Counterexample in `SL(2, ℂ)` whose image in `PSL(2, ℂ)` is `c`-reversible even though no
lift in `SL(2, ℂ)` is `c`-reversible. -/
noncomputable def pslLiftCounterexample : SL(2, ℂ) :=
  ⟨Matrix.diagonal ![2 * Complex.I, -Complex.I / 2], by
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; simp [Complex.I_sq]⟩

private lemma pslLiftCounterexample_map_star_inv :
    (((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) pslLiftCounterexample)⁻¹ : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![Complex.I / 2, -2 * Complex.I] := by
  rw [coe_inv, coe_map_starRingEnd, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pslLiftCounterexample, map_ofNat]

/-- The image of `pslLiftCounterexample` in `PSL(2, ℂ)` is `c`-reversible. -/
theorem isCReversiblePSL_pslLiftCounterexample :
    IsCReversiblePSL (QuotientGroup.mk pslLiftCounterexample) := by
  rw [isCReversiblePSL_mk_iff (by norm_num) pslLiftCounterexample]
  let h : SL(2, ℂ) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two_of]; norm_num⟩
  refine ⟨-1, by norm_num, h, ?_⟩
  have hinv_coe : ((h⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![0, -1], ![1, 0]] := by
    rw [coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  rw [hinv_coe, pslLiftCounterexample_map_star_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pslLiftCounterexample, h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- No lift of `QuotientGroup.mk pslLiftCounterexample` in `SL(2, ℂ)` is `c`-reversible. -/
theorem not_isCReversible_of_mk_eq_pslLiftCounterexample :
    ∀ g : SL(2, ℂ),
      (QuotientGroup.mk g : PSL(2, ℂ)) = QuotientGroup.mk pslLiftCounterexample →
        ¬ IsCReversible g := by
  intro g hg hrev
  rw [QuotientGroup.eq] at hg
  have hg' : g⁻¹ * pslLiftCounterexample = 1 ∨ g⁻¹ * pslLiftCounterexample = -1 :=
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg
  obtain ⟨h, hh⟩ := hrev
  have htr := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ).trace) hh
  rw [Matrix.SpecialLinearGroup.trace_mul_mul_inv] at htr
  have htr_lhs :
      (pslLiftCounterexample : Matrix (Fin 2) (Fin 2) ℂ).trace = 3 / 2 * Complex.I := by
    simp only [pslLiftCounterexample, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have htr_rhs :
      (((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) pslLiftCounterexample)⁻¹ : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ).trace = -3 / 2 * Complex.I := by
    rw [pslLiftCounterexample_map_star_inv, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rcases hg' with heq | heq
  · have hgeq : g = pslLiftCounterexample := by
      simpa [mul_assoc] using (congrArg (fun k ↦ g * k) heq).symm
    subst hgeq; rw [htr_lhs, htr_rhs] at htr
    have him := congrArg Complex.im htr; simp at him; norm_num at him
  · have hgeq : g = -pslLiftCounterexample := by
      simpa [mul_assoc] using (congrArg (fun k ↦ -(g * k)) heq).symm
    subst hgeq
    have hneg_map :
        Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (-pslLiftCounterexample) =
          -Matrix.SpecialLinearGroup.map (starRingEnd ℂ) pslLiftCounterexample := by
      ext i j; simp [coe_neg]
    have hneg_rhs :
        (((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (-pslLiftCounterexample))⁻¹ : SL(2, ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) =
          -(((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) pslLiftCounterexample)⁻¹ : SL(2, ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hneg_map, inv_neg, coe_neg]
    rw [coe_neg, Matrix.trace_neg, htr_lhs, hneg_rhs, Matrix.trace_neg, htr_rhs] at htr
    have him := congrArg Complex.im htr; simp at him; norm_num at him

end Papers.arxiv_2506_15336
