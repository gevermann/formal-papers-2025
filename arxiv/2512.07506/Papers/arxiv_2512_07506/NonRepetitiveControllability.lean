module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Zonglin Liu, Marcel van Gerven,
   "Control of Discrete-Time Linear Systems with Charge-Balanced Inputs", arXiv:2512.07506 (v1),
   https://arxiv.org/abs/2512.07506v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07506.NonRepetitiveMinEnergy
public import PaperLib.LinearAlgebra.LeonardPair.SimpleSpectrum
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Controllability under Non-Repetitive Charge-Balanced Inputs

This module formalizes Section 3.2 (`Controllability`) of `arXiv:2512.07506v1`, establishing
spectral conditions for controllability of discrete-time linear systems under non-repetitive
charge-balanced inputs, together with the repaired horizon condition `Fintype.card n ≤ b` in
Corollary 3 and a concrete `2 × 2` counterexample at `b = 1 < 2`.

## Main declarations

- `complexSpectrum` and `HasSimpleComplexSpectrum`: the complex eigenvalue spectrum `\sigma(A)`
  and simplicity (separability over `ℂ` / `Fintype.card n` distinct complex roots of the
  characteristic polynomial).
- `exists_left_eigenvector_of_pow_hasSimpleComplexSpectrum`: inheritance of left eigenvectors of
  `A` from left eigenvectors of `A^h` when `A^h` has simple spectrum.
- `theorem1_isChargeBalancedControllable`: Theorem 1 proving that
  `(A, B)` is controllable under charge-balanced inputs whenever `(A, B)` is controllable,
  `1 ∉ \sigma(A)`, and `A^h` has simple spectrum for some `h ≥ 2`.
- `corollary1_necessary_conditions`: Corollary 1 proving necessity of controllability of `(A, B)`
  and `1 ∉ \sigma(A)`.
- `lemma3_exists_block_length_forall_basis`, `lemma3_exists_block_length`, and
  `lemma3_isChargeBalancedControllable`: Lemma 3 constructing an explicit
  block length `h ≥ 2` via `lcm` of eigenvalue-ratio orders so that `A^h` has simple spectrum
  and `(A^h, S Q)` is controllable for every orthonormal kernel basis `Q`.
- `corollary2_real_spectrum_three_of_basis`, `corollary2_real_spectrum_three`, and
  `corollary2_isChargeBalancedControllable`: Corollary 2 showing `h = 3` suffices for every
  orthonormal kernel basis `Q` when `A` has distinct real eigenvalues and `1 ∉ \sigma(A)`.
- `corollary3_nonRepetitiveMinEnergyControl_eq_inv`: Corollary 3,
  repaired with the explicit block-horizon condition `Fintype.card n ≤ b`, ensuring invertibility
  of `G_{h,b}` and uniqueness of the inverse-Gramian minimum-energy charge-balanced control law.
- `counterexample_corollary3_horizon_one`, `not_corollary3_without_horizon_bound`, and
  `not_corollary3_reachable_without_horizon_bound`: counterexample on `Fin 2 × Fin 1`
  (`h = 2`, `b = 1 < 2`) satisfying all hypotheses of Theorem 1 while `G_{2,1}` is singular and
  `b = 1` block fails to reach `ℝ²`, refuting Corollary 3 (and even `b`-block charge-balanced
  reachability) without `Fintype.card n ≤ b`.

## Source correspondence

- `main.tex` (`arXiv:2512.07506v1`), Section 3.2
  (`Controllability`, lines 218–396):
  - Theorem 1 (`\label{generic_ctr}`, lines 221–284).
  - Corollary 1 (lines 287–289).
  - Lemma 3 (`\label{h_exist}`, lines 294–319).
  - Example 1 (`\label{exmp_1}`, lines 323–354).
  - Corollary 2 (lines 358–361).
  - Corollary 3 (`\label{non_rep_control}`, lines 363–368).

## Standard Lean axioms

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07506

open Matrix

@[expose] public section

section ComplexSpectrum

/-- The complex eigenvalue spectrum `\sigma(A) \subset \mathbb{C}` of a real square matrix
`A : Matrix n n ℝ`. -/
noncomputable abbrev complexSpectrum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Set ℂ :=
  spectrum ℂ (A.map (algebraMap ℝ ℂ))

/-- Defining equation for `complexSpectrum`. -/
theorem complexSpectrum_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    complexSpectrum A = spectrum ℂ (A.map (algebraMap ℝ ℂ)) := rfl

/-- Membership characterization for `complexSpectrum`. -/
@[simp]
lemma mem_complexSpectrum_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (lam : ℂ) :
    lam ∈ complexSpectrum A ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul

/-- `lam ∈ complexSpectrum A` if and only if `lam` is a root of the complexified characteristic
polynomial of `A`. -/
theorem mem_complexSpectrum_iff_isRoot_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (lam : ℂ) :
    lam ∈ complexSpectrum A ↔ (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot lam := by
  rw [complexSpectrum_def, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

/-- `lam ∈ complexSpectrum A` if and only if `lam` admits a nonzero left eigenvector
`vᵀ A = lam vᵀ` over `ℂ`. -/
theorem mem_complexSpectrum_transpose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (lam : ℂ) :
    lam ∈ complexSpectrum A ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ))ᵀ *ᵥ v = lam • v := by
  rw [complexSpectrum_def, ← Matrix.spectrum_transpose, ← Matrix.transpose_map,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]

/-- Predicate asserting that `M : Matrix n n ℝ` has simple complex spectrum, i.e., its
characteristic polynomial has no repeated roots over `ℂ`. -/
def HasSimpleComplexSpectrum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  (M.charpoly.map (algebraMap ℝ ℂ)).Separable

/-- Defining equation for `HasSimpleComplexSpectrum`. -/
theorem hasSimpleComplexSpectrum_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    HasSimpleComplexSpectrum M = (M.charpoly.map (algebraMap ℝ ℂ)).Separable := rfl

/-- Characterization of `HasSimpleComplexSpectrum`. -/
@[simp]
lemma hasSimpleComplexSpectrum_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    HasSimpleComplexSpectrum M ↔ (M.charpoly.map (algebraMap ℝ ℂ)).Separable := Iff.rfl

/-- `HasSimpleComplexSpectrum M` holds if and only if `M` has `Fintype.card n` distinct roots of
its characteristic polynomial in `ℂ`. -/
theorem hasSimpleComplexSpectrum_iff_card_rootSet {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    HasSimpleComplexSpectrum M ↔
      Fintype.card ((M.charpoly.map (algebraMap ℝ ℂ)).rootSet ℂ) = Fintype.card n := by
  classical
  let p : Polynomial ℂ := M.charpoly.map (algebraMap ℝ ℂ)
  have hp_monic : p.Monic := M.charpoly_monic.map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_deg : p.natDegree = Fintype.card n := by
    rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hp_splits : (p.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  rw [hasSimpleComplexSpectrum_iff, ← hp_deg,
    ← Polynomial.card_rootSet_eq_natDegree_iff_of_splits hp_ne hp_splits]

/-- `HasSimpleComplexSpectrum M` holds if and only if the multiset of complex roots of
`M.charpoly` has no duplicates. -/
theorem hasSimpleComplexSpectrum_iff_nodup_roots {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    HasSimpleComplexSpectrum M ↔ (M.charpoly.map (algebraMap ℝ ℂ)).roots.Nodup := by
  let p : Polynomial ℂ := M.charpoly.map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hp_splits : p.Splits := IsAlgClosed.splits p
  rw [hasSimpleComplexSpectrum_iff, ← Polynomial.nodup_roots_iff_of_splits hp_ne hp_splits]

/-- `HasSimpleComplexSpectrum M` is equivalent to `Module.End.HasSimpleSpectrum` for the
complexified linear map `(M.map (algebraMap ℝ ℂ)).toLin'`. -/
theorem hasSimpleComplexSpectrum_iff_hasSimpleSpectrum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    HasSimpleComplexSpectrum M ↔
      Module.End.HasSimpleSpectrum (M.map (algebraMap ℝ ℂ)).toLin' := by
  rw [hasSimpleComplexSpectrum_iff, Module.End.hasSimpleSpectrum_iff, Matrix.charpoly_toLin',
    Matrix.charpoly_map]
  exact ⟨fun h ↦ ⟨IsAlgClosed.splits _, h⟩, fun h ↦ h.2⟩

/-- `A` having simple complex spectrum with all eigenvalues real is equivalent to
`Module.End.HasSimpleSpectrum` for `A.toLin' : Module.End ℝ (n → ℝ)`. -/
theorem hasSimpleRealSpectrum_iff_hasSimpleSpectrum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (HasSimpleComplexSpectrum A ∧ ∀ lam ∈ complexSpectrum A, lam.im = 0) ↔
      Module.End.HasSimpleSpectrum A.toLin' := by
  rw [Module.End.hasSimpleSpectrum_iff, Matrix.charpoly_toLin', hasSimpleComplexSpectrum_iff,
    Polynomial.separable_map, and_comm (a := A.charpoly.Splits)]
  refine and_congr_right fun hsep ↦ ?_
  have hne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hmap_ne : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  constructor
  · intro hreal
    rw [Polynomial.splits_iff_card_roots]
    have hsplitC : (A.charpoly.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    have hcardC : (A.charpoly.map (algebraMap ℝ ℂ)).roots.card = A.charpoly.natDegree := by
      rw [Polynomial.splits_iff_card_roots.mp hsplitC, Polynomial.natDegree_map]
    have hsepC : (A.charpoly.map (algebraMap ℝ ℂ)).Separable :=
      (Polynomial.separable_map (algebraMap ℝ ℂ)).mpr hsep
    have hnodupC : (A.charpoly.map (algebraMap ℝ ℂ)).roots.Nodup :=
      (Polynomial.nodup_roots_iff_of_splits hmap_ne hsplitC).mpr hsepC
    have hle_deg : A.charpoly.roots.card ≤ A.charpoly.natDegree := Polynomial.card_roots' _
    have hinj : Set.InjOn Complex.re ↑(A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have hmem₁ : z₁ ∈ complexSpectrum A := by
        rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots hmap_ne]
        exact Multiset.mem_toFinset.mp (Finset.mem_coe.mp hz₁)
      have hmem₂ : z₂ ∈ complexSpectrum A := by
        rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots hmap_ne]
        exact Multiset.mem_toFinset.mp (Finset.mem_coe.mp hz₂)
      exact Complex.ext hfeq ((hreal z₁ hmem₁).trans (hreal z₂ hmem₂).symm)
    have hsub :
        (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re ⊆
          A.charpoly.roots.toFinset := by
      intro r hr
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      have hz_root : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z :=
        (Polynomial.mem_roots hmap_ne).mp (Multiset.mem_toFinset.mp hz)
      have hz_spec : z ∈ complexSpectrum A :=
        (mem_complexSpectrum_iff_isRoot_charpoly A z).mpr hz_root
      have hz_eq : algebraMap ℝ ℂ z.re = z := Complex.ext rfl (hreal z hz_spec).symm
      have hr_eval : algebraMap ℝ ℂ (A.charpoly.eval z.re) = 0 := by
        rw [← Polynomial.eval_map_apply, hz_eq]
        exact hz_root
      have hr_root : A.charpoly.IsRoot z.re :=
        (map_eq_zero (algebraMap ℝ ℂ)).mp hr_eval
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hr_root)
    have hle_roots : (A.charpoly.map (algebraMap ℝ ℂ)).roots.card ≤ A.charpoly.roots.card := by
      calc
        (A.charpoly.map (algebraMap ℝ ℂ)).roots.card
            = (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.card :=
              (Multiset.toFinset_card_of_nodup hnodupC).symm
        _ = ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ A.charpoly.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ A.charpoly.roots.card := Multiset.toFinset_card_le _
    omega
  · intro hsplit lam hlam
    rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots hmap_ne,
      hsplit.roots_map (algebraMap ℝ ℂ)] at hlam
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hlam
    rfl

private lemma pow_transpose_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) {v : n → ℂ} {lam : ℂ} (hv : B *ᵥ v = lam • v) (k : ℕ) :
    (B ^ k) *ᵥ v = (lam ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]

/-- **Left-eigenvector inheritance**: if `A^h` has simple complex spectrum and `v ≠ 0` is a left
eigenvector of `A^h` with eigenvalue `mu`, then `v` is also a left eigenvector of `A` with some
eigenvalue `lam ∈ ℂ` satisfying `lam ^ h = mu`. -/
theorem exists_left_eigenvector_of_pow_hasSimpleComplexSpectrum {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} {h : ℕ} (hsimp : HasSimpleComplexSpectrum (A ^ h))
    {v : n → ℂ} (hv : v ≠ 0) {mu : ℂ}
    (hmu : ((A ^ h).map (algebraMap ℝ ℂ))ᵀ *ᵥ v = mu • v) :
    ∃ lam : ℂ, (A.map (algebraMap ℝ ℂ))ᵀ *ᵥ v = lam • v ∧ lam ^ h = mu := by
  let A_C : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let M : Matrix n n ℂ := (A_Cᵀ) ^ h
  have hM_eq : ((A ^ h).map (algebraMap ℝ ℂ))ᵀ = M := by
    rw [Matrix.map_pow, Matrix.transpose_pow]
  have hMv : M *ᵥ v = mu • v := by
    rwa [← hM_eq]
  have hM_sep : M.charpoly.Separable := by
    have hchar : M.charpoly = (A ^ h).charpoly.map (algebraMap ℝ ℂ) := by
      rw [← hM_eq, Matrix.charpoly_transpose, Matrix.charpoly_map]
    rw [hchar]
    exact hsimp
  let φ : Module.End ℂ (n → ℂ) := M.toLin'
  have hφ_sep : φ.charpoly.Separable := by
    rwa [Matrix.charpoly_toLin']
  have hmult : φ.charpoly.rootMultiplicity mu ≤ 1 :=
    Polynomial.rootMultiplicity_le_one_of_separable hφ_sep mu
  have hfinrank : Module.finrank ℂ (φ.eigenspace mu) ≤ 1 :=
    (LinearMap.finrank_eigenspace_le φ mu).trans hmult
  let w : n → ℂ := A_Cᵀ *ᵥ v
  have hw_eig : M *ᵥ w = mu • w := by
    dsimp [M, w]
    rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ', ← Matrix.mulVec_mulVec,
      show ((A_Cᵀ) ^ h) *ᵥ v = mu • v from hMv, Matrix.mulVec_smul]
  have hv_mem : v ∈ φ.eigenspace mu := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hMv
  have hw_mem : w ∈ φ.eigenspace mu := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hw_eig
  have hspan_le : Submodule.span ℂ ({v} : Set (n → ℂ)) ≤ φ.eigenspace mu :=
    (Submodule.span_singleton_le_iff_mem v _).mpr hv_mem
  have hspan : Submodule.span ℂ ({v} : Set (n → ℂ)) = φ.eigenspace mu := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
    have hle1 : Module.finrank ℂ (Submodule.span ℂ ({v} : Set (n → ℂ))) ≤
        Module.finrank ℂ (φ.eigenspace mu) := Submodule.finrank_mono hspan_le
    rw [finrank_span_singleton hv] at hle1 ⊢
    omega
  have hw_span : w ∈ Submodule.span ℂ ({v} : Set (n → ℂ)) := by
    rwa [hspan]
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hw_span
  refine ⟨lam, hlam.symm, ?_⟩
  have hpow : M *ᵥ v = (lam ^ h) • v :=
    pow_transpose_mulVec_of_eigenvector A_Cᵀ hlam.symm h
  rw [hMv] at hpow
  exact smul_left_injective ℂ hv hpow.symm

end ComplexSpectrum

section Theorem1AndCorollaries

/-- Lifted controllability of `(A^h, S Q)` under the hypotheses of Theorem 1
for any orthonormal kernel basis `Q` of `chargeBalanceMatrix h m`. -/
theorem isControllable_lifted_of_hasSimpleComplexSpectrum {n m k : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    {h : ℕ} (hh : 2 ≤ h) (hsimp : HasSimpleComplexSpectrum (A ^ h))
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q) :
    Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro mu v hv hmu
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hmu' : ((A ^ h).map f)ᵀ *ᵥ v = mu • v := by
    rwa [← Matrix.transpose_map]
  obtain ⟨lam, hlam, hlam_pow⟩ :=
    exists_left_eigenvector_of_pow_hasSimpleComplexSpectrum hsimp hv hmu'
  have hlam_spec : lam ∈ complexSpectrum A :=
    (mem_complexSpectrum_transpose_iff A lam).mpr ⟨v, hv, hlam⟩
  have hlam_ne_one : lam ≠ 1 := fun heq ↦ h1 (heq ▸ hlam_spec)
  have hBv : (B.map f)ᵀ *ᵥ v ≠ 0 := by
    rw [← Matrix.transpose_map]
    exact Matrix.isControllable_real_iff_pbh.mp hctrl lam v hv (by rwa [Matrix.transpose_map])
  intro hSQv
  rw [Matrix.transpose_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec] at hSQv
  let w : Fin h × m → ℂ := ((blockControllabilityMatrix A B h).map f)ᵀ *ᵥ v
  have hQw : (Q.map f)ᵀ *ᵥ w = 0 := hSQv
  have hQw_re : Qᵀ *ᵥ (fun q ↦ (w q).re) = 0 := by
    ext r
    have hr := congrArg Complex.re (congrFun hQw r)
    simpa [Matrix.mulVec, dotProduct, f] using hr
  have hQw_im : Qᵀ *ᵥ (fun q ↦ (w q).im) = 0 := by
    ext r
    have hr := congrArg Complex.im (congrFun hQw r)
    simpa [Matrix.mulVec, dotProduct, f] using hr
  obtain ⟨α_re, hα_re⟩ := (hQ.transpose_mulVec_eq_zero_iff _).mp hQw_re
  obtain ⟨α_im, hα_im⟩ := (hQ.transpose_mulVec_eq_zero_iff _).mp hQw_im
  let α : m → ℂ := fun j ↦ ⟨α_re j, α_im j⟩
  have hw_eq : ∀ (r : Fin h) (j : m), w (r, j) = α j := fun r j ↦ by
    apply Complex.ext
    · exact hα_re r j
    · exact hα_im r j
  have hw_formula : ∀ (r : Fin h) (j : m),
      w (r, j) = lam ^ (h - 1 - (r : ℕ)) * ((B.map f)ᵀ *ᵥ v) j := by
    intro r j
    have hpow_v : ((A.map f)ᵀ ^ (h - 1 - (r : ℕ))) *ᵥ v =
        (lam ^ (h - 1 - (r : ℕ))) • v :=
      pow_transpose_mulVec_of_eigenvector (A.map f)ᵀ hlam (h - 1 - (r : ℕ))
    have hmat : (((A.map f) ^ (h - 1 - (r : ℕ)) * (B.map f))ᵀ *ᵥ v) j =
        lam ^ (h - 1 - (r : ℕ)) * ((B.map f)ᵀ *ᵥ v) j := by
      rw [Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mulVec_mulVec, hpow_v,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hmat]
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      blockControllabilityMatrix_apply, Matrix.mul_apply, f]
    have hApow : ∀ (i i₁ : n),
        (algebraMap ℝ ℂ) ((A ^ (h - 1 - (r : ℕ))) i i₁) =
          ((A.map (algebraMap ℝ ℂ)) ^ (h - 1 - (r : ℕ))) i i₁ := fun i i₁ ↦ by
      rw [← Matrix.map_apply (M := A ^ (h - 1 - (r : ℕ))) (f := algebraMap ℝ ℂ), Matrix.map_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    simp only [map_mul, hApow, Finset.sum_mul]
  let r₁ : Fin h := ⟨h - 1, by omega⟩
  let r₀ : Fin h := ⟨h - 2, by omega⟩
  have hα_eq : α = (B.map f)ᵀ *ᵥ v := by
    ext j
    have h1j := (hw_eq r₁ j).symm.trans (hw_formula r₁ j)
    have hexp : h - 1 - (r₁ : ℕ) = 0 := by simp [r₁]
    rw [hexp, pow_zero, one_mul] at h1j
    exact h1j
  have hlam_eq : lam • ((B.map f)ᵀ *ᵥ v) = (B.map f)ᵀ *ᵥ v := by
    ext j
    have h0j := (hw_eq r₀ j).symm.trans (hw_formula r₀ j)
    have hexp : h - 1 - (r₀ : ℕ) = 1 := by simp [r₀]; omega
    rw [hexp, pow_one, hα_eq] at h0j
    simpa [smul_eq_mul] using h0j.symm
  have hsub : (lam - 1) • ((B.map f)ᵀ *ᵥ v) = 0 := by
    rw [sub_smul, one_smul, hlam_eq, sub_self]
  have hsub_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam_ne_one
  exact hBv ((smul_eq_zero.mp hsub).resolve_left hsub_ne)

/-- **Theorem 1 (`\label{generic_ctr}`, `main.tex:221-228`)**: A discrete-time linear system
`(A, B)` is controllable under charge-balanced inputs if `(A, B)` is controllable,
`1 ∉ \sigma(A)`, and there exists `h ≥ 2` such that `A^h` has a simple complex spectrum. -/
theorem theorem1_isChargeBalancedControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    {h : ℕ} (hh : 2 ≤ h) (hsimp : HasSimpleComplexSpectrum (A ^ h)) :
    IsChargeBalancedControllable A B :=
  isChargeBalancedControllable_of_lifted_isControllable hh
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m)
    (isControllable_lifted_of_hasSimpleComplexSpectrum hctrl h1 hh hsimp
      (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m))

/-- **Corollary 1 (`main.tex:287-289`)**: If `(A, B)` is controllable under charge-balanced
inputs, then `(A, B)` is controllable in the classical sense and `1 ∉ \sigma(A)`. -/
theorem corollary1_necessary_conditions {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hcb : IsChargeBalancedControllable A B) :
    Matrix.IsControllable A B ∧ (1 : ℂ) ∉ complexSpectrum A := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isControllable_iff_forall_exists_control]
    intro x₀ x_f
    obtain ⟨h, b, _, _, u, _, htraj⟩ := hcb x₀ x_f
    exact ⟨b * h, u, htraj⟩
  · intro h1
    obtain ⟨v, hv, hAv⟩ := (mem_complexSpectrum_transpose_iff A 1).mp h1
    rw [one_smul] at hAv
    have hex_idx : ∃ i₀ : n, v i₀ ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨i₀, hi₀⟩ := hex_idx
    have hre_or_im : (v i₀).re ≠ 0 ∨ (v i₀).im ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hi₀ (Complex.ext hboth.1 hboth.2)
    let w : n → ℝ := if (v i₀).re ≠ 0 then fun i ↦ (v i).re else fun i ↦ (v i).im
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hw_i0 := congrFun hw0 i₀
      dsimp only [w] at hw_i0
      split_ifs at hw_i0 with hre
      · exact hre hw_i0
      · exact (hre_or_im.resolve_left hre) hw_i0
    have hAw : Aᵀ *ᵥ w = w := by
      ext i
      dsimp only [w]
      split_ifs with hre
      · have hi := congrArg Complex.re (congrFun hAv i)
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Complex.mul_re] using hi
      · have hi := congrArg Complex.im (congrFun hAv i)
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Complex.mul_im] using hi
    have hAw_pow : ∀ k : ℕ, (Aᵀ ^ k) *ᵥ w = w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hAw]
    obtain ⟨h, b, hh, _, u, hu_cb, htraj⟩ := hcb 0 w
    have horth : ∀ p ≤ b, w ⬝ᵥ Matrix.controlTrajectory A B 0 u (p * h) = 0 := by
      intro p
      induction p with
      | zero => simp
      | succ p ih =>
        intro hp_le
        rw [controlTrajectory_block_step, dotProduct_add]
        have h1_zero : w ⬝ᵥ ((A ^ h) *ᵥ Matrix.controlTrajectory A B 0 u (p * h)) = 0 := by
          rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
            Matrix.transpose_pow, hAw_pow h, dotProduct_comm, ih (Nat.le_of_succ_le hp_le)]
        rw [h1_zero, zero_add, blockControllabilityMatrix_mulVec, dotProduct_sum]
        have hterm : ∀ i : Fin h,
            w ⬝ᵥ ((A ^ (h - 1 - (i : ℕ)) * B) *ᵥ fun j ↦ blockVec u h p (i, j)) =
              (Bᵀ *ᵥ w) ⬝ᵥ u (p * h + (i : ℕ)) := fun i ↦ by
          rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
            Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mulVec_mulVec, hAw_pow,
            dotProduct_comm]
          rfl
        simp_rw [hterm, ← dotProduct_sum]
        have hcb_p := (chargeBalanceMatrix_mulVec_blockVec_eq_zero_iff u p).mp
          (hu_cb p (Nat.lt_of_succ_le hp_le))
        rw [hcb_p, dotProduct_zero]
    have hww : w ⬝ᵥ w = 0 := by
      have hb := horth b le_rfl
      rwa [htraj] at hb
    exact hw_ne (dotProduct_self_eq_zero.mp hww)

end Theorem1AndCorollaries

section Lemma3AndCorollaries

/-- If `A` has simple complex spectrum and the `h`-th power map `lam ↦ lam ^ h` is injective on
`complexSpectrum A`, then `A^h` also has simple complex spectrum. -/
theorem hasSimpleComplexSpectrum_pow_of_injOn {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hsimp : HasSimpleComplexSpectrum A) (h : ℕ)
    (hinj : Set.InjOn (fun lam : ℂ ↦ lam ^ h) (complexSpectrum A)) :
    HasSimpleComplexSpectrum (A ^ h) := by
  classical
  let pA : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  let pAh : Polynomial ℂ := (A ^ h).charpoly.map (algebraMap ℝ ℂ)
  have hpAh_ne : pAh ≠ 0 := ((A ^ h).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hpAh_deg : pAh.natDegree = Fintype.card n := by
    rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hcard_pA : Fintype.card (pA.rootSet ℂ) = Fintype.card n :=
    (hasSimpleComplexSpectrum_iff_card_rootSet A).mp hsimp
  have hmem_Ah : ∀ lam ∈ pA.rootSet ℂ, lam ^ h ∈ pAh.rootSet ℂ := by
    intro lam hlam
    have hroot : pA.IsRoot lam := (Polynomial.mem_rootSet.mp hlam).2
    have hspec : lam ∈ complexSpectrum A :=
      (mem_complexSpectrum_iff_isRoot_charpoly A lam).mpr hroot
    obtain ⟨v, hv, hAv⟩ := (mem_complexSpectrum_iff A lam).mp hspec
    have hAhv : ((A ^ h).map (algebraMap ℝ ℂ)) *ᵥ v = (lam ^ h) • v := by
      rw [Matrix.map_pow]
      exact pow_transpose_mulVec_of_eigenvector (A.map (algebraMap ℝ ℂ)) hAv h
    have hspec_h : lam ^ h ∈ complexSpectrum (A ^ h) :=
      (mem_complexSpectrum_iff (A ^ h) (lam ^ h)).mpr ⟨v, hv, hAhv⟩
    have hroot_h : pAh.IsRoot (lam ^ h) :=
      (mem_complexSpectrum_iff_isRoot_charpoly (A ^ h) (lam ^ h)).mp hspec_h
    exact Polynomial.mem_rootSet.mpr ⟨hpAh_ne, hroot_h⟩
  let fMap : pA.rootSet ℂ → pAh.rootSet ℂ :=
    fun lam ↦ ⟨lam.1 ^ h, hmem_Ah lam.1 lam.2⟩
  have hf_inj : Function.Injective fMap := by
    intro x y hxy
    have hxeq : x.1 ^ h = y.1 ^ h := congrArg Subtype.val hxy
    have hx_spec : x.1 ∈ complexSpectrum A :=
      (mem_complexSpectrum_iff_isRoot_charpoly A x.1).mpr (Polynomial.mem_rootSet.mp x.2).2
    have hy_spec : y.1 ∈ complexSpectrum A :=
      (mem_complexSpectrum_iff_isRoot_charpoly A y.1).mpr (Polynomial.mem_rootSet.mp y.2).2
    exact Subtype.ext (hinj hx_spec hy_spec hxeq)
  have hcard_le : Fintype.card n ≤ Fintype.card (pAh.rootSet ℂ) := by
    rw [← hcard_pA]
    exact Fintype.card_le_of_injective fMap hf_inj
  rw [hasSimpleComplexSpectrum_iff]
  exact Polynomial.separable_of_natDegree_le_card_rootSet hpAh_ne (hpAh_deg ▸ hcard_le)

private lemma exists_pow_hasSimpleComplexSpectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hsimp : HasSimpleComplexSpectrum A) :
    ∃ h ≥ 2, HasSimpleComplexSpectrum (A ^ h) := by
  classical
  let pA : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  let S : Finset ℂ := pA.roots.toFinset
  have hpA_ne : pA ≠ 0 := (A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hmem_S : ∀ lam : ℂ, lam ∈ S ↔ lam ∈ complexSpectrum A := fun lam ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpA_ne,
      mem_complexSpectrum_iff_isRoot_charpoly]
  let ordPair : ℂ × ℂ → ℕ := fun q ↦
    if hq : ∃ k : ℕ, 1 ≤ k ∧ q.1 ^ k = q.2 ^ k then Nat.find hq else 1
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter fun q ↦ q.1 ≠ q.2
  let L : ℕ := pairs.lcm ordPair
  let h : ℕ := L + 1
  have hL_pos : 1 ≤ L := by
    have hord_pos : ∀ q, 1 ≤ ordPair q := fun q ↦ by
      dsimp [ordPair]
      split_ifs with hex
      · exact (Nat.find_spec hex).1
      · exact le_rfl
    have hL_ne : L ≠ 0 := by
      intro h0
      obtain ⟨q, _, hq0⟩ := (Finset.lcm_eq_zero_iff).mp h0
      have := hord_pos q
      omega
    omega
  refine ⟨h, by omega, ?_⟩
  refine hasSimpleComplexSpectrum_pow_of_injOn hsimp h fun lam₁ hlam₁ lam₂ hlam₂ hpow_eq ↦ ?_
  dsimp only at hpow_eq
  by_contra hne
  have hq_mem : (lam₁, lam₂) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem_S lam₁).mpr hlam₁,
      (hmem_S lam₂).mpr hlam₂⟩, hne⟩
  have hex : ∃ k : ℕ, 1 ≤ k ∧ lam₁ ^ k = lam₂ ^ k := ⟨h, by omega, hpow_eq⟩
  let d : ℕ := ordPair (lam₁, lam₂)
  have hd_spec : 1 ≤ d ∧ lam₁ ^ d = lam₂ ^ d := by
    dsimp [d, ordPair]
    simp only [hex, ↓reduceDIte]
    exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2⟩
  have hd_dvd_L : d ∣ L := Finset.dvd_lcm hq_mem
  obtain ⟨q, hqL⟩ := hd_dvd_L
  have hh_eq : h = d * q + 1 := by simp [h, hqL]
  have hpow_step : lam₁ ^ h = lam₂ ^ (d * q) * lam₁ := by
    rw [hh_eq, pow_add, pow_mul, hd_spec.2, pow_one, ← pow_mul]
  have hpow_step₂ : lam₂ ^ h = lam₂ ^ (d * q) * lam₂ := by
    rw [hh_eq, pow_add, pow_one]
  have hlam₂_ne : lam₂ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero L)] at hpow_eq
    exact hne ((eq_zero_of_pow_eq_zero hpow_eq).trans h0.symm)
  have hpow_ne : lam₂ ^ (d * q) ≠ 0 := pow_ne_zero (d * q) hlam₂_ne
  rw [hpow_step, hpow_step₂] at hpow_eq
  exact hne (mul_left_cancel₀ hpow_ne hpow_eq)

/-- **Lemma 3 (`\label{h_exist}`, `main.tex:294-296`)**: If `(A, B)` is controllable,
`1 ∉ \sigma(A)`, and `A` has simple complex spectrum, then there exists a block length `h ≥ 2`
such that `(A^h, S Q)` is controllable for every orthonormal kernel basis `Q` of
`chargeBalanceMatrix h m`. -/
theorem lemma3_exists_block_length_forall_basis {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : HasSimpleComplexSpectrum A) :
    ∃ h ≥ 2, ∀ {k : Type*} [Fintype k] [DecidableEq k] {Q : Matrix (Fin h × m) k ℝ},
      IsChargeBalancedKernelBasis Q →
      Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q) := by
  obtain ⟨h, hh, hsimp_h⟩ := exists_pow_hasSimpleComplexSpectrum hsimp
  exact ⟨h, hh, fun hQ ↦
    isControllable_lifted_of_hasSimpleComplexSpectrum hctrl h1 hh hsimp_h hQ⟩

/-- **Lemma 3 (`\label{h_exist}`, `main.tex:294-296`)**: If `(A, B)` is controllable,
`1 ∉ \sigma(A)`, and `A` has simple complex spectrum, then there exists a block length `h ≥ 2`
such that `(A^h, S Q)` is controllable. -/
theorem lemma3_exists_block_length {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : HasSimpleComplexSpectrum A) :
    ∃ h ≥ 2, Matrix.IsControllable (A ^ h)
      (blockControllabilityMatrix A B h * canonicalChargeBalanceBasis h m) := by
  obtain ⟨h, hh, hforall⟩ := lemma3_exists_block_length_forall_basis hctrl h1 hsimp
  exact ⟨h, hh, hforall (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m)⟩

/-- Immediate consequence of Lemma 3: if `(A, B)` is controllable, `1 ∉ \sigma(A)`, and `A` has
simple complex spectrum, then `(A, B)` is controllable under charge-balanced inputs. -/
theorem lemma3_isChargeBalancedControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : HasSimpleComplexSpectrum A) :
    IsChargeBalancedControllable A B := by
  obtain ⟨h, hh, hctrl_h⟩ := lemma3_exists_block_length hctrl h1 hsimp
  exact isChargeBalancedControllable_of_lifted_isControllable hh
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m) hctrl_h

/-- **Corollary 2 (`main.tex:358-360`)**: If `(A, B)` is controllable, `1 ∉ \sigma(A)`, and all
eigenvalues of `A` are real and distinct, then `(A^3, S Q)` is controllable at `h = 3` for every
orthonormal kernel basis `Q` of `chargeBalanceMatrix 3 m`. -/
theorem corollary2_real_spectrum_three_of_basis {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : HasSimpleComplexSpectrum A)
    (hreal : ∀ lam ∈ complexSpectrum A, lam.im = 0)
    {Q : Matrix (Fin 3 × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q) :
    Matrix.IsControllable (A ^ 3) (blockControllabilityMatrix A B 3 * Q) := by
  have hsimp3 : HasSimpleComplexSpectrum (A ^ 3) := by
    refine hasSimpleComplexSpectrum_pow_of_injOn hsimp 3 fun lam₁ hlam₁ lam₂ hlam₂ hcube ↦ ?_
    have him₁ : lam₁.im = 0 := hreal lam₁ hlam₁
    have him₂ : lam₂.im = 0 := hreal lam₂ hlam₂
    have hre₁ : (lam₁.re : ℂ) = lam₁ := Complex.ext rfl him₁.symm
    have hre₂ : (lam₂.re : ℂ) = lam₂ := Complex.ext rfl him₂.symm
    rw [← hre₁, ← hre₂] at hcube
    have hreal_cube : lam₁.re ^ 3 = lam₂.re ^ 3 := by
      have hre := congrArg Complex.re hcube
      simpa [pow_three] using hre
    have hre_eq : lam₁.re = lam₂.re :=
      (Odd.strictMono_pow (by decide : Odd 3)).injective hreal_cube
    rw [← hre₁, ← hre₂, hre_eq]
  exact isControllable_lifted_of_hasSimpleComplexSpectrum hctrl h1 (by omega) hsimp3 hQ

/-- **Corollary 2 (`main.tex:358-360`)**: If `(A, B)` is controllable, `1 ∉ \sigma(A)`, and all
eigenvalues of `A` are real and distinct, then `(A^3, S Q)` is controllable for `h = 3`. -/
theorem corollary2_real_spectrum_three {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : HasSimpleComplexSpectrum A)
    (hreal : ∀ lam ∈ complexSpectrum A, lam.im = 0) :
    Matrix.IsControllable (A ^ 3)
      (blockControllabilityMatrix A B 3 * canonicalChargeBalanceBasis 3 m) :=
  corollary2_real_spectrum_three_of_basis hctrl h1 hsimp hreal
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m)

/-- Immediate consequence of Corollary 2: if `(A, B)` is controllable, `1 ∉ \sigma(A)`, and all
eigenvalues of `A` are real and distinct, then `(A, B)` is controllable under charge-balanced
inputs. -/
theorem corollary2_isChargeBalancedControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : HasSimpleComplexSpectrum A)
    (hreal : ∀ lam ∈ complexSpectrum A, lam.im = 0) :
    IsChargeBalancedControllable A B :=
  isChargeBalancedControllable_of_lifted_isControllable (by omega)
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) m)
    (corollary2_real_spectrum_three hctrl h1 hsimp hreal)

/-- Restatement of Corollary 2 using `Module.End.HasSimpleSpectrum` on `A.toLin'`. -/
theorem corollary2_isChargeBalancedControllable_of_hasSimpleSpectrum {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    (hsimp : Module.End.HasSimpleSpectrum A.toLin') :
    IsChargeBalancedControllable A B := by
  obtain ⟨hsimpC, hreal⟩ := (hasSimpleRealSpectrum_iff_hasSimpleSpectrum A).mpr hsimp
  exact corollary2_isChargeBalancedControllable hctrl h1 hsimpC hreal

/-- **Corollary 3 (`\label{non_rep_control}`, `main.tex:363-368`, repaired with
`Fintype.card n ≤ b`)**: Under the hypotheses of Theorem 1 with block length `h ≥ 2` and block
horizon `b ≥ Fintype.card n`, the `b`-block controllability Gramian `G_{h,b}` is invertible and
the unique minimum-energy charge-balanced control steering `x₀` to `x_f` in `b` blocks is
`U_p^* = Q Qᵀ Sᵀ (\bar{A}ᵀ)^{b - 1 - p} G_{h,b}⁻¹ (x_f - \bar{A}^b x_0)`. -/
theorem corollary3_nonRepetitiveMinEnergyControl_eq_inv {n m k : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (h1 : (1 : ℂ) ∉ complexSpectrum A)
    {h : ℕ} (hh : 2 ≤ h) (hsimp : HasSimpleComplexSpectrum (A ^ h))
    {Q : Matrix (Fin h × m) k ℝ} (hQ : IsChargeBalancedKernelBasis Q)
    {b : ℕ} (hb : Fintype.card n ≤ b) (x₀ x_f : n → ℝ) :
    IsUnit (blockControllabilityGramian A B Q b) ∧
      (∀ p < b, nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p =
        (Q * Qᵀ * (blockControllabilityMatrix A B h)ᵀ * ((A ^ h)ᵀ ^ (b - 1 - p)) *
          (blockControllabilityGramian A B Q b)⁻¹) *ᵥ (x_f - ((A ^ h) ^ b) *ᵥ x₀)) ∧
      (∀ p : ℕ, chargeBalanceMatrix h m *ᵥ
        blockVec (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) h p = 0) ∧
      Matrix.controlTrajectory A B x₀
        (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) (b * h) = x_f ∧
      (∀ u : ℕ → m → ℝ,
        (∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0) →
        Matrix.controlTrajectory A B x₀ u (b * h) = x_f →
        Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ≤
          Matrix.controlEnergy (b * h) u ∧
        (Matrix.controlEnergy (b * h) u =
          Matrix.controlEnergy (b * h) (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) ↔
          ∀ p < b, blockVec u h p = nonRepetitiveMinEnergyBlock A B Q b x₀ x_f p)) := by
  have hctrl_lifted : Matrix.IsControllable (A ^ h) (blockControllabilityMatrix A B h * Q) :=
    isControllable_lifted_of_hasSimpleComplexSpectrum hctrl h1 hh hsimp hQ
  have hposdef : (blockControllabilityGramian A B Q b).PosDef :=
    posDef_blockControllabilityGramian_of_le hctrl_lifted hb
  have hunit : IsUnit (blockControllabilityGramian A B Q b) := hposdef.isUnit
  have hreach : x_f - ((A ^ h) ^ b) *ᵥ x₀ ∈
      LinearMap.range (blockControllabilityGramian A B Q b).mulVecLin := by
    have hsurj : Function.Surjective (blockControllabilityGramian A B Q b).mulVecLin := by
      rw [← LinearMap.range_eq_top, blockControllabilityGramian_def,
        Matrix.range_controllabilityGramian_eq_reachableSubmoduleUpTo,
        Matrix.reachableSubmoduleUpTo_eq_of_card_le hb]
      exact hctrl_lifted
    exact hsurj _
  refine ⟨hunit,
    fun p hp ↦ nonRepetitiveMinEnergyBlock_eq_inv_of_le hctrl_lifted hb x₀ x_f hp,
    chargeBalance_nonRepetitiveMinEnergyControl A B hQ b x₀ x_f,
    controlTrajectory_nonRepetitiveMinEnergyControl A B Q b x₀ x_f hreach,
    fun u hu_cb hu_traj ↦ ⟨?_, ?_⟩⟩
  · exact controlEnergy_nonRepetitiveMinEnergyControl_le A B hQ b x₀ x_f hreach hu_cb hu_traj
  · exact controlEnergy_eq_nonRepetitiveMinEnergyControl_iff
      A B hQ b x₀ x_f hreach hu_cb hu_traj

end Lemma3AndCorollaries

section Corollary3Counterexample

/-- State transition matrix `A` from Example 1 (`\label{exmp_1}`, `main.tex:326-328`):
rotation by `2π / 3` on `ℝ²`. -/
noncomputable def exmp1MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -(1 / 2 : ℝ) else -(Real.sqrt 3 / 2)
    else
      if j = 0 then Real.sqrt 3 / 2 else -(1 / 2 : ℝ)

/-- Input matrix `B = [1; 0]` from Example 1 (`\label{exmp_1}`, `main.tex:329-331`). -/
def exmp1MatrixB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0

/-- Defining equation for `exmp1MatrixA`. -/
theorem exmp1MatrixA_def :
    exmp1MatrixA =
      Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then
          if j = 0 then -(1 / 2 : ℝ) else -(Real.sqrt 3 / 2)
        else
          if j = 0 then Real.sqrt 3 / 2 else -(1 / 2 : ℝ) := rfl

/-- Defining equation for `exmp1MatrixB`. -/
theorem exmp1MatrixB_def :
    exmp1MatrixB = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `exmp1MatrixA`. -/
@[simp]
lemma exmp1MatrixA_apply (i j : Fin 2) :
    exmp1MatrixA i j =
      if i = 0 then
        if j = 0 then -(1 / 2 : ℝ) else -(Real.sqrt 3 / 2)
      else
        if j = 0 then Real.sqrt 3 / 2 else -(1 / 2 : ℝ) := rfl

/-- Entrywise evaluation of `exmp1MatrixB`. -/
@[simp]
lemma exmp1MatrixB_apply (i : Fin 2) (j : Fin 1) :
    exmp1MatrixB i j = if i = 0 then (1 : ℝ) else 0 := rfl

/-- `(exmp1MatrixA, exmp1MatrixB)` is controllable. -/
theorem isControllable_exmp1 : Matrix.IsControllable exmp1MatrixA exmp1MatrixB := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin]
  refine eq_top_iff.mpr fun x _ ↦ ?_
  let e : Fin 1 → ℝ := fun _ ↦ 1
  have hb0 : (exmp1MatrixA ^ 0 * exmp1MatrixB) *ᵥ e ∈
      Matrix.reachableSubmoduleUpTo exmp1MatrixA exmp1MatrixB 2 :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) e
  have hb1 : (exmp1MatrixA ^ 1 * exmp1MatrixB) *ᵥ e ∈
      Matrix.reachableSubmoduleUpTo exmp1MatrixA exmp1MatrixB 2 :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) e
  have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
  let c₁ : ℝ := x 0 + x 1 / Real.sqrt 3
  let c₂ : ℝ := 2 * x 1 / Real.sqrt 3
  have hcomb : x = c₁ • ((exmp1MatrixA ^ 0 * exmp1MatrixB) *ᵥ e) +
      c₂ • ((exmp1MatrixA ^ 1 * exmp1MatrixB) *ᵥ e) := by
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, Matrix.one_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mul_apply,
        exmp1MatrixA_apply, exmp1MatrixB_apply, e, c₁, c₂]
      norm_num
      field_simp [hs_ne]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, Matrix.one_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mul_apply,
        exmp1MatrixA_apply, exmp1MatrixB_apply, e, c₁, c₂]
      norm_num
      field_simp [hs_ne]
  rw [hcomb]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ hb0) (Submodule.smul_mem _ c₂ hb1)

/-- `1 ∉ \sigma(exmp1MatrixA)`. -/
theorem one_not_mem_complexSpectrum_exmp1 : (1 : ℂ) ∉ complexSpectrum exmp1MatrixA := by
  rw [mem_complexSpectrum_iff]
  rintro ⟨v, hv, hAv⟩
  have h0 := congrFun hAv 0
  have h1 := congrFun hAv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    exmp1MatrixA_apply, Pi.smul_apply, one_smul] at h0 h1
  norm_num at h0 h1
  have hs_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hv0_6 : v 0 * 6 = 0 := by
    linear_combination (-3 : ℂ) * h0 + (Real.sqrt 3 : ℂ) * h1 -
      (1 / 2 : ℂ) * (v 0) * hs_sq
  have hv1_6 : v 1 * 6 = 0 := by
    linear_combination (-Real.sqrt 3 : ℂ) * h0 + (-3 : ℂ) * h1 -
      (1 / 2 : ℂ) * (v 1) * hs_sq
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_6).resolve_right (by norm_num)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_6).resolve_right (by norm_num)
  apply hv
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

private lemma exmp1MatrixA_sq_apply (i j : Fin 2) :
    (exmp1MatrixA ^ 2) i j =
      if i = 0 then
        if j = 0 then -(1 / 2 : ℝ) else Real.sqrt 3 / 2
      else
        if j = 0 then -(Real.sqrt 3 / 2) else -(1 / 2 : ℝ) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, exmp1MatrixA_apply] <;>
    norm_num <;>
    linarith [hs3]

/-- `exmp1MatrixA ^ 2` has simple complex spectrum (distinct eigenvalues `e^{\pm 2\pi i / 3}`). -/
theorem hasSimpleComplexSpectrum_exmp1_sq : HasSimpleComplexSpectrum (exmp1MatrixA ^ 2) := by
  classical
  let p : Polynomial ℂ := ((exmp1MatrixA ^ 2).charpoly).map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := (((exmp1MatrixA ^ 2).charpoly_monic).map (algebraMap ℝ ℂ)).ne_zero
  have hp_deg : p.natDegree = 2 := by
    rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let z₁ : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  let z₂ : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have him := congrArg Complex.im heq
    dsimp [z₁, z₂] at him
    have hs_pos : 0 < Real.sqrt 3 := by positivity
    linarith
  have heig : ∀ (s : ℝ), s ^ 2 = 3 →
      (⟨-(1 / 2 : ℝ), s / 2⟩ : ℂ) ∈ p.rootSet ℂ := by
    intro s hs_sq
    rw [Polynomial.mem_rootSet]
    refine ⟨hp_ne, ?_⟩
    have hmap : p.map (algebraMap ℂ ℂ) = p := Polynomial.map_id
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap,
      ← Polynomial.IsRoot.def, ← mem_complexSpectrum_iff_isRoot_charpoly, mem_complexSpectrum_iff]
    let v : Fin 2 → ℂ := fun i ↦ if i = 0 then (Real.sqrt 3 : ℂ) else (s : ℂ) * Complex.I
    have hv0 : v 0 ≠ 0 := by
      simp only [v, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
      positivity
    refine ⟨v, fun hv_eq ↦ hv0 (congrFun hv_eq 0), ?_⟩
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        exmp1MatrixA_sq_apply, Pi.smul_apply, smul_eq_mul, v]
      apply Complex.ext <;> simp; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        exmp1MatrixA_sq_apply, Pi.smul_apply, smul_eq_mul, v]
      apply Complex.ext <;> simp
      linarith
  have hz₁_mem : z₁ ∈ p.rootSet ℂ :=
    heig (Real.sqrt 3) (Real.sq_sqrt (by norm_num))
  have hz₂_mem : z₂ ∈ p.rootSet ℂ := by
    have hsq : (-Real.sqrt 3) ^ 2 = 3 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have hz₂_eq : z₂ = ⟨-(1 / 2 : ℝ), (-Real.sqrt 3) / 2⟩ := by
      apply Complex.ext <;> simp [z₂]; ring
    rw [hz₂_eq]
    exact heig (-Real.sqrt 3) hsq
  have hsub : ({z₁, z₂} : Finset ℂ) ⊆ (p.rootSet ℂ).toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Set.mem_toFinset]
    rcases hz with rfl | rfl
    · exact hz₁_mem
    · exact hz₂_mem
  have hcard : 2 ≤ Fintype.card (p.rootSet ℂ) := by
    rw [← Set.toFinset_card]
    calc
      2 = ({z₁, z₂} : Finset ℂ).card := (Finset.card_pair hz_ne).symm
      _ ≤ (p.rootSet ℂ).toFinset.card := Finset.card_le_card hsub
  rw [hasSimpleComplexSpectrum_iff]
  exact Polynomial.separable_of_natDegree_le_card_rootSet hp_ne (hp_deg ▸ hcard)

/-- **Counterexample for `b < Fintype.card n` in Corollary 3**: on `Fin 2 × Fin 1` with
`exmp1MatrixA`, `exmp1MatrixB`, `h = 2`, and `b = 1 < 2`, all hypotheses of Theorem 1 hold, yet
the `1`-block controllability Gramian `G_{2,1}` is singular (`¬ IsUnit`) and there exists a
target state `x_f : Fin 2 → ℝ` not reachable from `0` in `b = 1` block. -/
theorem counterexample_corollary3_horizon_one :
    Matrix.IsControllable exmp1MatrixA exmp1MatrixB ∧
      (1 : ℂ) ∉ complexSpectrum exmp1MatrixA ∧
      HasSimpleComplexSpectrum (exmp1MatrixA ^ 2) ∧
      ¬ IsUnit (blockControllabilityGramian exmp1MatrixA exmp1MatrixB
        (canonicalChargeBalanceBasis 2 (Fin 1)) 1) ∧
      ∃ x_f : Fin 2 → ℝ, ∀ u : ℕ → Fin 1 → ℝ,
        (∀ p < 1, chargeBalanceMatrix 2 (Fin 1) *ᵥ blockVec u 2 p = 0) →
        Matrix.controlTrajectory exmp1MatrixA exmp1MatrixB 0 u (1 * 2) ≠ x_f := by
  let Q := canonicalChargeBalanceBasis 2 (Fin 1)
  have hQ : IsChargeBalancedKernelBasis Q :=
    isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 1)
  let S : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ :=
    blockControllabilityMatrix exmp1MatrixA exmp1MatrixB 2
  let c : Fin 2 → ℝ := (S * Q) *ᵥ fun _ ↦ 1
  have hSQ_col : ∀ w : Fin (2 - 1) × Fin 1 → ℝ, (S * Q) *ᵥ w = w (0, 0) • c := by
    intro w
    have hw : w = w (0, 0) • fun _ ↦ (1 : ℝ) := by
      ext ⟨r, j⟩
      fin_cases r; fin_cases j
      simp
    conv_lhs => rw [hw, Matrix.mulVec_smul]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h1 := congrFun hc0 1
    simp only [c, S, Q, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.mul_apply, blockControllabilityMatrix_apply,
      canonicalChargeBalanceBasis_apply, helmertMatrix_apply,
      exmp1MatrixB_apply] at h1
    norm_num at h1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -c 1 else c 0
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hc_ne
    ext i
    fin_cases i
    · simpa [y] using congrFun hy0 1
    · have h0 := congrFun hy0 0
      simp only [y, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at h0
      exact h0
  have hy_orth : y ⬝ᵥ c = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, y, one_ne_zero, ↓reduceIte]
    ring
  have hGy : blockControllabilityGramian exmp1MatrixA exmp1MatrixB Q 1 *ᵥ y = 0 := by
    rw [blockControllabilityGramian_def, Matrix.controllabilityGramian_def,
      Finset.sum_range_one, pow_zero, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    have hTy : (S * Q)ᵀ *ᵥ y = 0 := by
      ext ⟨r, j⟩
      fin_cases r; fin_cases j
      have hdot : ((S * Q)ᵀ *ᵥ y) (0, 0) = y ⬝ᵥ c := by
        simp only [c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        ring
      exact hdot.trans hy_orth
    rw [hTy, Matrix.mulVec_zero]
  have hnot_unit : ¬ IsUnit (blockControllabilityGramian exmp1MatrixA exmp1MatrixB Q 1) := by
    intro hunit
    have hmul := congrArg ((blockControllabilityGramian exmp1MatrixA exmp1MatrixB Q 1)⁻¹ *ᵥ ·) hGy
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hy_ne hmul
  refine ⟨isControllable_exmp1, one_not_mem_complexSpectrum_exmp1,
    hasSimpleComplexSpectrum_exmp1_sq, hnot_unit, y, fun u hu_cb htraj ↦ ?_⟩
  obtain ⟨w0, hw0⟩ := hQ.exists_repr (hu_cb 0 (by omega))
  have htraj_eq : Matrix.controlTrajectory exmp1MatrixA exmp1MatrixB 0 u (1 * 2) =
      w0 (0, 0) • c := by
    rw [controlTrajectory_block_lifted exmp1MatrixA exmp1MatrixB Q 0 u (fun _ ↦ w0) 1
      (fun p hp ↦ by interval_cases p; exact hw0.symm),
      Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, Matrix.mulVec_zero,
      zero_add, hSQ_col]
  have hy_dot : y ⬝ᵥ y = 0 := by
    calc
      y ⬝ᵥ y = y ⬝ᵥ (w0 (0, 0) • c) := by rw [← htraj_eq, htraj]
      _ = (w0 (0, 0) • c) ⬝ᵥ y := dotProduct_comm _ _
      _ = w0 (0, 0) * (c ⬝ᵥ y) := smul_dotProduct _ _ _
      _ = w0 (0, 0) * (y ⬝ᵥ c) := by rw [dotProduct_comm]
      _ = 0 := by rw [hy_orth, mul_zero]
  exact hy_ne (dotProduct_self_eq_zero.mp hy_dot)

/-- **Refutation of the unrepaired Corollary 3 without `Fintype.card n ≤ b`**: dropping the
block-horizon lower bound `Fintype.card n ≤ b` makes Corollary 3 false, as witnessed by the
`2 × 1` system of Example 1 at `h = 2`, `b = 1`. -/
theorem not_corollary3_without_horizon_bound :
    ¬ (∀ {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} {B : Matrix n m ℝ},
      Matrix.IsControllable A B → (1 : ℂ) ∉ complexSpectrum A →
      ∀ {h : ℕ}, 2 ≤ h → HasSimpleComplexSpectrum (A ^ h) →
      ∀ {Q : Matrix (Fin h × m) k ℝ}, IsChargeBalancedKernelBasis Q →
      ∀ {b : ℕ}, 1 ≤ b → ∀ x₀ x_f : n → ℝ,
      IsUnit (blockControllabilityGramian A B Q b) ∧
        Matrix.controlTrajectory A B x₀
          (nonRepetitiveMinEnergyControl A B Q b x₀ x_f) (b * h) = x_f) := by
  intro hUncorr
  obtain ⟨hctrl, h1, hsimp, hnot_unit, x_f, _⟩ := counterexample_corollary3_horizon_one
  have hQ : IsChargeBalancedKernelBasis (canonicalChargeBalanceBasis 2 (Fin 1)) :=
    isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 1)
  have hres := hUncorr hctrl h1 (h := 2) (by omega) hsimp hQ (b := 1) (by omega) 0 x_f
  exact hnot_unit hres.1

/-- **Stronger refutation of Corollary 3 without `Fintype.card n ≤ b`**: dropping the
block-horizon lower bound `Fintype.card n ≤ b` makes even mere `b`-block charge-balanced
reachability fail under all hypotheses of Theorem 1, as witnessed by
`counterexample_corollary3_horizon_one` at `h = 2`, `b = 1 < 2`. -/
theorem not_corollary3_reachable_without_horizon_bound :
    ¬ (∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
      {A : Matrix n n ℝ} {B : Matrix n m ℝ},
      Matrix.IsControllable A B → (1 : ℂ) ∉ complexSpectrum A →
      ∀ {h : ℕ}, 2 ≤ h → HasSimpleComplexSpectrum (A ^ h) →
      ∀ {b : ℕ}, 1 ≤ b → ∀ x₀ x_f : n → ℝ,
      ∃ u : ℕ → m → ℝ,
        (∀ p < b, chargeBalanceMatrix h m *ᵥ blockVec u h p = 0) ∧
        Matrix.controlTrajectory A B x₀ u (b * h) = x_f) := by
  intro hReach
  obtain ⟨hctrl, h1, hsimp, _, x_f, hx_f⟩ := counterexample_corollary3_horizon_one
  obtain ⟨u, hu_cb, htraj⟩ := hReach hctrl h1 (h := 2) (by omega) hsimp (b := 1) (by omega) 0 x_f
  exact hx_f u hu_cb htraj

end Corollary3Counterexample

end

end Papers.arxiv_2512_07506
