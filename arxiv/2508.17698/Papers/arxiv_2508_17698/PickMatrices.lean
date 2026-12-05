module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kojin, Shuhei Kuwahara, Michio Seto,
   "Indefinite structure of the Bergman kernel on the open unit disk", arXiv:2508.17698 (v1),
   https://arxiv.org/abs/2508.17698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17698.InvariantDistance
public import Papers.arxiv_2508_17698.RationalMaps
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Pick Matrices and Indefinite Two-Point Interpolation on the Hyperbolic Ball

Formalizes Section 5 and the introductory main theorem of Kenta Kojin, Shuhei Kuwahara, and
Michio Seto, *Indefinite structure of the Bergman kernel on the open unit disk*
(`arXiv:2508.17698v1`, `seto_20250822_arxiv.tex`, lines 185–196
and 590–775): Szegő–Pick matrices, Hadamard factorization $M_\Phi = P \odot P$, Loewner order for
$\mathcal{K}$-contractions, rational classes $\mathcal{R}(\Omega)$ and
$\mathcal{R}\mathcal{S}_\Phi(\Omega)$, the polar-hyperplane witness $(0, 4)^\top \in \Omega$ and
sharp pole-avoidance condition, cleared-denominator compositions $\varphi_{\mathbf{b}} \circ T
\circ \varphi_{\mathbf{a}}$, the unconditional four-way equivalence and introductory main theorem,
the $2 \times 2$ Hadamard-square equivalence, and the $3 \times 3$ Pick matrix counterexample.

## Main declarations

* `szegoPickMatrix`, `twoPointPickMatrix`, `bergmanPickMatrix_eq_hadamard_twoPointPickMatrix`,
  `bergmanPickMatrix_posSemidef_iff_exists_schurClass`: classical Szegő–Pick matrices, Hadamard
  factorization of $M_\Phi$, and modified two-point Schur interpolation.
* `isKContraction_iff_posSemidef`, `isKContraction_iff_matrix_le`, `isKContraction_ne_zero`:
  Loewner matrix-order characterization of contractions on $\mathcal{K}$.
* `mulVecRatMap`, `ratSelfMapClass`, `rudinPhiRatMap_mem_ratSelfMapClass`, `ratSchurPhiClass`,
  `example52DefectVec`, `mulVecRatMap_one_example52DefectVec_not_mem_ratSchurPhiClass`,
  `mulVecRatMap_rudinPhiRatMap_mem_ratSelfMapClass`,
  `mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass`: rational self-maps $\mathcal{R}(\Omega)$,
  the class $\mathcal{R}\mathcal{S}_\Phi(\Omega)$, polar-hyperplane counterexample, and sharp
  regularity condition.
* `compContractionBiratRatMap`, `bergmanPickMatrix_posSemidef_tfae`,
  `bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass`, `intro_indefinite_two_point_pick`,
  `hadamard_self_twoPointPickMatrix_posSemidef_iff`, `example54PickMatrix`,
  `not_posSemidef_example54PickMatrix`, `posDef_example54PickMatrix_hadamard_self`: unconditional
  four-way two-point Pick equivalence, introductory main theorem, $2 \times 2$ Hadamard-square
  corollary, and $3 \times 3$ counterexample.

## Source correspondence

* Section 1, lines 185–196: `intro_indefinite_two_point_pick`.
* Section 5, lines 597–629: `szegoPickMatrix`,
  `twoPointPickMatrix`, `bergmanPickMatrix_eq_hadamard_twoPointPickMatrix`,
  `twoPointPickMatrix_posSemidef_iff`, `bergmanPickMatrix_posSemidef_iff_exists_schurClass`,
  `isKContraction_iff_posSemidef`, `isKContraction_iff_matrix_le`, `isKContraction_ne_zero`.
* Section 5, lines 630–654: `mulVecRatMap`, `ratSelfMapClass`,
  `rudinPhiRatMap_mem_ratSelfMapClass`, `ratSchurPhiClass`, `example52DefectVec`,
  `mulVecRatMap_one_example52DefectVec_not_mem_ratSchurPhiClass`,
  `mulVecRatMap_rudinPhiRatMap_mem_ratSelfMapClass`,
  `mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass`,
  `mulVecRatMap_rudinPhiRatMap_phiMap_mem_ratSchurPhiClass`.
* Section 5, lines 657–775: `compContractionBiratRatMap`,
  `bergmanPickMatrix_posSemidef_tfae`, `bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass`,
  `hadamard_self_twoPointPickMatrix_posSemidef_iff`, `example54PickMatrix`,
  `not_posSemidef_example54PickMatrix`, `posDef_example54PickMatrix_hadamard_self`.

## Formalization Notes

In  (`seto_20250822_arxiv.tex`, lines 638–654, `arXiv:2508.17698v1`), while
$T \varphi_{\mathbf{a}} \in \mathcal{R}(\Omega)$ holds unconditionally, regularity along
$\Phi(\mathbb{D})$ requires $\forall \lambda \in \mathbb{D},\, \langle \Phi(\lambda), \mathbf{a}
\rangle_{\mathcal{K}} \neq 1$: at $\mathbf{a} = (0, 4)^\top \in \Omega$,
$\langle \Phi(i / 2), \mathbf{a} \rangle_{\mathcal{K}} = 1$
(`mulVecRatMap_one_example52DefectVec_not_mem_ratSchurPhiClass`). Under that condition — automatic
for $\mathbf{a} = \Phi(w)$ ($w \in \mathbb{D}$) or $\sqrt{2}\|a_0\| + \|a_1\| \le 1$ — membership in
$\mathcal{R}\mathcal{S}_\Phi(\Omega)$ holds (`mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass`).
In  (lines 686–693), `bergmanPickMatrix_posSemidef_tfae` constructs a pole-free
$\mathcal{K}$-contraction $T$ and proves the four-way equivalence unconditionally.
-/

public section

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2508_17698

/-! ### Classical Pick Matrices and Two-Point Schur Interpolation -/

/-- The classical Szegő–Pick matrix with $(i, j)$ entry
$\frac{1 - w_i \overline{w_j}}{1 - \lambda_i \overline{\lambda_j}}$. -/
def szegoPickMatrix {ι : Type*} (lam w : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (1 - w i * conj (w j)) / (1 - lam i * conj (lam j))

@[simp, grind =]
theorem szegoPickMatrix_apply {ι : Type*} (lam w : ι → ℂ) (i j : ι) :
    szegoPickMatrix lam w i j = (1 - w i * conj (w j)) / (1 - lam i * conj (lam j)) := by rfl

/-- `szegoPickMatrix` is Hermitian for any index family. -/
theorem szegoPickMatrix_isHermitian {ι : Type*} (lam w : ι → ℂ) :
    (szegoPickMatrix lam w).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, RCLike.star_def, szegoPickMatrix_apply, szegoPickMatrix_apply,
    map_div₀, map_sub, map_sub, map_one, map_mul, map_mul]
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [mul_comm (conj (w j)), mul_comm (conj (lam j))]

/-- The $2 \times 2$ Szegő–Pick matrix $P(\lambda_1, \lambda_2; w_1, w_2)$. -/
def twoPointPickMatrix (lam₁ lam₂ w₁ w₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  szegoPickMatrix ![lam₁, lam₂] ![w₁, w₂]

@[simp, grind =]
theorem twoPointPickMatrix_apply (lam₁ lam₂ w₁ w₂ : ℂ) (i j : Fin 2) :
    twoPointPickMatrix lam₁ lam₂ w₁ w₂ i j =
      (1 - ![w₁, w₂] i * conj (![w₁, w₂] j)) / (1 - ![lam₁, lam₂] i * conj (![lam₁, lam₂] j)) := by
  rfl

/-- `twoPointPickMatrix` is Hermitian for all complex arguments. -/
theorem twoPointPickMatrix_isHermitian (lam₁ lam₂ w₁ w₂ : ℂ) :
    (twoPointPickMatrix lam₁ lam₂ w₁ w₂).IsHermitian :=
  szegoPickMatrix_isHermitian ![lam₁, lam₂] ![w₁, w₂]

/-- The Bergman Pick matrix $M_\Phi$ equals the Hadamard square $P \odot P$. -/
theorem bergmanPickMatrix_eq_hadamard_twoPointPickMatrix (lam₁ lam₂ w₁ w₂ : ℂ) :
    bergmanPickMatrix lam₁ lam₂ w₁ w₂ =
      twoPointPickMatrix lam₁ lam₂ w₁ w₂ ⊙ twoPointPickMatrix lam₁ lam₂ w₁ w₂ := by
  ext i j
  rw [bergmanPickMatrix_def, Matrix.hadamard_apply, Matrix.of_apply, twoPointPickMatrix_apply,
    one_sub_kInner_phiMap, one_sub_kInner_phiMap, ← div_pow, sq]

private lemma twoPointPickMatrix_posSemidef_of_exists_schurClass {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1)
    (hf_ex : ∃ f ∈ schurClass, f lam₁ = w₁ ∧ f lam₂ = w₂) :
    (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef := by
  obtain ⟨f, hf, hf₁, hf₂⟩ := hf_ex
  let v : Fin 2 → ball (0 : ℂ) 1 := ![⟨lam₁, hlam₁⟩, ⟨lam₂, hlam₂⟩]
  have hsub := (posSemidef_szegoPickKernel_of_mem_schurClass hf).submatrix v
  have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ))).submatrix v v =
      twoPointPickMatrix lam₁ lam₂ w₁ w₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [v, hf₁, hf₂]
  rwa [heq] at hsub

/-- Modified two-point Pick interpolation for $M_\Phi$: for distinct $\lambda_1, \lambda_2 \in
\mathbb{D}$ and $w_1, w_2 \in \mathbb{D}$, $M_\Phi(\lambda_1, \lambda_2; w_1, w_2) \ge 0$ iff there
exists $f \in \mathcal{S}$ with $f(\lambda_1) = w_1$ and $f(\lambda_2) = w_2$. -/
theorem bergmanPickMatrix_posSemidef_iff_exists_schurClass {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ↔
      ∃ f ∈ schurClass, f lam₁ = w₁ ∧ f lam₂ = w₂ := by
  refine ⟨fun hpsd ↦ ?_, fun hf_ex ↦ ?_⟩
  · have hle : TauCeti.pseudoHyperbolicExpr w₁ w₂ ≤ TauCeti.pseudoHyperbolicExpr lam₁ lam₂ :=
      (bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le hw₁ hw₂ hlam₁ hlam₂).mp
        ((bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂).mp hpsd)
    let mLam : ℂ → ℂ := fun z ↦ (z - lam₂) / (1 - conj lam₂ * z)
    let mWinv : ℂ → ℂ := fun ζ ↦ (ζ - (-w₂)) / (1 - conj (-w₂) * ζ)
    let a : ℂ := mLam lam₁; let b : ℂ := (w₁ - w₂) / (1 - conj w₂ * w₁); let c : ℂ := b / a
    have ha_ne : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (one_sub_conj_mul_ne_zero hlam₁ hlam₂)
    have hc_le : ‖c‖ ≤ 1 := by
      rw [norm_div, ← TauCeti.pseudoHyperbolicExpr_def w₁ w₂,
        ← TauCeti.pseudoHyperbolicExpr_def lam₁ lam₂]
      exact div_le_one_of_le₀ hle (TauCeti.pseudoHyperbolicExpr_nonneg lam₁ lam₂)
    have hlam₂' : ‖lam₂‖ < 1 := mem_ball_zero_iff.mp hlam₂
    have hmLam_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hlam₂'
    have hmLam_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hlam₂'
    have hneg_w₂ : ‖-w₂‖ < 1 := by simpa only [norm_neg] using mem_ball_zero_iff.mp hw₂
    have hmWinv_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_w₂
    have hmWinv_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_w₂
    have hcm_maps : MapsTo (fun z ↦ c * mLam z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul]
      have hmz : ‖mLam z‖ < 1 := mem_ball_zero_iff.mp (hmLam_maps hz)
      nlinarith [norm_nonneg (mLam z)]
    let f : ℂ → ℂ := fun z ↦ mWinv (c * mLam z)
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
      DifferentiableOn.comp hmWinv_diff (hmLam_diff.const_mul c) hcm_maps
    have hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hmWinv_maps.comp hcm_maps
    refine ⟨f, mem_schurClass_iff.mpr ⟨hf_diff, fun z hz ↦ (mem_ball_zero_iff.mp (hf_maps hz)).le⟩,
      ?_, by change mWinv (c * mLam lam₂) = w₂; simp [mLam, mWinv]⟩
    change mWinv (c * mLam lam₁) = w₁
    rw [show c * mLam lam₁ = b from div_mul_cancel₀ b ha_ne]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hw₂) hw₁
  · have hP := twoPointPickMatrix_posSemidef_of_exists_schurClass hlam₁ hlam₂ hf_ex
    rw [bergmanPickMatrix_eq_hadamard_twoPointPickMatrix]; exact hP.hadamard hP

/-- Positivity criterion for the $2 \times 2$ Szegő–Pick matrix on $\mathbb{D}$:
$P(\lambda_1, \lambda_2; w_1, w_2) \ge 0 \iff \rho(w_1, w_2) \le \rho(\lambda_1, \lambda_2)$. -/
theorem twoPointPickMatrix_posSemidef_iff {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ↔
      bergmanDist w₁ w₂ ≤ bergmanDist lam₁ lam₂ := by
  refine ⟨fun hP ↦ (bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂).mp ?_, fun hle ↦ ?_⟩
  · rw [bergmanPickMatrix_eq_hadamard_twoPointPickMatrix]; exact hP.hadamard hP
  · by_cases hne : lam₁ = lam₂
    · subst hne
      have h0 : TauCeti.pseudoHyperbolicExpr w₁ w₂ ≤ 0 := by
        have hph :=
          (bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le hw₁ hw₂ hlam₁ hlam₁).mp hle
        rwa [TauCeti.pseudoHyperbolicExpr_def lam₁ lam₁, sub_self, zero_div, norm_zero] at hph
      rw [TauCeti.pseudoHyperbolicExpr_def, norm_le_zero_iff, div_eq_zero_iff] at h0
      have hw_eq : w₁ = w₂ := sub_eq_zero.mp (h0.resolve_right (one_sub_conj_mul_ne_zero hw₁ hw₂))
      exact twoPointPickMatrix_posSemidef_of_exists_schurClass hlam₁ hlam₁
        ⟨fun _ ↦ w₁, mem_schurClass_iff.mpr
          ⟨differentiableOn_const w₁, fun _ _ ↦ (mem_ball_zero_iff.mp hw₁).le⟩, rfl, hw_eq⟩
    · exact twoPointPickMatrix_posSemidef_of_exists_schurClass hlam₁ hlam₂
        ((bergmanPickMatrix_posSemidef_iff_exists_schurClass hlam₁ hlam₂ hne hw₁ hw₂).mp
          ((bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂).mpr hle))

/-! ### Loewner-Order Characterization of $\mathcal{K}$-Contractions -/

private lemma complex_ofReal_nonneg_iff {r : ℝ} : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
    Complex.ofReal_im, and_true]

/-- No $\mathcal{K}$-contraction is the zero matrix. -/
theorem isKContraction_ne_zero {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) : T ≠ 0 := by
  rintro rfl
  have h := (isKContraction_iff 0).mp hT ![0, 1]
  rw [Matrix.zero_mulVec, kInner_zero_left, Complex.zero_re, kInner_self_re] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, norm_one] at h; norm_num at h

private lemma kInner_finset_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin 2 → ℂ))
    (v : Fin 2 → ℂ) : kInner (∑ i ∈ s, f i) v = ∑ i ∈ s, kInner (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, kInner_add_left, ih, Finset.sum_insert ha]

private lemma kInner_finset_sum_right {ι : Type*} (s : Finset ι) (u : Fin 2 → ℂ)
    (g : ι → (Fin 2 → ℂ)) : kInner u (∑ j ∈ s, g j) = ∑ j ∈ s, kInner u (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, kInner_add_right, ih, Finset.sum_insert ha]

private lemma kInner_sum_conj_smul {κ : Type*} [Fintype κ] (x : κ → ℂ) (f : κ → (Fin 2 → ℂ)) :
    kInner (∑ i : κ, conj (x i) • f i) (∑ j : κ, conj (x j) • f j) =
      ∑ i : κ, ∑ j : κ, star (x i) * kInner (f i) (f j) * x j := by
  rw [kInner_finset_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kInner_finset_sum_right]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, kInner_smul_left, kInner_smul_right,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

universe u in
/-- For any $\mathcal{K}$-contraction $T$ and family $\lambda : \iota \to \mathbb{C}^2$, the kernel
$(i, j) \mapsto \langle \lambda_i, \lambda_j \rangle_{\mathcal{K}} -
\langle T\lambda_i, T\lambda_j \rangle_{\mathcal{K}}$ is positive semidefinite. -/
theorem IsKContraction.posSemidef_kInner_sub {ι : Type u} {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKContraction T) (lam : ι → (Fin 2 → ℂ)) :
    (Matrix.of fun i j : ι ↦
      kInner (lam i) (lam j) - kInner (T *ᵥ lam i) (T *ᵥ lam j)).PosSemidef := by
  change Matrix.PosSemidef fun i j : ι ↦ kInner (lam i) (lam j) - kInner (T *ᵥ lam i) (T *ᵥ lam j)
  refine TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mpr ⟨fun i j ↦ ?_, fun {κ} _ v x ↦ ?_⟩
  · rw [RCLike.star_def, map_sub, kInner_conj_symm, kInner_conj_symm]
  · let z : Fin 2 → ℂ := ∑ i : κ, conj (x i) • lam (v i)
    have hTz : T *ᵥ z = ∑ i : κ, conj (x i) • (T *ᵥ lam (v i)) := by
      simp only [z, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hzz := kInner_sum_conj_smul x (fun i ↦ lam (v i))
    have hTzz : kInner (T *ᵥ z) (T *ᵥ z) =
        ∑ i : κ, ∑ j : κ, star (x i) * kInner (T *ᵥ lam (v i)) (T *ᵥ lam (v j)) * x j := by
      rw [hTz]; exact kInner_sum_conj_smul x (fun i ↦ T *ᵥ lam (v i))
    have hsum : (∑ i : κ, ∑ j : κ,
        star (x i) * (kInner (lam (v i)) (lam (v j)) -
          kInner (T *ᵥ lam (v i)) (T *ᵥ lam (v j))) * x j) =
        kInner z z - kInner (T *ᵥ z) (T *ᵥ z) := by
      rw [show kInner z z = _ from hzz, hTzz, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, kInner_self_eq_coe_re z, kInner_self_eq_coe_re (T *ᵥ z), ← Complex.ofReal_sub,
      complex_ofReal_nonneg_iff]
    exact sub_nonneg.mpr ((isKContraction_iff T).mp hT z)

/-- Finite Gram-matrix characterization of $\mathcal{K}$-contractions. -/
theorem isKContraction_iff_posSemidef (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKContraction T ↔ ∀ (n : ℕ) (lam : Fin n → (Fin 2 → ℂ)),
      (Matrix.of fun i j : Fin n ↦
        kInner (lam i) (lam j) - kInner (T *ᵥ lam i) (T *ᵥ lam j)).PosSemidef := by
  refine ⟨fun hT n lam ↦ hT.posSemidef_kInner_sub lam,
    fun h ↦ (isKContraction_iff T).mpr fun z ↦ ?_⟩
  have h1 := (h 1 (fun _ ↦ z)).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_one,
    Matrix.of_apply, mul_one, one_mul] at h1
  rw [kInner_self_eq_coe_re z, kInner_self_eq_coe_re (T *ᵥ z), ← Complex.ofReal_sub,
    complex_ofReal_nonneg_iff] at h1
  exact sub_nonneg.mp h1

/-- Loewner matrix-order characterization of $\mathcal{K}$-contractions. -/
theorem isKContraction_iff_matrix_le (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKContraction T ↔ ∀ (n : ℕ) (lam : Fin n → (Fin 2 → ℂ)),
      (Matrix.of fun i j : Fin n ↦ kInner (T *ᵥ lam i) (T *ᵥ lam j)) ≤
        (Matrix.of fun i j : Fin n ↦ kInner (lam i) (lam j)) := by
  rw [isKContraction_iff_posSemidef]
  exact forall_congr' fun n ↦ forall_congr' fun lam ↦ by rw [Matrix.le_iff]; rfl

/-! ### Rational Self-Map Classes $\mathcal{R}(\Omega)$ and $\mathcal{R}\mathcal{S}_\Phi(\Omega)$ -/

/-- Linear post-composition of $F : \mathbb{C}^2 \dashrightarrow \mathbb{C}^2$ by $T$. -/
def mulVecRatMap (T : Matrix (Fin 2) (Fin 2) ℂ) (F : C2RatMap) : C2RatMap :=
  fun i ↦ T i 0 • F 0 + T i 1 • F 1

@[simp, grind =]
theorem mulVecRatMap_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (F : C2RatMap) (i : Fin 2) :
    mulVecRatMap T F i = T i 0 • F 0 + T i 1 • F 1 := by rfl

@[simp]
theorem mulVecRatMap_one (F : C2RatMap) :
    mulVecRatMap (1 : Matrix (Fin 2) (Fin 2) ℂ) F = F := by
  ext i; fin_cases i <;> simp [mulVecRatMap_apply]

private lemma smul_ratCoord_eq_algebraMap_mul (c : ℂ) (f : RatCoord) :
    c • f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (MvPolynomial.C c) * f := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) RatCoord]; rfl

private lemma isCoordRegularAt_const_smul (c : ℂ) {f : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) : IsCoordRegularAt (c • f) z := by
  rw [smul_ratCoord_eq_algebraMap_mul]; exact (isCoordRegularAt_algebraMap _ z).mul hf

private lemma evalCoord_const_smul (c : ℂ) {f : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) : evalCoord (c • f) z = c * evalCoord f z := by
  rw [smul_ratCoord_eq_algebraMap_mul, evalCoord_mul (isCoordRegularAt_algebraMap _ z) hf,
    evalCoord_algebraMap, MvPolynomial.eval_C]

/-- `mulVecRatMap T` preserves regularity of rational maps at $\mathbf{z}$. -/
theorem IsRatMapRegularAt.mulVecRatMap {F : C2RatMap} {z : Fin 2 → ℂ}
    (hF : IsRatMapRegularAt F z) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsRatMapRegularAt (mulVecRatMap T F) z := by
  rw [isRatMapRegularAt_iff] at hF ⊢
  exact fun i ↦ (isCoordRegularAt_const_smul _ (hF 0)).add (isCoordRegularAt_const_smul _ (hF 1))

/-- Evaluating `mulVecRatMap T F` at a regular point $\mathbf{z}$ yields $T \cdot F(\mathbf{z})$. -/
theorem evalRatMap_mulVecRatMap {F : C2RatMap} {z : Fin 2 → ℂ}
    (hF : IsRatMapRegularAt F z) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    evalRatMap (mulVecRatMap T F) z = T *ᵥ evalRatMap F z := by
  have hF' := (isRatMapRegularAt_iff F z).mp hF
  ext i; rw [evalRatMap_apply, mulVecRatMap_apply,
    evalCoord_add (isCoordRegularAt_const_smul _ (hF' 0)) (isCoordRegularAt_const_smul _ (hF' 1)),
    evalCoord_const_smul _ (hF' 0), evalCoord_const_smul _ (hF' 1)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The class $\mathcal{R}(\Omega)$ of rational self-maps of $\Omega$. -/
def ratSelfMapClass : Set C2RatMap :=
  {F | (∃ z ∈ omegaBall, IsRatMapRegularAt F z) ∧
    ∀ z ∈ omegaBall, IsRatMapRegularAt F z → evalRatMap F z ∈ omegaBall}

@[simp, grind =]
theorem mem_ratSelfMapClass_iff {F : C2RatMap} :
    F ∈ ratSelfMapClass ↔ (∃ z ∈ omegaBall, IsRatMapRegularAt F z) ∧
      ∀ z ∈ omegaBall, IsRatMapRegularAt F z → evalRatMap F z ∈ omegaBall := by rfl

/-- The indefinite rational Pick–Schur class $\mathcal{R}\mathcal{S}_\Phi(\Omega)$. -/
def ratSchurPhiClass : Set C2RatMap :=
  {F | F ∈ ratSelfMapClass ∧
    (∀ z ∈ ball (0 : ℂ) 1, IsRatMapRegularAt F (phiMap z)) ∧
    (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - kInner (evalRatMap F (phiMap z)) (evalRatMap F (phiMap lam))) /
        (1 - kInner (phiMap z) (phiMap lam))).PosSemidef}

@[simp, grind =]
theorem mem_ratSchurPhiClass_iff {F : C2RatMap} :
    F ∈ ratSchurPhiClass ↔ F ∈ ratSelfMapClass ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsRatMapRegularAt F (phiMap z)) ∧
      (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner (evalRatMap F (phiMap z)) (evalRatMap F (phiMap lam))) /
          (1 - kInner (phiMap z) (phiMap lam))).PosSemidef := by rfl

private lemma algebraMap_ratCoord_ne_zero_of_eval_ne_zero {z : Fin 2 → ℂ}
    {q : MvPolynomial (Fin 2) ℂ} (hq : MvPolynomial.eval z q ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) RatCoord)).mpr
    fun h0 ↦ hq (by rw [h0, map_zero])

private lemma not_isCoordRegularAt_of_eval_denom_eq_zero {f : RatCoord} {z : Fin 2 → ℂ}
    {p d : MvPolynomial (Fin 2) ℂ}
    (hd_alg : algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord d ≠ 0)
    (hf : f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord d)
    (hdz : MvPolynomial.eval z d = 0) (hpz : MvPolynomial.eval z p ≠ 0) :
    ¬ IsCoordRegularAt f z := by
  intro hreg; obtain ⟨p', q', hq'_ne, hf'⟩ := (isCoordRegularAt_iff f z).mp hreg
  have hmul_alg := (div_eq_div_iff hd_alg (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq'_ne)).mp
    (hf.symm.trans hf')
  rw [← map_mul, ← map_mul] at hmul_alg
  have hmul_eval := congrArg (MvPolynomial.eval z)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) RatCoord hmul_alg)
  rw [map_mul, map_mul, hdz, mul_zero] at hmul_eval
  exact mul_ne_zero hpz hq'_ne hmul_eval

/-- Homogenized norm-defect identity for Rudin's numerator and denominator expressions. -/
theorem homogenized_rudin_norm_eq {b : Fin 2 → ℂ} (hb : b ∈ omegaBall) (q : ℂ) (w : Fin 2 → ℂ) :
    let P : Fin 2 → ℂ := q • b - (kInner w b / (1 + (sParam b : ℂ))) • b - (sParam b : ℂ) • w
    ((‖q - kInner w b‖ ^ 2 : ℝ) : ℂ) - kInner P P =
      (1 - kInner b b) * (((‖q‖ ^ 2 : ℝ) : ℂ) - kInner w w) := by
  intro P; have h1s : (1 : ℂ) + (sParam b : ℂ) ≠ 0 := one_add_sParam_ne_zero b
  have hs : kInner b b = 1 - (sParam b : ℂ) ^ 2 := by
    linear_combination sParam_sq_complex_of_mem_omegaBall hb
  have hnorm_sub : ((‖q - kInner w b‖ ^ 2 : ℝ) : ℂ) =
      (q - kInner w b) * (conj q - conj (kInner w b)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
  have hnorm_q : ((‖q‖ ^ 2 : ℝ) : ℂ) = q * conj q := by rw [Complex.ofReal_pow, ← Complex.mul_conj']
  dsimp only [P]; rw [hnorm_sub, hnorm_q]
  simp only [kInner_sub_left, kInner_sub_right, kInner_smul_left, kInner_smul_right,
    map_div₀, map_add, map_one, Complex.conj_ofReal, ← kInner_conj_symm w b]
  rw [hs]; field_simp [h1s]; ring

private lemma homogenized_rudin_norm_re {b : Fin 2 → ℂ} (hb : b ∈ omegaBall) (q : ℂ)
    (w : Fin 2 → ℂ) :
    let P : Fin 2 → ℂ := q • b - (kInner w b / (1 + (sParam b : ℂ))) • b - (sParam b : ℂ) • w
    ‖q - kInner w b‖ ^ 2 - (kInner P P).re =
      (1 - (kInner b b).re) * (‖q‖ ^ 2 - (kInner w w).re) := by
  intro P; have h := congrArg Complex.re (homogenized_rudin_norm_eq hb q w)
  have h1 : (1 - kInner b b) * (((‖q‖ ^ 2 : ℝ) : ℂ) - kInner w w) =
      (((1 - (kInner b b).re) * (‖q‖ ^ 2 - (kInner w w).re) : ℝ) : ℂ) := by
    rw [kInner_self_eq_coe_re b, kInner_self_eq_coe_re w]; push_cast; rfl
  rw [h1, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h; exact h

private lemma inv_smul_mem_omegaBall {d : ℂ} {P : Fin 2 → ℂ} (hd : d ≠ 0)
    (hP : (kInner P P).re < ‖d‖ ^ 2) : d⁻¹ • P ∈ omegaBall := by
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  rw [mem_omegaBall_iff, kInner_smul_left, kInner_smul_right, map_inv₀, ← mul_assoc, ← mul_inv,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    inv_mul_lt_iff₀ hd2, mul_one]
  exact hP

private lemma mulVecRatMap_rudinPhiRatMap_eq_div (T : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 2 → ℂ) (i : Fin 2) :
    mulVecRatMap T (rudinPhiRatMap a) i =
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord
        (MvPolynomial.C (T i 0) * rudinNumPoly a 0 +
          MvPolynomial.C (T i 1) * rudinNumPoly a 1) /
        algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinDenomPoly a) := by
  rw [mulVecRatMap_apply, rudinPhiRatMap_apply, rudinPhiRatMap_apply,
    smul_ratCoord_eq_algebraMap_mul, smul_ratCoord_eq_algebraMap_mul,
    mul_div_assoc', mul_div_assoc', ← add_div, map_add, map_mul, map_mul]

/-- Polar-hyperplane irregularity for $T \varphi_{\mathbf{a}}$ when
$\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} = 1$. -/
theorem not_isRatMapRegularAt_mulVecRatMap_rudinPhiRatMap_of_kInner_eq_one
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hz : z ∈ omegaBall) (hza : kInner z a = 1) :
    ¬ IsRatMapRegularAt (mulVecRatMap T (rudinPhiRatMap a)) z := by
  intro hreg
  let M : Fin 2 → ℂ := (1 : ℂ) • a - (kInner z a / (1 + (sParam a : ℂ))) • a - (sParam a : ℂ) • z
  have hhom := homogenized_rudin_norm_re ha 1 z
  change ‖(1 : ℂ) - kInner z a‖ ^ 2 - (kInner M M).re =
    (1 - (kInner a a).re) * (‖(1 : ℂ)‖ ^ 2 - (kInner z z).re) at hhom
  rw [hza, sub_self, norm_zero, norm_one] at hhom
  have ha_pos : 0 < 1 - (kInner a a).re := sub_pos.mpr (mem_omegaBall_iff.mp ha)
  have hz_pos : 0 < 1 - (kInner z z).re := sub_pos.mpr (mem_omegaBall_iff.mp hz)
  have hTM_neg : (kInner (T *ᵥ M) (T *ᵥ M)).re < 0 :=
    lt_of_le_of_lt ((isKContraction_iff T).mp hT M) (by nlinarith [mul_pos ha_pos hz_pos])
  have hTM_ne : T *ᵥ M ≠ 0 := fun h0 ↦ by
    rw [h0, kInner_zero_left, Complex.zero_re] at hTM_neg; exact lt_irrefl 0 hTM_neg
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin 2, (T *ᵥ M) i ≠ 0 := by
    by_contra! hall; exact hTM_ne (funext hall)
  have hden_alg : algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinDenomPoly a) ≠ 0 :=
    algebraMap_ratCoord_ne_zero_of_eval_ne_zero (z := 0)
      (by rw [eval_rudinDenomPoly, kInner_zero_left, sub_zero]; exact one_ne_zero)
  have hp_eval : MvPolynomial.eval z
      (MvPolynomial.C (T i 0) * rudinNumPoly a 0 +
        MvPolynomial.C (T i 1) * rudinNumPoly a 1) = (T *ᵥ M) i := by
    simp only [map_add, map_mul, MvPolynomial.eval_C, eval_rudinNumPoly, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, M, Pi.sub_apply, Pi.smul_apply, one_smul, smul_eq_mul]
  exact not_isCoordRegularAt_of_eval_denom_eq_zero hden_alg
    (mulVecRatMap_rudinPhiRatMap_eq_div T a i) (by rw [eval_rudinDenomPoly, hza, sub_self])
    (by rw [hp_eval]; exact hi_ne) (((isRatMapRegularAt_iff _ z).mp hreg) i)

/-- For every $\mathcal{K}$-contraction $T$ and $\mathbf{a} \in \Omega$,
`mulVecRatMap T (rudinPhiRatMap a)` belongs to $\mathcal{R}(\Omega)$. -/
theorem mulVecRatMap_rudinPhiRatMap_mem_ratSelfMapClass {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKContraction T) {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    mulVecRatMap T (rudinPhiRatMap a) ∈ ratSelfMapClass := by
  refine mem_ratSelfMapClass_iff.mpr ⟨⟨0, zero_mem_omegaBall, ?_⟩, fun z hz hreg ↦ ?_⟩
  · exact (isRatMapRegularAt_rudinPhiRatMap (by simp)).mulVecRatMap T
  · have hza : kInner z a ≠ 1 := fun h1 ↦
      not_isRatMapRegularAt_mulVecRatMap_rudinPhiRatMap_of_kInner_eq_one hT ha hz h1 hreg
    rw [evalRatMap_mulVecRatMap (isRatMapRegularAt_rudinPhiRatMap hza) T,
      evalRatMap_rudinPhiRatMap hza]
    let M : Fin 2 → ℂ := (1 : ℂ) • a - (kInner z a / (1 + (sParam a : ℂ))) • a - (sParam a : ℂ) • z
    have hhom := homogenized_rudin_norm_re ha 1 z
    change ‖(1 : ℂ) - kInner z a‖ ^ 2 - (kInner M M).re =
      (1 - (kInner a a).re) * (‖(1 : ℂ)‖ ^ 2 - (kInner z z).re) at hhom
    rw [norm_one] at hhom
    have ha_pos : 0 < 1 - (kInner a a).re := sub_pos.mpr (mem_omegaBall_iff.mp ha)
    have hz_pos : 0 < 1 - (kInner z z).re := sub_pos.mpr (mem_omegaBall_iff.mp hz)
    have hTM_lt : (kInner (T *ᵥ M) (T *ᵥ M)).re < ‖1 - kInner z a‖ ^ 2 := by
      have hle := (isKContraction_iff T).mp hT M; nlinarith [mul_pos ha_pos hz_pos]
    have hrud : T *ᵥ rudinPhi a z = (1 - kInner z a)⁻¹ • (T *ᵥ M) := by
      rw [rudinPhi_def, ← Matrix.mulVec_smul]; simp only [M, one_smul]
    rw [hrud]; exact inv_smul_mem_omegaBall (sub_ne_zero.mpr hza.symm) hTM_lt

/-- Every birational automorphism lift `rudinPhiRatMap a` ($\mathbf{a} \in \Omega$) belongs to
$\mathcal{R}(\Omega)$. -/
theorem rudinPhiRatMap_mem_ratSelfMapClass {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    rudinPhiRatMap a ∈ ratSelfMapClass := by
  rw [← mulVecRatMap_one (rudinPhiRatMap a)]
  exact mulVecRatMap_rudinPhiRatMap_mem_ratSelfMapClass isKContraction_one ha

/-! ### Polar-Hyperplane Witness and Repaired Membership in $\mathcal{R}\mathcal{S}_\Phi(\Omega)$ -/

/-- Nonneutral vector $\mathbf{a} = (0, 4)^\top \in \Omega$ whose polar hyperplane meets
$\Phi(\mathbb{D})$ at $\lambda = i / 2$. -/
def example52DefectVec : Fin 2 → ℂ := ![0, 4]

@[simp, grind =]
theorem example52DefectVec_apply_zero : example52DefectVec 0 = 0 := by rfl

@[simp, grind =]
theorem example52DefectVec_apply_one : example52DefectVec 1 = 4 := by rfl

/-- `example52DefectVec` belongs to $\Omega$ and is nonneutral. -/
theorem example52DefectVec_mem_omegaBall_and_not_isKNeutral :
    example52DefectVec ∈ omegaBall ∧ ¬ IsKNeutral example52DefectVec := by
  have hk : kInner example52DefectVec example52DefectVec = (-16 : ℂ) := by
    rw [kInner_def, example52DefectVec_apply_zero, example52DefectVec_apply_one, map_zero,
      map_ofNat]; norm_num
  exact ⟨by rw [mem_omegaBall_iff, hk]; norm_num, by rw [isKNeutral_def, hk]; norm_num⟩

/-- At $\lambda = i / 2 \in \mathbb{D}$, $\langle \Phi(i / 2), (0, 4)^\top \rangle_{\mathcal{K}}
= 1$. -/
theorem half_I_mem_ball_and_kInner_phiMap_example52DefectVec :
    (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      kInner (phiMap (Complex.I / 2)) example52DefectVec = 1 := by
  refine ⟨by rw [mem_ball_zero_iff, norm_div, Complex.norm_I, RCLike.norm_ofNat]; norm_num, ?_⟩
  rw [kInner_def, phiMap_apply_zero, phiMap_apply_one, example52DefectVec_apply_zero,
    example52DefectVec_apply_one, map_zero, map_ofNat, mul_zero, zero_sub]
  have hI : (Complex.I / 2) ^ 2 = (-1 / 4 : ℂ) := by ring_nf; rw [Complex.I_sq]; norm_num
  rw [hI]; norm_num

/-- `mulVecRatMap T (rudinPhiRatMap example52DefectVec)` is not regular at $\Phi(i / 2)$. -/
theorem not_isRatMapRegularAt_mulVecRatMap_example52DefectVec
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) :
    ¬ IsRatMapRegularAt (mulVecRatMap T (rudinPhiRatMap example52DefectVec))
      (phiMap (Complex.I / 2)) :=
  not_isRatMapRegularAt_mulVecRatMap_rudinPhiRatMap_of_kInner_eq_one hT
    example52DefectVec_mem_omegaBall_and_not_isKNeutral.1
    (phiMap_mem_omegaBall half_I_mem_ball_and_kInner_phiMap_example52DefectVec.1)
    half_I_mem_ball_and_kInner_phiMap_example52DefectVec.2

/-- `mulVecRatMap T (rudinPhiRatMap example52DefectVec)` does not belong to `ratSchurPhiClass`. -/
theorem mulVecRatMap_example52DefectVec_not_mem_ratSchurPhiClass
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) :
    mulVecRatMap T (rudinPhiRatMap example52DefectVec) ∉ ratSchurPhiClass := fun hmem ↦
  not_isRatMapRegularAt_mulVecRatMap_example52DefectVec hT
    ((mem_ratSchurPhiClass_iff.mp hmem).2.1 (Complex.I / 2)
      half_I_mem_ball_and_kInner_phiMap_example52DefectVec.1)

/-- For $T = I$, `mulVecRatMap 1 (rudinPhiRatMap example52DefectVec) ∉ ratSchurPhiClass`. -/
theorem mulVecRatMap_one_example52DefectVec_not_mem_ratSchurPhiClass :
    mulVecRatMap (1 : Matrix (Fin 2) (Fin 2) ℂ) (rudinPhiRatMap example52DefectVec) ∉
      ratSchurPhiClass :=
  mulVecRatMap_example52DefectVec_not_mem_ratSchurPhiClass isKContraction_one

private lemma posSemidef_inv_one_sub_kInner_phiMap :
    (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - kInner (phiMap z.1) (phiMap lam.1))⁻¹).PosSemidef := by
  have hsz := posSemidef_szegoPickKernel_of_mem_schurClass (f := fun _ ↦ 0)
    (mem_schurClass_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩)
  have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦ (1 - kInner (phiMap z.1) (phiMap lam.1))⁻¹) =
      (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - (0 : ℂ) * conj (0 : ℂ)) / (1 - (z : ℂ) * conj (lam : ℂ))) ⊙
      (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - (0 : ℂ) * conj (0 : ℂ)) / (1 - (z : ℂ) * conj (lam : ℂ))) := by
    ext z lam
    rw [Matrix.of_apply, Matrix.hadamard_apply, Matrix.of_apply, one_sub_kInner_phiMap, zero_mul,
      sub_zero, one_div, ← inv_pow, sq]
  rw [heq]; exact hsz.hadamard hsz

private lemma posSemidef_rudin_defect_rankOne {ι : Type*} {b : Fin 2 → ℂ} (hb : b ∈ omegaBall)
    (u : ι → (Fin 2 → ℂ)) :
    (Matrix.of fun i j : ι ↦
      (1 - kInner b b) / ((1 - kInner (u i) b) * (1 - kInner b (u j)))).PosSemidef := by
  let g : ι → ℂ := fun i ↦ (sParam b : ℂ) / conj (1 - kInner (u i) b)
  have heq : (Matrix.of fun i j : ι ↦
      (1 - kInner b b) / ((1 - kInner (u i) b) * (1 - kInner b (u j)))) =
      Matrix.of (fun i j : ι ↦ star (g i) * g j) := by
    ext i j
    simp only [Matrix.of_apply, g, RCLike.star_def, map_div₀, Complex.conj_ofReal,
      map_sub, map_one, kInner_conj_symm]
    rw [← sParam_sq_complex_of_mem_omegaBall hb, sq, div_mul_div_comm]
  rw [heq]; exact TauCeti.posSemidef_rankOne g

private lemma posSemidef_contraction_rudinPhi_kernel {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKContraction T) {a : Fin 2 → ℂ} (ha : a ∈ omegaBall)
    (hreg : ∀ lam ∈ ball (0 : ℂ) 1, kInner (phiMap lam) a ≠ 1) :
    (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - kInner (T *ᵥ rudinPhi a (phiMap z.1)) (T *ᵥ rudinPhi a (phiMap lam.1))) /
        (1 - kInner (phiMap z.1) (phiMap lam.1))).PosSemidef := by
  let u : ball (0 : ℂ) 1 → (Fin 2 → ℂ) := fun z ↦ rudinPhi a (phiMap z.1)
  have hsum := ((hT.posSemidef_kInner_sub u).hadamard posSemidef_inv_one_sub_kInner_phiMap).add
    (posSemidef_rudin_defect_rankOne ha (fun z : ball (0 : ℂ) 1 ↦ phiMap z.1))
  have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - kInner (T *ᵥ rudinPhi a (phiMap z.1)) (T *ᵥ rudinPhi a (phiMap lam.1))) /
        (1 - kInner (phiMap z.1) (phiMap lam.1))) =
      ((Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
          kInner (u z) (u lam) - kInner (T *ᵥ u z) (T *ᵥ u lam)) ⊙
        (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦ (1 - kInner (phiMap z.1) (phiMap lam.1))⁻¹)) +
      (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner a a) / ((1 - kInner (phiMap z.1) a) * (1 - kInner a (phiMap lam.1)))) := by
    ext z lam
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.hadamard_apply, u]
    have hden := one_sub_kInner_phiMap_ne_zero z.2 lam.2
    have hrud := one_sub_kInner_rudinPhi_of_ne_one ha (hreg z.1 z.2) (hreg lam.1 lam.2)
    have hrud_div : (1 - kInner (rudinPhi a (phiMap z.1)) (rudinPhi a (phiMap lam.1))) /
        (1 - kInner (phiMap z.1) (phiMap lam.1)) =
        (1 - kInner a a) / ((1 - kInner (phiMap z.1) a) * (1 - kInner a (phiMap lam.1))) := by
      rw [hrud, mul_div_cancel_right₀ _ hden]
    rw [← hrud_div, ← div_eq_mul_inv, ← add_div]; congr 1; ring
  rw [heq]; exact hsum

/-- Sharp pole-avoidance membership theorem for $T \varphi_{\mathbf{a}}$: under
$\forall \lambda \in \mathbb{D},\, \langle \Phi(\lambda), \mathbf{a} \rangle_{\mathcal{K}} \neq 1$,
`mulVecRatMap T (rudinPhiRatMap a)` belongs to `ratSchurPhiClass`. -/
theorem mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKContraction T) {a : Fin 2 → ℂ} (ha : a ∈ omegaBall)
    (hreg : ∀ lam ∈ ball (0 : ℂ) 1, kInner (phiMap lam) a ≠ 1) :
    mulVecRatMap T (rudinPhiRatMap a) ∈ ratSchurPhiClass := by
  refine mem_ratSchurPhiClass_iff.mpr
    ⟨mulVecRatMap_rudinPhiRatMap_mem_ratSelfMapClass hT ha,
      fun z hz ↦ (isRatMapRegularAt_rudinPhiRatMap (hreg z hz)).mulVecRatMap T, ?_⟩
  have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - kInner (evalRatMap (mulVecRatMap T (rudinPhiRatMap a)) (phiMap z))
          (evalRatMap (mulVecRatMap T (rudinPhiRatMap a)) (phiMap lam))) /
        (1 - kInner (phiMap z) (phiMap lam))) =
      Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner (T *ᵥ rudinPhi a (phiMap z.1)) (T *ᵥ rudinPhi a (phiMap lam.1))) /
          (1 - kInner (phiMap z.1) (phiMap lam.1)) := by
    ext z lam
    rw [Matrix.of_apply, Matrix.of_apply,
      evalRatMap_mulVecRatMap (isRatMapRegularAt_rudinPhiRatMap (hreg z.1 z.2)) T,
      evalRatMap_mulVecRatMap (isRatMapRegularAt_rudinPhiRatMap (hreg lam.1 lam.2)) T,
      evalRatMap_rudinPhiRatMap (hreg z.1 z.2), evalRatMap_rudinPhiRatMap (hreg lam.1 lam.2)]
  rw [heq]; exact posSemidef_contraction_rudinPhi_kernel hT ha hreg

/-- Unconditional corollary for $\mathbf{a} = \Phi(w)$ ($w \in \mathbb{D}$). -/
theorem mulVecRatMap_rudinPhiRatMap_phiMap_mem_ratSchurPhiClass {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKContraction T) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    mulVecRatMap T (rudinPhiRatMap (phiMap w)) ∈ ratSchurPhiClass :=
  mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass hT (phiMap_mem_omegaBall hw)
    fun _ hlam h1 ↦ one_sub_kInner_phiMap_ne_zero hlam hw (by rw [h1, sub_self])

/-- Unconditional norm-bound corollary: if $\sqrt{2}\|a_0\| + \|a_1\| \le 1$, then
`mulVecRatMap T (rudinPhiRatMap a)` belongs to `ratSchurPhiClass`. -/
theorem mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass_of_norm_le
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) {a : Fin 2 → ℂ}
    (ha_norm : Real.sqrt 2 * ‖a 0‖ + ‖a 1‖ ≤ 1) :
    mulVecRatMap T (rudinPhiRatMap a) ∈ ratSchurPhiClass := by
  have ha0_sq : 2 * ‖a 0‖ ^ 2 ≤ 1 := by
    have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (a 0))) zero_le_one).mpr
      (by linarith [norm_nonneg (a 1)])
    rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have ha_ball : a ∈ omegaBall := by
    rw [mem_omegaBall_iff_norm]; nlinarith [sq_nonneg ‖a 0‖, sq_nonneg ‖a 1‖]
  refine mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass hT ha_ball fun lam hlam h1 ↦ ?_
  have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hlt1 : ‖kInner (phiMap lam) a‖ < 1 := by
    rw [kInner_def, phiMap_apply_zero, phiMap_apply_one]
    have htri := norm_sub_le (((Real.sqrt 2 : ℝ) : ℂ) * lam * conj (a 0)) (lam ^ 2 * conj (a 1))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_conj, Complex.norm_conj, norm_pow] at htri
    have hsq_le : ‖lam‖ ^ 2 ≤ ‖lam‖ := by nlinarith [norm_nonneg lam]
    have hprod : Real.sqrt 2 * ‖lam‖ * ‖a 0‖ + ‖lam‖ ^ 2 * ‖a 1‖ ≤
        ‖lam‖ * (Real.sqrt 2 * ‖a 0‖ + ‖a 1‖) := by nlinarith [norm_nonneg (a 1)]
    have hprod2 : ‖lam‖ * (Real.sqrt 2 * ‖a 0‖ + ‖a 1‖) ≤ ‖lam‖ := by nlinarith [norm_nonneg lam]
    linarith
  rw [h1, norm_one] at hlt1; exact lt_irrefl 1 hlt1

/-- Euclidean small-ball corollary: if $\|a_0\|^2 + \|a_1\|^2 \le 1 / 3$, then
`mulVecRatMap T (rudinPhiRatMap a)` belongs to `ratSchurPhiClass`. -/
theorem mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass_of_norm_sq_le
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) {a : Fin 2 → ℂ}
    (ha_sq : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 ≤ 1 / 3) :
    mulVecRatMap T (rudinPhiRatMap a) ∈ ratSchurPhiClass := by
  refine mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass_of_norm_le hT ?_
  have hnn : 0 ≤ Real.sqrt 2 * ‖a 0‖ + ‖a 1‖ := by positivity
  have hexp : 3 * (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) - (Real.sqrt 2 * ‖a 0‖ + ‖a 1‖) ^ 2 =
      (‖a 0‖ - Real.sqrt 2 * ‖a 1‖) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; nlinarith
  exact (sq_le_sq₀ hnn zero_le_one).mp (by linarith [sq_nonneg (‖a 0‖ - Real.sqrt 2 * ‖a 1‖)])

/-! ### Main Four-Way Equivalence and Indefinite Two-Point Pick Interpolation -/

/-- Cleared-denominator rational map representing $\varphi_{\mathbf{b}} \circ T \circ
\varphi_{\mathbf{a}}$. -/
def compContractionBiratRatMap (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 2 → ℂ) : C2RatMap :=
  let q := rudinDenomPoly a
  let tm : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦
    MvPolynomial.C (T j 0) * rudinNumPoly a 0 + MvPolynomial.C (T j 1) * rudinNumPoly a 1
  let kw := MvPolynomial.C (conj (b 0)) * tm 0 - MvPolynomial.C (conj (b 1)) * tm 1
  let d := q - kw
  fun i ↦
    algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord
      (q * MvPolynomial.C (b i) - MvPolynomial.C (b i / (1 + (sParam b : ℂ))) * kw -
        MvPolynomial.C (sParam b : ℂ) * tm i) /
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord d

private def compBiratTmPoly (T : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ) (j : Fin 2) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (T j 0) * rudinNumPoly a 0 + MvPolynomial.C (T j 1) * rudinNumPoly a 1
private def compBiratDenomPoly (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  rudinDenomPoly a - (MvPolynomial.C (conj (b 0)) * compBiratTmPoly T a 0 -
    MvPolynomial.C (conj (b 1)) * compBiratTmPoly T a 1)
private def compBiratNumPoly (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ)
    (i : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  rudinDenomPoly a * MvPolynomial.C (b i) -
    MvPolynomial.C (b i / (1 + (sParam b : ℂ))) *
      (MvPolynomial.C (conj (b 0)) * compBiratTmPoly T a 0 -
        MvPolynomial.C (conj (b 1)) * compBiratTmPoly T a 1) -
    MvPolynomial.C (sParam b : ℂ) * compBiratTmPoly T a i

private lemma compContractionBiratRatMap_eq_div (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 2 → ℂ) (i : Fin 2) :
    compContractionBiratRatMap b T a i =
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (compBiratNumPoly b T a i) /
        algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (compBiratDenomPoly b T a) := by rfl

private lemma eval_compBiratDenomPoly (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (a z : Fin 2 → ℂ) :
    MvPolynomial.eval z (compBiratDenomPoly b T a) =
      (1 - kInner z a) - kInner (T *ᵥ (fun j ↦ MvPolynomial.eval z (rudinNumPoly a j))) b := by
  simp only [compBiratDenomPoly, compBiratTmPoly, kInner_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, map_sub, map_add, map_mul, MvPolynomial.eval_C, eval_rudinDenomPoly]; ring

private lemma eval_compBiratNumPoly (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (a z : Fin 2 → ℂ) (i : Fin 2) :
    let W := T *ᵥ (fun j ↦ MvPolynomial.eval z (rudinNumPoly a j))
    MvPolynomial.eval z (compBiratNumPoly b T a i) =
      ((1 - kInner z a) • b - (kInner W b / (1 + (sParam b : ℂ))) • b - (sParam b : ℂ) • W) i := by
  intro W; simp only [compBiratNumPoly, compBiratTmPoly, W, kInner_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, map_sub, map_add, map_mul, MvPolynomial.eval_C, eval_rudinDenomPoly,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma eval_rudinNumPoly_self_eq_zero {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (j : Fin 2) :
    MvPolynomial.eval a (rudinNumPoly a j) = 0 := by
  have h1s : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := one_add_sParam_ne_zero a
  have hkaa : kInner a a = (1 - (sParam a : ℂ)) * (1 + (sParam a : ℂ)) := by
    linear_combination sParam_sq_complex_of_mem_omegaBall ha
  rw [eval_rudinNumPoly, hkaa, mul_div_cancel_right₀ _ h1s]; ring

private lemma one_sub_kInner_self_ne_zero {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    1 - kInner a a ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
  exact (mem_omegaBall_iff.mp ha).ne (by linarith)

/-- For any $\mathbf{a}, \mathbf{b} \in \Omega$ and $\mathcal{K}$-contraction $T$,
`compContractionBiratRatMap b T a` belongs to $\mathcal{R}(\Omega)$. -/
theorem compContractionBiratRatMap_mem_ratSelfMapClass {b : Fin 2 → ℂ} (hb : b ∈ omegaBall)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKContraction T) {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    compContractionBiratRatMap b T a ∈ ratSelfMapClass := by
  have hd_at_a : MvPolynomial.eval a (compBiratDenomPoly b T a) ≠ 0 := by
    have h0 : (fun j ↦ MvPolynomial.eval a (rudinNumPoly a j)) = 0 :=
      funext (eval_rudinNumPoly_self_eq_zero ha)
    rw [eval_compBiratDenomPoly, h0, Matrix.mulVec_zero, kInner_zero_left, sub_zero]
    exact one_sub_kInner_self_ne_zero ha
  have hd_alg := algebraMap_ratCoord_ne_zero_of_eval_ne_zero hd_at_a
  refine mem_ratSelfMapClass_iff.mpr ⟨⟨a, ha, ?_⟩, fun z hz hreg ↦ ?_⟩
  · exact (isRatMapRegularAt_iff _ a).mpr fun i ↦ (isCoordRegularAt_iff _ a).mpr
      ⟨compBiratNumPoly b T a i, compBiratDenomPoly b T a, hd_at_a,
        compContractionBiratRatMap_eq_div b T a i⟩
  · let M : Fin 2 → ℂ := fun j ↦ MvPolynomial.eval z (rudinNumPoly a j); let W : Fin 2 → ℂ := T *ᵥ M
    let qz : ℂ := 1 - kInner z a; let dz : ℂ := qz - kInner W b
    let Pz : Fin 2 → ℂ := qz • b - (kInner W b / (1 + (sParam b : ℂ))) • b - (sParam b : ℂ) • W
    have hM_eq : M = (1 : ℂ) • a - (kInner z a / (1 + (sParam a : ℂ))) • a -
        (sParam a : ℂ) • z := by
      ext j; simp only [M, eval_rudinNumPoly, Pi.sub_apply, Pi.smul_apply, one_smul, smul_eq_mul]
    have hhom_a := homogenized_rudin_norm_re ha 1 z
    rw [← hM_eq, norm_one] at hhom_a
    have hhom_b : ‖dz‖ ^ 2 - (kInner Pz Pz).re =
        (1 - (kInner b b).re) * (‖qz‖ ^ 2 - (kInner W W).re) := homogenized_rudin_norm_re hb qz W
    have ha_pos : 0 < 1 - (kInner a a).re := sub_pos.mpr (mem_omegaBall_iff.mp ha)
    have hb_pos : 0 < 1 - (kInner b b).re := sub_pos.mpr (mem_omegaBall_iff.mp hb)
    have hz_pos : 0 < 1 - (kInner z z).re := sub_pos.mpr (mem_omegaBall_iff.mp hz)
    have hW_pos : 0 < ‖qz‖ ^ 2 - (kInner W W).re := by
      have hle := (isKContraction_iff T).mp hT M
      change ‖(1 : ℂ) - kInner z a‖ ^ 2 - (kInner M M).re = _ at hhom_a
      change 0 < ‖(1 : ℂ) - kInner z a‖ ^ 2 - (kInner (T *ᵥ M) (T *ᵥ M)).re
      nlinarith [mul_pos ha_pos hz_pos]
    have hP_pos : 0 < ‖dz‖ ^ 2 - (kInner Pz Pz).re := by nlinarith [mul_pos hb_pos hW_pos]
    have hdz_ne : dz ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hP_pos
      have hPz_ne : Pz ≠ 0 := fun hp0 ↦ by
        rw [hp0, kInner_zero_left, Complex.zero_re] at hP_pos; nlinarith
      obtain ⟨i, hi_ne⟩ : ∃ i : Fin 2, Pz i ≠ 0 := by by_contra! hall; exact hPz_ne (funext hall)
      exact not_isCoordRegularAt_of_eval_denom_eq_zero hd_alg
        (compContractionBiratRatMap_eq_div b T a i) (by rw [eval_compBiratDenomPoly]; exact h0)
        (by rw [eval_compBiratNumPoly]; exact hi_ne) (((isRatMapRegularAt_iff _ z).mp hreg) i)
    have hd_eval_ne : MvPolynomial.eval z (compBiratDenomPoly b T a) ≠ 0 := by
      rw [eval_compBiratDenomPoly]; exact hdz_ne
    have heval : evalRatMap (compContractionBiratRatMap b T a) z = dz⁻¹ • Pz := by
      ext i; rw [evalRatMap_apply,
        evalCoord_eq_div (p := compBiratNumPoly b T a i) (q := compBiratDenomPoly b T a)
          hd_eval_ne (compContractionBiratRatMap_eq_div b T a i),
        eval_compBiratNumPoly, eval_compBiratDenomPoly, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
    rw [heval]; exact inv_smul_mem_omegaBall hdz_ne (by linarith)

/-- Whenever $\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$ and
$\langle T \widehat{\varphi}_{\mathbf{a}}(\mathbf{z}), \mathbf{b} \rangle_{\mathcal{K}} \neq 1$,
`compContractionBiratRatMap b T a` is regular at $\mathbf{z}$ and evaluates to
$\widehat{\varphi}_{\mathbf{b}}(T \widehat{\varphi}_{\mathbf{a}}(\mathbf{z}))$. -/
theorem isRatMapRegularAt_and_evalRatMap_compContractionBiratRatMap
    (b : Fin 2 → ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) (a z : Fin 2 → ℂ)
    (hza : kInner z a ≠ 1) (hwb : kInner (T *ᵥ rudinPhi a z) b ≠ 1) :
    IsRatMapRegularAt (compContractionBiratRatMap b T a) z ∧
      evalRatMap (compContractionBiratRatMap b T a) z = rudinPhi b (T *ᵥ rudinPhi a z) := by
  have hqz : 1 - kInner z a ≠ 0 := sub_ne_zero.mpr hza.symm
  have hwz : 1 - kInner (T *ᵥ rudinPhi a z) b ≠ 0 := sub_ne_zero.mpr hwb.symm
  let M : Fin 2 → ℂ := fun j ↦ MvPolynomial.eval z (rudinNumPoly a j)
  have hW_eq : T *ᵥ M = (1 - kInner z a) • (T *ᵥ rudinPhi a z) := by
    rw [← Matrix.mulVec_smul]; congr 1; ext j
    simp only [M, rudinPhi_def, eval_rudinNumPoly, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hqz, one_mul]
  have hd_eval : MvPolynomial.eval z (compBiratDenomPoly b T a) =
      (1 - kInner z a) * (1 - kInner (T *ᵥ rudinPhi a z) b) := by
    rw [eval_compBiratDenomPoly, show (T *ᵥ fun j ↦ MvPolynomial.eval z (rudinNumPoly a j)) =
      T *ᵥ M from rfl, hW_eq, kInner_smul_left]; ring
  have hd_ne : MvPolynomial.eval z (compBiratDenomPoly b T a) ≠ 0 := by
    rw [hd_eval]; exact mul_ne_zero hqz hwz
  refine ⟨(isRatMapRegularAt_iff _ z).mpr fun i ↦ (isCoordRegularAt_iff _ z).mpr
    ⟨compBiratNumPoly b T a i, compBiratDenomPoly b T a, hd_ne,
      compContractionBiratRatMap_eq_div b T a i⟩, ?_⟩
  ext i; rw [evalRatMap_apply,
    evalCoord_eq_div (p := compBiratNumPoly b T a i) (q := compBiratDenomPoly b T a)
      hd_ne (compContractionBiratRatMap_eq_div b T a i),
    eval_compBiratNumPoly, hd_eval]
  change (((1 - kInner z a) • b - (kInner (T *ᵥ M) b / (1 + (sParam b : ℂ))) • b -
    (sParam b : ℂ) • (T *ᵥ M)) i) / _ = _
  rw [hW_eq, kInner_smul_left]
  have hnum : ((1 - kInner z a) • b -
      (((1 - kInner z a) * kInner (T *ᵥ rudinPhi a z) b) / (1 + (sParam b : ℂ))) • b -
      (sParam b : ℂ) • ((1 - kInner z a) • (T *ᵥ rudinPhi a z))) i =
      (1 - kInner z a) * (b i - (kInner (T *ᵥ rudinPhi a z) b / (1 + (sParam b : ℂ))) * b i -
        (sParam b : ℂ) * (T *ᵥ rudinPhi a z) i) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum, mul_div_mul_left _ _ hqz, rudinPhi_def b (T *ᵥ rudinPhi a z)]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]

private def gPlus (u : ℂ) : Fin 2 → ℂ :=
  ((Real.sqrt (2 - ‖u‖ ^ 2) : ℝ) : ℂ)⁻¹ • ![((Real.sqrt 2 : ℝ) : ℂ), u]
private def gMinus (u : ℂ) : Fin 2 → ℂ :=
  ((Real.sqrt (2 - ‖u‖ ^ 2) : ℝ) : ℂ)⁻¹ • ![conj u, ((Real.sqrt 2 : ℝ) : ℂ)]
private def kRankOneMatrix (w u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ w i * (if j = 0 then conj (u 0) else -conj (u 1))

private lemma kRankOneMatrix_mulVec (w u z : Fin 2 → ℂ) :
    kRankOneMatrix w u *ᵥ z = kInner z u • w := by
  ext i; simp only [kRankOneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, Pi.smul_apply, smul_eq_mul, kInner_def]; ring

private lemma sqrt_two_sub_norm_sq_ne_zero {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ((Real.sqrt (2 - ‖u‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; have hlt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  exact (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg u])).ne'

private lemma gPlus_gMinus_frame {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    kInner (gPlus u) (gPlus u) = 1 ∧ kInner (gMinus u) (gMinus u) = -1 ∧
      kInner (gPlus u) (gMinus u) = 0 ∧
      phiMap u = (u * ((Real.sqrt (2 - ‖u‖ ^ 2) : ℝ) : ℂ)) • gPlus u ∧
      ∀ z : Fin 2 → ℂ, z = kInner z (gPlus u) • gPlus u - kInner z (gMinus u) • gMinus u := by
  have hlt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hpos : 0 < 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hr_ne : ((Real.sqrt (2 - ‖u‖ ^ 2) : ℝ) : ℂ) ≠ 0 := sqrt_two_sub_norm_sq_ne_zero hu
  have hr_sq : ((Real.sqrt (2 - ‖u‖ ^ 2) : ℝ) : ℂ) ^ 2 = 2 - u * conj u := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, Complex.ofReal_sub, Complex.ofReal_ofNat,
      Complex.mul_conj', ← Complex.ofReal_pow]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  refine ⟨?_, ?_, ?_, ?_, fun z ↦ ?_⟩
  · rw [kInner_def]; simp only [gPlus, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp [hr_ne]; ring_nf; rw [hr_sq, hs2]
  · rw [kInner_def]; simp only [gMinus, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, map_inv₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    field_simp [hr_ne]; ring_nf; rw [hr_sq, hs2]; ring
  · rw [kInner_def]; simp only [gPlus, gMinus, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, map_inv₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  · ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, phiMap_apply_zero, phiMap_apply_one, gPlus,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      field_simp [hr_ne]
  · ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kInner_def,
        gPlus, gMinus, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_inv₀,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] <;>
      (field_simp [hr_ne]; ring_nf; rw [hr_sq, hs2]; ring)

private lemma kInner_self_re_of_frame {u w : Fin 2 → ℂ}
    (hu : kInner u u = 1) (hw : kInner w w = -1) (huw : kInner u w = 0) (α β : ℂ) :
    (kInner (α • u - β • w) (α • u - β • w)).re = ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
  have hwu : kInner w u = 0 := by rw [← kInner_conj_symm, huw, map_zero]
  have h : kInner (α • u - β • w) (α • u - β • w) = ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
    simp only [kInner_sub_left, kInner_sub_right, kInner_smul_left, kInner_smul_right,
      hu, hw, huw, hwu]
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow,
      ← Complex.mul_conj' α, ← Complex.mul_conj' β]; ring
  rw [h, Complex.ofReal_re]

private lemma contraction_quad_bound {A s a b u v : ℝ} (hA : 0 < A) (hAs : A = 1 - s ^ 2)
    (hyx : A ≤ A * v ^ 2 - u ^ 2) : (a * s + b * u) ^ 2 - b ^ 2 * v ^ 2 ≤ a ^ 2 - b ^ 2 := by
  have hquad : A * ((a ^ 2 - b ^ 2) - ((a * s + b * u) ^ 2 - b ^ 2 * v ^ 2)) =
      (A * a - s * u * b) ^ 2 + (A * v ^ 2 - u ^ 2 - A) * b ^ 2 := by rw [hAs]; ring
  have hnn : 0 ≤ A * ((a ^ 2 - b ^ 2) - ((a * s + b * u) ^ 2 - b ^ 2 * v ^ 2)) := by
    rw [hquad]; have h1 : 0 ≤ A * v ^ 2 - u ^ 2 - A := by linarith
    positivity
  linarith [(mul_nonneg_iff_of_pos_left hA).mp hnn]

private lemma discriminant_poly_eq (a c w₂ : ℂ) :
    let b := c * a
    (2 - ‖b‖ ^ 2) * ‖((Real.sqrt 2 : ℝ) : ℂ) * c * (conj a - c * conj w₂)‖ ^ 2 +
      ((2 - ‖a‖ ^ 2) - ‖c‖ ^ 2 * (2 - ‖b‖ ^ 2)) * ‖(2 : ℂ) - b * conj w₂‖ ^ 2 -
      (2 - ‖a‖ ^ 2) * ‖((Real.sqrt 2 : ℝ) : ℂ) * (conj b - conj w₂)‖ ^ 2 =
    (2 - ‖a‖ ^ 2) * (1 - ‖c‖ ^ 2) * (2 - ‖b‖ ^ 2) * (2 - ‖w₂‖ ^ 2 * (1 + ‖c‖ ^ 2)) := by
  intro b; rw [← Complex.ofReal_inj]
  have hn2 (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  dsimp only [b]; push_cast
  simp only [← Complex.ofReal_pow, hn2, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring_nf; rw [hs2]; ring

private lemma exists_complex_quad_ge {A : ℝ} {B C : ℂ} (hA : 0 < A)
    (hΔ : 0 < ‖B‖ ^ 2 + A - ‖C‖ ^ 2) :
    ∃ y : ℂ, A ≤ A * ‖y‖ ^ 2 - ‖B - C * y‖ ^ 2 := by
  rcases lt_or_ge (‖C‖ ^ 2) A with hCA | hAC
  · let d : ℝ := A - ‖C‖ ^ 2
    have hd : 0 < d := sub_pos.mpr hCA
    let t : ℝ := (2 * ‖B‖ * ‖C‖ + A + ‖B‖ ^ 2) / d + 1
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    refine ⟨(t : ℂ), ?_⟩
    have htri : ‖B - C * (t : ℂ)‖ ≤ ‖B‖ + ‖C‖ * t := by
      have h1 := norm_sub_le B (C * (t : ℂ))
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn] at h1
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    rw [Complex.norm_real, Real.norm_of_nonneg ht_nn]
    have hdt : d * t = 2 * ‖B‖ * ‖C‖ + A + ‖B‖ ^ 2 + d := by dsimp [t]; field_simp [hd.ne']
    have hd_def : A - ‖C‖ ^ 2 = d := rfl
    have hq_nn : 0 ≤ (2 * ‖B‖ * ‖C‖ + A + ‖B‖ ^ 2) / d := by positivity
    have ht1 : 1 ≤ t := by dsimp [t]; linarith
    nlinarith
  · have hC2 : 0 < ‖C‖ ^ 2 := lt_of_lt_of_le hA hAC
    have hB2 : 0 < ‖B‖ ^ 2 := by linarith
    have hC_ne : C ≠ 0 := fun h0 ↦ by simp [h0] at hC2
    have hb_n : ‖B‖ ≠ 0 := fun h0 ↦ by simp [h0] at hB2
    have hc_n : ‖C‖ ≠ 0 := norm_ne_zero_iff.mpr hC_ne
    let r : ℝ := (‖B‖ ^ 2 + A) / ‖B‖ ^ 2
    have hr_pos : 0 < r := by dsimp [r]; positivity
    refine ⟨(r : ℂ) * (B / C), ?_⟩
    have hsub : B - C * ((r : ℂ) * (B / C)) = ((-(A / ‖B‖ ^ 2) : ℝ) : ℂ) * B := by
      have hCB : C * ((r : ℂ) * (B / C)) = (r : ℂ) * B := by field_simp [hC_ne]
      have hr1 : (1 : ℂ) - (r : ℂ) = ((-(A / ‖B‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        congr 1; dsimp [r]; field_simp [hb_n]; ring
      rw [hCB, show B - (r : ℂ) * B = (1 - (r : ℂ)) * B by ring, hr1]
    rw [hsub, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hA hB2)]
    have hid : A * (r * (‖B‖ / ‖C‖)) ^ 2 - (A / ‖B‖ ^ 2 * ‖B‖) ^ 2 - A =
        A * (‖B‖ ^ 2 + A) * (‖B‖ ^ 2 + A - ‖C‖ ^ 2) / (‖B‖ ^ 2 * ‖C‖ ^ 2) := by
      dsimp [r]; field_simp [hb_n, hc_n]; ring
    have hpos : 0 < A * (‖B‖ ^ 2 + A) * (‖B‖ ^ 2 + A - ‖C‖ ^ 2) / (‖B‖ ^ 2 * ‖C‖ ^ 2) :=
      div_pos (mul_pos (mul_pos hA (by linarith)) hΔ) (mul_pos hB2 hC2)
    linarith

private lemma exists_tilde_kContraction {a b c w₂ : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1)
    (hb_eq : b = c * a) (hc_le : ‖c‖ ≤ 1) :
    ∃ Tt : Matrix (Fin 2) (Fin 2) ℂ, IsKContraction Tt ∧ Tt *ᵥ phiMap a = phiMap b ∧
      ∀ z : Fin 2 → ℂ, kInner (Tt *ᵥ z) (phiMap w₂) =
        kInner (Matrix.diagonal ![c, c ^ 2] *ᵥ z) (phiMap w₂) := by
  rcases hc_le.lt_or_eq with hc_lt | hc_eq
  · have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
    have hw₂_lt : ‖w₂‖ < 1 := mem_ball_zero_iff.mp hw₂
    let Da : ℝ := 2 - ‖a‖ ^ 2; let Db : ℝ := 2 - ‖b‖ ^ 2
    have hDa : 0 < Da := by dsimp [Da]; nlinarith [norm_nonneg a]
    have hDb : 0 < Db := by dsimp [Db]; nlinarith [norm_nonneg b]
    let R : ℝ := Real.sqrt Db / Real.sqrt Da
    have hR_nn : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hR_sq : R ^ 2 = Db / Da := by rw [div_pow, Real.sq_sqrt hDb.le, Real.sq_sqrt hDa.le]
    let S : ℂ := c * (R : ℂ)
    have hS_sq : ‖S‖ ^ 2 = ‖c‖ ^ 2 * Db / Da := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_nn, mul_pow, hR_sq, mul_div_assoc]
    have hDa_sub : Da - ‖c‖ ^ 2 * Db = (1 - ‖c‖ ^ 2) * (2 - (1 + ‖c‖ ^ 2) * ‖a‖ ^ 2) := by
      dsimp [Da, Db]; rw [hb_eq, norm_mul, mul_pow]; ring
    have hDa_sub_pos : 0 < Da - ‖c‖ ^ 2 * Db := by
      rw [hDa_sub]
      have hc2 : ‖c‖ ^ 2 < 1 := by nlinarith [norm_nonneg c]
      have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
      exact mul_pos (by linarith) (by nlinarith)
    let A : ℝ := 1 - ‖S‖ ^ 2
    have hA_eq : A = (Da - ‖c‖ ^ 2 * Db) / Da := by dsimp [A]; rw [hS_sq]; field_simp [hDa.ne']
    have hA_pos : 0 < A := by rw [hA_eq]; exact div_pos hDa_sub_pos hDa
    let Pplus : ℂ := 2 - b * conj w₂
    let Pminus : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * (conj b - conj w₂)
    let Qstar : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * c * (conj a - c * conj w₂)
    have hPplus_ne : Pplus ≠ 0 := fun h0 ↦ by
      have hn := congrArg norm (sub_eq_zero.mp h0)
      rw [RCLike.norm_ofNat, norm_mul, Complex.norm_conj] at hn
      nlinarith [norm_nonneg b, norm_nonneg w₂]
    let B : ℂ := Qstar * (R : ℂ) / Pplus; let C : ℂ := Pminus / Pplus
    have hΔ : 0 < ‖B‖ ^ 2 + A - ‖C‖ ^ 2 := by
      have hPplus2 : 0 < ‖Pplus‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPplus_ne)
      have hB_sq : ‖B‖ ^ 2 = Db * ‖Qstar‖ ^ 2 / (Da * ‖Pplus‖ ^ 2) := by
        dsimp [B]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_nn, div_pow, mul_pow,
          hR_sq]; field_simp [hDa.ne', hPplus2.ne']
      have hC_sq : ‖C‖ ^ 2 = ‖Pminus‖ ^ 2 / ‖Pplus‖ ^ 2 := by dsimp [C]; rw [norm_div, div_pow]
      have hnum_eq : Db * ‖Qstar‖ ^ 2 + (Da - ‖c‖ ^ 2 * Db) * ‖Pplus‖ ^ 2 - Da * ‖Pminus‖ ^ 2 =
          Da * (1 - ‖c‖ ^ 2) * Db * (2 - ‖w₂‖ ^ 2 * (1 + ‖c‖ ^ 2)) := by
        simpa only [Da, Db, Pplus, Pminus, Qstar, ← hb_eq] using discriminant_poly_eq a c w₂
      have hnum_pos : 0 < Db * ‖Qstar‖ ^ 2 + (Da - ‖c‖ ^ 2 * Db) * ‖Pplus‖ ^ 2 -
          Da * ‖Pminus‖ ^ 2 := by
        rw [hnum_eq]
        have hc2 : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
        have hw2_sq : ‖w₂‖ ^ 2 < 1 := by nlinarith [norm_nonneg w₂]
        exact mul_pos (mul_pos (mul_pos hDa hc2) hDb) (by nlinarith [sq_nonneg ‖c‖])
      have hsum_eq : ‖B‖ ^ 2 + A - ‖C‖ ^ 2 =
          (Db * ‖Qstar‖ ^ 2 + (Da - ‖c‖ ^ 2 * Db) * ‖Pplus‖ ^ 2 - Da * ‖Pminus‖ ^ 2) /
            (Da * ‖Pplus‖ ^ 2) := by rw [hB_sq, hA_eq, hC_sq]; field_simp [hDa.ne', hPplus2.ne']
      rw [hsum_eq]; exact div_pos hnum_pos (mul_pos hDa hPplus2)
    obtain ⟨y, hy⟩ := exists_complex_quad_ge hA_pos hΔ
    let x : ℂ := B - C * y; let v : Fin 2 → ℂ := x • gPlus b + y • gMinus b
    let Tt : Matrix (Fin 2) (Fin 2) ℂ :=
      kRankOneMatrix (S • gPlus b) (gPlus a) - kRankOneMatrix v (gMinus a)
    have hTt_apply (z : Fin 2 → ℂ) :
        Tt *ᵥ z = kInner z (gPlus a) • (S • gPlus b) - kInner z (gMinus a) • v := by
      simp only [Tt, Matrix.sub_mulVec, kRankOneMatrix_mulVec]
    obtain ⟨hpa_p, hma_m, hpma, hphi_a, hdecomp_a⟩ := gPlus_gMinus_frame ha
    obtain ⟨hpb_p, hmb_m, hpmb, hphi_b, _⟩ := gPlus_gMinus_frame hb
    have hmpa : kInner (gMinus a) (gPlus a) = 0 := by rw [← kInner_conj_symm, hpma, map_zero]
    refine ⟨Tt, (isKContraction_iff Tt).mpr fun z ↦ ?_, ?_, fun z ↦ ?_⟩
    · let α : ℂ := kInner z (gPlus a); let β : ℂ := kInner z (gMinus a)
      have hz_re : (kInner z z).re = ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
        conv_lhs => rw [hdecomp_a z]
        exact kInner_self_re_of_frame hpa_p hma_m hpma α β
      have hTz_vec : Tt *ᵥ z = (α * S - β * x) • gPlus b - (β * y) • gMinus b := by
        rw [hTt_apply]
        ext i; simp only [α, β, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hTz_re : (kInner (Tt *ᵥ z) (Tt *ᵥ z)).re = ‖α * S - β * x‖ ^ 2 - ‖β * y‖ ^ 2 := by
        rw [hTz_vec]; exact kInner_self_re_of_frame hpb_p hmb_m hpmb (α * S - β * x) (β * y)
      rw [hz_re, hTz_re, norm_mul β y, mul_pow]
      have htri : ‖α * S - β * x‖ ≤ ‖α‖ * ‖S‖ + ‖β‖ * ‖x‖ := by
        have h1 := norm_sub_le (α * S) (β * x); rwa [norm_mul α S, norm_mul β x] at h1
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
      linarith [contraction_quad_bound hA_pos (s := ‖S‖) (a := ‖α‖) (b := ‖β‖)
        (u := ‖x‖) (v := ‖y‖) rfl hy]
    · rw [hphi_a, hphi_b, Matrix.mulVec_smul, hTt_apply, hpa_p, hpma, one_smul, zero_smul,
        sub_zero, smul_smul]
      have hra_ne : ((Real.sqrt Da : ℝ) : ℂ) ≠ 0 := sqrt_two_sub_norm_sq_ne_zero ha
      congr 1
      have hDa_def : 2 - ‖a‖ ^ 2 = Da := rfl
      have hDb_def : 2 - ‖b‖ ^ 2 = Db := rfl
      rw [hDa_def, hDb_def]; dsimp only [S, R]; rw [Complex.ofReal_div, hb_eq]; field_simp [hra_ne]
    · have hra_ne : ((Real.sqrt Da : ℝ) : ℂ) ≠ 0 := sqrt_two_sub_norm_sq_ne_zero ha
      have hrb_ne : ((Real.sqrt Db : ℝ) : ℂ) ≠ 0 := sqrt_two_sub_norm_sq_ne_zero hb
      have hgp : Tt *ᵥ gPlus a = Matrix.diagonal ![c, c ^ 2] *ᵥ gPlus a := by
        rw [hTt_apply, hpa_p, hpma, one_smul, zero_smul, sub_zero]
        have hra' : ((Real.sqrt (2 - ‖a‖ ^ 2) : ℝ) : ℂ) ≠ 0 := hra_ne
        have hrb' : ((Real.sqrt (2 - ‖c * a‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by rw [← hb_eq]; exact hrb_ne
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, S, R, Da, Db, gPlus, hb_eq, Complex.ofReal_div,
            Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> field_simp [hra', hrb']
      have hgm : kInner (Tt *ᵥ gMinus a) (phiMap w₂) =
          kInner (Matrix.diagonal ![c, c ^ 2] *ᵥ gMinus a) (phiMap w₂) := by
        rw [hTt_apply, hmpa, hma_m, zero_smul, neg_one_smul, zero_sub, neg_neg]
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
        have hxP : x * Pplus + y * Pminus = Qstar * (R : ℂ) := by
          dsimp only [x, B, C]; field_simp [hPplus_ne]; ring
        have hL : kInner v (phiMap w₂) =
            ((Real.sqrt Db : ℝ) : ℂ)⁻¹ * conj w₂ * (x * Pplus + y * Pminus) := by
          rw [kInner_def]
          simp only [v, gPlus, gMinus, Db, phiMap_def, Pplus, Pminus, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow,
            Complex.conj_ofReal]
          ring_nf; rw [hs2]; ring
        have hR_eq : kInner (Matrix.diagonal ![c, c ^ 2] *ᵥ gMinus a) (phiMap w₂) =
            ((Real.sqrt Da : ℝ) : ℂ)⁻¹ * conj w₂ * Qstar := by
          simp only [gMinus, phiMap_def, Qstar, Matrix.mulVec_diagonal, kInner_def,
            Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
            map_pow, Complex.conj_ofReal]; ring
        rw [hL, hxP, hR_eq]; dsimp only [R]; rw [Complex.ofReal_div]; field_simp [hra_ne, hrb_ne]
      conv_lhs => rw [hdecomp_a z]
      conv_rhs => rw [hdecomp_a z]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, kInner_sub_left, kInner_smul_left, hgp, hgm]
  · refine ⟨Matrix.diagonal ![c, c ^ 2], ?_, ?_, fun _ ↦ rfl⟩
    · refine IsKSharpUnitary.isKContraction ((isKSharpUnitary_iff_kInner_self _).mpr fun z ↦ ?_)
      rw [kInner_self_eq_ofReal, kInner_self_eq_ofReal]
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
        norm_pow, hc_eq, one_pow, one_mul]
    · ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
          Matrix.cons_val_one, phiMap_apply_zero, phiMap_apply_one, hb_eq] <;> ring

private lemma exists_poleFree_kContraction {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1)
    (hdist : bergmanDist w₁ w₂ ≤ bergmanDist lam₁ lam₂) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ, IsKContraction T ∧
      T *ᵥ rudinPhi (phiMap lam₂) (phiMap lam₁) = rudinPhi (phiMap w₂) (phiMap w₁) ∧
      ∀ z ∈ ball (0 : ℂ) 1, kInner (T *ᵥ rudinPhi (phiMap lam₂) (phiMap z)) (phiMap w₂) ≠ 1 := by
  let a : ℂ := (lam₂ - lam₁) / (1 - conj lam₂ * lam₁)
  let b : ℂ := (w₂ - w₁) / (1 - conj w₂ * w₁); let c : ℂ := b / a
  have ha_norm : ‖a‖ = TauCeti.pseudoHyperbolicExpr lam₁ lam₂ := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_div, norm_sub_rev]
  have hb_norm : ‖b‖ = TauCeti.pseudoHyperbolicExpr w₁ w₂ := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_div, norm_sub_rev]
  have ha : a ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ha_norm]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam₁ hlam₂
  have hb : b ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hb_norm]; exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw₁ hw₂
  have ha_ne : a ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hne.symm) (one_sub_conj_mul_ne_zero hlam₁ hlam₂)
  have hb_eq : b = c * a := (div_mul_cancel₀ b ha_ne).symm
  have hc_le : ‖c‖ ≤ 1 := by
    rw [norm_div, hb_norm, ha_norm]
    exact div_le_one_of_le₀
      ((bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le hw₁ hw₂ hlam₁ hlam₂).mp hdist)
      (TauCeti.pseudoHyperbolicExpr_nonneg lam₁ lam₂)
  obtain ⟨Tt, hTt, hTt_ab, hTt_w₂⟩ := exists_tilde_kContraction ha hb hw₂ hb_eq hc_le
  let T : Matrix (Fin 2) (Fin 2) ℂ := phiIntertwineMatrix w₂ * Tt * phiIntertwineMatrix lam₂
  have hT_con : IsKContraction T :=
    ((isKSharpUnitary_phiIntertwineMatrix hw₂).isKContraction.mul hTt).mul
      (isKSharpUnitary_phiIntertwineMatrix hlam₂).isKContraction
  have hT_on_phi (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      T *ᵥ rudinPhi (phiMap lam₂) (phiMap z) =
        phiIntertwineMatrix w₂ *ᵥ (Tt *ᵥ phiMap ((lam₂ - z) / (1 - conj lam₂ * z))) := by
    rw [rudinPhi_phiMap_eq_biratMap hlam₂, biratMap_phiMap_eq_phiIntertwineMatrix_mulVec hlam₂ hz]
    simp only [T, Matrix.mulVec_mulVec, Matrix.mul_assoc, phiIntertwineMatrix_mul_self hlam₂,
      Matrix.mul_one]
  refine ⟨T, hT_con, ?_, fun z hz h1 ↦ ?_⟩
  · rw [hT_on_phi lam₁ hlam₁, show (lam₂ - lam₁) / (1 - conj lam₂ * lam₁) = a from rfl, hTt_ab,
      rudinPhi_phiMap_eq_biratMap hw₂, biratMap_phiMap_eq_phiIntertwineMatrix_mulVec hw₂ hw₁]
  · let uz : ℂ := (lam₂ - z) / (1 - conj lam₂ * z)
    have huz : uz ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_sub_rev,
        ← TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
      exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hlam₂
    have hcuz : c * uz ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul]
      have hlt : ‖uz‖ < 1 := mem_ball_zero_iff.mp huz; nlinarith [norm_nonneg uz]
    have hdiag : Matrix.diagonal ![c, c ^ 2] *ᵥ phiMap uz = phiMap (c * uz) := by
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
          Matrix.cons_val_one, phiMap_apply_zero, phiMap_apply_one] <;> ring
    rw [hT_on_phi z hz, kInner_mulVec_left, kSharp_phiIntertwineMatrix,
      phiIntertwineMatrix_mulVec_phiMap_self hw₂, hTt_w₂, hdiag] at h1
    exact one_sub_kInner_phiMap_ne_zero hcuz hw₂ (by rw [h1, sub_self])

/-- Equivalence between $M_\Phi(\lambda_1, \lambda_2; w_1, w_2) \ge 0$ and solvability in
$\mathcal{R}\mathcal{S}_\Phi(\Omega)$. -/
theorem bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ↔
      ∃ F ∈ ratSchurPhiClass,
        evalRatMap F (phiMap lam₁) = phiMap w₁ ∧ evalRatMap F (phiMap lam₂) = phiMap w₂ := by
  refine ⟨fun hpsd ↦ ?_, ?_⟩
  · obtain ⟨T, hT, hT_interp, hT_pole⟩ := exists_poleFree_kContraction hlam₁ hlam₂ hne hw₁ hw₂
      ((bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂).mp hpsd)
    let F : C2RatMap := compContractionBiratRatMap (phiMap w₂) T (phiMap lam₂)
    have hlam_slit (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : kInner (phiMap z) (phiMap lam₂) ≠ 1 :=
      (mem_omegaSlit_iff.mp (phiMap_mem_omegaSlit hz hlam₂)).2
    have hF_reg_eval (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :=
      isRatMapRegularAt_and_evalRatMap_compContractionBiratRatMap (phiMap w₂) T (phiMap lam₂)
        (phiMap z) (hlam_slit z hz) (hT_pole z hz)
    refine ⟨F, mem_ratSchurPhiClass_iff.mpr
      ⟨compContractionBiratRatMap_mem_ratSelfMapClass (phiMap_mem_omegaBall hw₂) hT
          (phiMap_mem_omegaBall hlam₂), fun z hz ↦ (hF_reg_eval z hz).1, ?_⟩, ?_, ?_⟩
    · let v : ball (0 : ℂ) 1 → (Fin 2 → ℂ) := fun z ↦ T *ᵥ rudinPhi (phiMap lam₂) (phiMap z.1)
      have hprod := (posSemidef_rudin_defect_rankOne (phiMap_mem_omegaBall hw₂) v).hadamard
        (posSemidef_contraction_rudinPhi_kernel hT (phiMap_mem_omegaBall hlam₂) hlam_slit)
      have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
          (1 - kInner (evalRatMap F (phiMap z)) (evalRatMap F (phiMap lam))) /
            (1 - kInner (phiMap z) (phiMap lam))) =
          (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
            (1 - kInner (phiMap w₂) (phiMap w₂)) /
              ((1 - kInner (v z) (phiMap w₂)) * (1 - kInner (phiMap w₂) (v lam)))) ⊙
          (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
            (1 - kInner (v z) (v lam)) / (1 - kInner (phiMap z.1) (phiMap lam.1))) := by
        ext z lam; simp only [Matrix.of_apply, Matrix.hadamard_apply, v]
        rw [(hF_reg_eval z.1 z.2).2, (hF_reg_eval lam.1 lam.2).2,
          one_sub_kInner_rudinPhi_of_ne_one (phiMap_mem_omegaBall hw₂)
            (hT_pole z.1 z.2) (hT_pole lam.1 lam.2), mul_div_assoc]
      rw [heq]; exact hprod
    · rw [(hF_reg_eval lam₁ hlam₁).2, hT_interp]
      exact rudinPhi_rudinPhi (phiMap_mem_omegaBall hw₂)
        (mem_omegaSlit_iff.mp (phiMap_mem_omegaSlit hw₁ hw₂)).2
    · rw [(hF_reg_eval lam₂ hlam₂).2, rudinPhi_apply_self (phiMap_mem_omegaBall hlam₂),
        Matrix.mulVec_zero, rudinPhi_apply_zero]
  · rintro ⟨F, hF, hF₁, hF₂⟩
    let v : Fin 2 → ball (0 : ℂ) 1 := ![⟨lam₁, hlam₁⟩, ⟨lam₂, hlam₂⟩]
    have hsub := ((mem_ratSchurPhiClass_iff.mp hF).2.2).submatrix v
    have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner (evalRatMap F (phiMap z)) (evalRatMap F (phiMap lam))) /
          (1 - kInner (phiMap z) (phiMap lam))).submatrix v v =
        bergmanPickMatrix lam₁ lam₂ w₁ w₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [v, hF₁, hF₂]
    rwa [heq] at hsub

/-- Equivalence between $M_\Phi \ge 0$ and $P \ge 0$ on $\mathbb{D}$. -/
theorem bergmanPickMatrix_posSemidef_iff_twoPointPickMatrix_posSemidef {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ↔
      (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef := by
  rw [bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂,
    twoPointPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂]

/-- Equivalence between $P(\lambda_1, \lambda_2; w_1, w_2) \ge 0$ and solvability in
$\mathcal{R}\mathcal{S}_\Phi(\Omega)$. -/
theorem twoPointPickMatrix_posSemidef_iff_exists_ratSchurPhiClass {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ↔
      ∃ F ∈ ratSchurPhiClass,
        evalRatMap F (phiMap lam₁) = phiMap w₁ ∧ evalRatMap F (phiMap lam₂) = phiMap w₂ := by
  rw [← bergmanPickMatrix_posSemidef_iff_twoPointPickMatrix_posSemidef hlam₁ hlam₂ hw₁ hw₂,
    bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass hlam₁ hlam₂ hne hw₁ hw₂]

/-- Equivalence between $\rho(w_1, w_2) \le \rho(\lambda_1, \lambda_2)$ and solvability in
$\mathcal{R}\mathcal{S}_\Phi(\Omega)$. -/
theorem bergmanDist_le_iff_exists_ratSchurPhiClass {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    bergmanDist w₁ w₂ ≤ bergmanDist lam₁ lam₂ ↔
      ∃ F ∈ ratSchurPhiClass,
        evalRatMap F (phiMap lam₁) = phiMap w₁ ∧ evalRatMap F (phiMap lam₂) = phiMap w₂ := by
  rw [← bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂,
    bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass hlam₁ hlam₂ hne hw₁ hw₂]

/-- Four-way equivalence for two-point Pick interpolation on $\mathbb{D}$. -/
theorem bergmanPickMatrix_posSemidef_tfae {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    List.TFAE
      [(bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef,
        (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef,
        bergmanDist w₁ w₂ ≤ bergmanDist lam₁ lam₂,
        ∃ F ∈ ratSchurPhiClass,
          evalRatMap F (phiMap lam₁) = phiMap w₁ ∧ evalRatMap F (phiMap lam₂) = phiMap w₂] := by
  have h12 := bergmanPickMatrix_posSemidef_iff_twoPointPickMatrix_posSemidef hlam₁ hlam₂ hw₁ hw₂
  have h13 := bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂
  have h14 := bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass hlam₁ hlam₂ hne hw₁ hw₂
  have hiff {r : Prop}
      (hr : r = (bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ∨
        r = (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ∨
        r = (bergmanDist w₁ w₂ ≤ bergmanDist lam₁ lam₂) ∨
        r = (∃ F ∈ ratSchurPhiClass,
          evalRatMap F (phiMap lam₁) = phiMap w₁ ∧ evalRatMap F (phiMap lam₂) = phiMap w₂)) :
      r ↔ (bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef := by
    rcases hr with rfl | rfl | rfl | rfl; exacts [Iff.rfl, h12.symm, h13.symm, h14.symm]
  intro p hp q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  exact (hiff hp).trans (hiff hq).symm

/-- Simultaneous classical and indefinite two-point Pick interpolation on $\mathbb{D}$ and
$\Omega$. -/
theorem intro_indefinite_two_point_pick {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hne : lam₁ ≠ lam₂)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1)
    (hpsd : (bergmanPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef) :
    (∃ f ∈ schurClass, f lam₁ = w₁ ∧ f lam₂ = w₂) ∧
      ∃ F : C2RatMap, (∃ z ∈ omegaBall, IsRatMapRegularAt F z) ∧
        IsRatMapRegularAt F (phiMap lam₁) ∧ IsRatMapRegularAt F (phiMap lam₂) ∧
        evalRatMap F (phiMap lam₁) = phiMap w₁ ∧ evalRatMap F (phiMap lam₂) = phiMap w₂ ∧
        ∀ z ∈ omegaBall, IsRatMapRegularAt F z →
          ‖evalRatMap F z 0‖ ^ 2 - ‖evalRatMap F z 1‖ ^ 2 < 1 := by
  refine ⟨(bergmanPickMatrix_posSemidef_iff_exists_schurClass hlam₁ hlam₂ hne hw₁ hw₂).mp hpsd, ?_⟩
  obtain ⟨F, hF, hF₁, hF₂⟩ :=
    (bergmanPickMatrix_posSemidef_iff_exists_ratSchurPhiClass hlam₁ hlam₂ hne hw₁ hw₂).mp hpsd
  obtain ⟨hself, hreg_phi, _⟩ := mem_ratSchurPhiClass_iff.mp hF
  obtain ⟨hne_reg, hmaps⟩ := mem_ratSelfMapClass_iff.mp hself
  exact ⟨F, hne_reg, hreg_phi lam₁ hlam₁, hreg_phi lam₂ hlam₂, hF₁, hF₂,
    fun z hz hrz ↦ mem_omegaBall_iff_norm.mp (hmaps z hz hrz)⟩

/-! ### Hadamard-Square Corollary for $2 \times 2$ Pick Matrices and $3 \times 3$ Counterexample -/

/-- For every $2 \times 2$ Pick matrix $P$ on $\mathbb{D}$, $P \odot P \ge 0 \iff P \ge 0$. -/
theorem hadamard_self_twoPointPickMatrix_posSemidef_iff {lam₁ lam₂ w₁ w₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1)
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (twoPointPickMatrix lam₁ lam₂ w₁ w₂ ⊙ twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef ↔
      (twoPointPickMatrix lam₁ lam₂ w₁ w₂).PosSemidef := by
  rw [← bergmanPickMatrix_eq_hadamard_twoPointPickMatrix,
    bergmanPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂,
    twoPointPickMatrix_posSemidef_iff hlam₁ hlam₂ hw₁ hw₂]

/-- Three-point source nodes $(2 / 3, 3 / 4, 0)$ in $\mathbb{D}$. -/
def example54Lam : Fin 3 → ℂ := ![2 / 3, 3 / 4, 0]
/-- Three-point target values $(1 / 3, 1 / 4, 0)$ in $\mathbb{D}$. -/
def example54W : Fin 3 → ℂ := ![1 / 3, 1 / 4, 0]
/-- The $3 \times 3$ Szegő–Pick matrix associated with `example54Lam` and `example54W`. -/
def example54PickMatrix : Matrix (Fin 3) (Fin 3) ℂ := szegoPickMatrix example54Lam example54W

/-- All three nodes of `example54Lam` and `example54W` lie in $\mathbb{D}$. -/
theorem example54Lam_mem_ball_and_example54W_mem_ball :
    ∀ i : Fin 3, example54Lam i ∈ ball (0 : ℂ) 1 ∧ example54W i ∈ ball (0 : ℂ) 1 := by
  intro i; fin_cases i <;>
    simp only [example54Lam, example54W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    constructor <;> (rw [mem_ball_zero_iff]; norm_num)

/-- Explicit entries of `example54PickMatrix`. -/
theorem example54PickMatrix_eq :
    example54PickMatrix = Matrix.of ![![8 / 5, 11 / 6, 1], ![11 / 6, 15 / 7, 1], ![1, 1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [example54PickMatrix, szegoPickMatrix_apply, example54Lam, example54W,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_div₀, map_one, map_ofNat, map_zero] <;> norm_num

/-- Explicit entries of `example54PickMatrix ⊙ example54PickMatrix`. -/
theorem example54PickMatrix_hadamard_self_eq :
    example54PickMatrix ⊙ example54PickMatrix =
      Matrix.of ![![64 / 25, 121 / 36, 1], ![121 / 36, 225 / 49, 1], ![1, 1, 1]] := by
  rw [example54PickMatrix_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.hadamard_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- Determinant of `example54PickMatrix`: $\det P = -11 / 1260$. -/
theorem det_example54PickMatrix : example54PickMatrix.det = -11 / 1260 := by
  rw [example54PickMatrix_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- `example54PickMatrix` is not positive semidefinite. -/
theorem not_posSemidef_example54PickMatrix : ¬ example54PickMatrix.PosSemidef := by
  intro hpsd; have hdet := hpsd.det_nonneg
  rw [det_example54PickMatrix, Complex.le_def] at hdet; norm_num at hdet

/-- Leading $2 \times 2$ principal minor determinant of
`example54PickMatrix ⊙ example54PickMatrix`: $29087 / 63504$. -/
theorem det_leadingTwo_example54PickMatrix_hadamard_self :
    ((example54PickMatrix ⊙ example54PickMatrix).submatrix Fin.castSucc Fin.castSucc).det =
      29087 / 63504 := by
  rw [example54PickMatrix_hadamard_self_eq, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Full $3 \times 3$ determinant of `example54PickMatrix ⊙ example54PickMatrix`:
$45119 / 1587600$. -/
theorem det_example54PickMatrix_hadamard_self :
    (example54PickMatrix ⊙ example54PickMatrix).det = 45119 / 1587600 := by
  rw [example54PickMatrix_hadamard_self_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- `example54PickMatrix ⊙ example54PickMatrix` is strictly positive definite. -/
theorem posDef_example54PickMatrix_hadamard_self :
    (example54PickMatrix ⊙ example54PickMatrix).PosDef := by
  have hH : (example54PickMatrix ⊙ example54PickMatrix).IsHermitian := by
    have hP := szegoPickMatrix_isHermitian example54Lam example54W; exact hP.hadamard hP
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  let u₀ : ℂ := x 0 + x 1 + x 2
  let u₁ : ℂ := x 0 + (2125 / 1404 : ℂ) * x 1
  let u₂ : ℂ := x 1
  have hsos : star x ⬝ᵥ ((example54PickMatrix ⊙ example54PickMatrix) *ᵥ x) =
      ((‖u₀‖ ^ 2 + (39 / 25 : ℝ) * ‖u₁‖ ^ 2 + (45119 / 2476656 : ℝ) * ‖u₂‖ ^ 2 : ℝ) : ℂ) := by
    have hn2 (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
      rw [Complex.ofReal_pow, mul_comm, ← Complex.mul_conj']
    rw [example54PickMatrix_hadamard_self_eq]; push_cast
    simp only [← Complex.ofReal_pow, hn2, u₀, u₁, u₂, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, map_div₀, map_ofNat]; ring
  rw [hsos, Complex.lt_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, and_true]
  by_contra! hle
  have h0 : 0 ≤ ‖u₀‖ ^ 2 := sq_nonneg _; have h1 : 0 ≤ ‖u₁‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖u₂‖ ^ 2 := sq_nonneg _
  have hu₂ : u₂ = 0 := norm_eq_zero.mp (by nlinarith)
  have hu₁ : u₁ = 0 := norm_eq_zero.mp (by nlinarith)
  have hu₀ : u₀ = 0 := norm_eq_zero.mp (by nlinarith)
  have hx1 : x 1 = 0 := hu₂
  have hx0 : x 0 = 0 := by dsimp [u₁] at hu₁; rw [hx1, mul_zero, add_zero] at hu₁; exact hu₁
  have hx2 : x 2 = 0 := by dsimp [u₀] at hu₀; rw [hx0, hx1, add_zero, zero_add] at hu₀; exact hu₀
  exact hx (by ext i; fin_cases i <;> assumption)

/-- `example54PickMatrix ⊙ example54PickMatrix` is positive semidefinite. -/
theorem posSemidef_example54PickMatrix_hadamard_self :
    (example54PickMatrix ⊙ example54PickMatrix).PosSemidef :=
  posDef_example54PickMatrix_hadamard_self.posSemidef

end Papers.arxiv_2508_17698

end
