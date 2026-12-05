module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.CowenDouglas

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Canonical Matrix Representation for Operators in $B_1^s(\Omega_q)$

This module formalizes Section 5.1 of `arXiv:2510.19523` under standard Lean axioms:

1. **Quaternionic Gram--Schmidt orthogonalization (`quatOrthProj`, `quatGramSchmidtNormed`)**:
   finite-rank right-quaternionic orthogonal projections and Gram--Schmidt orthonormalization,
   establishing orthonormality, prefix span preservation, unitary equivariance, and
   triangular-scale invariance.
2. **Jet orthonormal basis and canonical matrix (`jetOrthonormalBasis`, `canonicalMatrix`)**:
   orthonormal basis $\{e_i(\omega_0)\}_{i \in \mathbb{N}}$ of the derivative jet
   $\{\gamma^{(i)}(\omega_0)\}_{i \in \mathbb{N}}$, density of its span, the action formula
   $T e_{i+1}(\omega_0) = e_{i+1}(\omega_0)\omega_0 + P_i(T e_{i+1}(\omega_0))$, upper
   triangularity, and constant diagonal $\omega_0$.
3. **Rank-$1$ frame scaling (Lemma 5.1)**: any two rank-$1$ right holomorphic frames
   $\gamma_1, \gamma_2$ of `cowenDouglasCurve T` over open $\Delta \subseteq \mathbb{C} \setminus
   \mathbb{R}$ satisfy $\gamma_2(\omega) = \gamma_1(\omega) f(\omega)$ for a nowhere-vanishing
   complex holomorphic function $f$ on $\Delta$.
4. **Canonical matrix uniqueness modulo $\mathrm{ad}_{e^{\mathbf{i}\theta}}$ (Lemma 5.2, &
Remark 5.3)**: defines `adPhase` and shows changing the local frame
   rotates the jet basis by $e^{\mathbf{i}\theta_0}$ ($\theta_0 \in [0, 2\pi)$) and conjugates the
   canonical matrix by `adPhase θ₀`.
5. **Unitary classification via canonical matrices (Theorem 5.4)**: characterizes
   quaternionic unitary equivalence of $T_1, T_2 \in B_1^s(\Omega_q)$ (and
   $B_1^s(\Omega_{\mathrm{red}})$) via canonical matrix equivalence modulo `adPhase θ₀`.

## Main declarations

- `Papers.arxiv_2510_19523.quatOrthProj`,
  `Papers.arxiv_2510_19523.quatGramSchmidtNormed`,
  `Papers.arxiv_2510_19523.quatInner_quatGramSchmidtNormed`,
  `Papers.arxiv_2510_19523.span_quatGramSchmidtNormed_eq`,
  `Papers.arxiv_2510_19523.quatGramSchmidtNormed_comp_unitary`,
  `Papers.arxiv_2510_19523.quatGramSchmidtNormed_eq_smul_coeComplex_of_triangular`.
- `Papers.arxiv_2510_19523.jetOrthonormalBasis`,
  `Papers.arxiv_2510_19523.canonicalMatrix`,
  `Papers.arxiv_2510_19523.quatInner_jetOrthonormalBasis`,
  `Papers.arxiv_2510_19523.quatClosedSpan_jetOrthonormalBasis`,
  `Papers.arxiv_2510_19523.apply_jetOrthonormalBasis_zero`,
  `Papers.arxiv_2510_19523.apply_jetOrthonormalBasis_succ`,
  `Papers.arxiv_2510_19523.canonicalMatrix_eq_zero_of_lt`,
  `Papers.arxiv_2510_19523.canonicalMatrix_diag`.
- `Papers.arxiv_2510_19523.exists_holomorphic_scale_of_rankOne_frames`.
- `Papers.arxiv_2510_19523.adPhase`,
  `Papers.arxiv_2510_19523.exists_phase_jetOrthonormalBasis_and_canonicalMatrix`.
- `Papers.arxiv_2510_19523.isQuatUnitarilyEquiv_iff_canonicalMatrix_phase_red`,
  `Papers.arxiv_2510_19523.isQuatUnitarilyEquiv_iff_canonicalMatrix_phase`.

## Source correspondence

Corresponds to `sn-article.tex` (Section 5.1, lines 1266--1385):
- Gram--Schmidt orthogonalization and canonical matrix (lines 1268--1312): `quatOrthProj`,
  `quatGramSchmidtNormed`, `jetOrthonormalBasis`, `canonicalMatrix`,
  `apply_jetOrthonormalBasis_zero`, `apply_jetOrthonormalBasis_succ`,
  `canonicalMatrix_eq_zero_of_lt`, `canonicalMatrix_diag`
- Lemma 5.1 (`\label{FR}`, lines 1314--1323): `exists_holomorphic_scale_of_rankOne_frames`
- Lemma 5.2 (`\label{Canonical}`, lines 1325--1371) & Remark 5.3 (lines 1372--1374): `adPhase`,
  `adPhase_zero`, `adPhase_add`, `exists_phase_jetOrthonormalBasis_and_canonicalMatrix`
- Theorem 5.4 (`\label{CbyC}`, lines 1376--1385):
  `isQuatUnitarilyEquiv_iff_canonicalMatrix_phase_red`,
  `isQuatUnitarilyEquiv_iff_canonicalMatrix_phase`

## Formalization Notes

- In Eq. (5.1) (line 1272 of `sn-article.tex`), the Gram--Schmidt sum is printed as
  $\sum_{k=1}^{i-1}$ instead of $\sum_{k=0}^{i-1}$ (matching $P_{i-1}$ in line 1282); we formalize
  the exact $0$-indexed sum.
- In lines 1290--1298 of `sn-article.tex`, the derivation of $T e_{i+1}(\omega_0)$ prints
  $T P_i(\gamma^{(i)}(\omega_0))$ for $T P_i(\gamma^{(i+1)}(\omega_0))$ and
  $k\gamma^{(i+1)}(\omega_0)$ / $k\gamma^{(i)}(\omega_0)$ for $(i+1)\gamma^{(i)}(\omega_0)$; in
  lines 1304--1310, the diagonal omits the subscript $\omega_0$ and entry $(1, 3)$ repeats $e_2$
  for $e_3$. All statements here are proved in exact form.
-/

public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal

namespace Papers.arxiv_2510_19523

/-! ### 1. Quaternionic Orthogonal Projection & Gram--Schmidt Orthogonalization -/

section QuatGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem quatInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    quatInner (∑ a ∈ s, f a) y = ∑ a ∈ s, quatInner (f a) y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quatInner_add_left, ih]

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem smul_coe_real_eq {x : E} (r : ℝ) : x <• (r : ℍ) = r • x := by
  rw [show (r : ℍ) = r • (1 : ℍ) from Algebra.algebraMap_eq_smul_one r,
    op_smul, smul_assoc, op_one, one_smul]

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem smul_op_mul_eq (x : E) (p q : ℍ) : (x <• p) <• q = x <• (p * q) := by
  rw [← mul_smul, ← op_mul]

private theorem norm_coeComplex_eq (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  simpa only [Quaternion.sliceEmbed_imI] using
    Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere z

private theorem star_coeComplex_eq (z : ℂ) : star (z : ℍ) = ((star z : ℂ) : ℍ) := by
  ext <;> simp

private theorem coeComplex_smul_real_eq (r : ℝ) (z : ℂ) : ((r • z : ℂ) : ℍ) = r • (z : ℍ) := by
  simpa only [Quaternion.sliceEmbed_imI] using
    Quaternion.sliceEmbed_smul (⟨0, 1, 0, 0⟩ : ℍ) r z

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem clm_map_real_smul (L : E →L[ℍᵐᵒᵖ] E) (r : ℝ) (x : E) :
    L (r • x) = r • L x := by
  rw [← smul_coe_real_eq, L.map_smul, smul_coe_real_eq]

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Finite-rank right-quaternionic orthogonal projection
$P_n(x) = \sum_{k=0}^{n} e_k \langle x, e_k \rangle_{\mathbb{H}}$. -/
noncomputable def quatOrthProj (e : ℕ → E) (n : ℕ) (x : E) : E :=
  ∑ k : Fin (n + 1), e k <• quatInner x (e k)

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `quatOrthProj`. -/
theorem quatOrthProj_def (e : ℕ → E) (n : ℕ) (x : E) :
    quatOrthProj e n x = ∑ k : Fin (n + 1), e k <• quatInner x (e k) := by
  rw [quatOrthProj]

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Evaluating `quatOrthProj` at index `0`. -/
@[simp, grind =]
theorem quatOrthProj_zero (e : ℕ → E) (x : E) :
    quatOrthProj e 0 x = e 0 <• quatInner x (e 0) := by
  simp [quatOrthProj_def]

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- Additivity of `quatOrthProj`. -/
@[simp, grind =]
theorem quatOrthProj_add (e : ℕ → E) (n : ℕ) (x y : E) :
    quatOrthProj e n (x + y) = quatOrthProj e n x + quatOrthProj e n y := by
  simp only [quatOrthProj_def, quatInner_add_left, op_add, add_smul, Finset.sum_add_distrib]

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- Subtraction compatibility of `quatOrthProj`. -/
@[simp, grind =]
theorem quatOrthProj_sub (e : ℕ → E) (n : ℕ) (x y : E) :
    quatOrthProj e n (x - y) = quatOrthProj e n x - quatOrthProj e n y := by
  simp only [quatOrthProj_def, quatInner_sub_left, op_sub, sub_smul, Finset.sum_sub_distrib]

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- Right $\mathbb{H}$-linearity of `quatOrthProj`. -/
@[simp, grind =]
theorem quatOrthProj_op_smul (e : ℕ → E) (n : ℕ) (x : E) (q : ℍ) :
    quatOrthProj e n (x <• q) = quatOrthProj e n x <• q := by
  simp only [quatOrthProj_def, quatInner_op_smul_left, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (smul_op_mul_eq (e k) (quatInner x (e k)) q).symm

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- Real scalar homogeneity of `quatOrthProj`. -/
@[simp, grind =]
theorem quatOrthProj_smul_real (e : ℕ → E) (n : ℕ) (r : ℝ) (x : E) :
    quatOrthProj e n (r • x) = r • quatOrthProj e n x := by
  rw [← smul_coe_real_eq, quatOrthProj_op_smul, smul_coe_real_eq]

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- `quatOrthProj e n x` lies in $\mathrm{span}_{\mathbb{H}^{\mathrm{op}}}\{e_0, \dots, e_n\}$. -/
theorem quatOrthProj_mem_span (e : ℕ → E) (n : ℕ) (x : E) :
    quatOrthProj e n x ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin (n + 1) ↦ e k)) := by
  rw [quatOrthProj_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem sum_quatInner_eq_self_of_mem_span {e : ℕ → E} {m : ℕ}
    (he : ∀ i j : Fin m, quatInner (e i) (e j) = if i = j then 1 else 0)
    {x : E} (hx : x ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin m ↦ e k))) :
    ∑ k : Fin m, e k <• quatInner x (e k) = x := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by
      simp only [quatInner_add_left, op_add, add_smul, Finset.sum_add_distrib, ha, hb])
    (fun q a _ ha ↦ by
      change ∑ k : Fin m, e k <• quatInner (a <• unop q) (e k) = a <• unop q
      simp_rw [quatInner_op_smul_left, ← smul_op_mul_eq]
      rw [← Finset.smul_sum, ha]) hx
  rintro _ ⟨j, rfl⟩
  have hterm : ∀ k : Fin m, e k <• quatInner (e j) (e k) = if k = j then e j else 0 := fun k ↦ by
    rw [he j k]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  simp [hterm]

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- For orthonormal $\{e_0, \dots, e_n\}$, `quatOrthProj e n` fixes every vector in its span. -/
theorem quatOrthProj_eq_self_of_mem_span {e : ℕ → E} {n : ℕ}
    (he : ∀ i j : Fin (n + 1), quatInner (e i) (e j) = if i = j then 1 else 0)
    {x : E} (hx : x ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin (n + 1) ↦ e k))) :
    quatOrthProj e n x = x := by
  rw [quatOrthProj_def]
  exact sum_quatInner_eq_self_of_mem_span he hx

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- For orthonormal $\{e_0, \dots, e_n\}$, $x - P_n(x)$ is orthogonal to every $e_j$. -/
theorem quatInner_sub_quatOrthProj_eq_zero {e : ℕ → E} {n : ℕ}
    (he : ∀ i j : Fin (n + 1), quatInner (e i) (e j) = if i = j then 1 else 0)
    (x : E) (j : Fin (n + 1)) :
    quatInner (x - quatOrthProj e n x) (e j) = 0 := by
  rw [quatInner_sub_left, quatOrthProj_def, quatInner_sum_left]
  have hterm : ∀ k : Fin (n + 1),
      quatInner (e k <• quatInner x (e k)) (e j) =
        if k = j then quatInner x (e j) else 0 := fun k ↦ by
    rw [quatInner_op_smul_left, he k j]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp [hterm]

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Orthonormalized quaternionic Gram--Schmidt sequence of $v : \mathbb{N} \to E$:
$u_n = v_n - \sum_{k=0}^{n-1} e_k \langle v_n, e_k \rangle_{\mathbb{H}}$ and
$e_n = \|u_n\|^{-1} u_n$. -/
noncomputable def quatGramSchmidtNormed (v : ℕ → E) (n : ℕ) : E :=
  let u : E := v n - ∑ k : Fin n,
    quatGramSchmidtNormed v k <• quatInner (v n) (quatGramSchmidtNormed v k)
  (‖u‖⁻¹ : ℝ) • u
termination_by n

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Defining recurrence of `quatGramSchmidtNormed`. -/
theorem quatGramSchmidtNormed_eq (v : ℕ → E) (n : ℕ) :
    quatGramSchmidtNormed v n =
      (‖v n - ∑ k : Fin n,
          quatGramSchmidtNormed v k <• quatInner (v n) (quatGramSchmidtNormed v k)‖⁻¹ : ℝ) •
        (v n - ∑ k : Fin n,
          quatGramSchmidtNormed v k <• quatInner (v n) (quatGramSchmidtNormed v k)) := by
  rw [quatGramSchmidtNormed]

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Base step of `quatGramSchmidtNormed`: $e_0 = \|v_0\|^{-1} v_0$. -/
@[simp, grind =]
theorem quatGramSchmidtNormed_zero (v : ℕ → E) :
    quatGramSchmidtNormed v 0 = (‖v 0‖⁻¹ : ℝ) • v 0 := by
  rw [quatGramSchmidtNormed_eq]
  simp

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Successor step of `quatGramSchmidtNormed` via `quatOrthProj`. -/
theorem quatGramSchmidtNormed_succ (v : ℕ → E) (n : ℕ) :
    quatGramSchmidtNormed v (n + 1) =
      (‖v (n + 1) - quatOrthProj (quatGramSchmidtNormed v) n (v (n + 1))‖⁻¹ : ℝ) •
        (v (n + 1) - quatOrthProj (quatGramSchmidtNormed v) n (v (n + 1))) := by
  rw [quatGramSchmidtNormed_eq, quatOrthProj_def]

private theorem quatGramSchmidtNormed_prefix_props {v : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i)) (m : ℕ) :
    (∀ i j : Fin m,
      quatInner (quatGramSchmidtNormed v i) (quatGramSchmidtNormed v j) =
        if i = j then 1 else 0) ∧
    Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin m ↦ quatGramSchmidtNormed v i)) =
      Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin m ↦ v i)) := by
  induction m with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, by simp [Set.range_eq_empty]⟩
  | succ m ih =>
    obtain ⟨h_orth, h_span⟩ := ih
    let p : E := ∑ k : Fin m,
      quatGramSchmidtNormed v k <• quatInner (v m) (quatGramSchmidtNormed v k)
    let u : E := v m - p
    have hp_mem_v : p ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin m ↦ v k)) :=
      h_span ▸ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hmem : v m ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin m ↦ v k)) :=
        (sub_eq_zero.mp hu0) ▸ hp_mem_v
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
      let d : Fin (m + 1) → ℍᵐᵒᵖ := Fin.lastCases (-1 : ℍᵐᵒᵖ) (fun k : Fin m ↦ c k)
      have hsum0 : ∑ i : Fin (m + 1), d i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.lastCases_castSucc, Fin.lastCases_last, neg_smul, one_smul,
          Fin.val_castSucc, Fin.val_last]
        have hcsum : ∑ k : Fin m, c k • v k = v m := by simpa [Finsupp.sum_fintype] using hc
        rw [hcsum, add_neg_cancel]
      have hlast := Fintype.linearIndependent_iff.mp (hv (m + 1)) d hsum0 (Fin.last m)
      simp only [d, Fin.lastCases_last, neg_eq_zero] at hlast
      exact one_ne_zero hlast
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hem_eq : quatGramSchmidtNormed v m = (‖u‖⁻¹ : ℝ) • u := quatGramSchmidtNormed_eq v m
    have hem_norm : ‖quatGramSchmidtNormed v m‖ = 1 := by
      rw [hem_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    have hem_orth : ∀ k : Fin m,
        quatInner (quatGramSchmidtNormed v m) (quatGramSchmidtNormed v k) = 0 := fun k ↦ by
      rw [hem_eq, quatInner_smul_real_left]
      have hu_orth : quatInner u (quatGramSchmidtNormed v k) = 0 := by
        change quatInner (v m - p) (quatGramSchmidtNormed v k) = 0
        rw [quatInner_sub_left, quatInner_sum_left]
        have hterm : ∀ j : Fin m,
            quatInner (quatGramSchmidtNormed v j <• quatInner (v m) (quatGramSchmidtNormed v j))
              (quatGramSchmidtNormed v k) =
            if j = k then quatInner (v m) (quatGramSchmidtNormed v k) else 0 := fun j ↦ by
          rw [quatInner_op_smul_left, h_orth j k]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        simp [hterm]
      rw [hu_orth, smul_zero]
    constructor
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.val_last, ↓reduceIte, quatInner_self, hem_norm, one_pow,
            Quaternion.coe_one]
        · simp only [(Fin.castSucc_lt_last j').ne', ↓reduceIte, Fin.val_last, Fin.val_castSucc]
          exact hem_orth j'
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [(Fin.castSucc_lt_last i').ne, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
          rw [quatInner_conj_symm, hem_orth i', star_zero]
        · simp only [Fin.val_castSucc, Fin.castSucc_inj]
          exact h_orth i' j'
    · have hrange_eq : ∀ f : ℕ → E,
          Set.range (fun i : Fin (m + 1) ↦ f i) =
            insert (f m) (Set.range (fun i : Fin m ↦ f i)) := fun f ↦ by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩; exact Fin.lastCases (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩) i
        · rintro (rfl | ⟨k, rfl⟩)
          · exact ⟨Fin.last m, rfl⟩
          · exact ⟨k.castSucc, rfl⟩
      rw [hrange_eq (quatGramSchmidtNormed v), hrange_eq v,
        Submodule.span_insert, Submodule.span_insert, h_span]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [Submodule.span_singleton_le_iff_mem, hem_eq, ← smul_coe_real_eq]
        exact Submodule.smul_mem _ _ <|
          Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_right hp_mem_v)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hvm_eq : v m = quatGramSchmidtNormed v m <• (‖u‖ : ℍ) + p := by
          rw [smul_coe_real_eq, hem_eq, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
          exact (sub_add_cancel (v m) p).symm
        rw [hvm_eq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right hp_mem_v)

/-- Orthonormality of `quatGramSchmidtNormed`:
$\langle e_i, e_j \rangle_{\mathbb{H}} = \delta_{ij}$. -/
theorem quatInner_quatGramSchmidtNormed {v : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i)) (i j : ℕ) :
    quatInner (quatGramSchmidtNormed v i) (quatGramSchmidtNormed v j) =
      if i = j then 1 else 0 := by
  have h := (quatGramSchmidtNormed_prefix_props hv (max i j + 1)).1
    ⟨i, by omega⟩ ⟨j, by omega⟩
  simpa [Fin.ext_iff] using h

/-- Unit norm of each Gram--Schmidt vector: $\|e_i\| = 1$. -/
theorem norm_quatGramSchmidtNormed {v : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i)) (i : ℕ) :
    ‖quatGramSchmidtNormed v i‖ = 1 := by
  have h1 := quatInner_quatGramSchmidtNormed hv i i
  simp only [↓reduceIte, quatInner_self] at h1
  have hre : ‖quatGramSchmidtNormed v i‖ ^ 2 = 1 := by
    simpa only [Quaternion.re_coe, Quaternion.re_one] using congrArg QuaternionAlgebra.re h1
  nlinarith [norm_nonneg (quatGramSchmidtNormed v i)]

/-- Finite-prefix span preservation of `quatGramSchmidtNormed`. -/
theorem span_quatGramSchmidtNormed_eq {v : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i)) (k : ℕ) :
    Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin k ↦ quatGramSchmidtNormed v i)) =
      Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin k ↦ v i)) :=
  (quatGramSchmidtNormed_prefix_props hv k).2

/-- Full algebraic span preservation of `quatGramSchmidtNormed`. -/
theorem span_range_quatGramSchmidtNormed_eq {v : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i)) :
    Submodule.span ℍᵐᵒᵖ (Set.range (quatGramSchmidtNormed v)) =
      Submodule.span ℍᵐᵒᵖ (Set.range v) := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨n, rfl⟩
  · have hmem : quatGramSchmidtNormed v n ∈
        Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin (n + 1) ↦ v i)) := by
      rw [← span_quatGramSchmidtNormed_eq hv (n + 1)]
      exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩) hmem
  · have hmem : v n ∈
        Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin (n + 1) ↦ quatGramSchmidtNormed v i)) := by
      rw [span_quatGramSchmidtNormed_eq hv (n + 1)]
      exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩) hmem

private theorem quatGramSchmidtNormed_comp_quatInner_preserving
    {U : E →L[ℍᵐᵒᵖ] E} (hU : ∀ x y : E, quatInner (U x) (U y) = quatInner x y)
    (v : ℕ → E) (n : ℕ) :
    quatGramSchmidtNormed (fun i ↦ U (v i)) n = U (quatGramSchmidtNormed v n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnorm : ∀ x : E, ‖U x‖ = ‖x‖ := fun x ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← re_quatInner_self, ← re_quatInner_self, hU x x]
    rw [quatGramSchmidtNormed_eq, quatGramSchmidtNormed_eq]
    have hsum : ∑ k : Fin n,
          quatGramSchmidtNormed (fun i ↦ U (v i)) k <•
            quatInner (U (v n)) (quatGramSchmidtNormed (fun i ↦ U (v i)) k) =
        U (∑ k : Fin n,
            quatGramSchmidtNormed v k <• quatInner (v n) (quatGramSchmidtNormed v k)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ih k k.isLt, hU, U.map_smul]
    rw [hsum, ← map_sub, hnorm, clm_map_real_smul]

/-- Unitary equivariance of `quatGramSchmidtNormed`. -/
theorem quatGramSchmidtNormed_comp_unitary [CompleteSpace E] {U : E →L[ℍᵐᵒᵖ] E}
    (hU : IsQuatUnitary U) (v : ℕ → E) (n : ℕ) :
    quatGramSchmidtNormed (fun i ↦ U (v i)) n = U (quatGramSchmidtNormed v n) :=
  quatGramSchmidtNormed_comp_quatInner_preserving ((isQuatUnitary_iff U).mp hU).2 v n

/-- Triangular-scale invariance of `quatGramSchmidtNormed` for a nonzero quaternion $q$. -/
theorem quatGramSchmidtNormed_eq_smul_of_triangular {v w : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i))
    {q : ℍ} (hq : q ≠ 0)
    (htri : ∀ n : ℕ, w n - v n <• q ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin n ↦ v k)))
    (n : ℕ) :
    quatGramSchmidtNormed w n = quatGramSchmidtNormed v n <• ((‖q‖⁻¹ : ℝ) • q) := by
  let q₀ : ℍ := (‖q‖⁻¹ : ℝ) • q
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hq₀_mul : q₀ * star q₀ = 1 := by
    have hnorm : ‖q₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one,
      Quaternion.coe_one]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [quatGramSchmidtNormed_eq w n, quatGramSchmidtNormed_eq v n]
    have hsum_w :
        ∑ k : Fin n,
          quatGramSchmidtNormed w k <• quatInner (w n) (quatGramSchmidtNormed w k) =
        ∑ k : Fin n,
          quatGramSchmidtNormed v k <• quatInner (w n) (quatGramSchmidtNormed v k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ih k k.isLt, quatInner_op_smul_right, smul_op_mul_eq, ← mul_assoc, hq₀_mul, one_mul]
    let r : E := w n - v n <• q
    have hr_proj :
        ∑ k : Fin n, quatGramSchmidtNormed v k <• quatInner r (quatGramSchmidtNormed v k) = r :=
      sum_quatInner_eq_self_of_mem_span
        (fun i j ↦ (quatGramSchmidtNormed_prefix_props hv n).1 i j)
        (by rw [span_quatGramSchmidtNormed_eq hv n]; exact htri n)
    have hwn_eq : w n = v n <• q + r := (add_sub_cancel _ _).symm
    have hproj_wn :
        ∑ k : Fin n, quatGramSchmidtNormed v k <• quatInner (w n) (quatGramSchmidtNormed v k) =
          (∑ k : Fin n,
            quatGramSchmidtNormed v k <• quatInner (v n) (quatGramSchmidtNormed v k)) <• q + r := by
      rw [hwn_eq]
      simp_rw [quatInner_add_left, op_add, add_smul, Finset.sum_add_distrib, hr_proj,
        quatInner_op_smul_left, ← smul_op_mul_eq, ← Finset.smul_sum]
    set uv : E := v n -
      ∑ k : Fin n, quatGramSchmidtNormed v k <• quatInner (v n) (quatGramSchmidtNormed v k)
    have huw :
        w n - ∑ k : Fin n,
          quatGramSchmidtNormed w k <• quatInner (w n) (quatGramSchmidtNormed w k) = uv <• q := by
      rw [hsum_w, hproj_wn, hwn_eq]
      simp only [uv, smul_sub]
      abel
    rw [huw, norm_smul, norm_op, mul_inv_rev]
    change (‖uv‖⁻¹ * ‖q‖⁻¹) • (uv <• q) = ((‖uv‖⁻¹ : ℝ) • uv) <• ((‖q‖⁻¹ : ℝ) • q)
    rw [op_smul, smul_assoc, smul_comm (op q) (‖uv‖⁻¹ : ℝ) uv, smul_smul, mul_comm ‖uv‖⁻¹ ‖q‖⁻¹]

/-- Complex-scalar triangular-scale invariance of `quatGramSchmidtNormed`: for nonzero $u \in
\mathbb{C}$ with $w_n - v_n u \in \mathrm{span}_{\mathbb{H}^{\mathrm{op}}}\{v_0, \dots,
v_{n-1}\}$, `quatGramSchmidtNormed w n = quatGramSchmidtNormed v n <• ((u / ‖u‖ : ℂ) : ℍ)`. -/
theorem quatGramSchmidtNormed_eq_smul_coeComplex_of_triangular {v w : ℕ → E}
    (hv : ∀ k : ℕ, LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ v i))
    {u : ℂ} (hu : u ≠ 0)
    (htri : ∀ n : ℕ,
      w n - v n <• (u : ℍ) ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin n ↦ v k)))
    (n : ℕ) :
    quatGramSchmidtNormed w n =
      quatGramSchmidtNormed v n <• ((u / (‖u‖ : ℂ) : ℂ) : ℍ) := by
  have hq : (u : ℍ) ≠ 0 := fun h0 ↦
    hu (norm_eq_zero.mp (by rw [← norm_coeComplex_eq, h0, norm_zero]))
  have hres := quatGramSchmidtNormed_eq_smul_of_triangular hv hq htri n
  have hscale : (‖(u : ℍ)‖⁻¹ : ℝ) • (u : ℍ) = ((u / (‖u‖ : ℂ) : ℂ) : ℍ) := by
    rw [norm_coeComplex_eq, ← coeComplex_smul_real_eq]
    congr 1
    rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rwa [hscale] at hres

end QuatGramSchmidt

/-! ### 2. Jet Orthonormal Basis & Canonical Matrix Representation -/

section JetBasisAndCanonicalMatrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Jet orthonormal basis $\{e_i(\omega_0)\}_{i=0}^\infty$ obtained by Gram--Schmidt
orthogonalization of $\{\gamma^{(i)}(\omega_0)\}_{i=0}^\infty$. -/
noncomputable def jetOrthonormalBasis (γ : ℂ → E) (ω₀ : ℂ) : ℕ → E :=
  quatGramSchmidtNormed (fun i ↦ iteratedRightHolomDeriv i γ ω₀)

/-- Definitional unfolding of `jetOrthonormalBasis`. -/
theorem jetOrthonormalBasis_def (γ : ℂ → E) (ω₀ : ℂ) :
    jetOrthonormalBasis γ ω₀ = quatGramSchmidtNormed (fun i ↦ iteratedRightHolomDeriv i γ ω₀) := by
  rw [jetOrthonormalBasis]

/-- Zeroth jet basis vector: $e_0(\omega_0) = \|\gamma(\omega_0)\|^{-1} \gamma(\omega_0)$. -/
@[simp, grind =]
theorem jetOrthonormalBasis_zero (γ : ℂ → E) (ω₀ : ℂ) :
    jetOrthonormalBasis γ ω₀ 0 = (‖γ ω₀‖⁻¹ : ℝ) • γ ω₀ := by
  rw [jetOrthonormalBasis_def, quatGramSchmidtNormed_zero, iteratedRightHolomDeriv_zero]

/-- Successor recurrence for `jetOrthonormalBasis` in terms of `quatOrthProj`. -/
theorem jetOrthonormalBasis_succ (γ : ℂ → E) (ω₀ : ℂ) (n : ℕ) :
    jetOrthonormalBasis γ ω₀ (n + 1) =
      (‖iteratedRightHolomDeriv (n + 1) γ ω₀ -
          quatOrthProj (jetOrthonormalBasis γ ω₀) n
            (iteratedRightHolomDeriv (n + 1) γ ω₀)‖⁻¹ : ℝ) •
        (iteratedRightHolomDeriv (n + 1) γ ω₀ -
          quatOrthProj (jetOrthonormalBasis γ ω₀) n (iteratedRightHolomDeriv (n + 1) γ ω₀)) := by
  rw [jetOrthonormalBasis_def, quatGramSchmidtNormed_succ]

/-- Canonical matrix representation $N(\omega_0)_{j, i} = \langle T e_i(\omega_0), e_j(\omega_0)
\rangle_{\mathbb{H}}$ of $T$ at $\omega_0$ induced by a local frame $\gamma$. -/
noncomputable def canonicalMatrix (T : E →L[ℍᵐᵒᵖ] E) (γ : ℂ → E) (ω₀ : ℂ) (j i : ℕ) : ℍ :=
  quatInner (T (jetOrthonormalBasis γ ω₀ i)) (jetOrthonormalBasis γ ω₀ j)

/-- Definitional unfolding of `canonicalMatrix`. -/
theorem canonicalMatrix_def (T : E →L[ℍᵐᵒᵖ] E) (γ : ℂ → E) (ω₀ : ℂ) (j i : ℕ) :
    canonicalMatrix T γ ω₀ j i =
      quatInner (T (jetOrthonormalBasis γ ω₀ i)) (jetOrthonormalBasis γ ω₀ j) := by
  rw [canonicalMatrix]

/-- Base-vector action $T e_0(\omega_0) = e_0(\omega_0)\,\omega_0$. -/
theorem apply_jetOrthonormalBasis_zero {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) :
    T (jetOrthonormalBasis γ ω₀ 0) = jetOrthonormalBasis γ ω₀ 0 <• (ω₀ : ℍ) := by
  have heig : T (γ ω₀) = γ ω₀ <• (ω₀ : ℍ) :=
    (hγ.isRightHolomorphicSection 0).mem_rightEigenspace hΔ hω₀
  rw [jetOrthonormalBasis_zero, clm_map_real_smul, heig, smul_comm (op (ω₀ : ℍ)) (‖γ ω₀‖⁻¹ : ℝ)]

section CompleteJet

variable [CompleteSpace E]

/-- Rank-$1$ specialization of Lemma 3.10: finite prefixes $\{\gamma^{(i)}(\omega_0) \mid i < k\}$
are right $\mathbb{H}$-linearly independent. -/
theorem linearIndependent_iteratedRightHolomDeriv_rankOne
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (k : ℕ) :
    LinearIndependent ℍᵐᵒᵖ (fun i : Fin k ↦ iteratedRightHolomDeriv i γ ω₀) :=
  (hγ.linearIndependent_iteratedRightHolomDeriv hΔ hω₀ hω₀_im k).comp
    (fun i : Fin k ↦ (i, (0 : Fin 1))) fun _ _ h ↦ congrArg Prod.fst h

/-- Orthonormality of the jet basis: $\langle e_i(\omega_0), e_j(\omega_0) \rangle_{\mathbb{H}} =
\delta_{ij}$. -/
theorem quatInner_jetOrthonormalBasis
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (i j : ℕ) :
    quatInner (jetOrthonormalBasis γ ω₀ i) (jetOrthonormalBasis γ ω₀ j) =
      if i = j then 1 else 0 :=
  quatInner_quatGramSchmidtNormed
    (linearIndependent_iteratedRightHolomDeriv_rankOne hΔ hγ hω₀ hω₀_im) i j

/-- Unit norm of every jet basis vector: $\|e_i(\omega_0)\| = 1$. -/
theorem norm_jetOrthonormalBasis
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (i : ℕ) :
    ‖jetOrthonormalBasis γ ω₀ i‖ = 1 :=
  norm_quatGramSchmidtNormed
    (linearIndependent_iteratedRightHolomDeriv_rankOne hΔ hγ hω₀ hω₀_im) i

/-- Finite-prefix span equality $\mathrm{span}_{\mathbb{H}^{\mathrm{op}}}\{e_0, \dots, e_{k-1}\} =
\mathrm{span}_{\mathbb{H}^{\mathrm{op}}}\{\gamma^{(0)}(\omega_0), \dots,
\gamma^{(k-1)}(\omega_0)\}$. -/
theorem span_jetOrthonormalBasis_eq
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (k : ℕ) :
    Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin k ↦ jetOrthonormalBasis γ ω₀ i)) =
      Submodule.span ℍᵐᵒᵖ (Set.range (fun i : Fin k ↦ iteratedRightHolomDeriv i γ ω₀)) :=
  span_quatGramSchmidtNormed_eq
    (linearIndependent_iteratedRightHolomDeriv_rankOne hΔ hγ hω₀ hω₀_im) k

/-- Totality of the jet orthonormal basis for $T \in B_1^s(\Omega_{\mathrm{red}})$:
$\bigvee_{\mathbb{H}} \{e_i(\omega_0) \mid i \in \mathbb{N}\} = E$. -/
theorem quatClosedSpan_jetOrthonormalBasis
    {Ω_red Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ : ℂ → E} {ω₀ : ℂ}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red) (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT : IsQuatCowenDouglasRed 1 Ω_red T)
    (hΔ_sub : Δ ⊆ Ω_red) (hΔ_open : IsOpen Δ) (hω₀ : ω₀ ∈ Δ)
    (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ)) :
    quatClosedSpan (Set.range (jetOrthonormalBasis γ ω₀)) = ⊤ := by
  have hderiv := (hT.isRightHolomorphicCurve hΩ_open hIm).quatClosedSpan_iteratedDeriv_eq_top
    hΩ_open hΩ_conn hT.quatClosedSpan_ker_eq_top hΔ_sub hΔ_open hω₀ hγ
  have hrange : Set.range (fun p : ℕ × Fin 1 ↦ iteratedRightHolomDeriv p.1 γ ω₀) =
      Set.range (fun i : ℕ ↦ iteratedRightHolomDeriv i γ ω₀) := by
    ext x; simp only [Set.mem_range, Prod.exists, Fin.exists_fin_one]
  rw [hrange] at hderiv
  rw [quatClosedSpan_def, jetOrthonormalBasis_def,
    span_range_quatGramSchmidtNormed_eq
      (linearIndependent_iteratedRightHolomDeriv_rankOne hΔ_open hγ hω₀ (hIm ω₀ (hΔ_sub hω₀)))]
  exact hderiv

/-- Action formula on higher jet basis vectors (lines 1285--1300):
$T e_{i+1}(\omega_0) = e_{i+1}(\omega_0)\,\omega_0 + P_i(T e_{i+1}(\omega_0))$. -/
theorem apply_jetOrthonormalBasis_succ
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (i : ℕ) :
    T (jetOrthonormalBasis γ ω₀ (i + 1)) =
      jetOrthonormalBasis γ ω₀ (i + 1) <• (ω₀ : ℍ) +
        quatOrthProj (jetOrthonormalBasis γ ω₀) i (T (jetOrthonormalBasis γ ω₀ (i + 1))) := by
  let e := jetOrthonormalBasis γ ω₀
  let d : ℕ → E := fun k ↦ iteratedRightHolomDeriv k γ ω₀
  let H : Submodule ℍᵐᵒᵖ E := Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin (i + 1) ↦ d k))
  have hsec := hγ.isRightHolomorphicSection 0
  have hH_inv : ∀ x ∈ H, T x ∈ H := fun x hx ↦ by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact H.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact H.add_mem ha hb)
      (fun q _ _ ha ↦ by rw [T.map_smul]; exact H.smul_mem q ha) hx
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    cases k with
    | zero =>
      rw [show T (d 0) = d 0 <• (ω₀ : ℍ) by simpa [d] using hsec.mem_rightEigenspace hΔ hω₀]
      exact H.smul_mem _ (Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
    | succ m =>
      have hs : T (d (m + 1)) = d (m + 1) <• (ω₀ : ℍ) + ((m + 1 : ℕ) : ℝ) • d m :=
        hsec.apply_iteratedRightHolomDeriv_succ hΔ m hω₀
      rw [hs, ← smul_coe_real_eq]
      exact H.add_mem (H.smul_mem _ (Submodule.subset_span ⟨⟨m + 1, hk⟩, rfl⟩))
        (H.smul_mem _ (Submodule.subset_span ⟨⟨m, Nat.lt_of_succ_lt hk⟩, rfl⟩))
  have hspan_e : Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin (i + 1) ↦ e k)) = H :=
    span_jetOrthonormalBasis_eq hΔ hγ hω₀ hω₀_im (i + 1)
  let p : E := quatOrthProj e i (d (i + 1))
  let u : E := d (i + 1) - p
  have hp_H : p ∈ H := hspan_e ▸ quatOrthProj_mem_span e i (d (i + 1))
  let w : E := p <• (ω₀ : ℍ) + ((i + 1 : ℕ) : ℝ) • d i - T p
  have hw_H : w ∈ H := by
    refine H.sub_mem (H.add_mem (H.smul_mem _ hp_H) ?_) (hH_inv p hp_H)
    rw [← smul_coe_real_eq]
    exact H.smul_mem _ (Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩)
  have hTu : T u = u <• (ω₀ : ℍ) + w := by
    have hs : T (d (i + 1)) = d (i + 1) <• (ω₀ : ℍ) + ((i + 1 : ℕ) : ℝ) • d i :=
      hsec.apply_iteratedRightHolomDeriv_succ hΔ i hω₀
    simp only [u, w, map_sub, hs, smul_sub]
    abel
  have hTe : T (e (i + 1)) = e (i + 1) <• (ω₀ : ℍ) + (‖u‖⁻¹ : ℝ) • w := by
    have he_succ : e (i + 1) = (‖u‖⁻¹ : ℝ) • u := jetOrthonormalBasis_succ γ ω₀ i
    rw [he_succ, clm_map_real_smul, hTu, smul_add, smul_comm (op (ω₀ : ℍ)) (‖u‖⁻¹ : ℝ) u]
  have hw'_mem : (‖u‖⁻¹ : ℝ) • w ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin (i + 1) ↦ e k)) := by
    rw [hspan_e, ← smul_coe_real_eq]
    exact H.smul_mem _ hw_H
  have horth_i : ∀ a b : Fin (i + 1), quatInner (e a) (e b) = if a = b then 1 else 0 :=
    fun a b ↦ by simpa [Fin.ext_iff] using quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im a b
  have hproj_e : quatOrthProj e i (e (i + 1)) = 0 := by
    rw [quatOrthProj_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i + 1 ≠ (k : ℕ) := by omega
    simp [e, quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im (i + 1) k, hne]
  have hproj_Te : quatOrthProj e i (T (e (i + 1))) = (‖u‖⁻¹ : ℝ) • w := by
    rw [hTe, quatOrthProj_add, quatOrthProj_op_smul, hproj_e, smul_zero, zero_add,
      quatOrthProj_eq_self_of_mem_span horth_i hw'_mem]
  rw [hproj_Te]
  exact hTe

/-- Upper triangularity of the canonical matrix: $N(\omega_0)_{j, i} = 0$ for $i < j$. -/
theorem canonicalMatrix_eq_zero_of_lt
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) {i j : ℕ} (hij : i < j) :
    canonicalMatrix T γ ω₀ j i = 0 := by
  rw [canonicalMatrix_def]
  cases i with
  | zero =>
    have hne : (0 : ℕ) ≠ j := by omega
    rw [apply_jetOrthonormalBasis_zero hΔ hγ hω₀, quatInner_op_smul_left,
      quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im 0 j]
    simp only [hne, ↓reduceIte, zero_mul]
  | succ m =>
    have hne : m + 1 ≠ j := by omega
    rw [apply_jetOrthonormalBasis_succ hΔ hγ hω₀ hω₀_im m, quatInner_add_left,
      quatInner_op_smul_left, quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im (m + 1) j]
    simp only [hne, ↓reduceIte, zero_mul, zero_add, quatOrthProj_def, quatInner_sum_left]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkj : (k : ℕ) ≠ j := by omega
    simp [quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im k j, hkj]

/-- Constant diagonal of the canonical matrix: $N(\omega_0)_{i, i} = \omega_0$. -/
theorem canonicalMatrix_diag
    {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {γ : ℂ → E}
    (hΔ : IsOpen Δ) (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ))
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Δ) (hω₀_im : ω₀.im ≠ 0) (i : ℕ) :
    canonicalMatrix T γ ω₀ i i = (ω₀ : ℍ) := by
  rw [canonicalMatrix_def]
  cases i with
  | zero =>
    rw [apply_jetOrthonormalBasis_zero hΔ hγ hω₀, quatInner_op_smul_left,
      quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im 0 0]
    simp only [↓reduceIte, one_mul]
  | succ m =>
    rw [apply_jetOrthonormalBasis_succ hΔ hγ hω₀ hω₀_im m, quatInner_add_left,
      quatInner_op_smul_left, quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im (m + 1) (m + 1)]
    simp only [↓reduceIte, one_mul, quatOrthProj_def, quatInner_sum_left]
    have hproj0 :
        ∑ k : Fin (m + 1),
          quatInner
            (jetOrthonormalBasis γ ω₀ k <•
              quatInner (T (jetOrthonormalBasis γ ω₀ (m + 1))) (jetOrthonormalBasis γ ω₀ k))
            (jetOrthonormalBasis γ ω₀ (m + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hkm : (k : ℕ) ≠ m + 1 := by omega
        simp [quatInner_jetOrthonormalBasis hΔ hγ hω₀ hω₀_im k (m + 1), hkm]
    rw [hproj0, add_zero]

end CompleteJet

end JetBasisAndCanonicalMatrix

/-! ### 3. Lemma 5.1: Holomorphic Scaling Between Rank-$1$ Frames -/

section Lemma51

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Lemma 5.1: Any two rank-$1$ right holomorphic frames $\gamma_1, \gamma_2$ of
`cowenDouglasCurve T` on an open set $\Delta \subseteq \mathbb{C} \setminus \mathbb{R}$ satisfy
$\gamma_2(\omega) = \gamma_1(\omega)\, f(\omega)$ for a nowhere-vanishing complex holomorphic
function $f$ on $\Delta$. -/
theorem exists_holomorphic_scale_of_rankOne_frames
    {Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ₁ γ₂ : ℂ → E}
    (hΔ_open : IsOpen Δ) (hIm : ∀ ω ∈ Δ, ω.im ≠ 0)
    (hγ₁ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ₁))
    (hγ₂ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ₂)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Δ ∧ (∀ ω ∈ Δ, f ω ≠ 0) ∧
      ∀ ω ∈ Δ, γ₂ ω = γ₁ ω <• (f ω : ℍ) := by
  let f : ℂ → ℂ := fun ω ↦
    ⟪ComplexRep.ofQuat (γ₁ ω), ComplexRep.ofQuat (γ₂ ω)⟫_ℂ /
      ⟪ComplexRep.ofQuat (γ₁ ω), ComplexRep.ofQuat (γ₁ ω)⟫_ℂ
  have hpoint : ∀ ω ∈ Δ, f ω ≠ 0 ∧ γ₂ ω = γ₁ ω <• (f ω : ℍ) := fun ω hω ↦ by
    have hγ₁_eig : γ₁ ω ∈ rightEigenspace T (ω : ℍ) :=
      (hγ₁.isRightHolomorphicSection 0).mem_rightEigenspace hΔ_open hω
    have hγ₂_eig : γ₂ ω ∈ rightEigenspace T (ω : ℍ) :=
      (hγ₂.isRightHolomorphicSection 0).mem_rightEigenspace hΔ_open hω
    have hspanC := (span_quatOp_eq_ker_sQuadraticPencil_iff_complex T (hIm ω hω)
      (v := fun _ : Fin 1 ↦ γ₁ ω) (fun _ ↦ hγ₁_eig)).mp (hγ₁.span_eq hω)
    have hmem : ComplexRep.ofQuat (γ₂ ω) ∈ Submodule.span ℂ {ComplexRep.ofQuat (γ₁ ω)} := by
      have hrange : Set.range (fun _ : Fin 1 ↦ ComplexRep.ofQuat (γ₁ ω)) =
          {ComplexRep.ofQuat (γ₁ ω)} := by ext x; simp
      rw [← hrange, hspanC, mem_ker_toComplexCLM_sub_iff]
      exact hγ₂_eig
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hγ₁_ne : γ₁ ω ≠ 0 := (hγ₁.linearIndependent hω).ne_zero (0 : Fin 1)
    have hγ₂_ne : γ₂ ω ≠ 0 := (hγ₂.linearIndependent hω).ne_zero (0 : Fin 1)
    have hofγ₁_ne : ComplexRep.ofQuat (γ₁ ω) ≠ 0 := fun h ↦ hγ₁_ne (congrArg ComplexRep.toQuat h)
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hc
      exact hγ₂_ne (congrArg ComplexRep.toQuat hc.symm)
    have hinner_ne : ⟪ComplexRep.ofQuat (γ₁ ω), ComplexRep.ofQuat (γ₁ ω)⟫_ℂ ≠ 0 :=
      inner_self_ne_zero.mpr hofγ₁_ne
    have hf_eq : f ω = c := by
      simp only [f, ← hc, inner_smul_right, mul_div_cancel_right₀ c hinner_ne]
    exact ⟨hf_eq ▸ hc_ne, by rw [hf_eq]; exact (congrArg ComplexRep.toQuat hc).symm⟩
  refine ⟨f, fun ω₀ hω₀ ↦ ?_, fun ω hω ↦ (hpoint ω hω).1, fun ω hω ↦ (hpoint ω hω).2⟩
  let v₀ : ComplexRep E := ComplexRep.ofQuat (γ₁ ω₀)
  let num : ℂ → ℂ := fun ω ↦ ⟪v₀, ComplexRep.ofQuat (γ₂ ω)⟫_ℂ
  let den : ℂ → ℂ := fun ω ↦ ⟪v₀, ComplexRep.ofQuat (γ₁ ω)⟫_ℂ
  have hnum_diff : DifferentiableAt ℂ num ω₀ :=
    (innerSL ℂ v₀).differentiableAt.comp ω₀
      (isRightHolomorphicAt_iff_differentiableAt_ofQuat.mp (hγ₂.isRightHolomorphicOn 0 ω₀ hω₀))
  have hden_diff : DifferentiableAt ℂ den ω₀ :=
    (innerSL ℂ v₀).differentiableAt.comp ω₀
      (isRightHolomorphicAt_iff_differentiableAt_ofQuat.mp (hγ₁.isRightHolomorphicOn 0 ω₀ hω₀))
  have hden₀_ne : den ω₀ ≠ 0 := inner_self_ne_zero.mpr fun h ↦
    (hγ₁.linearIndependent hω₀).ne_zero (0 : Fin 1) (congrArg ComplexRep.toQuat h)
  have hev_eq : f =ᶠ[𝓝 ω₀] fun ω ↦ num ω / den ω :=
    (Filter.Eventually.and (hΔ_open.mem_nhds hω₀)
      (hden_diff.continuousAt.eventually_ne hden₀_ne)).mono fun ω ⟨hω, hden_ne⟩ ↦ by
        have hγ₂_eq : ComplexRep.ofQuat (γ₂ ω) = f ω • ComplexRep.ofQuat (γ₁ ω) :=
          congrArg ComplexRep.ofQuat (hpoint ω hω).2
        have hnum_eq : num ω = f ω * den ω := by simp only [num, den, hγ₂_eq, inner_smul_right]
        dsimp only
        rw [hnum_eq, mul_div_cancel_right₀ (f ω) hden_ne]
  exact ((hnum_diff.div hden_diff hden₀_ne).congr_of_eventuallyEq hev_eq).differentiableWithinAt

end Lemma51

/-! ### 4. Adjoint Phase Action, Lemma 5.2 & Remark 5.3 -/

section AdPhaseAndLemma52

/-- Adjoint phase action $\mathrm{ad}_{e^{\mathbf{i}\theta}}(M) = e^{-\mathbf{i}\theta} M
e^{\mathbf{i}\theta}$ on infinite quaternionic matrices. -/
noncomputable def adPhase (θ : ℝ) (M : ℕ → ℕ → ℍ) (j i : ℕ) : ℍ :=
  ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ) * M j i *
    ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ)

/-- Definitional unfolding of `adPhase`. -/
theorem adPhase_def (θ : ℝ) (M : ℕ → ℕ → ℍ) :
    adPhase θ M = fun j i ↦
      ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ) * M j i *
        ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) := by
  funext j i; rw [adPhase]

/-- Entrywise evaluation formula for `adPhase`. -/
@[simp, grind =]
theorem adPhase_apply (θ : ℝ) (M : ℕ → ℕ → ℍ) (j i : ℕ) :
    adPhase θ M j i =
      ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ) * M j i *
        ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) := by
  rw [adPhase]

private theorem norm_coeComplex_exp_I_mul (θ : ℝ) :
    ‖((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ)‖ = 1 := by
  rw [norm_coeComplex_eq, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem star_coeComplex_exp_I_mul (θ : ℝ) :
    star ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) =
      ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ) := by
  rw [star_coeComplex_eq]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem coeComplex_exp_neg_mul_exp (θ : ℝ) :
    ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ) *
      ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) = 1 := by
  rw [← Quaternion.coeComplex_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    Quaternion.coeComplex_one]

private theorem coeComplex_exp_mul_exp_neg (θ : ℝ) :
    ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) *
      ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ) = 1 := by
  rw [← Quaternion.coeComplex_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    Quaternion.coeComplex_one]

/-- Remark 5.3 (identity): `adPhase 0` acts trivially. -/
@[simp, grind =]
theorem adPhase_zero (M : ℕ → ℕ → ℍ) : adPhase 0 M = M := by
  funext j i; simp [adPhase_apply]

/-- Remark 5.3 (group action): `adPhase (θ₁ + θ₂) M = adPhase θ₁ (adPhase θ₂ M)`. -/
theorem adPhase_add (θ₁ θ₂ : ℝ) (M : ℕ → ℕ → ℍ) :
    adPhase (θ₁ + θ₂) M = adPhase θ₁ (adPhase θ₂ M) := by
  funext j i
  simp only [adPhase_apply, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add,
    Quaternion.coeComplex_mul, mul_assoc]
  rw [show ((Complex.exp (Complex.I * (θ₂ : ℂ)) : ℂ) : ℍ) *
        ((Complex.exp (Complex.I * (θ₁ : ℂ)) : ℂ) : ℍ) =
      ((Complex.exp (Complex.I * (θ₁ : ℂ)) : ℂ) : ℍ) *
        ((Complex.exp (Complex.I * (θ₂ : ℂ)) : ℂ) : ℍ) by
    rw [← Quaternion.coeComplex_mul, mul_comm, Quaternion.coeComplex_mul]]

/-- Inverse law for `adPhase`: `adPhase (-θ) (adPhase θ M) = M`. -/
@[simp, grind =]
theorem adPhase_neg_adPhase (θ : ℝ) (M : ℕ → ℕ → ℍ) :
    adPhase (-θ) (adPhase θ M) = M := by
  rw [← adPhase_add, neg_add_cancel, adPhase_zero]

/-- Right-inverse law for `adPhase`: `adPhase θ (adPhase (-θ) M) = M`. -/
@[simp, grind =]
theorem adPhase_adPhase_neg (θ : ℝ) (M : ℕ → ℕ → ℍ) :
    adPhase θ (adPhase (-θ) M) = M := by
  rw [← adPhase_add, add_neg_cancel, adPhase_zero]

/-- Periodicity of `adPhase` modulo $2\pi$. -/
theorem adPhase_two_pi_add (θ : ℝ) (M : ℕ → ℕ → ℍ) :
    adPhase (θ + 2 * Real.pi) M = adPhase θ M := by
  funext j i
  have hpos : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hneg : Complex.exp (-(Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.exp_neg, hpos, ← Complex.exp_neg]
  simp only [adPhase_apply, hpos, hneg]

/-- Every entry of `adPhase θ M` lies on the axial $2$-sphere of the corresponding entry of $M$. -/
theorem adPhase_mem_sAxialSphere (θ : ℝ) (M : ℕ → ℕ → ℍ) (j i : ℕ) :
    adPhase θ M j i ∈ Quaternion.sAxialSphere (M j i) := by
  rw [Quaternion.mem_sAxialSphere_iff_exists_norm_one_conj]
  let u : ℍ := ((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ)
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = star ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) from
      (star_coeComplex_exp_I_mul θ).symm, norm_star, norm_coeComplex_exp_I_mul]
  have hu_inv : u⁻¹ = ((Complex.exp (Complex.I * (θ : ℂ)) : ℂ) : ℍ) :=
    inv_eq_of_mul_eq_one_right (coeComplex_exp_neg_mul_exp θ)
  exact ⟨u, hu_norm, by rw [adPhase_apply, hu_inv]⟩

/-- `adPhase` preserves the real part of every matrix entry. -/
theorem re_adPhase (θ : ℝ) (M : ℕ → ℕ → ℍ) (j i : ℕ) :
    (adPhase θ M j i).re = (M j i).re :=
  (Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq.mp
    (adPhase_mem_sAxialSphere θ M j i)).1

/-- `adPhase` preserves the norm of every matrix entry. -/
theorem norm_adPhase (θ : ℝ) (M : ℕ → ℕ → ℍ) (j i : ℕ) :
    ‖adPhase θ M j i‖ = ‖M j i‖ := by
  have hu_norm : ‖((Complex.exp (-(Complex.I * (θ : ℂ))) : ℂ) : ℍ)‖ = 1 := by
    rw [← star_coeComplex_exp_I_mul, norm_star, norm_coeComplex_exp_I_mul]
  rw [adPhase_apply, norm_mul, norm_mul, hu_norm, one_mul, norm_coeComplex_exp_I_mul, mul_one]

private theorem exists_phase_of_ne_zero {u : ℂ} (hu : u ≠ 0) :
    ∃ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      u / (‖u‖ : ℂ) = Complex.exp (Complex.I * (θ₀ : ℂ)) := by
  have hnorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have harg_eq : u / (‖u‖ : ℂ) = Complex.exp (Complex.I * (u.arg : ℂ)) := by
    rw [div_eq_iff hnorm_ne, mul_comm _ (‖u‖ : ℂ), mul_comm Complex.I (u.arg : ℂ)]
    exact (Complex.norm_mul_exp_arg_mul_I u).symm
  by_cases hnonneg : 0 ≤ u.arg
  · exact ⟨u.arg, ⟨hnonneg, lt_of_le_of_lt (Complex.arg_le_pi u) (by linarith [Real.pi_pos])⟩,
      harg_eq⟩
  · push Not at hnonneg
    refine ⟨u.arg + 2 * Real.pi,
      ⟨by linarith [Complex.neg_pi_lt_arg u, Real.pi_pos], by linarith⟩, ?_⟩
    rw [harg_eq]
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Lemma 5.2: Changing the local rank-$1$ right holomorphic frame on open
$\Delta \subseteq \mathbb{C} \setminus \mathbb{R}$ rotates every jet basis vector by a single
phase $e^{\mathbf{i}\theta_0}$ ($\theta_0 \in [0, 2\pi)$) and conjugates the canonical matrix by
`adPhase θ₀`. -/
theorem exists_phase_jetOrthonormalBasis_and_canonicalMatrix
    {Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} {γ₁ γ₂ : ℂ → E} {ω₀ : ℂ}
    (hΔ_open : IsOpen Δ) (hIm : ∀ ω ∈ Δ, ω.im ≠ 0) (hω₀ : ω₀ ∈ Δ)
    (hγ₁ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ₁))
    (hγ₂ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ₂)) :
    ∃ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (∀ i : ℕ, jetOrthonormalBasis γ₂ ω₀ i =
        jetOrthonormalBasis γ₁ ω₀ i <• ((Complex.exp (Complex.I * (θ₀ : ℂ)) : ℂ) : ℍ)) ∧
      canonicalMatrix T γ₂ ω₀ = adPhase θ₀ (canonicalMatrix T γ₁ ω₀) := by
  obtain ⟨f, hf_diff, hf_ne, hf_eq⟩ :=
    exists_holomorphic_scale_of_rankOne_frames hΔ_open hIm hγ₁ hγ₂
  have htri : ∀ n : ℕ,
      iteratedRightHolomDeriv n γ₂ ω₀ - iteratedRightHolomDeriv n γ₁ ω₀ <• (f ω₀ : ℍ) ∈
        Submodule.span ℍᵐᵒᵖ (Set.range (fun k : Fin n ↦ iteratedRightHolomDeriv k γ₁ ω₀)) := by
    intro n
    have hev : (fun w ↦ ComplexRep.ofQuat (γ₂ w)) =ᶠ[𝓝 ω₀]
        (fun w ↦ ComplexRep.ofQuat (γ₁ w <• (f w : ℍ))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Δ, hΔ_open.mem_nhds hω₀, fun w hw ↦ congrArg ComplexRep.ofQuat (hf_eq w hw)⟩
    have hderiv_eq : iteratedRightHolomDeriv n γ₂ ω₀ =
        iteratedRightHolomDeriv n (fun w ↦ γ₁ w <• (f w : ℍ)) ω₀ :=
      congrArg ComplexRep.toQuat (hev.iteratedDeriv_eq n)
    rw [hderiv_eq,
      iteratedRightHolomDeriv_op_smul_holom hΔ_open (hγ₁.isRightHolomorphicOn 0) hf_diff n hω₀,
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self,
      iteratedDeriv_zero, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [← smul_coe_real_eq]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩))
  have hli := linearIndependent_iteratedRightHolomDeriv_rankOne hΔ_open hγ₁ hω₀ (hIm ω₀ hω₀)
  obtain ⟨θ₀, hθ₀, hphase⟩ := exists_phase_of_ne_zero (hf_ne ω₀ hω₀)
  have hbasis : ∀ i : ℕ, jetOrthonormalBasis γ₂ ω₀ i =
      jetOrthonormalBasis γ₁ ω₀ i <• ((Complex.exp (Complex.I * (θ₀ : ℂ)) : ℂ) : ℍ) := fun i ↦ by
    rw [jetOrthonormalBasis_def, jetOrthonormalBasis_def, ← hphase]
    exact quatGramSchmidtNormed_eq_smul_coeComplex_of_triangular
      (v := fun k ↦ iteratedRightHolomDeriv k γ₁ ω₀)
      (w := fun k ↦ iteratedRightHolomDeriv k γ₂ ω₀) hli (hf_ne ω₀ hω₀) htri i
  refine ⟨θ₀, hθ₀, hbasis, ?_⟩
  funext j i
  rw [canonicalMatrix_def, hbasis i, hbasis j, T.map_smul, quatInner_op_smul_left,
    quatInner_op_smul_right, star_coeComplex_exp_I_mul, adPhase_apply, canonicalMatrix_def]

end AdPhaseAndLemma52

/-! ### 5. Theorem 5.4: Unitary Classification via Canonical Matrix Representations -/

section Theorem54

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

omit [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E] in
private theorem mul_sQuadraticPencil_of_intertwine {U T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (hUT : U * T₁ = T₂ * U) (s : ℍ) :
    U * Quaternion.sQuadraticPencil s T₁ = Quaternion.sQuadraticPencil s T₂ * U := by
  have hU2 : U * T₁ ^ 2 = T₂ ^ 2 * U := by
    calc U * T₁ ^ 2 = (U * T₁) * T₁ := by rw [pow_two, mul_assoc]
      _ = (T₂ * U) * T₁ := by rw [hUT]
      _ = T₂ * (U * T₁) := by rw [mul_assoc]
      _ = T₂ * (T₂ * U) := by rw [hUT]
      _ = T₂ ^ 2 * U := by rw [pow_two, mul_assoc]
  rw [Quaternion.sQuadraticPencil_def, Quaternion.sQuadraticPencil_def]
  simp only [mul_add, mul_sub, add_mul, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, one_mul, hUT, hU2]

/-- A quaternionic unitary operator intertwining $T_1$ and $T_2$ pushes forward any right
holomorphic frame of `cowenDouglasCurve T₁` to one of `cowenDouglasCurve T₂`. -/
theorem RightHolomorphicFrame.comp_unitary {n : ℕ} {Δ : Set ℂ} {U T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    {γ : Fin n → ℂ → E} (hU : IsQuatUnitary U) (hUT : U * T₁ = T₂ * U)
    (hγ : RightHolomorphicFrame (cowenDouglasCurve T₁) Δ n γ) :
    RightHolomorphicFrame (cowenDouglasCurve T₂) Δ n (fun i ω ↦ U (γ i ω)) := by
  obtain ⟨hL, hR⟩ := hU
  have hU_inj : Function.Injective U := fun x y hxy ↦
    (DFunLike.congr_fun hL x).symm.trans ((congrArg (quatAdjoint U) hxy).trans
      (DFunLike.congr_fun hL y))
  refine ⟨fun i ↦ (hγ.isRightHolomorphicOn i).comp_clm U, fun ω hω ↦ ?_⟩
  refine ⟨(hγ.linearIndependent hω).map' (U : E →ₗ[ℍᵐᵒᵖ] E) (LinearMap.ker_eq_bot.mpr hU_inj), ?_⟩
  have hrange : Set.range (fun i : Fin n ↦ U (γ i ω)) =
      (U : E →ₗ[ℍᵐᵒᵖ] E) '' Set.range (fun i : Fin n ↦ γ i ω) := by ext y; simp
  rw [hrange, ← Submodule.map_span, hγ.span_eq hω]
  ext y
  rw [Submodule.mem_map, mem_cowenDouglasCurve_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_cowenDouglasCurve_iff] at hx
    have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_intertwine hUT (ω : ℍ)) x
    change Quaternion.sQuadraticPencil (ω : ℍ) T₂ (U x) = 0
    change U (Quaternion.sQuadraticPencil (ω : ℍ) T₁ x) =
      Quaternion.sQuadraticPencil (ω : ℍ) T₂ (U x) at hcomm
    rw [← hcomm, hx, map_zero]
  · intro hy
    have hRy : U (quatAdjoint U y) = y := DFunLike.congr_fun hR y
    refine ⟨quatAdjoint U y, ?_, hRy⟩
    rw [mem_cowenDouglasCurve_iff]
    have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_intertwine hUT (ω : ℍ))
      (quatAdjoint U y)
    change U (Quaternion.sQuadraticPencil (ω : ℍ) T₁ (quatAdjoint U y)) =
      Quaternion.sQuadraticPencil (ω : ℍ) T₂ (U (quatAdjoint U y)) at hcomm
    rw [hRy, hy] at hcomm
    exact hU_inj (hcomm.trans (map_zero U).symm)

/-- Unitary equivariance of `jetOrthonormalBasis`. -/
theorem jetOrthonormalBasis_comp_unitary {Δ : Set ℂ} {U : E →L[ℍᵐᵒᵖ] E} {γ : ℂ → E} {ω₀ : ℂ}
    (hU : IsQuatUnitary U) (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicOn γ Δ) (hω₀ : ω₀ ∈ Δ)
    (i : ℕ) :
    jetOrthonormalBasis (fun ω ↦ U (γ ω)) ω₀ i = U (jetOrthonormalBasis γ ω₀ i) := by
  have hfun : (fun k ↦ iteratedRightHolomDeriv k (fun ω ↦ U (γ ω)) ω₀) =
      fun k ↦ U (iteratedRightHolomDeriv k γ ω₀) :=
    funext fun k ↦ iteratedRightHolomDeriv_comp_clm hΔ hγ U k hω₀
  rw [jetOrthonormalBasis_def, hfun, quatGramSchmidtNormed_comp_unitary hU,
    ← jetOrthonormalBasis_def]

/-- Unitary invariance of `canonicalMatrix` under intertwining $U T_1 = T_2 U$. -/
theorem canonicalMatrix_comp_unitary {Δ : Set ℂ} {U T₁ T₂ : E →L[ℍᵐᵒᵖ] E} {γ : ℂ → E} {ω₀ : ℂ}
    (hU : IsQuatUnitary U) (hUT : U * T₁ = T₂ * U)
    (hΔ : IsOpen Δ) (hγ : IsRightHolomorphicOn γ Δ) (hω₀ : ω₀ ∈ Δ) :
    canonicalMatrix T₂ (fun ω ↦ U (γ ω)) ω₀ = canonicalMatrix T₁ γ ω₀ := by
  funext j i
  rw [canonicalMatrix_def, canonicalMatrix_def,
    jetOrthonormalBasis_comp_unitary hU hΔ hγ hω₀ i,
    jetOrthonormalBasis_comp_unitary hU hΔ hγ hω₀ j]
  have hT2U : T₂ (U (jetOrthonormalBasis γ ω₀ i)) = U (T₁ (jetOrthonormalBasis γ ω₀ i)) :=
    (DFunLike.congr_fun hUT (jetOrthonormalBasis γ ω₀ i)).symm
  rw [hT2U, ((isQuatUnitary_iff U).mp hU).2]

/-- Theorem 5.4 (reduced-domain version): $T_1, T_2 \in B_1^s(\Omega_{\mathrm{red}})$ on connected
open $\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$ are quaternionic unitarily
equivalent if and only if their canonical matrices at $\omega_0 \in \Delta_1 \cap \Delta_2$ differ
by `adPhase θ₀` for some $\theta_0 \in [0, 2\pi)$. -/
theorem isQuatUnitarilyEquiv_iff_canonicalMatrix_phase_red
    {Ω_red Δ₁ Δ₂ : Set ℂ} {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} {γ₁ γ₂ : ℂ → E} {ω₀ : ℂ}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red) (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT₁ : IsQuatCowenDouglasRed 1 Ω_red T₁) (hT₂ : IsQuatCowenDouglasRed 1 Ω_red T₂)
    (hΔ₁_sub : Δ₁ ⊆ Ω_red) (hΔ₁_open : IsOpen Δ₁) (hω₀₁ : ω₀ ∈ Δ₁)
    (hγ₁ : RightHolomorphicFrame (cowenDouglasCurve T₁) Δ₁ 1 (fun _ ↦ γ₁))
    (hΔ₂_sub : Δ₂ ⊆ Ω_red) (hΔ₂_open : IsOpen Δ₂) (hω₀₂ : ω₀ ∈ Δ₂)
    (hγ₂ : RightHolomorphicFrame (cowenDouglasCurve T₂) Δ₂ 1 (fun _ ↦ γ₂)) :
    IsQuatUnitarilyEquiv T₁ T₂ ↔
      ∃ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        canonicalMatrix T₂ γ₂ ω₀ = adPhase θ₀ (canonicalMatrix T₁ γ₁ ω₀) := by
  constructor
  · rintro ⟨U, hU, hUT⟩
    have hγ₁' := hγ₁.comp_unitary hU hUT
    obtain ⟨θ₀, hθ₀, _, hmat⟩ :=
      exists_phase_jetOrthonormalBasis_and_canonicalMatrix
        (hΔ₁_open.inter hΔ₂_open) (fun ω hω ↦ hIm ω (hΔ₁_sub hω.1)) ⟨hω₀₁, hω₀₂⟩
        (hγ₁'.mono Set.inter_subset_left) (hγ₂.mono Set.inter_subset_right)
    rw [canonicalMatrix_comp_unitary hU hUT hΔ₁_open (hγ₁.isRightHolomorphicOn 0) hω₀₁] at hmat
    exact ⟨θ₀, hθ₀, hmat⟩
  · rintro ⟨θ₀, _, hmat⟩
    let e₁ : ℕ → E := jetOrthonormalBasis γ₁ ω₀
    let e₂ : ℕ → E := jetOrthonormalBasis γ₂ ω₀
    let u : ℍ := ((Complex.exp (-(Complex.I * (θ₀ : ℂ))) : ℂ) : ℍ)
    have hstar_u : star u = ((Complex.exp (Complex.I * (θ₀ : ℂ)) : ℂ) : ℍ) := by
      dsimp only [u]; rw [← star_coeComplex_exp_I_mul, star_star]
    have hstar_mul : star u * u = 1 := by rw [hstar_u]; exact coeComplex_exp_mul_exp_neg θ₀
    have hmul_star : u * star u = 1 := by rw [hstar_u]; exact coeComplex_exp_neg_mul_exp θ₀
    let w : ℕ → E := fun i ↦ e₂ i <• u
    have hspan_e₁ : quatClosedSpan (Set.range e₁) = ⊤ :=
      quatClosedSpan_jetOrthonormalBasis hΩ_open hΩ_conn hIm hT₁ hΔ₁_sub hΔ₁_open hω₀₁ hγ₁
    have hspan_e₂ : quatClosedSpan (Set.range e₂) = ⊤ :=
      quatClosedSpan_jetOrthonormalBasis hΩ_open hΩ_conn hIm hT₂ hΔ₂_sub hΔ₂_open hω₀₂ hγ₂
    have hspan_w_eq : Submodule.span ℍᵐᵒᵖ (Set.range w) = Submodule.span ℍᵐᵒᵖ (Set.range e₂) := by
      refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · have hrec : e₂ i = w i <• star u := by
          change e₂ i = (e₂ i <• u) <• star u
          rw [smul_op_mul_eq, hmul_star, op_one, one_smul]
        rw [hrec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hspan_w : quatClosedSpan (Set.range w) = ⊤ := by
      rw [quatClosedSpan_def, hspan_w_eq, ← quatClosedSpan_def]; exact hspan_e₂
    have hω₀_im : ω₀.im ≠ 0 := hIm ω₀ (hΔ₁_sub hω₀₁)
    have hinner : ∀ a b : ℕ, quatInner (w a) (w b) = quatInner (e₁ a) (e₁ b) := fun a b ↦ by
      simp only [w, e₁, e₂, quatInner_op_smul_left, quatInner_op_smul_right,
        quatInner_jetOrthonormalBasis hΔ₂_open hγ₂ hω₀₂ hω₀_im a b,
        quatInner_jetOrthonormalBasis hΔ₁_open hγ₁ hω₀₁ hω₀_im a b]
      split_ifs <;> simp [hstar_mul]
    obtain ⟨U, ⟨hU, hUe⟩, _⟩ := existsUnique_quatUnitary_of_quatInner_eq hspan_e₁ hspan_w hinner
    have hUT_e₁ : ∀ i : ℕ, U (T₁ (e₁ i)) = T₂ (U (e₁ i)) := fun i ↦ by
      refine sub_eq_zero.mp <|
        (quatClosedSpan_eq_top_iff _).mp hspan_w (U (T₁ (e₁ i)) - T₂ (U (e₁ i))) ?_
      rintro _ ⟨j, rfl⟩
      rw [quatInner_conj_symm, quatInner_sub_left, ← hUe j]
      have hLHS : quatInner (U (T₁ (e₁ i))) (U (e₁ j)) = canonicalMatrix T₁ γ₁ ω₀ j i := by
        rw [((isQuatUnitary_iff U).mp hU).2, canonicalMatrix_def]
      have hRHS : quatInner (T₂ (U (e₁ i))) (U (e₁ j)) = canonicalMatrix T₁ γ₁ ω₀ j i := by
        rw [hUe i, hUe j, T₂.map_smul, quatInner_op_smul_left, quatInner_op_smul_right]
        change star u * canonicalMatrix T₂ γ₂ ω₀ j i * u = canonicalMatrix T₁ γ₁ ω₀ j i
        rw [congrFun (congrFun hmat j) i, adPhase_apply, ← hstar_u]
        change star u * (u * canonicalMatrix T₁ γ₁ ω₀ j i * star u) * u =
          canonicalMatrix T₁ γ₁ ω₀ j i
        calc star u * (u * canonicalMatrix T₁ γ₁ ω₀ j i * star u) * u
            = (star u * u) * canonicalMatrix T₁ γ₁ ω₀ j i * (star u * u) := by
                simp only [mul_assoc]
          _ = canonicalMatrix T₁ γ₁ ω₀ j i := by rw [hstar_mul, one_mul, mul_one]
      rw [hLHS, hRHS, sub_self, star_zero]
    have hUT : U * T₁ = T₂ * U := by
      have : IsBoundedSMul ℍᵐᵒᵖ E := IsBoundedSMul.of_norm_smul_le fun q x ↦ (norm_smul q x).le
      let D : E →L[ℍᵐᵒᵖ] E := U * T₁ - T₂ * U
      have hker_sub : (quatClosedSpan (Set.range e₁) : Set E) ⊆ {x : E | D x = 0} := by
        rw [quatClosedSpan_def, Submodule.topologicalClosure_coe]
        refine closure_minimal ?_ (isClosed_eq D.continuous continuous_const)
        intro x hx
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, add_zero])
          (fun q a _ ha ↦ by
            rw [Set.mem_ofPred_eq] at ha ⊢; rw [D.map_smul, ha, smul_zero]) hx
        rintro _ ⟨i, rfl⟩
        exact sub_eq_zero.mpr (hUT_e₁ i)
      ext x
      exact sub_eq_zero.mp (hker_sub (by simp [hspan_e₁]) : D x = 0)
    exact ⟨U, hU, hUT⟩

/-- Theorem 5.4: Two operators $T_1, T_2 \in B_1^s(\Omega_q)$ on an axially
symmetric connected open domain $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$ are
quaternionic unitarily equivalent if and only if their canonical matrix representations at
$\omega_0 \in \Delta_1 \cap \Delta_2 \subseteq \Omega_{\mathrm{red}}$ satisfy
$N_2(\omega_0) = e^{-\mathbf{i}\theta_0} N_1(\omega_0) e^{\mathbf{i}\theta_0}$ for some
$\theta_0 \in [0, 2\pi)$. -/
theorem isQuatUnitarilyEquiv_iff_canonicalMatrix_phase
    {Ω_q : Set ℍ} {Δ₁ Δ₂ : Set ℂ} {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} {γ₁ γ₂ : ℂ → E} {ω₀ : ℂ}
    (hΩ_sym : Quaternion.IsAxiallySymmetric Ω_q) (hΩ_open : IsOpen Ω_q)
    (hΩ_conn : IsConnected Ω_q) (hΩ_im : ∀ ω ∈ Ω_q, ω.im ≠ 0)
    (hT₁ : IsQuatCowenDouglas 1 Ω_q T₁) (hT₂ : IsQuatCowenDouglas 1 Ω_q T₂)
    (hΔ₁_sub : Δ₁ ⊆ axiallyReducedSet Ω_q) (hΔ₁_open : IsOpen Δ₁) (hω₀₁ : ω₀ ∈ Δ₁)
    (hγ₁ : RightHolomorphicFrame (cowenDouglasCurve T₁) Δ₁ 1 (fun _ ↦ γ₁))
    (hΔ₂_sub : Δ₂ ⊆ axiallyReducedSet Ω_q) (hΔ₂_open : IsOpen Δ₂) (hω₀₂ : ω₀ ∈ Δ₂)
    (hγ₂ : RightHolomorphicFrame (cowenDouglasCurve T₂) Δ₂ 1 (fun _ ↦ γ₂)) :
    IsQuatUnitarilyEquiv T₁ T₂ ↔
      ∃ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        canonicalMatrix T₂ γ₂ ω₀ = adPhase θ₀ (canonicalMatrix T₁ γ₁ ω₀) := by
  have hdisj : Disjoint Ω_q (Set.range ((↑) : ℝ → ℍ)) :=
    Set.disjoint_left.mpr fun q hq ⟨r, hr⟩ ↦ hΩ_im q hq (hr ▸ Quaternion.im_coe r)
  exact isQuatUnitarilyEquiv_iff_canonicalMatrix_phase_red
    (isOpen_axiallyReducedSet hΩ_open hdisj) (isConnected_axiallyReducedSet hΩ_conn)
    (fun ω hω ↦ (axiallyReducedSet_subset_upperHalfPlane hdisj hω).ne')
    ((isQuatCowenDouglas_iff_red hΩ_sym T₁).mp hT₁)
    ((isQuatCowenDouglas_iff_red hΩ_sym T₂).mp hT₂)
    hΔ₁_sub hΔ₁_open hω₀₁ hγ₁ hΔ₂_sub hΔ₂_open hω₀₂ hγ₂

end Theorem54

end Papers.arxiv_2510_19523
