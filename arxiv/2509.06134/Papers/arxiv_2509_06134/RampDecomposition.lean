module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Cabaña, E. M. Cabaña, "Brownian sheet
   and uniformity tests on the hypercube", arXiv:2509.06134, https://arxiv.org/abs/2509.06134v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.PinnedBridge
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ramp and Tent Decomposition on the Unit Hypercube

This module formalizes Section 2.1, the $L^2$ ramp-tent
norm identity of Section 3.1, and the constructive proof in the Appendix of A. Cabaña and E. M.
Cabaña, *"Brownian sheet and uniformity tests on the
hypercube"* (`arXiv:2509.06134v1`).

## Main definitions and results

- **Lower boundary, faces, tents, and ramps**: `lowerBoundary` ($\partial^- C$),
  `vanishesOnLowerBoundary`, `faceProj` ($\mathbf{t}_H$), `face` ($C_H$), `faceBoundary`
  ($\partial_H C_H$), `IsTent`, `coordProd` ($|\mathbf{t}|$), `offFaceProd`
  ($|\mathbf{t}_{J \setminus H}|$), and `rampOfTent` ($R_{g_H}$).
- **Orthogonality across faces (Lemma 1)**:
  `rampOfTent_eq_zero_of_not_subset` and `rampOfTent_eq_zero_of_card_eq_ne`.
- **Constructive ramp-tent decomposition (Theorem 1(i))**:
  `inductiveRemainder`, `tentOp` ($\mathcal{T}_H$), `rampOp` ($\mathcal{R}_H$),
  `tentOp_eq_altTent`, `isTent_tentOp`, `sum_rampOp_eq`, and
  `existsUnique_ramp_decomposition`.
- **Linearity, continuity, and supremum bounds (Theorem 1(ii))**:
  `tentOp_add`, `tentOp_smul`, `rampOp_add`, `rampOp_smul`, `continuous_tentOp`,
  `continuous_rampOp`, `kpBound`, `abs_tentOp_le_kpBound_mul`, `abs_rampOp_le_kpBound_mul`,
  `abs_tentOp_le_two_pow_card_mul`, and the counterexample `not_sup_tentOp_le_without_abs`
  showing that the supremum bound in Theorem 1(ii) requires absolute values.
- **$L^2$ ramp-tent norm identity**: `integral_sq_rampOfTent` and
  `three_pow_mul_integral_sq_rampOfTent`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped unitInterval

namespace Papers.arxiv_2509_06134

open ProbabilityTheory

/-! ### 1. Lower Boundary, Faces, Tents, and Ramps -/

/-- The lower boundary $\partial^- C = \{\mathbf{t} \in [0, 1]^p \mid \exists j, t_j = 0\}$
of the unit hypercube `Cube01 p`. -/
def lowerBoundary (p : ℕ) : Set (Cube01 p) :=
  {t | ∃ j : Fin p, t j = 0}

theorem lowerBoundary_def (p : ℕ) :
    lowerBoundary p = {t | ∃ j : Fin p, t j = 0} := by
  rw [lowerBoundary]

@[simp]
theorem mem_lowerBoundary_iff {p : ℕ} {t : Cube01 p} :
    t ∈ lowerBoundary p ↔ ∃ j : Fin p, t j = 0 := by
  rw [lowerBoundary_def]; rfl

/-- Predicate asserting that `g : Cube01 p → ℝ` vanishes on `lowerBoundary p`. -/
def vanishesOnLowerBoundary {p : ℕ} (g : Cube01 p → ℝ) : Prop :=
  ∀ t ∈ lowerBoundary p, g t = 0

theorem vanishesOnLowerBoundary_def {p : ℕ} (g : Cube01 p → ℝ) :
    vanishesOnLowerBoundary g ↔ ∀ t ∈ lowerBoundary p, g t = 0 := by
  rw [vanishesOnLowerBoundary]

theorem vanishesOnLowerBoundary_zero (p : ℕ) :
    vanishesOnLowerBoundary (0 : Cube01 p → ℝ) :=
  fun _ _ ↦ rfl

theorem vanishesOnLowerBoundary.add {p : ℕ} {f g : Cube01 p → ℝ}
    (hf : vanishesOnLowerBoundary f) (hg : vanishesOnLowerBoundary g) :
    vanishesOnLowerBoundary (f + g) :=
  fun t ht ↦ by simp [hf t ht, hg t ht]

theorem vanishesOnLowerBoundary.sub {p : ℕ} {f g : Cube01 p → ℝ}
    (hf : vanishesOnLowerBoundary f) (hg : vanishesOnLowerBoundary g) :
    vanishesOnLowerBoundary (f - g) :=
  fun t ht ↦ by simp [hf t ht, hg t ht]

theorem vanishesOnLowerBoundary.smul {p : ℕ} (c : ℝ) {g : Cube01 p → ℝ}
    (hg : vanishesOnLowerBoundary g) :
    vanishesOnLowerBoundary (c • g) :=
  fun t ht ↦ by simp [hg t ht]

/-- Projection $\mathbf{t}_H$ onto the $H$-face of `Cube01 p`, keeping coordinates in `H`
and setting coordinates outside `H` to `1`. -/
def faceProj {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) : Cube01 p :=
  fun j ↦ if j ∈ H then t j else 1

theorem faceProj_def {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    faceProj H t = fun j ↦ if j ∈ H then t j else 1 := by
  ext1 j; simp [faceProj]

@[simp]
theorem faceProj_apply_of_mem {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p} {j : Fin p}
    (hj : j ∈ H) : faceProj H t j = t j := by
  simp [faceProj, hj]

@[simp]
theorem faceProj_apply_of_notMem {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p} {j : Fin p}
    (hj : j ∉ H) : faceProj H t j = 1 := by
  simp [faceProj, hj]

@[simp]
theorem faceProj_idem {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    faceProj H (faceProj H t) = faceProj H t := by
  ext1 j
  by_cases hj : j ∈ H <;> simp [hj]

theorem faceProj_faceProj_of_subset {p : ℕ} {S H : Finset (Fin p)} (hSH : S ⊆ H)
    (t : Cube01 p) : faceProj S (faceProj H t) = faceProj S t := by
  ext1 j
  by_cases hjS : j ∈ S
  · simp [hjS, hSH hjS]
  · simp [hjS]

@[simp]
theorem faceProj_empty {p : ℕ} (t : Cube01 p) :
    faceProj (∅ : Finset (Fin p)) t = 1 := by
  ext1 j; simp

@[simp]
theorem faceProj_univ {p : ℕ} (t : Cube01 p) :
    faceProj (Finset.univ : Finset (Fin p)) t = t := by
  ext1 j; simp

@[fun_prop]
theorem continuous_faceProj {p : ℕ} (H : Finset (Fin p)) :
    Continuous (faceProj H) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j ∈ H
  · simpa [faceProj, hj] using continuous_apply j
  · simpa [faceProj, hj] using continuous_const

/-- The $H$-face $C_H = \{\mathbf{t}_H \mid \mathbf{t} \in [0, 1]^p\}$ of dimension `#H`. -/
def face {p : ℕ} (H : Finset (Fin p)) : Set (Cube01 p) :=
  Set.range (faceProj H)

theorem face_def {p : ℕ} (H : Finset (Fin p)) :
    face H = Set.range (faceProj H) := by
  rw [face]

@[simp]
theorem mem_face_iff {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p} :
    t ∈ face H ↔ ∀ j ∉ H, t j = 1 := by
  rw [face_def]
  refine ⟨?_, fun h ↦ ⟨t, ?_⟩⟩
  · rintro ⟨s, rfl⟩ j hj
    exact faceProj_apply_of_notMem hj
  · ext1 j
    by_cases hj : j ∈ H
    · exact faceProj_apply_of_mem hj
    · rw [faceProj_apply_of_notMem hj, h j hj]

theorem faceProj_mem_face {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    faceProj H t ∈ face H := by
  rw [face_def]; exact ⟨t, rfl⟩

theorem faceProj_eq_self_of_mem_face {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p}
    (ht : t ∈ face H) : faceProj H t = t := by
  ext1 j
  by_cases hj : j ∈ H
  · exact faceProj_apply_of_mem hj
  · rw [faceProj_apply_of_notMem hj, mem_face_iff.mp ht j hj]

@[simp]
theorem face_empty_eq_singleton_one (p : ℕ) :
    face (∅ : Finset (Fin p)) = {1} := by
  ext t
  simp [funext_iff]

@[simp]
theorem face_univ_eq_univ (p : ℕ) :
    face (Finset.univ : Finset (Fin p)) = Set.univ := by
  ext t; simp

/-- The relative boundary $\partial_H C_H = \{\mathbf{t} \in C_H \mid \exists j \in H,
t_j = 0 \lor t_j = 1\}$ of the $H$-face. -/
def faceBoundary {p : ℕ} (H : Finset (Fin p)) : Set (Cube01 p) :=
  {t ∈ face H | ∃ j ∈ H, t j = 0 ∨ t j = 1}

theorem faceBoundary_def {p : ℕ} (H : Finset (Fin p)) :
    faceBoundary H = {t ∈ face H | ∃ j ∈ H, t j = 0 ∨ t j = 1} := by
  rw [faceBoundary]

@[simp]
theorem mem_faceBoundary_iff {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p} :
    t ∈ faceBoundary H ↔ t ∈ face H ∧ ∃ j ∈ H, t j = 0 ∨ t j = 1 := by
  rw [faceBoundary_def]; rfl

@[simp]
theorem faceBoundary_empty (p : ℕ) :
    faceBoundary (∅ : Finset (Fin p)) = ∅ := by
  ext t; simp

theorem mem_faceBoundary_imp_mem_face_erase_or_lowerBoundary {p : ℕ}
    {H : Finset (Fin p)} {t : Cube01 p} (ht : t ∈ faceBoundary H) :
    (∃ j ∈ H, t ∈ face (H.erase j)) ∨ t ∈ lowerBoundary p := by
  rcases mem_faceBoundary_iff.mp ht with ⟨htH, j, hjH, h0 | h1⟩
  · exact Or.inr ⟨j, h0⟩
  · refine Or.inl ⟨j, hjH, mem_face_iff.mpr fun i hi ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact h1
    · exact mem_face_iff.mp htH i fun hiH ↦ hi (Finset.mem_erase.mpr ⟨hij, hiH⟩)

/-- Predicate asserting that `gH : Cube01 p → ℝ` is an $H$-tent, i.e., vanishes on
`faceBoundary H`. -/
def IsTent {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ) : Prop :=
  ∀ t ∈ faceBoundary H, gH t = 0

theorem isTent_def {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ) :
    IsTent H gH ↔ ∀ t ∈ faceBoundary H, gH t = 0 := by
  rw [IsTent]

@[simp]
theorem isTent_empty {p : ℕ} (g : Cube01 p → ℝ) :
    IsTent (∅ : Finset (Fin p)) g :=
  fun _ ht ↦ by simp at ht

theorem IsTent.zero {p : ℕ} (H : Finset (Fin p)) :
    IsTent H (0 : Cube01 p → ℝ) :=
  fun _ _ ↦ rfl

theorem IsTent.add {p : ℕ} {H : Finset (Fin p)} {f g : Cube01 p → ℝ}
    (hf : IsTent H f) (hg : IsTent H g) : IsTent H (f + g) :=
  fun t ht ↦ by simp [hf t ht, hg t ht]

theorem IsTent.sub {p : ℕ} {H : Finset (Fin p)} {f g : Cube01 p → ℝ}
    (hf : IsTent H f) (hg : IsTent H g) : IsTent H (f - g) :=
  fun t ht ↦ by simp [hf t ht, hg t ht]

theorem IsTent.smul {p : ℕ} {H : Finset (Fin p)} (c : ℝ) {g : Cube01 p → ℝ}
    (hg : IsTent H g) : IsTent H (c • g) :=
  fun t ht ↦ by simp [hg t ht]

/-- Product $|\mathbf{t}| = \prod_{j=1}^p t_j$ of all coordinates of `t : Cube01 p`. -/
def coordProd {p : ℕ} (t : Cube01 p) : ℝ :=
  ∏ j : Fin p, (t j : ℝ)

theorem coordProd_def {p : ℕ} (t : Cube01 p) :
    coordProd t = ∏ j : Fin p, (t j : ℝ) := by
  rw [coordProd]

@[simp]
theorem coordProd_one (p : ℕ) : coordProd (1 : Cube01 p) = 1 := by
  simp [coordProd]

private theorem finset_prod_coe_le_one {p : ℕ} (s : Finset (Fin p)) (t : Cube01 p) :
    ∏ j ∈ s, (t j : ℝ) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 : 0 ≤ (t a : ℝ) := (t a).2.1
    have h1 : (t a : ℝ) ≤ 1 := (t a).2.2
    have hs : 0 ≤ ∏ j ∈ s, (t j : ℝ) := Finset.prod_nonneg fun j _ ↦ (t j).2.1
    nlinarith

/-- Product $|\mathbf{t}_{J \setminus H}| = \prod_{j \notin H} t_j$ of coordinates outside `H`. -/
def offFaceProd {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) : ℝ :=
  ∏ j ∈ Finset.univ \ H, (t j : ℝ)

theorem offFaceProd_def {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    offFaceProd H t = ∏ j ∈ Finset.univ \ H, (t j : ℝ) := by
  rw [offFaceProd]

@[simp]
theorem offFaceProd_empty {p : ℕ} (t : Cube01 p) :
    offFaceProd (∅ : Finset (Fin p)) t = coordProd t := by
  simp [offFaceProd, coordProd]

@[simp]
theorem offFaceProd_univ {p : ℕ} (t : Cube01 p) :
    offFaceProd (Finset.univ : Finset (Fin p)) t = 1 := by
  simp [offFaceProd]

theorem offFaceProd_nonneg {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    0 ≤ offFaceProd H t := by
  rw [offFaceProd_def]
  exact Finset.prod_nonneg fun j _ ↦ (t j).2.1

theorem offFaceProd_le_one {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    offFaceProd H t ≤ 1 := by
  rw [offFaceProd_def]
  exact finset_prod_coe_le_one (Finset.univ \ H) t

theorem offFaceProd_eq_one_of_mem_face {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p}
    (ht : t ∈ face H) : offFaceProd H t = 1 := by
  rw [offFaceProd_def]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hjH : j ∉ H := (Finset.mem_sdiff.mp hj).2
  simp [mem_face_iff.mp ht j hjH]

theorem offFaceProd_eq_zero_of_notMem_zero {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p}
    {j : Fin p} (hjH : j ∉ H) (htj : t j = 0) : offFaceProd H t = 0 := by
  rw [offFaceProd_def]
  refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩) ?_
  simp [htj]

@[fun_prop]
theorem continuous_offFaceProd {p : ℕ} (H : Finset (Fin p)) :
    Continuous (offFaceProd H) := by
  unfold offFaceProd
  fun_prop

/-- The $H$-ramp $R_{g_H}(\mathbf{t}) = |\mathbf{t}_{J \setminus H}| g_H(\mathbf{t}_H)$
associated to `gH : Cube01 p → ℝ`. -/
def rampOfTent {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ) (t : Cube01 p) : ℝ :=
  offFaceProd H t * gH (faceProj H t)

theorem rampOfTent_def {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ) (t : Cube01 p) :
    rampOfTent H gH t = offFaceProd H t * gH (faceProj H t) := by
  rw [rampOfTent]

theorem rampOfTent_eq_on_face {p : ℕ} {H : Finset (Fin p)} (gH : Cube01 p → ℝ)
    {t : Cube01 p} (ht : t ∈ face H) :
    rampOfTent H gH t = gH t := by
  rw [rampOfTent_def, offFaceProd_eq_one_of_mem_face ht, one_mul,
    faceProj_eq_self_of_mem_face ht]

theorem vanishesOnLowerBoundary_rampOfTent {p : ℕ} {H : Finset (Fin p)}
    {gH : Cube01 p → ℝ} (hgH : IsTent H gH) :
    vanishesOnLowerBoundary (rampOfTent H gH) := by
  rintro t ⟨j, htj⟩
  by_cases hj : j ∈ H
  · have hbd : faceProj H t ∈ faceBoundary H := by
      refine mem_faceBoundary_iff.mpr ⟨faceProj_mem_face H t, j, hj, Or.inl ?_⟩
      rw [faceProj_apply_of_mem hj, htj]
    rw [rampOfTent_def, hgH _ hbd, mul_zero]
  · rw [rampOfTent_def, offFaceProd_eq_zero_of_notMem_zero hj htj, zero_mul]

theorem abs_rampOfTent_le {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ)
    (t : Cube01 p) :
    |rampOfTent H gH t| ≤ |gH (faceProj H t)| := by
  rw [rampOfTent_def, abs_mul, abs_of_nonneg (offFaceProd_nonneg H t)]
  exact mul_le_of_le_one_left (abs_nonneg _) (offFaceProd_le_one H t)

/-! ### 2. Vanishing of $H$-Ramps on Other Faces (Lemma 1) -/

/-- Whenever $H \not\subseteq H'$, any $H$-ramp vanishes identically on the face $C_{H'}$. -/
theorem rampOfTent_eq_zero_of_not_subset {p : ℕ} {H H' : Finset (Fin p)}
    {gH : Cube01 p → ℝ} (hgH : IsTent H gH) (hsub : ¬ H ⊆ H') {t : Cube01 p}
    (ht : t ∈ face H') :
    rampOfTent H gH t = 0 := by
  obtain ⟨j, hjH, hjH'⟩ := Finset.not_subset.mp hsub
  have htj : t j = 1 := mem_face_iff.mp ht j hjH'
  have hbd : faceProj H t ∈ faceBoundary H := by
    refine mem_faceBoundary_iff.mpr ⟨faceProj_mem_face H t, j, hjH, Or.inr ?_⟩
    rw [faceProj_apply_of_mem hjH, htj]
  rw [rampOfTent_def, hgH _ hbd, mul_zero]

/-- Every $H$-ramp vanishes on every distinct face $C_{H'}$ of the same dimension `#H' = #H`. -/
theorem rampOfTent_eq_zero_of_card_eq_ne {p : ℕ} {H H' : Finset (Fin p)}
    {gH : Cube01 p → ℝ} (hgH : IsTent H gH) (hcard : H'.card = H.card)
    (hne : H' ≠ H) {t : Cube01 p} (ht : t ∈ face H') :
    rampOfTent H gH t = 0 := by
  refine rampOfTent_eq_zero_of_not_subset hgH (fun hsub ↦ hne ?_) ht
  exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

/-! ### 3. Constructive Inductive Decomposition and Closed-Form Alternating Sum -/

/-- Recursive remainders $g_{-1}, g_0, \dots, g_p$ of the Appendix construction, indexed so
that `inductiveRemainder p g 0 = g` ($= g_{-1}$) and
`inductiveRemainder p g (h + 1) = inductiveRemainder p g h - ∑_{#H = h} R_H` ($= g_h$). -/
def inductiveRemainder (p : ℕ) (g : Cube01 p → ℝ) : ℕ → Cube01 p → ℝ
  | 0 => g
  | h + 1 => fun t ↦ inductiveRemainder p g h t -
      ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
        rampOfTent H (inductiveRemainder p g h) t

@[simp]
theorem inductiveRemainder_zero (p : ℕ) (g : Cube01 p → ℝ) :
    inductiveRemainder p g 0 = g := by
  simp [inductiveRemainder]

theorem inductiveRemainder_succ (p : ℕ) (g : Cube01 p → ℝ) (h : ℕ) (t : Cube01 p) :
    inductiveRemainder p g (h + 1) t = inductiveRemainder p g h t -
      ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
        rampOfTent H (inductiveRemainder p g h) t := by
  simp [inductiveRemainder]

/-- The $H$-tent operator $\mathcal{T}_H(g)(\mathbf{t}) = g_{\#H - 1}(\mathbf{t}_H)$. -/
def tentOp {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) (t : Cube01 p) : ℝ :=
  inductiveRemainder p g H.card (faceProj H t)

theorem tentOp_def {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) (t : Cube01 p) :
    tentOp H g t = inductiveRemainder p g H.card (faceProj H t) := by
  rw [tentOp]

@[simp]
theorem tentOp_faceProj {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) (t : Cube01 p) :
    tentOp H g (faceProj H t) = tentOp H g t := by
  simp [tentOp]

/-- The $H$-ramp operator $\mathcal{R}_H(g) = R_{\mathcal{T}_H(g)}$. -/
def rampOp {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) : Cube01 p → ℝ :=
  rampOfTent H (tentOp H g)

theorem rampOp_def {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) :
    rampOp H g = rampOfTent H (tentOp H g) := by
  rw [rampOp]

theorem rampOp_eq_rampOfTent_inductiveRemainder {p : ℕ} (H : Finset (Fin p))
    (g : Cube01 p → ℝ) :
    rampOp H g = rampOfTent H (inductiveRemainder p g H.card) := by
  ext t
  simp [rampOp, rampOfTent, tentOp]

/-- Closed-form alternating sum expression for $\mathcal{T}_H(g)$ on `H.powerset`. -/
private def altTent {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) (t : Cube01 p) : ℝ :=
  ∑ S ∈ H.powerset,
    (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t)

private theorem altTent_faceProj {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ)
    (t : Cube01 p) :
    altTent H g (faceProj H t) = altTent H g t := by
  unfold altTent
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSH : S ⊆ H := Finset.mem_powerset.mp hS
  rw [faceProj_faceProj_of_subset hSH]
  have hprod : ∏ j ∈ H \ S, ((faceProj H t) j : ℝ) = ∏ j ∈ H \ S, (t j : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [faceProj_apply_of_mem (Finset.mem_sdiff.mp hj).1]
  rw [hprod]

private theorem sum_powerset_neg_one_pow_card_of_nonempty {α : Type*}
    {U : Finset α} (hU : U.Nonempty) :
    ∑ T ∈ U.powerset, (-1 : ℝ) ^ T.card = 0 := by
  classical
  obtain ⟨a, haU⟩ := hU
  have hUeq : insert a (U.erase a) = U := Finset.insert_erase haU
  have ha_not : a ∉ U.erase a := Finset.notMem_erase a U
  rw [← hUeq, Finset.powerset_insert, Finset.sum_union,
    Finset.sum_image (fun S₁ _ S₂ _ heq ↦ by
      have h1 : a ∉ S₁ := fun h ↦ ha_not (Finset.mem_powerset.mp ‹_› h)
      have h2 : a ∉ S₂ := fun h ↦ ha_not (Finset.mem_powerset.mp ‹_› h)
      simpa [h1, h2] using congrArg (fun V ↦ V.erase a) heq),
    ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha_not (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem haS, pow_succ]
    ring
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
    exact ha_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

private theorem altTent_eq_zero_of_mem_one {p : ℕ} {H : Finset (Fin p)}
    (g : Cube01 p → ℝ) {t : Cube01 p} {j : Fin p} (hjH : j ∈ H) (htj : t j = 1) :
    altTent H g t = 0 := by
  unfold altTent
  have hpart : H.powerset =
      (H.erase j).powerset ∪ (H.erase j).powerset.image (insert j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hSH ↦ ?_, ?_⟩
    · by_cases hjS : j ∈ S
      · refine Or.inr ⟨S.erase j, Finset.erase_subset_erase j hSH, Finset.insert_erase hjS⟩
      · exact Or.inl (Finset.subset_erase.mpr ⟨hSH, hjS⟩)
    · rintro (hS | ⟨S', hS', rfl⟩)
      · exact hS.trans (Finset.erase_subset j H)
      · exact Finset.insert_subset_iff.mpr ⟨hjH, hS'.trans (Finset.erase_subset j H)⟩
  have hdisj : Disjoint (H.erase j).powerset ((H.erase j).powerset.image (insert j)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
    have hjnot : j ∉ insert j S' := fun h ↦
      Finset.notMem_erase j H (Finset.mem_powerset.mp hS1 h)
    exact hjnot (Finset.mem_insert_self j S')
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq ↦ by
      have h1 : j ∉ S₁ := fun h ↦ Finset.notMem_erase j H (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h ↦ Finset.notMem_erase j H (Finset.mem_powerset.mp hS₂ h)
      simpa [h1, h2] using congrArg (fun U ↦ U.erase j) heq),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hSH : S ⊆ H := (Finset.mem_powerset.mp hS).trans (Finset.erase_subset j H)
  have hjS : j ∉ S := fun h ↦ Finset.notMem_erase j H (Finset.mem_powerset.mp hS h)
  have hcard_lt : S.card < H.card := Finset.card_lt_card ⟨hSH, fun hHS ↦ hjS (hHS hjH)⟩
  have hcard_ins : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hjS
  have hexp : H.card - S.card = (H.card - (insert j S).card) + 1 := by omega
  have hproj : faceProj (insert j S) t = faceProj S t := by
    ext1 i
    by_cases hij : i = j
    · subst hij
      rw [faceProj_apply_of_mem (Finset.mem_insert_self i S), htj,
        faceProj_apply_of_notMem hjS]
    · by_cases hiS : i ∈ S <;> simp [hij, hiS]
  have hprod : ∏ i ∈ H \ S, (t i : ℝ) = ∏ i ∈ H \ insert j S, (t i : ℝ) := by
    have hins : insert j (H \ insert j S) = H \ S := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨hiH, hi⟩)
        · exact ⟨hjH, hjS⟩
        · exact ⟨hiH, fun hiS ↦ hi (Or.inr hiS)⟩
      · rintro ⟨hiH, hiS⟩
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr ⟨hiH, by simp [hij, hiS]⟩
    rw [← hins, Finset.prod_insert (by simp), htj]
    simp
  rw [hexp, pow_succ, hproj, hprod]
  ring

private theorem rampOfTent_altTent_eq_zero_of_not_subset {p : ℕ} {K H : Finset (Fin p)}
    (g : Cube01 p → ℝ) (hsub : ¬ K ⊆ H) (t : Cube01 p) :
    rampOfTent K (altTent K g) (faceProj H t) = 0 := by
  obtain ⟨j, hjK, hjH⟩ := Finset.not_subset.mp hsub
  have hj1 : faceProj K (faceProj H t) j = 1 := by
    rw [faceProj_apply_of_mem hjK, faceProj_apply_of_notMem hjH]
  rw [rampOfTent_def, altTent_eq_zero_of_mem_one g hjK hj1, mul_zero]

private theorem inductiveRemainder_faceProj_eq_altTent_aux {p : ℕ} (g : Cube01 p → ℝ) :
    ∀ (h : ℕ),
      (∀ H : Finset (Fin p), H.card = h → ∀ u : Cube01 p,
        inductiveRemainder p g h (faceProj H u) = altTent H g u) ∧
      (∀ u : Cube01 p,
        inductiveRemainder p g h u = g u -
          ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h),
            rampOfTent K (altTent K g) u) := by
  intro h
  induction h with
  | zero =>
    refine ⟨fun H hH u ↦ ?_, fun u ↦ by simp⟩
    have hE : H = ∅ := Finset.card_eq_zero.mp hH
    subst hE
    simp [altTent]
  | succ h ih =>
    have hstep : ∀ H : Finset (Fin p), H.card = h + 1 → ∀ u : Cube01 p,
        inductiveRemainder p g (h + 1) (faceProj H u) = altTent H g u := by
      intro H hH u
      rw [inductiveRemainder_succ, ih.2 (faceProj H u)]
      have hsum_eq : ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card = h),
            rampOfTent K (inductiveRemainder p g h) (faceProj H u) =
          ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card = h),
            rampOfTent K (altTent K g) (faceProj H u) := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        have hcard : K.card = h := (Finset.mem_filter.mp hK).2
        rw [rampOfTent_def, rampOfTent_def, ih.1 K hcard, altTent_faceProj]
      rw [hsum_eq, ← sub_add_eq_sub_sub]
      have hlt_succ : Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1) =
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h)) ∪
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card = h)) := by
        ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj0 : Disjoint
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h))
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card = h)) := by
        rw [Finset.disjoint_left]; intro K h1 h2; simp at h1 h2; omega
      rw [← Finset.sum_union hdisj0, ← hlt_succ]
      have hsplit : Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1) =
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1 ∧ K ⊆ H)) ∪
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1 ∧ ¬ K ⊆ H)) := by
        ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
      have hdisj : Disjoint
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1 ∧ K ⊆ H))
          (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1 ∧ ¬ K ⊆ H)) := by
        rw [Finset.disjoint_left]
        intro K h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.2 h1.2
      rw [hsplit, Finset.sum_union hdisj]
      have hzero :
          ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1 ∧ ¬ K ⊆ H),
            rampOfTent K (altTent K g) (faceProj H u) = 0 :=
        Finset.sum_eq_zero fun K hK ↦
          rampOfTent_altTent_eq_zero_of_not_subset g (Finset.mem_filter.mp hK).2.2 u
      rw [hzero, add_zero]
      have hfilter : Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1 ∧ K ⊆ H) =
          H.powerset.erase H := by
        ext K
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_powerset]
        refine ⟨fun ⟨hcard, hKH⟩ ↦ ⟨?_, hKH⟩, fun ⟨hne, hKH⟩ ↦ ⟨?_, hKH⟩⟩
        · rintro rfl; omega
        · exact hH ▸ Finset.card_lt_card ⟨hKH, fun hHK ↦ hne (Finset.Subset.antisymm hKH hHK)⟩
      rw [hfilter]
      have hterm : ∀ K ∈ H.powerset.erase H,
          rampOfTent K (altTent K g) (faceProj H u) =
            ∑ S ∈ K.powerset, (-1 : ℝ) ^ (K.card - S.card) *
              (∏ j ∈ H \ S, (u j : ℝ)) * g (faceProj S u) := by
        intro K hK
        have hKH : K ⊆ H := Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2
        rw [rampOfTent_def, offFaceProd_def, altTent]
        have hoff : ∏ j ∈ Finset.univ \ K, ((faceProj H u) j : ℝ) =
            ∏ j ∈ H \ K, (u j : ℝ) := by
          have huniv : Finset.univ \ K = (H \ K) ∪ (Finset.univ \ H) := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
            tauto
          rw [huniv, Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1)]
          have h1 : ∏ j ∈ Finset.univ \ H, ((faceProj H u) j : ℝ) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              simp [faceProj_apply_of_notMem (Finset.mem_sdiff.mp hj).2]
          rw [h1, mul_one]
          exact Finset.prod_congr rfl fun j hj ↦ by
            simp [faceProj_apply_of_mem (Finset.mem_sdiff.mp hj).1]
        rw [hoff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSK : S ⊆ K := Finset.mem_powerset.mp hS
        have hSH : S ⊆ H := hSK.trans hKH
        rw [faceProj_faceProj_of_subset hKH, faceProj_faceProj_of_subset hSK]
        have hproj_prod : ∏ j ∈ K \ S, ((faceProj K u) j : ℝ) =
            ∏ j ∈ K \ S, (u j : ℝ) :=
          Finset.prod_congr rfl fun j hj ↦ by
            simp [faceProj_apply_of_mem (Finset.mem_sdiff.mp hj).1]
        rw [hproj_prod]
        have hprod : (∏ j ∈ H \ K, (u j : ℝ)) * (∏ j ∈ K \ S, (u j : ℝ)) =
            ∏ j ∈ H \ S, (u j : ℝ) := by
          rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        calc (∏ j ∈ H \ K, (u j : ℝ)) *
              ((-1 : ℝ) ^ (K.card - S.card) * (∏ j ∈ K \ S, (u j : ℝ)) * g (faceProj S u))
            = (-1 : ℝ) ^ (K.card - S.card) *
                ((∏ j ∈ H \ K, (u j : ℝ)) * (∏ j ∈ K \ S, (u j : ℝ))) * g (faceProj S u) := by
              ring
          _ = (-1 : ℝ) ^ (K.card - S.card) * (∏ j ∈ H \ S, (u j : ℝ)) * g (faceProj S u) := by
              rw [hprod]
      rw [Finset.sum_congr rfl hterm]
      have hswap : ∑ K ∈ H.powerset.erase H, ∑ S ∈ K.powerset,
            (-1 : ℝ) ^ (K.card - S.card) * (∏ j ∈ H \ S, (u j : ℝ)) * g (faceProj S u) =
          ∑ S ∈ H.powerset.erase H,
            (∑ K ∈ (H.powerset.erase H).filter (fun K ↦ S ⊆ K), (-1 : ℝ) ^ (K.card - S.card)) *
              ((∏ j ∈ H \ S, (u j : ℝ)) * g (faceProj S u)) := by
        rw [← Finset.sum_sigma (f := fun x : Σ _ : Finset (Fin p), Finset (Fin p) ↦
              (-1 : ℝ) ^ (x.1.card - x.2.card) * (∏ j ∈ H \ x.2, (u j : ℝ)) * g (faceProj x.2 u))]
        conv_rhs =>
          arg 2
          ext S
          rw [Finset.sum_mul]
        conv_rhs =>
          rw [← Finset.sum_sigma (f := fun x : Σ _ : Finset (Fin p), Finset (Fin p) ↦
            (-1 : ℝ) ^ (x.2.card - x.1.card) * ((∏ j ∈ H \ x.1, (u j : ℝ)) * g (faceProj x.1 u)))]
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨K, S⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_powerset] at hp ⊢
          rcases hp with ⟨⟨hne, hKH⟩, hSK⟩
          refine ⟨⟨fun hSH ↦ hne (Finset.Subset.antisymm hKH (hSH ▸ hSK)), hSK.trans hKH⟩,
            ⟨hne, hKH⟩, hSK⟩
        · intro ⟨K₁, S₁⟩ _ ⟨K₂, S₂⟩ _ heq
          cases heq; rfl
        · intro ⟨S, K⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_powerset] at hp
          refine ⟨⟨K, S⟩, ?_, rfl⟩
          simp [hp.2.1.1, hp.2.1.2, hp.2.2]
        · intro ⟨K, S⟩ _; simp [mul_assoc]
      rw [hswap]
      have hcoeff : ∀ S ∈ H.powerset.erase H,
          (∑ K ∈ (H.powerset.erase H).filter (fun K ↦ S ⊆ K), (-1 : ℝ) ^ (K.card - S.card)) =
            -((-1 : ℝ) ^ (H.card - S.card)) := by
        intro S hS
        have hSH : S ⊆ H := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
        have hne : S ≠ H := (Finset.mem_erase.mp hS).1
        have hfull :
            ∑ K ∈ H.powerset.filter (fun K ↦ S ⊆ K), (-1 : ℝ) ^ (K.card - S.card) = 0 := by
          have hbij : ∑ K ∈ H.powerset.filter (fun K ↦ S ⊆ K), (-1 : ℝ) ^ (K.card - S.card) =
              ∑ T ∈ (H \ S).powerset, (-1 : ℝ) ^ T.card := by
            refine Finset.sum_bij (fun K _ ↦ K \ S) ?_ ?_ ?_ ?_
            · intro K hK
              simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
              exact Finset.sdiff_subset_sdiff hK.1 (Finset.Subset.refl S)
            · intro K₁ hK₁ K₂ hK₂ heq
              have h1 : S ⊆ K₁ := (Finset.mem_filter.mp hK₁).2
              have h2 : S ⊆ K₂ := (Finset.mem_filter.mp hK₂).2
              rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
            · intro T hT
              have hTH : T ⊆ H \ S := Finset.mem_powerset.mp hT
              refine ⟨T ∪ S, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨Finset.union_subset (hTH.trans Finset.sdiff_subset) hSH,
                  Finset.subset_union_right⟩
              · ext j
                simp only [Finset.mem_sdiff, Finset.mem_union]
                constructor
                · rintro ⟨hjT | hjS, hjnotS⟩
                  · exact hjT
                  · exact False.elim (hjnotS hjS)
                · intro hjT
                  exact ⟨Or.inl hjT, (Finset.mem_sdiff.mp (hTH hjT)).2⟩
            · intro K hK
              have hSK : S ⊆ K := (Finset.mem_filter.mp hK).2
              rw [Finset.card_sdiff_of_subset hSK]
          rw [hbij]
          refine sum_powerset_neg_one_pow_card_of_nonempty ?_
          exact Finset.sdiff_nonempty.mpr fun hHS ↦ hne (Finset.Subset.antisymm hSH hHS)
        have hsplitH : H.powerset.filter (fun K ↦ S ⊆ K) =
            insert H ((H.powerset.erase H).filter (fun K ↦ S ⊆ K)) := by
          ext K
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hKH, hSK⟩
            by_cases hK : K = H
            · exact Or.inl hK
            · exact Or.inr ⟨⟨hK, hKH⟩, hSK⟩
          · rintro (rfl | ⟨⟨_, hKH⟩, hSK⟩)
            · exact ⟨Finset.Subset.refl K, hSH⟩
            · exact ⟨hKH, hSK⟩
        rw [hsplitH, Finset.sum_insert (by simp)] at hfull
        linarith
      rw [Finset.sum_congr rfl fun S hS ↦ by rw [hcoeff S hS]]
      unfold altTent
      have hinsH : H.powerset = insert H (H.powerset.erase H) :=
        (Finset.insert_erase (Finset.mem_powerset.mpr (Finset.Subset.refl H))).symm
      conv_rhs => rw [hinsH]; rw [Finset.sum_insert (by simp)]
      rw [Nat.sub_self, pow_zero, Finset.sdiff_self, Finset.prod_empty, one_mul, one_mul]
      have hneg : ∑ S ∈ H.powerset.erase H,
            -((-1 : ℝ) ^ (H.card - S.card)) * ((∏ j ∈ H \ S, (u j : ℝ)) * g (faceProj S u)) =
          -∑ S ∈ H.powerset.erase H,
            (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (u j : ℝ)) * g (faceProj S u) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hneg]
      ring
    refine ⟨hstep, fun u ↦ ?_⟩
    rw [inductiveRemainder_succ, ih.2 u]
    have hsum_eq : ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
          rampOfTent H (inductiveRemainder p g h) u =
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
          rampOfTent H (altTent H g) u := by
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      have hcard : H.card = h := (Finset.mem_filter.mp hH).2
      rw [rampOfTent_def, rampOfTent_def, ih.1 H hcard u, altTent_faceProj]
    rw [hsum_eq]
    have hlt_succ : Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h + 1) =
        (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h)) ∪
        (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card = h)) := by
      ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj' : Disjoint
        (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card < h))
        (Finset.univ.filter (fun K : Finset (Fin p) ↦ K.card = h)) := by
      rw [Finset.disjoint_left]; intro K h1 h2; simp at h1 h2; omega
    rw [hlt_succ, Finset.sum_union hdisj']
    ring

/-- Closed-form alternating sum identity for `tentOp H g`. -/
theorem tentOp_eq_altTent {p : ℕ} (H : Finset (Fin p)) (g : Cube01 p → ℝ) (t : Cube01 p) :
    tentOp H g t = ∑ S ∈ H.powerset,
      (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t) :=
  (inductiveRemainder_faceProj_eq_altTent_aux g H.card).1 H rfl t

/-! ### 4. Theorem 1(i): Existence and Uniqueness of the Ramp Decomposition -/

/-- For any function `g` vanishing on the lower boundary, `tentOp H g` is an $H$-tent. -/
theorem isTent_tentOp {p : ℕ} {g : Cube01 p → ℝ} (hg : vanishesOnLowerBoundary g)
    (H : Finset (Fin p)) : IsTent H (tentOp H g) := by
  intro t ht
  rw [tentOp_eq_altTent]
  rcases mem_faceBoundary_iff.mp ht with ⟨_, j, hjH, h0 | h1⟩
  · refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hjS : j ∈ S
    · have hlow : faceProj S t ∈ lowerBoundary p := ⟨j, by rw [faceProj_apply_of_mem hjS, h0]⟩
      rw [hg _ hlow, mul_zero]
    · have hjdiff : j ∈ H \ S := Finset.mem_sdiff.mpr ⟨hjH, hjS⟩
      have hprod : ∏ i ∈ H \ S, (t i : ℝ) = 0 :=
        Finset.prod_eq_zero hjdiff (by simp [h0])
      rw [hprod, mul_zero, zero_mul]
  · exact altTent_eq_zero_of_mem_one g hjH h1

/-- Every function `g : Cube01 p → ℝ` vanishing on `lowerBoundary p` decomposes as the sum
of its $2^p$ ramps `rampOp H g`. -/
theorem sum_rampOp_eq {p : ℕ} {g : Cube01 p → ℝ} (hg : vanishesOnLowerBoundary g)
    (t : Cube01 p) :
    ∑ H : Finset (Fin p), rampOp H g t = g t := by
  have _ := hg
  have hsum : ∑ H : Finset (Fin p), rampOp H g t =
      ∑ H : Finset (Fin p), ∑ S ∈ H.powerset,
        (-1 : ℝ) ^ (H.card - S.card) * offFaceProd S t * g (faceProj S t) := by
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [rampOp_def, rampOfTent_def, tentOp_eq_altTent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSH : S ⊆ H := Finset.mem_powerset.mp hS
    rw [faceProj_faceProj_of_subset hSH]
    have hproj_prod : ∏ j ∈ H \ S, ((faceProj H t) j : ℝ) = ∏ j ∈ H \ S, (t j : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [faceProj_apply_of_mem (Finset.mem_sdiff.mp hj).1]
    rw [hproj_prod]
    have hprod : offFaceProd H t * (∏ j ∈ H \ S, (t j : ℝ)) = offFaceProd S t := by
      rw [offFaceProd_def, offFaceProd_def,
        ← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    calc offFaceProd H t *
          ((-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t))
        = (-1 : ℝ) ^ (H.card - S.card) *
            (offFaceProd H t * (∏ j ∈ H \ S, (t j : ℝ))) * g (faceProj S t) := by ring
      _ = (-1 : ℝ) ^ (H.card - S.card) * offFaceProd S t * g (faceProj S t) := by rw [hprod]
  rw [hsum]
  have hswap : ∑ H : Finset (Fin p), ∑ S ∈ H.powerset,
        (-1 : ℝ) ^ (H.card - S.card) * offFaceProd S t * g (faceProj S t) =
      ∑ S : Finset (Fin p),
        (∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ S ⊆ H),
          (-1 : ℝ) ^ (H.card - S.card)) * (offFaceProd S t * g (faceProj S t)) := by
    rw [← Finset.sum_sigma (f := fun x : Σ _ : Finset (Fin p), Finset (Fin p) ↦
          (-1 : ℝ) ^ (x.1.card - x.2.card) * offFaceProd x.2 t * g (faceProj x.2 t))]
    conv_rhs =>
      arg 2
      ext S
      rw [Finset.sum_mul]
    conv_rhs =>
      rw [← Finset.sum_sigma (f := fun x : Σ _ : Finset (Fin p), Finset (Fin p) ↦
        (-1 : ℝ) ^ (x.2.card - x.1.card) * (offFaceProd x.1 t * g (faceProj x.1 t)))]
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨H, S⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and,
        Finset.mem_filter] at hx ⊢
      exact hx
    · intro ⟨H₁, S₁⟩ _ ⟨H₂, S₂⟩ _ heq; cases heq; rfl
    · intro ⟨S, H⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      exact ⟨⟨H, S⟩, by simp [hx], rfl⟩
    · intro ⟨H, S⟩ _; simp [mul_assoc]
  rw [hswap, Finset.sum_eq_single Finset.univ]
  · simp [Finset.sum_filter]
  · intro S _ hne
    have hbij : ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ S ⊆ H),
          (-1 : ℝ) ^ (H.card - S.card) =
        ∑ T ∈ (Finset.univ \ S).powerset, (-1 : ℝ) ^ T.card := by
      refine Finset.sum_bij (fun H _ ↦ H \ S) ?_ ?_ ?_ ?_
      · intro H _; simp [Finset.sdiff_subset_sdiff]
      · intro H₁ h₁ H₂ h₂ heq
        have hS₁ : S ⊆ H₁ := (Finset.mem_filter.mp h₁).2
        have hS₂ : S ⊆ H₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.sdiff_union_of_subset hS₁, ← Finset.sdiff_union_of_subset hS₂, heq]
      · intro T hT
        have hTS : T ⊆ Finset.univ \ S := Finset.mem_powerset.mp hT
        refine ⟨T ∪ S, by simp, ?_⟩
        ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hjT | hjS, hjnotS⟩
          · exact hjT
          · exact False.elim (hjnotS hjS)
        · intro hjT
          exact ⟨Or.inl hjT, (Finset.mem_sdiff.mp (hTS hjT)).2⟩
      · intro H hH
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hH).2]
    rw [hbij, sum_powerset_neg_one_pow_card_of_nonempty, zero_mul]
    refine Finset.sdiff_nonempty.mpr fun huniv ↦ hne ?_
    exact Finset.eq_univ_of_forall fun j ↦ huniv (Finset.mem_univ j)
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Uniqueness of the ramp decomposition: there is a unique family `(T_H)_{H ⊆ J}` of $H$-tents
factoring through `faceProj H` whose associated ramps sum to `g`. -/
theorem existsUnique_ramp_decomposition {p : ℕ} {g : Cube01 p → ℝ}
    (hg : vanishesOnLowerBoundary g) :
    ∃! T : Finset (Fin p) → Cube01 p → ℝ,
      (∀ H, IsTent H (T H)) ∧
      (∀ H t, T H (faceProj H t) = T H t) ∧
      g = fun t ↦ ∑ H : Finset (Fin p), rampOfTent H (T H) t := by
  refine ⟨fun H ↦ tentOp H g, ⟨isTent_tentOp hg, fun H ↦ tentOp_faceProj H g, ?_⟩, ?_⟩
  · ext t; exact (sum_rampOp_eq hg t).symm
  · rintro T ⟨hTent, hProj, hEq⟩
    have hzero : ∀ (h : ℕ) (H : Finset (Fin p)), H.card = h →
        ∀ t : Cube01 p, T H t = tentOp H g t := by
      intro h
      induction h using Nat.strong_induction_on with
      | ind h ih =>
        intro H hcard t
        have hsum1 : ∑ H' : Finset (Fin p), rampOfTent H' (T H') (faceProj H t) =
            g (faceProj H t) := (congrFun hEq (faceProj H t)).symm
        have hsum2 : ∑ H' : Finset (Fin p), rampOfTent H' (tentOp H' g) (faceProj H t) =
            g (faceProj H t) := sum_rampOp_eq hg (faceProj H t)
        have hdiff : ∑ H' : Finset (Fin p),
            rampOfTent H' (fun s ↦ T H' s - tentOp H' g s) (faceProj H t) = 0 := by
          have : ∀ H' : Finset (Fin p),
              rampOfTent H' (fun s ↦ T H' s - tentOp H' g s) (faceProj H t) =
                rampOfTent H' (T H') (faceProj H t) -
                  rampOfTent H' (tentOp H' g) (faceProj H t) := by
            intro H'; simp [rampOfTent, mul_sub]
          simp_rw [this, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
        rw [Finset.sum_eq_single H] at hdiff
        · rw [rampOfTent_eq_on_face _ (faceProj_mem_face H t), hProj H t,
            tentOp_faceProj H g t] at hdiff
          exact sub_eq_zero.mp hdiff
        · intro H' _ hne
          have hTentDiff : IsTent H' (fun s ↦ T H' s - tentOp H' g s) :=
            (hTent H').sub (isTent_tentOp hg H')
          by_cases hlt : H'.card < h
          · have hfun : ∀ s, T H' s - tentOp H' g s = 0 :=
              fun s ↦ sub_eq_zero.mpr (ih H'.card hlt H' rfl s)
            rw [rampOfTent_def, hfun, mul_zero]
          · refine rampOfTent_eq_zero_of_not_subset hTentDiff (fun hsub ↦ hne ?_)
              (faceProj_mem_face H t)
            have hle : H'.card ≤ h := hcard ▸ Finset.card_le_card hsub
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · intro hnot; exact False.elim (hnot (Finset.mem_univ H))
    ext H t
    exact hzero H.card H rfl t

/-! ### 5. Theorem 1(ii): Linearity, Continuity, and Supremum Bounds -/

theorem tentOp_add {p : ℕ} (H : Finset (Fin p)) (f g : Cube01 p → ℝ) :
    tentOp H (f + g) = tentOp H f + tentOp H g := by
  ext t
  simp only [Pi.add_apply, tentOp_eq_altTent, mul_add, Finset.sum_add_distrib]

theorem tentOp_smul {p : ℕ} (H : Finset (Fin p)) (c : ℝ) (g : Cube01 p → ℝ) :
    tentOp H (c • g) = c • tentOp H g := by
  ext t
  simp only [Pi.smul_apply, smul_eq_mul, tentOp_eq_altTent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by ring

theorem rampOp_add {p : ℕ} (H : Finset (Fin p)) (f g : Cube01 p → ℝ) :
    rampOp H (f + g) = rampOp H f + rampOp H g := by
  ext t
  simp [rampOp, rampOfTent, tentOp_add, mul_add]

theorem rampOp_smul {p : ℕ} (H : Finset (Fin p)) (c : ℝ) (g : Cube01 p → ℝ) :
    rampOp H (c • g) = c • rampOp H g := by
  ext t
  simp only [Pi.smul_apply, smul_eq_mul, rampOp, rampOfTent, tentOp_smul]
  ring

/-- The $H$-tent operator bundled as an `ℝ`-linear map. -/
def tentLinearMap {p : ℕ} (H : Finset (Fin p)) : (Cube01 p → ℝ) →ₗ[ℝ] (Cube01 p → ℝ) where
  toFun := tentOp H
  map_add' := tentOp_add H
  map_smul' := tentOp_smul H

/-- The $H$-ramp operator bundled as an `ℝ`-linear map. -/
def rampLinearMap {p : ℕ} (H : Finset (Fin p)) : (Cube01 p → ℝ) →ₗ[ℝ] (Cube01 p → ℝ) where
  toFun := rampOp H
  map_add' := rampOp_add H
  map_smul' := rampOp_smul H

@[fun_prop]
theorem continuous_tentOp {p : ℕ} (H : Finset (Fin p)) {g : Cube01 p → ℝ}
    (hg : Continuous g) : Continuous (tentOp H g) := by
  have heq : tentOp H g = fun t ↦ ∑ S ∈ H.powerset,
      (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t) :=
    funext (tentOp_eq_altTent H g)
  rw [heq]
  fun_prop

@[fun_prop]
theorem continuous_rampOp {p : ℕ} (H : Finset (Fin p)) {g : Cube01 p → ℝ}
    (hg : Continuous g) : Continuous (rampOp H g) := by
  unfold rampOp rampOfTent
  fun_prop

/-- The dimension-dependent constant $K_p = \prod_{j=0}^{p-1} \left(1 + \binom{p}{j}\right)$
governing the inductive supremum bound for tent and ramp operators. -/
def kpBound (p : ℕ) : ℝ :=
  ∏ j ∈ Finset.range p, (1 + (Nat.choose p j : ℝ))

theorem kpBound_def (p : ℕ) :
    kpBound p = ∏ j ∈ Finset.range p, (1 + (Nat.choose p j : ℝ)) := by
  rw [kpBound]

private theorem bddAbove_range_of_continuous {p : ℕ} {f : Cube01 p → ℝ} (hf : Continuous f) :
    BddAbove (Set.range f) :=
  (isCompact_range hf).bddAbove

private theorem abs_le_sSup_range_abs {p : ℕ} {g : Cube01 p → ℝ} (hg : Continuous g)
    (t : Cube01 p) :
    |g t| ≤ sSup (Set.range fun s : Cube01 p ↦ |g s|) :=
  le_csSup (bddAbove_range_of_continuous (continuous_abs.comp hg)) ⟨t, rfl⟩

private theorem sSup_range_abs_nonneg {p : ℕ} {g : Cube01 p → ℝ} (hg : Continuous g) :
    0 ≤ sSup (Set.range fun s : Cube01 p ↦ |g s|) :=
  (abs_nonneg (g 1)).trans (abs_le_sSup_range_abs hg 1)

private theorem prod_range_mono_of_one_le {f : ℕ → ℝ} (hf : ∀ j, 1 ≤ f j) :
    ∀ {a b : ℕ}, a ≤ b → ∏ j ∈ Finset.range a, f j ≤ ∏ j ∈ Finset.range b, f j
  | a, b, hab => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.prod_range_succ]
      have hpos : 0 ≤ ∏ j ∈ Finset.range (a + k), f j :=
        Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (hf j)
      exact (ih (Nat.le_add_right a k)).trans (le_mul_of_one_le_right hpos (hf (a + k)))

private theorem abs_inductiveRemainder_le {p : ℕ} {g : Cube01 p → ℝ} (hg : Continuous g) :
    ∀ (h : ℕ) (t : Cube01 p),
      |inductiveRemainder p g h t| ≤
        (∏ j ∈ Finset.range h, (1 + (Nat.choose p j : ℝ))) *
          sSup (Set.range fun s : Cube01 p ↦ |g s|) := by
  intro h
  induction h with
  | zero =>
    intro t
    simpa using abs_le_sSup_range_abs hg t
  | succ h ih =>
    intro t
    rw [inductiveRemainder_succ]
    set C := (∏ j ∈ Finset.range h, (1 + (Nat.choose p j : ℝ))) *
      sSup (Set.range fun s : Cube01 p ↦ |g s|)
    have hsum : |∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
          rampOfTent H (inductiveRemainder p g h) t| ≤
        (Nat.choose p h : ℝ) * C := by
      calc |∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
              rampOfTent H (inductiveRemainder p g h) t|
          ≤ ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
              |rampOfTent H (inductiveRemainder p g h) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h), C := by
              refine Finset.sum_le_sum fun H _ ↦ ?_
              exact (abs_rampOfTent_le H _ t).trans (ih (faceProj H t))
        _ = ((Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h)).card : ℝ) * C := by
              simp
        _ = (Nat.choose p h : ℝ) * C := by
              have hfilter : Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h) =
                  (Finset.univ : Finset (Fin p)).powersetCard h := by
                ext H; simp
              rw [hfilter, Finset.card_powersetCard, Finset.card_fin]
    calc |inductiveRemainder p g h t -
            ∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
              rampOfTent H (inductiveRemainder p g h) t|
        ≤ |inductiveRemainder p g h t| +
            |∑ H ∈ Finset.univ.filter (fun H : Finset (Fin p) ↦ H.card = h),
              rampOfTent H (inductiveRemainder p g h) t| := abs_sub _ _
      _ ≤ C + (Nat.choose p h : ℝ) * C := add_le_add (ih t) hsum
      _ = (∏ j ∈ Finset.range (h + 1), (1 + (Nat.choose p j : ℝ))) *
            sSup (Set.range fun s : Cube01 p ↦ |g s|) := by
          rw [Finset.prod_range_succ]
          dsimp only [C]
          ring

/-- Supremum bound for $\mathcal{T}_H(g)$ with constant $K_p$. -/
theorem abs_tentOp_le_kpBound_mul {p : ℕ} (H : Finset (Fin p)) {g : Cube01 p → ℝ}
    (hg : Continuous g) (t : Cube01 p) :
    |tentOp H g t| ≤ kpBound p * sSup (Set.range fun s : Cube01 p ↦ |g s|) := by
  have hle : H.card ≤ p := by simpa using Finset.card_le_univ H
  have hprod : ∏ j ∈ Finset.range H.card, (1 + (Nat.choose p j : ℝ)) ≤ kpBound p := by
    rw [kpBound_def]
    exact prod_range_mono_of_one_le
      (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose p j)]) hle
  exact (abs_inductiveRemainder_le hg H.card (faceProj H t)).trans
    (mul_le_mul_of_nonneg_right hprod (sSup_range_abs_nonneg hg))

/-- Supremum bound for $\mathcal{R}_H(g)$ with constant $K_p$. -/
theorem abs_rampOp_le_kpBound_mul {p : ℕ} (H : Finset (Fin p)) {g : Cube01 p → ℝ}
    (hg : Continuous g) (t : Cube01 p) :
    |rampOp H g t| ≤ kpBound p * sSup (Set.range fun s : Cube01 p ↦ |g s|) :=
  (abs_rampOfTent_le H (tentOp H g) t).trans (abs_tentOp_le_kpBound_mul H hg (faceProj H t))

/-- Sharper dimension-independent bound $|\mathcal{T}_H(g)(\mathbf{t})| \le
2^{\#H} \sup_{\mathbf{s}} |g(\mathbf{s})|$ derived from the alternating sum formula. -/
theorem abs_tentOp_le_two_pow_card_mul {p : ℕ} (H : Finset (Fin p)) {g : Cube01 p → ℝ}
    (hg : Continuous g) (t : Cube01 p) :
    |tentOp H g t| ≤ (2 : ℝ) ^ H.card * sSup (Set.range fun s : Cube01 p ↦ |g s|) := by
  rw [tentOp_eq_altTent]
  set M := sSup (Set.range fun s : Cube01 p ↦ |g s|)
  calc |∑ S ∈ H.powerset,
          (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t)|
      ≤ ∑ S ∈ H.powerset,
          |(-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ H.powerset, M := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        have hprod0 : 0 ≤ ∏ j ∈ H \ S, (t j : ℝ) := Finset.prod_nonneg fun j _ ↦ (t j).2.1
        have hprod1 : ∏ j ∈ H \ S, (t j : ℝ) ≤ 1 := finset_prod_coe_le_one (H \ S) t
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hprod0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hprod1).trans
          (abs_le_sSup_range_abs hg (faceProj S t))
    _ = (2 : ℝ) ^ H.card * M := by
        simp

/-! ### 6. Erratum Counterexample for Literal Un-Absoluted Supremum Bound -/

/-- Counterexample showing that the literal bound $\sup_{\mathbf{t}} \mathcal{T}_H g(\mathbf{t})
\le K_p \sup_{\mathbf{t}} g(\mathbf{t})$ without absolute values fails: for $p = 2$,
$H = \{0\}$, and $g(t_0, t_1) = -t_0 t_1 (t_0 + t_1) / 2$, $g$ is continuous and vanishes on
$\partial^- C$ with $\sup g = 0$, whereas $\mathcal{T}_{\{0\}} g(1/2, 1) = 1/8 > 0$. -/
theorem not_sup_tentOp_le_without_abs :
    ¬ ∀ (p : ℕ) (H : Finset (Fin p)) (g : Cube01 p → ℝ),
      Continuous g → vanishesOnLowerBoundary g →
      sSup (Set.range (tentOp H g)) ≤ kpBound p * sSup (Set.range g) := by
  intro hall
  let g : Cube01 2 → ℝ := fun t ↦ -(t 0 : ℝ) * (t 1 : ℝ) * ((t 0 : ℝ) + (t 1 : ℝ)) / 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_low : vanishesOnLowerBoundary g := by
    rintro t ⟨j, hj⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at hj; simp [g, hj]
    · simp only [Fin.mk_one, Fin.isValue] at hj; simp [g, hj]
  have hsup_g : sSup (Set.range g) = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty g) ?_
      rintro _ ⟨t, rfl⟩
      have h0 : 0 ≤ (t 0 : ℝ) := (t 0).2.1
      have h1 : 0 ≤ (t 1 : ℝ) := (t 1).2.1
      have hnonneg : 0 ≤ (t 0 : ℝ) * (t 1 : ℝ) * ((t 0 : ℝ) + (t 1 : ℝ)) := by positivity
      dsimp [g]
      linarith
    · exact le_csSup (bddAbove_range_of_continuous hg_cont) ⟨0, by simp [g]⟩
  let t₀ : Cube01 2 := fun j ↦ if j = 0 then ⟨1 / 2, by norm_num, by norm_num⟩ else 1
  have htent_val : tentOp ({0} : Finset (Fin 2)) g t₀ = 1 / 8 := by
    rw [tentOp_eq_altTent]
    have hpow : ({0} : Finset (Fin 2)).powerset = insert ∅ {{0}} := by decide
    have hnotmem :
        (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
      simp
    rw [hpow, Finset.sum_insert hnotmem, Finset.sum_singleton]
    have hproj0 : faceProj ({0} : Finset (Fin 2)) t₀ = t₀ := by
      ext1 j; fin_cases j <;> simp [t₀]
    rw [hproj0]
    simp [g, t₀]
    norm_num
  have hbound := hall 2 ({0} : Finset (Fin 2)) g hg_cont hg_low
  rw [hsup_g, mul_zero] at hbound
  have hle : (1 / 8 : ℝ) ≤ sSup (Set.range (tentOp ({0} : Finset (Fin 2)) g)) := by
    rw [← htent_val]
    exact le_csSup (bddAbove_range_of_continuous (continuous_tentOp _ hg_cont)) ⟨t₀, rfl⟩
  linarith

/-! ### 7. $L^2$ Ramp-Tent Norm Identity -/

private theorem integral_unitInterval_coe_sq :
    ∫ x : unitInterval, (x : ℝ) ^ 2 = 1 / 3 := by
  have hmp : MeasurePreserving ((↑) : unitInterval → ℝ) volume (volume.restrict unitInterval) :=
    unitInterval.measurePreserving_coe
  have hcomp : ∫ x in unitInterval, x ^ 2 = ∫ x : unitInterval, (x : ℝ) ^ 2 := by
    rw [← hmp.map_eq, unitInterval.measurableEmbedding_coe.integral_map]
  rw [← hcomp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

/-- $L^2$ norm identity relating an $H$-ramp $R_{g_H}$ on $[0, 1]^p$ to its $H$-tent $g_H$ on
the face $C_H \cong [0, 1]^{\#H}$: $\|R_{g_H}\|_{L^2}^2 = 3^{-(p - \#H)} \|g_H\|_{L^2}^2$. -/
theorem integral_sq_rampOfTent {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ) :
    ∫ t : Cube01 p, (rampOfTent H gH t) ^ 2 =
      (1 / 3 : ℝ) ^ (p - H.card) *
        ∫ u : H → unitInterval, (gH (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1)) ^ 2 := by
  have hmp :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin p ↦ unitInterval) (fun j ↦ j ∈ H)
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p ↦ unitInterval) (fun j ↦ j ∈ H)
  have hrew := (hmp.symm.integral_comp' (g := fun t : Cube01 p ↦ (rampOfTent H gH t) ^ 2)).symm
  have hfactor : ∀ z :
        ({j : Fin p // j ∈ H} → unitInterval) × ({j : Fin p // ¬ j ∈ H} → unitInterval),
      (rampOfTent H gH (e.symm z)) ^ 2 =
        (gH (fun j ↦ if hj : j ∈ H then z.1 ⟨j, hj⟩ else 1)) ^ 2 *
          (∏ j : {j : Fin p // ¬ j ∈ H}, (z.2 j : ℝ) ^ 2) := by
    rintro ⟨u, v⟩
    have hproj : faceProj H (e.symm (u, v)) = fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1 := by
      ext1 j
      by_cases hj : j ∈ H <;> simp [e, faceProj, hj]
    have hoff : offFaceProd H (e.symm (u, v)) = ∏ j : {j : Fin p // ¬ j ∈ H}, (v j : ℝ) := by
      rw [offFaceProd_def]
      refine Finset.prod_bij (fun (j : Fin p) (hj : j ∈ Finset.univ \ H) ↦
          (⟨j, (Finset.mem_sdiff.mp hj).2⟩ : {j : Fin p // ¬ j ∈ H}))
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
      · intro j hj
        have hjH : ¬ j ∈ H := (Finset.mem_sdiff.mp hj).2
        simp [e, hjH]
    rw [rampOfTent_def, hproj, hoff, mul_pow, mul_comm, Finset.prod_pow]
  rw [hrew]
  simp_rw [hfactor]
  have hprod_int : ∫ v : {j : Fin p // ¬ j ∈ H} → unitInterval, ∏ j, (v j : ℝ) ^ 2 =
      (1 / 3 : ℝ) ^ (p - H.card) := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (fun x : unitInterval ↦ (x : ℝ) ^ 2),
      integral_unitInterval_coe_sq]
    simp [Fintype.card_subtype_compl]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun u : {j : Fin p // j ∈ H} → unitInterval ↦
        (gH (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1)) ^ 2)
      (g := fun v : {j : Fin p // ¬ j ∈ H} → unitInterval ↦ ∏ j, (v j : ℝ) ^ 2),
    hprod_int, mul_comm]
  congr 1
  generalize (Subtype.fintype fun j : Fin p ↦ j ∈ H) = inst1
  generalize Finset.Subtype.fintype H = inst2
  cases Subsingleton.elim inst1 inst2
  rfl

/-- Equivalent multiplicative form $3^{p - \#H} \|R_{g_H}\|_{L^2(C)}^2 = \|g_H\|_{L^2(C_H)}^2$
of the $L^2$ ramp-tent norm identity. -/
theorem three_pow_mul_integral_sq_rampOfTent {p : ℕ} (H : Finset (Fin p)) (gH : Cube01 p → ℝ) :
    (3 : ℝ) ^ (p - H.card) * ∫ t : Cube01 p, (rampOfTent H gH t) ^ 2 =
      ∫ u : H → unitInterval, (gH (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1)) ^ 2 := by
  rw [integral_sq_rampOfTent, ← mul_assoc, ← mul_pow]
  norm_num

end Papers.arxiv_2509_06134
