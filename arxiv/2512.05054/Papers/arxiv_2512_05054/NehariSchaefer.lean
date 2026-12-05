module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Hybrid
   Nehari-Schauder type fixed point results and applications", arXiv:2512.05054,
   https://arxiv.org/abs/2512.05054. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05054.NehariSchauder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Hybrid Nehari--Schauder and Nehari--Schaefer Fixed-Point Theorems (Part II: Sections 2.2--2.3)

This module formalizes Sections 2.2 and 2.3 of *Hybrid Nehari-Schauder type fixed point results
and applications* (`arXiv:2512.05054`), building on `Papers.arxiv_2512_05054.NehariSchauder`:
- **Section 2.2 (Single-equation corollary and Hilbert-space Nehari manifold)**:
  single-equation Nehari fixed-point theorem (`exists_fixedPoint_nehariCone`), the Hilbert-space
  functional $\mathcal{F}(\tilde{u}, u) = \langle u - \tilde{u}, u \rangle_{\mathbb{R}}$
  (`hilbertNehariFunctional`), exact recovery of the classical Nehari manifold
  $\mathcal{N}_K = \{u \in K \setminus \{0\} : \langle dE(u), u \rangle_{\mathbb{R}} = 0\}$
  (`hilbertNehariSet_eq_classicalNehariManifold`), the Riesz-gradient formulation
  (`hilbertGradient`, `hasFDerivAt_hilbertGradient`, `exists_criticalPoint_nehariHilbert`), and
  the continuous linear embedding functional (`embeddedHilbertFunctional`).
- **Section 2.3 (Nehari--Schaefer fixed-point theorem)**:
  the hybrid Nehari--Schaefer theorem (`exists_fixedPoint_nehariSchaefer`) combining Nehari-type
  conditions on $T_1$ with a Leray--Schauder boundary condition on $T_2$ over a closed ball
  $\overline{B}_R(0)$ via radial retraction.
- **Non-vacuity witnesses**:
  explicit non-degenerate witnesses (`exists_witness_nehariSchauder`,
  `exists_witness_nehariCone`, `exists_witness_criticalPoint_nehariHilbert`,
  `exists_witness_nehariSchaefer`) verifying joint satisfiability of all hypotheses of the main
  theorems.

## Source correspondence

Corresponds to Sections 2.2 and 2.3 of `bjourdoc.tex`:
- Section 2.2 (`\subsection{Nehari type fixed point theorem}`):
  - Single-equation `Corollary`: `HasUniqueConeNehariScale`, `coneNehariScale`,
    `HasConeSphereScaleBounds`, `exists_fixedPoint_nehariCone`,
    `exists_nontrivial_fixedPoint_nehariCone`.
  - Hilbert-space Nehari manifold recovery (`\eqref{T particular}`--`\eqref{N_k}`):
    `hilbertNehariFunctional`, `classicalNehariManifold`,
    `hilbertNehariSet_eq_classicalNehariManifold`, `hilbertGradient`,
    `hasFDerivAt_hilbertGradient`, `exists_criticalPoint_nehariHilbert`.
  - Continuous embedding `Remark`: `embeddedHilbertFunctional`,
    `continuous_embeddedHilbertFunctional`, `hasScalingZeroProperty_embeddedHilbertFunctional`.
- Section 2.3 (`\subsection{Nehari-Schaefer fixed point theorem}`):
  - `Theorem \ref{t2}`: `exists_fixedPoint_nehariSchaefer` and
    `exists_fixedPoint_nehariBoundary_nehariSchaefer`. (Condition `(a3)` in the source writes
    $S_{K_1}^1 \times D$ for $S_{K_1}^1 \times B_R$, and the final line of the proof writes `(a1)`
    for the Leray--Schauder boundary condition.)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05054

open Bornology Filter Metric Set Topology

/-! ### Section 2.2: Single-equation corollary and Hilbert-space Nehari manifold -/

section SingleEquationAndHilbert

/-- Single-equation uniqueness-and-existence condition `(c1)` for the positive scaling factor
$s(u) > 0$ solving $\mathcal{F}(T(s(u) u), s(u) u) = 0$ on $K \setminus \{0\}$. -/
def HasUniqueConeNehariScale {X : Type*} [Zero X] [SMul ℝ X] (K : Set X) (F : X × X → ℝ)
    (T : X → X) : Prop :=
  ∀ u ∈ K, u ≠ (0 : X) → ∃! s : ℝ, 0 < s ∧ F (T (s • u), s • u) = 0

/-- Definitional equality expanding `HasUniqueConeNehariScale`. -/
lemma hasUniqueConeNehariScale_def {X : Type*} [Zero X] [SMul ℝ X] (K : Set X)
    (F : X × X → ℝ) (T : X → X) :
    HasUniqueConeNehariScale K F T =
      (∀ u ∈ K, u ≠ (0 : X) → ∃! s : ℝ, 0 < s ∧ F (T (s • u), s • u) = 0) := rfl

/-- Equivalence characterizing `HasUniqueConeNehariScale`. -/
@[simp, grind =]
lemma hasUniqueConeNehariScale_iff {X : Type*} [Zero X] [SMul ℝ X] {K : Set X}
    {F : X × X → ℝ} {T : X → X} :
    HasUniqueConeNehariScale K F T ↔
      ∀ u ∈ K, u ≠ (0 : X) → ∃! s : ℝ, 0 < s ∧ F (T (s • u), s • u) = 0 := Iff.rfl

/-- Single-equation radial scaling factor $s(u) > 0$ solving $\mathcal{F}(T(s u), s u) = 0$
when it exists, and $0$ otherwise. -/
noncomputable def coneNehariScale {X : Type*} [SMul ℝ X] (F : X × X → ℝ) (T : X → X)
    (u : X) : ℝ :=
  nehariScale F (fun p : X × ℝ ↦ T p.1) u (0 : ℝ)

/-- Definitional equality expanding `coneNehariScale`. -/
lemma coneNehariScale_def {X : Type*} [SMul ℝ X] (F : X × X → ℝ) (T : X → X) (u : X) :
    coneNehariScale F T u = nehariScale F (fun p : X × ℝ ↦ T p.1) u (0 : ℝ) := rfl

/-- Product reduction for `HasUniqueConeNehariScale`. -/
lemma hasUniqueConeNehariScale_iff_prod {X : Type*} [Zero X] [SMul ℝ X] {K : Set X}
    {F : X × X → ℝ} {T : X → X} :
    HasUniqueConeNehariScale K F T ↔
      HasUniqueNehariScale K {(0 : ℝ)} F (fun p : X × ℝ ↦ T p.1) := by
  constructor
  · intro h u hu hu0 v hv
    rw [mem_singleton_iff] at hv
    exact h u hu hu0
  · intro h u hu hu0
    exact h u hu hu0 0 rfl

/-- Positivity of `coneNehariScale` on $K \setminus \{0\}$. -/
lemma coneNehariScale_pos {X : Type*} [Zero X] [SMul ℝ X] {K : Set X} {F : X × X → ℝ}
    {T : X → X} (hc1 : HasUniqueConeNehariScale K F T) {u : X} (hu : u ∈ K) (hu0 : u ≠ 0) :
    0 < coneNehariScale F T u :=
  nehariScale_pos (hasUniqueConeNehariScale_iff_prod.1 hc1) hu hu0 (mem_singleton (0 : ℝ))

/-- Defining equation $\mathcal{F}(T(s(u) u), s(u) u) = 0$ for `coneNehariScale`. -/
lemma coneNehariScale_spec {X : Type*} [Zero X] [SMul ℝ X] {K : Set X} {F : X × X → ℝ}
    {T : X → X} (hc1 : HasUniqueConeNehariScale K F T) {u : X} (hu : u ∈ K) (hu0 : u ≠ 0) :
    F (T (coneNehariScale F T u • u), coneNehariScale F T u • u) = 0 :=
  nehariScale_spec (hasUniqueConeNehariScale_iff_prod.1 hc1) hu hu0 (mem_singleton (0 : ℝ))

/-- Uniqueness characterization for `coneNehariScale`. -/
lemma eq_coneNehariScale_of_pos_of_zero {X : Type*} [Zero X] [SMul ℝ X] {K : Set X}
    {F : X × X → ℝ} {T : X → X} (hc1 : HasUniqueConeNehariScale K F T) {u : X} (hu : u ∈ K)
    (hu0 : u ≠ 0) {s : ℝ} (hs : 0 < s) (hF : F (T (s • u), s • u) = 0) :
    s = coneNehariScale F T u :=
  eq_nehariScale_of_pos_of_zero (hasUniqueConeNehariScale_iff_prod.1 hc1) hu hu0
    (mem_singleton (0 : ℝ)) hs hF

/-- Equivalence characterizing `coneNehariScale F T u = s` for $s > 0$. -/
lemma coneNehariScale_eq_iff {X : Type*} [Zero X] [SMul ℝ X] {K : Set X} {F : X × X → ℝ}
    {T : X → X} (hc1 : HasUniqueConeNehariScale K F T) {u : X} (hu : u ∈ K) (hu0 : u ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    coneNehariScale F T u = s ↔ F (T (s • u), s • u) = 0 :=
  nehariScale_eq_iff (hasUniqueConeNehariScale_iff_prod.1 hc1) hu hu0
    (mem_singleton (0 : ℝ)) hs

/-- Single-equation sphere scale bounds condition `(c2)` on $S_K^1$ with guarded infimum and
supremum. -/
def HasConeSphereScaleBounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (F : X × X → ℝ) (T : X → X) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ m < M ∧
    (coneUnitSphere K).Nonempty ∧
    BddBelow (coneNehariScale F T '' coneUnitSphere K) ∧
    BddAbove (coneNehariScale F T '' coneUnitSphere K) ∧
    m < sInf (coneNehariScale F T '' coneUnitSphere K) ∧
    sSup (coneNehariScale F T '' coneUnitSphere K) < M

/-- Definitional equality expanding `HasConeSphereScaleBounds`. -/
lemma hasConeSphereScaleBounds_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (F : X × X → ℝ) (T : X → X) :
    HasConeSphereScaleBounds K F T =
      (∃ m M : ℝ, 0 < m ∧ m < M ∧
        (coneUnitSphere K).Nonempty ∧
        BddBelow (coneNehariScale F T '' coneUnitSphere K) ∧
        BddAbove (coneNehariScale F T '' coneUnitSphere K) ∧
        m < sInf (coneNehariScale F T '' coneUnitSphere K) ∧
        sSup (coneNehariScale F T '' coneUnitSphere K) < M) := rfl

/-- Equivalence characterizing `HasConeSphereScaleBounds`. -/
@[simp, grind =]
lemma hasConeSphereScaleBounds_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {F : X × X → ℝ} {T : X → X} :
    HasConeSphereScaleBounds K F T ↔
      ∃ m M : ℝ, 0 < m ∧ m < M ∧
        (coneUnitSphere K).Nonempty ∧
        BddBelow (coneNehariScale F T '' coneUnitSphere K) ∧
        BddAbove (coneNehariScale F T '' coneUnitSphere K) ∧
        m < sInf (coneNehariScale F T '' coneUnitSphere K) ∧
        sSup (coneNehariScale F T '' coneUnitSphere K) < M := Iff.rfl

private lemma hasConeSphereScaleBounds_iff_prod {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set X} {F : X × X → ℝ} {T : X → X} :
    HasConeSphereScaleBounds K F T ↔
      HasSphereScaleBounds K {(0 : ℝ)} F (fun p : X × ℝ ↦ T p.1) := by
  have himg : (fun p : X × ℝ ↦ nehariScale F (fun q : X × ℝ ↦ T q.1) p.1 p.2) ''
      (coneUnitSphere K ×ˢ {(0 : ℝ)}) = coneNehariScale F T '' coneUnitSphere K := by
    ext y
    simp only [mem_image, mem_prod, mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, 0, ⟨hu, rfl⟩, rfl⟩
  have hne : (coneUnitSphere K ×ˢ {(0 : ℝ)}).Nonempty ↔ (coneUnitSphere K).Nonempty := by
    simp [Set.Nonempty]
  rw [hasConeSphereScaleBounds_iff, hasSphereScaleBounds_iff, himg, hne]

/-- Equivalence between `HasConeSphereScaleBounds` and uniform closed bounds $[a, b] \subset
(m, M)$ on $S_K^1$ when $S_K^1$ is nonempty. -/
theorem hasConeSphereScaleBounds_iff_exists_closed_bounds {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set X} {F : X × X → ℝ} {T : X → X}
    (hne : (coneUnitSphere K).Nonempty) :
    HasConeSphereScaleBounds K F T ↔
      ∃ m M a b : ℝ, 0 < m ∧ m < a ∧ b < M ∧
        ∀ u ∈ coneUnitSphere K, a ≤ coneNehariScale F T u ∧ coneNehariScale F T u ≤ b := by
  have hne' : (coneUnitSphere K ×ˢ {(0 : ℝ)}).Nonempty := hne.prod (singleton_nonempty 0)
  rw [hasConeSphereScaleBounds_iff_prod, hasSphereScaleBounds_iff_exists_closed_bounds hne']
  constructor
  · rintro ⟨m, M, a, b, hm, hma, hbM, hbd⟩
    exact ⟨m, M, a, b, hm, hma, hbM, fun u hu ↦ hbd u hu 0 rfl⟩
  · rintro ⟨m, M, a, b, hm, hma, hbM, hbd⟩
    refine ⟨m, M, a, b, hm, hma, hbM, fun u hu v hv ↦ ?_⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact hbd u hu

/-- Sufficient condition for `HasConeSphereScaleBounds` from uniform positive closed bounds
$0 < a \le s(u) \le b$ on $S_K^1$. -/
lemma hasConeSphereScaleBounds_of_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {F : X × X → ℝ} {T : X → X} (hne : (coneUnitSphere K).Nonempty) {a b : ℝ}
    (ha : 0 < a)
    (hb : ∀ u ∈ coneUnitSphere K, a ≤ coneNehariScale F T u ∧ coneNehariScale F T u ≤ b) :
    HasConeSphereScaleBounds K F T :=
  (hasConeSphereScaleBounds_iff_exists_closed_bounds hne).2
    ⟨a / 2, b + 1, a, b, half_pos ha, half_lt_self ha, lt_add_one b, hb⟩

/-- **Single-equation Nehari fixed-point corollary**: if $T : K \to K$ is completely continuous
on a non-degenerate cone $K$, $\mathcal{F} : K \times K \to \mathbb{R}$ is continuous with the
scaling-zero property, and `(c1)-(c2)` hold, then $T$ admits a fixed point $u \in K$ with either
$u = 0$ or $s(u) = 1$; if $T(0) \ne 0$, then $u \ne 0$ and $s(u) = 1$. -/
theorem exists_fixedPoint_nehariCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {T : X → X} {F : X × X → ℝ} (hK : IsNondegenerateCone K)
    (hT_cc : FixedPoint.IsCompletelyContinuousOn T K) (hT_maps : MapsTo T K K)
    (hF_cont : ContinuousOn F (K ×ˢ K)) (hF_prop : HasScalingZeroProperty K F)
    (hc1 : HasUniqueConeNehariScale K F T) (hc2 : HasConeSphereScaleBounds K F T) :
    ∃ u ∈ K, T u = u ∧ (u = 0 ∨ (u ≠ 0 ∧ coneNehariScale F T u = 1)) ∧
      (T 0 ≠ 0 → u ≠ 0 ∧ coneNehariScale F T u = 1) := by
  let D : Set ℝ := {(0 : ℝ)}
  let T₁ : X × ℝ → X := fun p ↦ T p.1
  let T₂ : X × ℝ → ℝ := fun _ ↦ 0
  have hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K ×ˢ D) := by
    refine ⟨hT_cc.continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1),
      fun B hB hBb ↦ ?_⟩
    have hB₁ : Prod.fst '' B ⊆ K := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hB hp).1
    have hB₁_bdd : Bornology.IsBounded (Prod.fst '' B) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hBb
      exact isBounded_iff_forall_norm_le.2
        ⟨C, fun x ⟨p, hp, hpx⟩ ↦ hpx ▸ (norm_fst_le p).trans (hC p hp)⟩
    have himg : T₁ '' B = T '' (Prod.fst '' B) := by
      rw [image_image]
    rw [himg]
    exact hT_cc.isCompact_closure_image hB₁ hB₁_bdd
  have hT₂_cc : FixedPoint.IsCompletelyContinuousOn T₂ (K ×ˢ D) := by
    refine ⟨continuousOn_const, fun B _ _ ↦ ?_⟩
    by_cases hB : B.Nonempty
    · have himg : T₂ '' B = {(0 : ℝ)} := by
        ext y
        simp only [T₂, mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨_, -, rfl⟩; rfl
        · rintro rfl; obtain ⟨p, hp⟩ := hB; exact ⟨p, hp, rfl⟩
      rw [himg, isClosed_singleton.closure_eq]
      exact isCompact_singleton
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      simp [hB]
  obtain ⟨u, hu, v, -, hT₁, -, hbranch, hno0⟩ := exists_fixedPoint_nehariSchauder hK
    (singleton_nonempty (0 : ℝ)) isBounded_singleton isClosed_singleton (convex_singleton 0)
    (isCompletelyContinuousOn_prodMk hT₁_cc hT₂_cc) (fun p hp ↦ hT_maps hp.1)
    (fun _ _ ↦ mem_singleton 0) hF_cont hF_prop (hasUniqueConeNehariScale_iff_prod.1 hc1)
    (hasConeSphereScaleBounds_iff_prod.1 hc2)
  refine ⟨u, hu, hT₁, ?_, fun hT0 ↦ ?_⟩
  · rcases hbranch with rfl | hub
    · exact Or.inl rfl
    · right
      rw [mem_nehariBoundary_iff] at hub
      exact ⟨hub.2.1, hub.2.2.2⟩
  · have hno0' : ∀ v' ∈ D, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v' := fun _ _ ↦ Or.inl hT0
    have hub := hno0 hno0'
    rw [mem_nehariBoundary_iff] at hub
    exact ⟨hub.2.1, hub.2.2.2⟩

/-- Nontrivial localization form of the single-equation Nehari fixed-point theorem when
$T(0) \ne 0$. -/
theorem exists_nontrivial_fixedPoint_nehariCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set X} {T : X → X} {F : X × X → ℝ} (hK : IsNondegenerateCone K)
    (hT_cc : FixedPoint.IsCompletelyContinuousOn T K) (hT_maps : MapsTo T K K)
    (hF_cont : ContinuousOn F (K ×ˢ K)) (hF_prop : HasScalingZeroProperty K F)
    (hc1 : HasUniqueConeNehariScale K F T) (hc2 : HasConeSphereScaleBounds K F T)
    (hT0 : T 0 ≠ 0) :
    ∃ u ∈ K, u ≠ 0 ∧ T u = u ∧ coneNehariScale F T u = 1 := by
  obtain ⟨u, hu, hTu, -, hloc⟩ :=
    exists_fixedPoint_nehariCone hK hT_cc hT_maps hF_cont hF_prop hc1 hc2
  exact ⟨u, hu, (hloc hT0).1, hTu, (hloc hT0).2⟩

/-- Variational Hilbert-space functional $\mathcal{F}(\tilde{u}, u) := \langle u - \tilde{u},
u \rangle_{\mathbb{R}}$ on a real inner product space $H$. -/
def hilbertNehariFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H × H → ℝ :=
  fun p ↦ @inner ℝ H _ (p.2 - p.1) p.2

/-- Definitional equality expanding `hilbertNehariFunctional`. -/
lemma hilbertNehariFunctional_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (hilbertNehariFunctional : H × H → ℝ) = fun p ↦ @inner ℝ H _ (p.2 - p.1) p.2 := rfl

/-- Evaluation formula for `hilbertNehariFunctional`. -/
@[simp, grind =]
lemma hilbertNehariFunctional_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u' u : H) :
    hilbertNehariFunctional (u', u) = @inner ℝ H _ (u - u') u := rfl

/-- Global continuity of `hilbertNehariFunctional` on $H \times H$. -/
theorem continuous_hilbertNehariFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    Continuous (hilbertNehariFunctional (H := H)) :=
  (continuous_snd.sub continuous_fst).inner continuous_snd

/-- `hilbertNehariFunctional` satisfies `HasScalingZeroProperty` on every subset $K \subseteq H$. -/
theorem hasScalingZeroProperty_hilbertNehariFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Set H) :
    HasScalingZeroProperty K hilbertNehariFunctional := by
  intro u _ hu0 lam hlam
  have hsub : u - lam • u = (1 - lam) • u := by rw [sub_smul, one_smul]
  rw [hilbertNehariFunctional_apply, hsub, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  simp only [hu0, or_false, sub_eq_zero]
  exact eq_comm

/-- Classical Nehari manifold $\mathcal{N}_K = \{u \in K \setminus \{0\} :
\langle dE(u), u \rangle_{\mathbb{R}} = 0\}$ relative to a cone $K \subseteq H$ and a vector
field $dE : H \to H$. -/
def classicalNehariManifold {H : Type*} [Zero H] [Inner ℝ H] (K : Set H) (dE : H → H) :
    Set H :=
  {u : H | u ∈ K ∧ u ≠ 0 ∧ @inner ℝ H _ (dE u) u = 0}

/-- Definitional equality expanding `classicalNehariManifold`. -/
lemma classicalNehariManifold_def {H : Type*} [Zero H] [Inner ℝ H] (K : Set H) (dE : H → H) :
    classicalNehariManifold K dE = {u : H | u ∈ K ∧ u ≠ 0 ∧ @inner ℝ H _ (dE u) u = 0} := rfl

/-- Membership characterization for `classicalNehariManifold`. -/
@[simp, grind =]
lemma mem_classicalNehariManifold_iff {H : Type*} [Zero H] [Inner ℝ H] {K : Set H}
    {dE : H → H} {u : H} :
    u ∈ classicalNehariManifold K dE ↔ u ∈ K ∧ u ≠ 0 ∧ @inner ℝ H _ (dE u) u = 0 := Iff.rfl

/-- Algebraic identity $\mathcal{F}(u - dE(u), u) = \langle dE(u), u \rangle_{\mathbb{R}}$. -/
lemma hilbertNehariFunctional_sub_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (dE : H → H) (u : H) :
    hilbertNehariFunctional (u - dE u, u) = @inner ℝ H _ (dE u) u := by
  simp only [hilbertNehariFunctional_apply, sub_sub_cancel]

/-- Equivalence between $s(u) = 1$ (for $u \in K \setminus \{0\}$) and membership in
`classicalNehariManifold K dE` when $T(u) = u - dE(u)$ and `(c1)` holds. -/
theorem coneNehariScale_eq_one_iff_mem_classicalNehariManifold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {dE : H → H}
    (hc1 : HasUniqueConeNehariScale K hilbertNehariFunctional (fun u ↦ u - dE u))
    {u : H} (hu : u ∈ K) (hu0 : u ≠ 0) :
    coneNehariScale hilbertNehariFunctional (fun u ↦ u - dE u) u = 1 ↔
      u ∈ classicalNehariManifold K dE := by
  rw [coneNehariScale_eq_iff hc1 hu hu0 one_pos, one_smul, hilbertNehariFunctional_sub_apply]
  exact ⟨fun h ↦ ⟨hu, hu0, h⟩, fun h ↦ h.2.2⟩

/-- Exact recovery of the classical Nehari manifold: for $T(u) = u - dE(u)$ on a real inner
product space $H$ under `(c1)`, the Nehari boundary projection equals
`classicalNehariManifold K dE`. -/
theorem hilbertNehariSet_eq_classicalNehariManifold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {dE : H → H}
    (hc1 : HasUniqueConeNehariScale K hilbertNehariFunctional (fun u ↦ u - dE u)) :
    Prod.fst '' nehariBoundary K {(0 : ℝ)} hilbertNehariFunctional (fun p : H × ℝ ↦ p.1 - dE p.1) =
      classicalNehariManifold K dE := by
  ext u
  rw [nehariBoundary_eq_zero_locus (hasUniqueConeNehariScale_iff_prod.1 hc1)]
  simp only [mem_image, mem_ofPred_eq, mem_singleton_iff, Prod.exists,
    hilbertNehariFunctional_sub_apply, mem_classicalNehariManifold_iff]
  constructor
  · rintro ⟨u', v', ⟨hu', hu'0, rfl, hzero⟩, rfl⟩
    exact ⟨hu', hu'0, hzero⟩
  · rintro ⟨hu, hu0, hzero⟩
    exact ⟨u, 0, ⟨hu, hu0, rfl, hzero⟩, rfl⟩

/-- Riesz gradient $\nabla E(u) \in H$ of a scalar functional $E : H \to \mathbb{R}$ on a real
Hilbert space $H$, defined via `InnerProductSpace.toDual ℝ H` applied to `fderiv ℝ E u`. When
$E$ is differentiable at $u$ (in particular when $E$ is $C^1$, as in
`exists_criticalPoint_nehariHilbert`), this is the genuine Riesz representative of the Fréchet
derivative of $E$ at $u$; at non-differentiable points it defaults to $0$ via Mathlib's
totalized `fderiv`. -/
noncomputable def hilbertGradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (E : H → ℝ) (u : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ E u)

/-- Definitional equality expanding `hilbertGradient`. -/
lemma hilbertGradient_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (E : H → ℝ) (u : H) :
    hilbertGradient E u = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ E u) := rfl

/-- Riesz pairing identity $\langle \nabla E(u), w \rangle_{\mathbb{R}} = DE(u)(w)$. -/
@[simp, grind =]
lemma inner_hilbertGradient_eq_fderiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (E : H → ℝ) (u w : H) :
    @inner ℝ H _ (hilbertGradient E u) w = fderiv ℝ E u w := by
  rw [hilbertGradient, InnerProductSpace.toDual_symm_apply]

/-- When $E : H \to \mathbb{R}$ is differentiable at $u$, its genuine Fréchet derivative at $u$
is represented via the Riesz isomorphism by `hilbertGradient E u`. -/
lemma hasFDerivAt_hilbertGradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {E : H → ℝ} {u : H} (hE : DifferentiableAt ℝ E u) :
    HasFDerivAt E (InnerProductSpace.toDual ℝ H (hilbertGradient E u)) u := by
  rw [hilbertGradient, (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  exact hE.hasFDerivAt

/-- Evaluation formula $\mathcal{F}(u - \nabla E(u), u) = DE(u)(u)$ for the Riesz gradient. -/
lemma hilbertNehariFunctional_sub_hilbertGradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (E : H → ℝ) (u : H) :
    hilbertNehariFunctional (u - hilbertGradient E u, u) = fderiv ℝ E u u := by
  rw [hilbertNehariFunctional_sub_apply, inner_hilbertGradient_eq_fderiv]

/-- Characterization of `classicalNehariManifold K (hilbertGradient E)` in terms of the
Fréchet derivative `fderiv ℝ E u u = 0`. When $E : H \to \mathbb{R}$ is differentiable (in
particular $C^1$), `fderiv ℝ E u` is the genuine Fréchet derivative of $E$ at $u$ and
`hilbertGradient E u` is its Riesz gradient. -/
theorem classicalNehariManifold_hilbertGradient_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Set H) (E : H → ℝ) :
    classicalNehariManifold K (hilbertGradient E) =
      {u : H | u ∈ K ∧ u ≠ 0 ∧ fderiv ℝ E u u = 0} := by
  ext u
  simp only [mem_classicalNehariManifold_iff, inner_hilbertGradient_eq_fderiv, mem_ofPred_eq]

/-- **Hilbert-space Nehari critical point theorem**: for a real Hilbert space $H$, a
non-degenerate cone $K \subseteq H$, and a $C^1$ functional $E : H \to \mathbb{R}$
(`ContDiff ℝ 1 E`) such that $T(u) = u - \nabla E(u)$ is completely continuous on $K$ with
$T(K) \subseteq K$ and satisfies `(c1)-(c2)` with respect to `hilbertNehariFunctional`, $E$
admits a genuine critical point $u \in K$ (`HasFDerivAt E 0 u` and `fderiv ℝ E u = 0`) with
either $u = 0$ or $u \in \mathcal{N}_K$; if $DE(0) \ne 0$, then $u \in \mathcal{N}_K$. -/
theorem exists_criticalPoint_nehariHilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {E : H → ℝ}
    (hK : IsNondegenerateCone K) (hE : ContDiff ℝ 1 E)
    (hT_cc : FixedPoint.IsCompletelyContinuousOn (fun u ↦ u - hilbertGradient E u) K)
    (hT_maps : MapsTo (fun u ↦ u - hilbertGradient E u) K K)
    (hc1 : HasUniqueConeNehariScale K hilbertNehariFunctional (fun u ↦ u - hilbertGradient E u))
    (hc2 : HasConeSphereScaleBounds K hilbertNehariFunctional (fun u ↦ u - hilbertGradient E u)) :
    ∃ u ∈ K, HasFDerivAt E (0 : H →L[ℝ] ℝ) u ∧ fderiv ℝ E u = 0 ∧
      (u = 0 ∨ u ∈ classicalNehariManifold K (hilbertGradient E)) ∧
      (fderiv ℝ E 0 ≠ 0 → u ∈ classicalNehariManifold K (hilbertGradient E)) := by
  let T : H → H := fun u ↦ u - hilbertGradient E u
  obtain ⟨u, hu, hTu, hbranch, hno0⟩ := exists_fixedPoint_nehariCone hK hT_cc hT_maps
    continuous_hilbertNehariFunctional.continuousOn
    (hasScalingZeroProperty_hilbertNehariFunctional K) hc1 hc2
  have hfix_iff : ∀ w : H, T w = w ↔ fderiv ℝ E w = 0 := fun w ↦ by
    change w - hilbertGradient E w = w ↔ fderiv ℝ E w = 0
    rw [sub_eq_self, hilbertGradient, (InnerProductSpace.toDual ℝ H).symm.map_eq_zero_iff]
  have hfderiv : fderiv ℝ E u = 0 := (hfix_iff u).1 hTu
  have hhas : HasFDerivAt E (0 : H →L[ℝ] ℝ) u :=
    hfderiv ▸ (hE.differentiable_one u).hasFDerivAt
  refine ⟨u, hu, hhas, hfderiv, ?_, fun h0 ↦ ?_⟩
  · rcases hbranch with rfl | ⟨hu0, hs1⟩
    · exact Or.inl rfl
    · exact Or.inr ((coneNehariScale_eq_one_iff_mem_classicalNehariManifold hc1 hu hu0).1 hs1)
  · have hT0 : T 0 ≠ 0 := by
      intro h0_eq
      exact h0 ((hfix_iff 0).1 (by simpa [T] using h0_eq))
    obtain ⟨hu0, hs1⟩ := hno0 hT0
    exact (coneNehariScale_eq_one_iff_mem_classicalNehariManifold hc1 hu hu0).1 hs1

/-- Nehari-type functional $\mathcal{F}(\tilde{u}, u) := \langle \iota u - \iota \tilde{u},
\iota u \rangle_H$ induced by a continuous linear embedding $\iota : X \toL[\mathbb{R}] H$ of a
real normed space into a real inner product space $H$. -/
def embeddedHilbertFunctional {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : X →L[ℝ] H) : X × X → ℝ :=
  fun p ↦ @inner ℝ H _ (ι p.2 - ι p.1) (ι p.2)

/-- Definitional equality expanding `embeddedHilbertFunctional`. -/
lemma embeddedHilbertFunctional_def {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : X →L[ℝ] H) :
    embeddedHilbertFunctional ι = fun p ↦ @inner ℝ H _ (ι p.2 - ι p.1) (ι p.2) := rfl

/-- Evaluation formula for `embeddedHilbertFunctional`. -/
@[simp, grind =]
lemma embeddedHilbertFunctional_apply {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : X →L[ℝ] H) (u' u : X) :
    embeddedHilbertFunctional ι (u', u) = @inner ℝ H _ (ι u - ι u') (ι u) := rfl

/-- Continuity of `embeddedHilbertFunctional ι`. -/
theorem continuous_embeddedHilbertFunctional {X H : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : X →L[ℝ] H) :
    Continuous (embeddedHilbertFunctional ι) :=
  ((ι.continuous.comp continuous_snd).sub (ι.continuous.comp continuous_fst)).inner
    (ι.continuous.comp continuous_snd)

/-- For any injective continuous linear map $\iota : X \toL[\mathbb{R}] H$,
`embeddedHilbertFunctional ι` satisfies `HasScalingZeroProperty` on every subset $K \subseteq X$. -/
theorem hasScalingZeroProperty_embeddedHilbertFunctional {X H : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : X →L[ℝ] H}
    (hι : Function.Injective ι) (K : Set X) :
    HasScalingZeroProperty K (embeddedHilbertFunctional ι) := by
  intro u _ hu0 lam hlam
  have hιu0 : ι u ≠ 0 := fun hzero ↦ hu0 (hι (hzero.trans ι.map_zero.symm))
  have hsub : ι u - ι (lam • u) = (1 - lam) • ι u := by
    rw [ι.map_smul, sub_smul, one_smul]
  rw [embeddedHilbertFunctional_apply, hsub, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  simp only [hιu0, or_false, sub_eq_zero]
  exact eq_comm

end SingleEquationAndHilbert

/-! ### Section 2.3: Nehari--Schaefer fixed-point theorem -/

section NehariSchaefer

private lemma isCompletelyContinuousOn_comp_radialRetraction {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {R R' : ℝ} (hR : 0 < R)
    {T₁ : X₁ × X₂ → X₁} {T₂ : X₁ × X₂ → X₂}
    (hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ Set.univ))
    (hT₂_cc : FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ Metric.closedBall (0 : X₂) R)) :
    FixedPoint.IsCompletelyContinuousOn
      (fun p : X₁ × X₂ ↦
        (T₁ (p.1, TauCeti.radialRetraction R p.2), T₂ (p.1, TauCeti.radialRetraction R p.2)))
      (K₁ ×ˢ Metric.closedBall (0 : X₂) R') := by
  let φ : X₁ × X₂ → X₁ × X₂ := fun p ↦ (p.1, TauCeti.radialRetraction R p.2)
  have hφ_cont : Continuous φ :=
    continuous_fst.prodMk
      ((TauCeti.lipschitzWith_radialRetraction hR.le).continuous.comp continuous_snd)
  have hφ_maps : MapsTo φ (K₁ ×ˢ Metric.closedBall (0 : X₂) R')
      (K₁ ×ˢ Metric.closedBall (0 : X₂) R) := fun p hp ↦
    ⟨hp.1, TauCeti.radialRetraction_mem_closedBall hR.le p.2⟩
  have hφ_bdd : ∀ B ⊆ K₁ ×ˢ Metric.closedBall (0 : X₂) R', Bornology.IsBounded B →
      Bornology.IsBounded (φ '' B) := fun B _ hBb ↦ by
    have hB₁_bdd : Bornology.IsBounded (Prod.fst '' B) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hBb
      exact isBounded_iff_forall_norm_le.2
        ⟨C, fun x ⟨p, hp, hpx⟩ ↦ hpx ▸ (norm_fst_le p).trans (hC p hp)⟩
    have hprod_bdd : Bornology.IsBounded ((Prod.fst '' B) ×ˢ Metric.closedBall (0 : X₂) R) :=
      hB₁_bdd.prod (isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : X₂) R))
    refine hprod_bdd.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, TauCeti.radialRetraction_mem_closedBall hR.le p.2⟩
  have h₁ : FixedPoint.IsCompletelyContinuousOn (T₁ ∘ φ)
      (K₁ ×ˢ Metric.closedBall (0 : X₂) R') := by
    refine ⟨hT₁_cc.continuousOn.comp hφ_cont.continuousOn (fun p hp ↦ ⟨(hφ_maps hp).1, trivial⟩),
      fun B hB hBb ↦ ?_⟩
    rw [image_comp]
    exact hT₁_cc.isCompact_closure_image
      (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ⟨(hφ_maps (hB hp)).1, trivial⟩) (hφ_bdd B hB hBb)
  have h₂ : FixedPoint.IsCompletelyContinuousOn (T₂ ∘ φ)
      (K₁ ×ˢ Metric.closedBall (0 : X₂) R') := by
    refine ⟨hT₂_cc.continuousOn.comp hφ_cont.continuousOn hφ_maps, fun B hB hBb ↦ ?_⟩
    rw [image_comp]
    exact hT₂_cc.isCompact_closure_image (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hφ_maps (hB hp))
      (hφ_bdd B hB hBb)
  exact isCompletelyContinuousOn_prodMk h₁ h₂

/-- **Nehari--Schaefer fixed-point theorem**: let $K_1 \subseteq X_1$ be a non-degenerate cone
and $B_R = \overline{B}_R(0) \subseteq X_2$ ($R > 0$) in real normed spaces. Suppose
$T_1 : K_1 \times X_2 \to K_1$ and $T_2 : K_1 \times B_R \to X_2$ are completely continuous,
$\mathcal{F} : K_1 \times K_1 \to \mathbb{R}$ is continuous with the scaling-zero property,
`(a1)` $T_2(K_1 \times B_R)$ is bounded, `(a2)-(a3)` hold on $B_R$, and the Leray--Schauder
boundary condition $v \ne \lambda T_2(u, v)$ holds for all $u \in K_1$, $v \in \partial B_R$, and
$\lambda \in (0, 1)$. Then $(T_1, T_2)$ has a fixed point $(u, v) \in K_1 \times B_R$ with either
$u = 0$ or $(u, v) \in U_b$. -/
theorem exists_fixedPoint_nehariSchaefer {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {R : ℝ} (hR : 0 < R) {T₁ : X₁ × X₂ → X₁} {T₂ : X₁ × X₂ → X₂}
    {F : X₁ × X₁ → ℝ} (hK₁ : IsNondegenerateCone K₁)
    (hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ Set.univ))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ Set.univ) K₁)
    (hT₂_cc : FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ Metric.closedBall (0 : X₂) R))
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (hF_prop : HasScalingZeroProperty K₁ F)
    (ha1 : Bornology.IsBounded (T₂ '' (K₁ ×ˢ Metric.closedBall (0 : X₂) R)))
    (ha2 : HasUniqueNehariScale K₁ (Metric.closedBall (0 : X₂) R) F T₁)
    (ha3 : HasSphereScaleBounds K₁ (Metric.closedBall (0 : X₂) R) F T₁)
    (hLS : ∀ u ∈ K₁, ∀ v ∈ Metric.sphere (0 : X₂) R,
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, v ≠ lam • T₂ (u, v)) :
    ∃ u ∈ K₁, ∃ v ∈ Metric.closedBall (0 : X₂) R,
      T₁ (u, v) = u ∧ T₂ (u, v) = v ∧
      (u = 0 ∨ (u, v) ∈ nehariBoundary K₁ (Metric.closedBall (0 : X₂) R) F T₁) ∧
      ((∀ v' ∈ Metric.closedBall (0 : X₂) R, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v') →
        (u, v) ∈ nehariBoundary K₁ (Metric.closedBall (0 : X₂) R) F T₁) := by
  obtain ⟨R₀, hR₀⟩ := ha1.subset_closedBall (0 : X₂)
  let R' : ℝ := max R R₀
  have hR_le : R ≤ R' := le_max_left R R₀
  have hR₀_le : R₀ ≤ R' := le_max_right R R₀
  have hR'_pos : 0 < R' := hR.trans_le hR_le
  let D : Set X₂ := Metric.closedBall (0 : X₂) R'
  let ret : X₂ → X₂ := TauCeti.radialRetraction R
  let T₁' : X₁ × X₂ → X₁ := fun p ↦ T₁ (p.1, ret p.2)
  let T₂' : X₁ × X₂ → X₂ := fun p ↦ T₂ (p.1, ret p.2)
  have hD_ne : D.Nonempty := nonempty_closedBall.2 hR'_pos.le
  have hD_bdd : Bornology.IsBounded D := isBounded_closedBall
  have hD_closed : IsClosed D := isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall (0 : X₂) R'
  have hT'_cc : FixedPoint.IsCompletelyContinuousOn (fun p ↦ (T₁' p, T₂' p)) (K₁ ×ˢ D) :=
    isCompletelyContinuousOn_comp_radialRetraction hR hT₁_cc hT₂_cc
  have hT₁'_maps : MapsTo T₁' (K₁ ×ˢ D) K₁ := fun p hp ↦ hT₁_maps ⟨hp.1, trivial⟩
  have hT₂'_maps : MapsTo T₂' (K₁ ×ˢ D) D := fun p hp ↦ by
    have hmem : T₂ (p.1, ret p.2) ∈ Metric.closedBall (0 : X₂) R₀ :=
      hR₀ ⟨(p.1, ret p.2), ⟨hp.1, TauCeti.radialRetraction_mem_closedBall hR.le p.2⟩, rfl⟩
    exact closedBall_subset_closedBall hR₀_le hmem
  have hh1 : HasUniqueNehariScale K₁ D F T₁' := fun u hu hu0 v _ ↦
    ha2 u hu hu0 (ret v) (TauCeti.radialRetraction_mem_closedBall hR.le v)
  have hs'_eq : ∀ u v, nehariScale F T₁' u v = nehariScale F T₁ u (ret v) :=
    fun _ _ ↦ rfl
  have hh2 : HasSphereScaleBounds K₁ D F T₁' := by
    have hne_BR : (coneUnitSphere K₁ ×ˢ Metric.closedBall (0 : X₂) R).Nonempty :=
      hK₁.nonempty_coneUnitSphere.prod (nonempty_closedBall.2 hR.le)
    obtain ⟨a, b, ha, hbd⟩ := (hasSphereScaleBounds_iff_exists_pos_bounds hne_BR).1 ha3
    exact hasSphereScaleBounds_of_bounds (hK₁.nonempty_coneUnitSphere.prod hD_ne) ha
      fun u hu v _ ↦ by
        rw [hs'_eq]
        exact hbd u hu (ret v) (TauCeti.radialRetraction_mem_closedBall hR.le v)
  obtain ⟨u, huK, v, -, hT₁', hT₂', -, -⟩ := exists_fixedPoint_nehariSchauder hK₁ hD_ne hD_bdd
    hD_closed hD_conv hT'_cc hT₁'_maps hT₂'_maps hF_cont hF_prop hh1 hh2
  have hv_mem : v ∈ Metric.closedBall (0 : X₂) R := by
    by_contra hv_not
    rw [mem_closedBall_zero_iff, not_le] at hv_not
    have hv_norm_pos : 0 < ‖v‖ := hR.trans hv_not
    let w : X₂ := ret v
    let lam : ℝ := R / ‖v‖
    have hw_eq : w = lam • v := TauCeti.radialRetraction_of_le_norm hv_not.le
    have hw_sphere : w ∈ Metric.sphere (0 : X₂) R := by
      rw [mem_sphere_zero_iff_norm]
      change ‖ret v‖ = R
      rw [TauCeti.norm_radialRetraction hR.le, min_eq_right hv_not.le]
    have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hR hv_norm_pos, (div_lt_one hv_norm_pos).2 hv_not⟩
    have hv_eq : v = T₂ (u, w) := hT₂'.symm
    have hray : w = lam • T₂ (u, w) := by
      rw [← hv_eq]
      exact hw_eq
    exact hLS u huK w hw_sphere lam hlam_mem hray
  have hret_v : ret v = v :=
    TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hv_mem)
  have hT₁_eq : T₁ (u, v) = u := by simpa only [T₁', hret_v] using hT₁'
  have hT₂_eq : T₂ (u, v) = v := by simpa only [T₂', hret_v] using hT₂'
  have hbranch : u = 0 ∨ (u, v) ∈ nehariBoundary K₁ (Metric.closedBall (0 : X₂) R) F T₁ := by
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      rw [mem_nehariBoundary_iff_zero ha2]
      refine ⟨huK, hu0, hv_mem, ?_⟩
      rw [hT₁_eq]
      exact hF_prop.apply_self huK hu0
  refine ⟨u, huK, v, hv_mem, hT₁_eq, hT₂_eq, hbranch, ?_⟩
  intro hno0
  rcases hbranch with hu0 | hub
  · exfalso
    have h10 : T₁ (0, v) = 0 := by simpa only [hu0] using hT₁_eq
    have h20 : T₂ (0, v) = v := by simpa only [hu0] using hT₂_eq
    rcases hno0 v hv_mem with hne1 | hne2
    · exact hne1 h10
    · exact hne2 h20
  · exact hub

/-- Nehari-boundary localization form of the Nehari--Schaefer theorem when $(T_1, T_2)$ has no
fixed point of the form $(0, v')$ with $v' \in \overline{B}_R(0)$. -/
theorem exists_fixedPoint_nehariBoundary_nehariSchaefer {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {R : ℝ} (hR : 0 < R) {T₁ : X₁ × X₂ → X₁} {T₂ : X₁ × X₂ → X₂}
    {F : X₁ × X₁ → ℝ} (hK₁ : IsNondegenerateCone K₁)
    (hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ Set.univ))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ Set.univ) K₁)
    (hT₂_cc : FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ Metric.closedBall (0 : X₂) R))
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (hF_prop : HasScalingZeroProperty K₁ F)
    (ha1 : Bornology.IsBounded (T₂ '' (K₁ ×ˢ Metric.closedBall (0 : X₂) R)))
    (ha2 : HasUniqueNehariScale K₁ (Metric.closedBall (0 : X₂) R) F T₁)
    (ha3 : HasSphereScaleBounds K₁ (Metric.closedBall (0 : X₂) R) F T₁)
    (hLS : ∀ u ∈ K₁, ∀ v ∈ Metric.sphere (0 : X₂) R,
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, v ≠ lam • T₂ (u, v))
    (hno0 : ∀ v' ∈ Metric.closedBall (0 : X₂) R, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v') :
    ∃ u ∈ K₁, ∃ v ∈ Metric.closedBall (0 : X₂) R,
      T₁ (u, v) = u ∧ T₂ (u, v) = v ∧
      (u, v) ∈ nehariBoundary K₁ (Metric.closedBall (0 : X₂) R) F T₁ := by
  obtain ⟨u, hu, v, hv, hT₁, hT₂, -, hloc⟩ :=
    exists_fixedPoint_nehariSchaefer hR hK₁ hT₁_cc hT₁_maps hT₂_cc hF_cont hF_prop ha1 ha2 ha3 hLS
  exact ⟨u, hu, v, hv, hT₁, hT₂, hloc hno0⟩

end NehariSchaefer

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma isNondegenerateCone_Ici_real : IsNondegenerateCone (Set.Ici (0 : ℝ)) :=
  ⟨isClosed_Ici, convex_Ici 0, fun _ hc _ hx ↦ mul_nonneg hc hx,
    ⟨1, le_of_lt one_pos, one_ne_zero⟩⟩

private lemma coneUnitSphere_Ici_real : coneUnitSphere (Set.Ici (0 : ℝ)) = {(1 : ℝ)} := by
  ext u
  simp only [mem_coneUnitSphere_iff, mem_Ici, Real.norm_eq_abs, mem_singleton_iff]
  constructor
  · rintro ⟨hu, habs⟩
    rwa [abs_of_nonneg hu] at habs
  · rintro rfl
    exact ⟨zero_le_one, abs_one⟩

private lemma hasUniqueNehariScale_witness_rational {D : Set ℝ}
    (hD : ∀ v ∈ D, 1 ≤ 2 + v ^ 2 ∧ 2 + v ^ 2 ≤ 3) :
    HasUniqueNehariScale (Set.Ici (0 : ℝ)) D hilbertNehariFunctional
      (fun p : ℝ × ℝ ↦ (2 + p.2 ^ 2) / (1 + p.1)) := by
  intro u hu hu0 v hv
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  let c : ℝ := 2 + v ^ 2
  have hc_pos : 0 < c := by linarith [(hD v hv).1]
  have hc_le : c ≤ 3 := (hD v hv).2
  let sstar : ℝ := (-1 + Real.sqrt (1 + 4 * c)) / (2 * u)
  have hdisc_pos : 0 < 1 + 4 * c := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * c) :=
    Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < 1 + 4 * c)
  have hsstar_pos : 0 < sstar := div_pos (by linarith) (by linarith)
  have hquad : ∀ s : ℝ, 0 < s →
      (hilbertNehariFunctional ((2 + v ^ 2) / (1 + s • u), s • u) = 0 ↔
        (s * u) ^ 2 + (s * u) - c = 0) := fun s hs ↦ by
    have hsu_pos : 0 < s * u := mul_pos hs hu_pos
    have hden_pos : 0 < 1 + s * u := by linarith
    simp only [hilbertNehariFunctional_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    constructor
    · intro hz
      have hsub : s * u - c / (1 + s * u) = 0 := by
        have hz' : (s * u) * (s * u - c / (1 + s * u)) = 0 := by
          dsimp only [c]
          exact hz
        exact (mul_eq_zero.1 hz').resolve_left hsu_pos.ne'
      have hmul := congrArg (· * (1 + s * u)) hsub
      rw [sub_mul, div_mul_cancel₀ _ hden_pos.ne', zero_mul] at hmul
      linarith
    · intro hq
      have hsub : s * u - c / (1 + s * u) = 0 := by
        field_simp [hden_pos.ne']
        linarith
      dsimp only [c] at hsub
      rw [hsub, mul_zero]
  have hroot : (sstar * u) ^ 2 + (sstar * u) - c = 0 := by
    have hsu_eq : sstar * u = (-1 + Real.sqrt (1 + 4 * c)) / 2 := by
      dsimp only [sstar]
      field_simp [hu_pos.ne']
    rw [hsu_eq]
    have hsq : Real.sqrt (1 + 4 * c) ^ 2 = 1 + 4 * c := Real.sq_sqrt hdisc_pos.le
    nlinarith [hsq]
  refine ⟨sstar, ⟨hsstar_pos, (hquad sstar hsstar_pos).2 hroot⟩, fun s ⟨hs, hF⟩ ↦ ?_⟩
  have hq : (s * u) ^ 2 + (s * u) - c = 0 := (hquad s hs).1 hF
  have hdiff : (s * u - sstar * u) * (s * u + sstar * u + 1) = 0 := by linarith
  have hsum_pos : 0 < s * u + sstar * u + 1 := by
    have : 0 < s * u := mul_pos hs hu_pos
    have : 0 < sstar * u := mul_pos hsstar_pos hu_pos
    linarith
  have hsu_eq : s * u = sstar * u := by
    have h0 := (mul_eq_zero.1 hdiff).resolve_right hsum_pos.ne'
    linarith
  exact mul_right_cancel₀ hu_pos.ne' hsu_eq

private lemma nehariScale_witness_rational_bounds {D : Set ℝ} (hD_ne : D.Nonempty)
    (hD : ∀ v ∈ D, 2 ≤ 2 + v ^ 2 ∧ 2 + v ^ 2 ≤ 3) :
    HasSphereScaleBounds (Set.Ici (0 : ℝ)) D hilbertNehariFunctional
      (fun p : ℝ × ℝ ↦ (2 + p.2 ^ 2) / (1 + p.1)) := by
  have hne : (coneUnitSphere (Set.Ici (0 : ℝ)) ×ˢ D).Nonempty :=
    isNondegenerateCone_Ici_real.nonempty_coneUnitSphere.prod hD_ne
  refine hasSphereScaleBounds_of_bounds hne (a := 1) (b := 2) zero_lt_one fun u hu v hv ↦ ?_
  rw [coneUnitSphere_Ici_real, mem_singleton_iff] at hu
  subst hu
  have hc := hD v hv
  have hu1 : HasUniqueNehariScale (Set.Ici (0 : ℝ)) D hilbertNehariFunctional
      (fun p : ℝ × ℝ ↦ (2 + p.2 ^ 2) / (1 + p.1)) :=
    hasUniqueNehariScale_witness_rational fun w hw ↦ ⟨by linarith [(hD w hw).1], (hD w hw).2⟩
  set s := nehariScale hilbertNehariFunctional (fun p : ℝ × ℝ ↦ (2 + p.2 ^ 2) / (1 + p.1)) 1 v
  have hs_pos : 0 < s := nehariScale_pos hu1 zero_le_one one_ne_zero hv
  have hs_spec : hilbertNehariFunctional ((2 + v ^ 2) / (1 + s • 1), s • 1) = 0 :=
    nehariScale_spec hu1 zero_le_one one_ne_zero hv
  have hmul : s ^ 2 + s = 2 + v ^ 2 := by
    simp only [hilbertNehariFunctional_apply, smul_eq_mul, mul_one,
      RCLike.inner_apply, conj_trivial] at hs_spec
    have hden : (0 : ℝ) < 1 + s := by linarith
    have h1 : s - (2 + v ^ 2) / (1 + s) = 0 := (mul_eq_zero.1 hs_spec).resolve_left hs_pos.ne'
    have h2 := congrArg (· * (1 + s)) h1
    rw [sub_mul, div_mul_cancel₀ _ hden.ne', zero_mul] at h2
    linarith
  constructor <;> nlinarith

/-- Non-vacuity witness for `exists_fixedPoint_nehariSchauder`:
on $\mathbb{R} \times \mathbb{R}$ with $K_1 = [0, \infty)$, $D = [-1, 1]$,
$T_1(u, v) = (2 + v^2) / (1 + u)$, $T_2(u, v) = u / (1 + u^2)$, and
$\mathcal{F}(\tilde{u}, u) = (u - \tilde{u}) u$, every hypothesis holds and $(T_1, T_2)$ has a
nontrivial fixed point on $U_b$ since $T_1(0, v) \ge 2 \ne 0$. -/
theorem exists_witness_nehariSchauder :
    ∃ (K₁ D : Set ℝ) (T₁ T₂ : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ),
      IsNondegenerateCone K₁ ∧ D.Nonempty ∧ Bornology.IsBounded D ∧ IsClosed D ∧
        Convex ℝ D ∧
        FixedPoint.IsCompletelyContinuousOn (fun p ↦ (T₁ p, T₂ p)) (K₁ ×ˢ D) ∧
        MapsTo T₁ (K₁ ×ˢ D) K₁ ∧ MapsTo T₂ (K₁ ×ˢ D) D ∧
        ContinuousOn F (K₁ ×ˢ K₁) ∧ HasScalingZeroProperty K₁ F ∧
        HasUniqueNehariScale K₁ D F T₁ ∧ HasSphereScaleBounds K₁ D F T₁ ∧
        (∀ v' ∈ D, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v') ∧
        (∃ u ∈ K₁, ∃ v ∈ D, T₁ (u, v) = u ∧ T₂ (u, v) = v ∧
          (u, v) ∈ nehariBoundary K₁ D F T₁) := by
  let K₁ : Set ℝ := Set.Ici 0
  let D : Set ℝ := Set.Icc (-1) 1
  let T₁ : ℝ × ℝ → ℝ := fun p ↦ (2 + p.2 ^ 2) / (1 + p.1)
  let T₂ : ℝ × ℝ → ℝ := fun p ↦ p.1 / (1 + p.1 ^ 2)
  let F : ℝ × ℝ → ℝ := hilbertNehariFunctional
  have hK₁ : IsNondegenerateCone K₁ := isNondegenerateCone_Ici_real
  have hD_ne : D.Nonempty := ⟨0, by norm_num [D]⟩
  have hD_bdd : Bornology.IsBounded D := isBounded_Icc (-1) 1
  have hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ D) := by
    have hcont : ContinuousOn T₁ (K₁ ×ˢ D) :=
      (continuousOn_const.add (continuousOn_snd.pow 2)).div
        (continuousOn_const.add continuousOn_fst) fun p hp ↦ by
          have : (0 : ℝ) ≤ p.1 := hp.1
          linarith
    refine ⟨hcont, fun B hB _ ↦ ?_⟩
    have hBb_img : Bornology.IsBounded (T₁ '' B) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨3, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hpKD := hB hp
      have hp1 : 0 ≤ p.1 := hpKD.1
      have hp2 : |p.2| ≤ 1 := abs_le.2 hpKD.2
      have hsq : p.2 ^ 2 ≤ 1 := by
        rw [← sq_abs p.2]
        nlinarith [abs_nonneg p.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_iff₀ (by linarith)]
      nlinarith
    exact hBb_img.isCompact_closure
  have hT₂_cc : FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ D) := by
    have hcont : ContinuousOn T₂ (K₁ ×ˢ D) :=
      continuousOn_fst.div (continuousOn_const.add (continuousOn_fst.pow 2)) fun p _ ↦ by
        positivity
    refine ⟨hcont, fun B hB _ ↦ ?_⟩
    have hBb_img : Bornology.IsBounded (T₂ '' B) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : 0 ≤ p.1 := (hB hp).1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp1 (by positivity)),
        div_le_one (by positivity)]
      nlinarith [sq_nonneg (p.1 - 1)]
    exact hBb_img.isCompact_closure
  have hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁ := fun p hp ↦ by
    have : 0 ≤ p.1 := hp.1
    exact div_nonneg (by positivity) (by linarith)
  have hT₂_maps : MapsTo T₂ (K₁ ×ˢ D) D := fun p hp ↦ by
    have hp1 : 0 ≤ p.1 := hp.1
    refine ⟨?_, ?_⟩
    · have : 0 ≤ p.1 / (1 + p.1 ^ 2) := div_nonneg hp1 (by positivity)
      linarith
    · rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (p.1 - 1)]
  have hD_bnd : ∀ v ∈ D, (2 : ℝ) ≤ 2 + v ^ 2 ∧ 2 + v ^ 2 ≤ 3 := fun v hv ↦ by
    have habs : |v| ≤ 1 := abs_le.2 hv
    have hsq : v ^ 2 ≤ 1 := by
      rw [← sq_abs v]
      nlinarith [abs_nonneg v]
    exact ⟨by linarith [sq_nonneg v], by linarith⟩
  have h1 := hasUniqueNehariScale_witness_rational fun v hv ↦
    ⟨by linarith [(hD_bnd v hv).1], (hD_bnd v hv).2⟩
  have h2 := nehariScale_witness_rational_bounds hD_ne hD_bnd
  have hno0 : ∀ v' ∈ D, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v' := fun v' _ ↦ by
    left
    dsimp only [T₁]
    have : 0 < (2 + v' ^ 2) / (1 + (0 : ℝ)) := by positivity
    exact this.ne'
  refine ⟨K₁, D, T₁, T₂, F, hK₁, hD_ne, hD_bdd, isClosed_Icc, convex_Icc (-1) 1,
    isCompletelyContinuousOn_prodMk hT₁_cc hT₂_cc, hT₁_maps, hT₂_maps,
    continuous_hilbertNehariFunctional.continuousOn,
    hasScalingZeroProperty_hilbertNehariFunctional K₁, h1, h2, hno0, ?_⟩
  exact exists_fixedPoint_nehariBoundary_nehariSchauder hK₁ hD_ne hD_bdd isClosed_Icc
    (convex_Icc (-1) 1) (isCompletelyContinuousOn_prodMk hT₁_cc hT₂_cc) hT₁_maps hT₂_maps
    continuous_hilbertNehariFunctional.continuousOn
    (hasScalingZeroProperty_hilbertNehariFunctional K₁) h1 h2 hno0

/-- Non-vacuity witness for `exists_fixedPoint_nehariCone`: on $K = [0, \infty) \subseteq
\mathbb{R}$, $T(u) = 2 / (1 + u)$, and $\mathcal{F}(\tilde{u}, u) = (u - \tilde{u}) u$, $T$
satisfies `(c1)-(c2)` with $T(0) = 2 \ne 0$ and has a unique nontrivial fixed point $u = 1$ with
$s(u) = 1$. -/
theorem exists_witness_nehariCone :
    ∃ (K : Set ℝ) (T : ℝ → ℝ) (F : ℝ × ℝ → ℝ),
      IsNondegenerateCone K ∧ FixedPoint.IsCompletelyContinuousOn T K ∧ MapsTo T K K ∧
        ContinuousOn F (K ×ˢ K) ∧ HasScalingZeroProperty K F ∧
        HasUniqueConeNehariScale K F T ∧ HasConeSphereScaleBounds K F T ∧
        T 0 ≠ 0 ∧ ∃ u ∈ K, u ≠ 0 ∧ T u = u ∧ coneNehariScale F T u = 1 := by
  let K : Set ℝ := Set.Ici 0
  let T : ℝ → ℝ := fun u ↦ 2 / (1 + u)
  let F : ℝ × ℝ → ℝ := hilbertNehariFunctional
  have hK : IsNondegenerateCone K := isNondegenerateCone_Ici_real
  have hT_cc : FixedPoint.IsCompletelyContinuousOn T K := by
    have hcont : ContinuousOn T K :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu ↦ by
        have : 0 ≤ u := hu
        linarith
    refine ⟨hcont, fun B hB _ ↦ ?_⟩
    have hBb : Bornology.IsBounded (T '' B) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hu0 : 0 ≤ u := hB hu
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_iff₀ (by linarith)]
      linarith
    exact hBb.isCompact_closure
  have hT_maps : MapsTo T K K := fun u hu ↦ by
    have : 0 ≤ u := hu
    exact div_nonneg (by positivity) (by linarith)
  have h1_prod := hasUniqueNehariScale_witness_rational (D := {(0 : ℝ)}) fun v hv ↦ by
    rw [mem_singleton_iff] at hv; subst hv; norm_num
  have h1_T : HasUniqueNehariScale K {(0 : ℝ)} F (fun p : ℝ × ℝ ↦ T p.1) := by
    intro u hu hu0 v hv
    rw [mem_singleton_iff] at hv
    subst hv
    simpa only [T, F, zero_pow two_ne_zero, add_zero] using h1_prod u hu hu0 0 rfl
  have hc1 : HasUniqueConeNehariScale K F T :=
    hasUniqueConeNehariScale_iff_prod.2 h1_T
  have hc2 : HasConeSphereScaleBounds K F T := by
    rw [hasConeSphereScaleBounds_iff_prod]
    have hb2 := nehariScale_witness_rational_bounds (singleton_nonempty (0 : ℝ)) fun v hv ↦ by
      rw [mem_singleton_iff] at hv; subst hv; norm_num
    have hscale_eq : ∀ u ∈ coneUnitSphere K,
        nehariScale F (fun p : ℝ × ℝ ↦ T p.1) u (0 : ℝ) =
          nehariScale hilbertNehariFunctional
            (fun p : ℝ × ℝ ↦ (2 + p.2 ^ 2) / (1 + p.1)) u (0 : ℝ) := by
      intro u hu
      have huK : u ∈ Set.Ici (0 : ℝ) := hu.1
      have hu0 : u ≠ 0 := by
        intro h0
        have hn : ‖u‖ = 1 := hu.2
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hs_pos := nehariScale_pos h1_T huK hu0 (mem_singleton (0 : ℝ))
      have hs_spec := nehariScale_spec h1_T huK hu0 (mem_singleton (0 : ℝ))
      have hs_spec' : hilbertNehariFunctional
          ((2 + (0 : ℝ) ^ 2) / (1 + nehariScale F (fun p : ℝ × ℝ ↦ T p.1) u 0 • u),
            nehariScale F (fun p : ℝ × ℝ ↦ T p.1) u 0 • u) = 0 := by
        simpa only [T, F, zero_pow two_ne_zero, add_zero] using hs_spec
      exact eq_nehariScale_of_pos_of_zero h1_prod huK hu0 (mem_singleton (0 : ℝ)) hs_pos hs_spec'
    have hset_eq :
        (fun p : ℝ × ℝ ↦ nehariScale F (fun p : ℝ × ℝ ↦ T p.1) p.1 p.2) ''
            (coneUnitSphere K ×ˢ {(0 : ℝ)}) =
          (fun p : ℝ × ℝ ↦ nehariScale hilbertNehariFunctional
              (fun p : ℝ × ℝ ↦ (2 + p.2 ^ 2) / (1 + p.1)) p.1 p.2) ''
            (coneUnitSphere (Set.Ici (0 : ℝ)) ×ˢ {(0 : ℝ)}) := by
      ext y
      simp only [mem_image, mem_prod, mem_singleton_iff, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
        exact ⟨a, 0, ⟨ha, rfl⟩, (hscale_eq a ha).symm⟩
      · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
        exact ⟨a, 0, ⟨ha, rfl⟩, hscale_eq a ha⟩
    rw [hasSphereScaleBounds_iff]
    rw [hasSphereScaleBounds_iff] at hb2
    rcases hb2 with ⟨m, M, hm, hmM, hne, hbb, hba, hinf, hsup⟩
    exact ⟨m, M, hm, hmM, hne, hset_eq ▸ hbb, hset_eq ▸ hba, hset_eq ▸ hinf, hset_eq ▸ hsup⟩
  have hT0 : T 0 ≠ 0 := by norm_num [T]
  refine ⟨K, T, F, hK, hT_cc, hT_maps, continuous_hilbertNehariFunctional.continuousOn,
    hasScalingZeroProperty_hilbertNehariFunctional K, hc1, hc2, hT0, ?_⟩
  exact exists_nontrivial_fixedPoint_nehariCone hK hT_cc hT_maps
    continuous_hilbertNehariFunctional.continuousOn
    (hasScalingZeroProperty_hilbertNehariFunctional K) hc1 hc2 hT0

/-- Non-vacuity witness for `exists_criticalPoint_nehariHilbert`: on $H = \mathbb{R}$ with
$K = [0, \infty)$ and the $C^1$ energy functional $E(u) = \frac{1}{2} u^2 - 2 \arctan u$
(so $u - \nabla E(u) = 2 / (1 + u^2)$), all hypotheses of `exists_criticalPoint_nehariHilbert`
hold with $DE(0) \ne 0$, yielding a genuine critical point $u \in \mathcal{N}_K$. -/
theorem exists_witness_criticalPoint_nehariHilbert :
    ∃ (K : Set ℝ) (E : ℝ → ℝ),
      IsNondegenerateCone K ∧ ContDiff ℝ 1 E ∧
        FixedPoint.IsCompletelyContinuousOn (fun u ↦ u - hilbertGradient E u) K ∧
        MapsTo (fun u ↦ u - hilbertGradient E u) K K ∧
        HasUniqueConeNehariScale K hilbertNehariFunctional (fun u ↦ u - hilbertGradient E u) ∧
        HasConeSphereScaleBounds K hilbertNehariFunctional (fun u ↦ u - hilbertGradient E u) ∧
        fderiv ℝ E 0 ≠ 0 ∧
        ∃ u ∈ K, HasFDerivAt E (0 : ℝ →L[ℝ] ℝ) u ∧ fderiv ℝ E u = 0 ∧
          u ∈ classicalNehariManifold K (hilbertGradient E) := by
  let K : Set ℝ := Set.Ici 0
  let E : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 - 2 * Real.arctan u
  have hK : IsNondegenerateCone K := isNondegenerateCone_Ici_real
  have hE : ContDiff ℝ 1 E :=
    (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul Real.contDiff_arctan)
  have hderiv : ∀ u : ℝ, HasDerivAt E (u - 2 / (1 + u ^ 2)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) u u := by
      convert (((hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)).const_mul (1 / 2 : ℝ)) using 1
      · funext x; ring
      · ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan x) (2 / (1 + u ^ 2)) u := by
      convert (Real.hasDerivAt_arctan u).const_mul (2 : ℝ) using 1
      ring
    exact h1.sub h2
  have hT_eq : (fun u ↦ u - hilbertGradient E u) = fun u ↦ 2 / (1 + u ^ 2) := by
    ext u
    have h1 := inner_hilbertGradient_eq_fderiv E u 1
    rw [(hderiv u).hasFDerivAt.fderiv] at h1
    have hgrad : hilbertGradient E u = u - 2 / (1 + u ^ 2) := by
      simpa [RCLike.inner_apply, conj_trivial] using h1
    rw [hgrad]
    ring
  have hT_cc : FixedPoint.IsCompletelyContinuousOn (fun u ↦ u - hilbertGradient E u) K := by
    rw [hT_eq]
    have hcont : ContinuousOn (fun u : ℝ ↦ 2 / (1 + u ^ 2)) K :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) fun u _ ↦ by
        positivity
    refine ⟨hcont, fun B _ _ ↦ ?_⟩
    have hBb : Bornology.IsBounded ((fun u : ℝ ↦ 2 / (1 + u ^ 2)) '' B) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      have hden : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      linarith
    exact hBb.isCompact_closure
  have hT_maps : MapsTo (fun u ↦ u - hilbertGradient E u) K K := by
    rw [hT_eq]
    intro u _
    change 0 ≤ 2 / (1 + u ^ 2)
    positivity
  have hc1 : HasUniqueConeNehariScale K hilbertNehariFunctional
      (fun u ↦ u - hilbertGradient E u) := by
    rw [hT_eq]
    intro u hu hu0
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hroot_iff : ∀ s : ℝ, 0 < s →
        (hilbertNehariFunctional (2 / (1 + (s • u) ^ 2), s • u) = 0 ↔ s = u⁻¹) := fun s hs ↦ by
      have hsu_pos : 0 < s * u := mul_pos hs hu_pos
      have hden_pos : 0 < 1 + (s * u) ^ 2 := by positivity
      have hquad_pos : 0 < (s * u) ^ 2 + s * u + 2 := by positivity
      simp only [hilbertNehariFunctional_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      constructor
      · intro hz
        have hsub : s * u - 2 / (1 + (s * u) ^ 2) = 0 :=
          (mul_eq_zero.1 hz).resolve_left hsu_pos.ne'
        have hmul := congrArg (· * (1 + (s * u) ^ 2)) hsub
        rw [sub_mul, div_mul_cancel₀ _ hden_pos.ne', zero_mul] at hmul
        have hfac : (s * u - 1) * ((s * u) ^ 2 + s * u + 2) = 0 := by linarith
        have hsu_one : s * u = 1 := by
          have := (mul_eq_zero.1 hfac).resolve_right hquad_pos.ne'
          linarith
        exact eq_inv_of_mul_eq_one_left hsu_one
      · rintro rfl
        have hsu_one : u⁻¹ * u = 1 := inv_mul_cancel₀ hu_pos.ne'
        rw [hsu_one]
        norm_num
    exact ⟨u⁻¹, ⟨inv_pos.2 hu_pos, (hroot_iff u⁻¹ (inv_pos.2 hu_pos)).2 rfl⟩,
      fun s ⟨hs, hF⟩ ↦ (hroot_iff s hs).1 hF⟩
  have hc2 : HasConeSphereScaleBounds K hilbertNehariFunctional
      (fun u ↦ u - hilbertGradient E u) := by
    refine hasConeSphereScaleBounds_of_bounds isNondegenerateCone_Ici_real.nonempty_coneUnitSphere
      (a := 1 / 2) (b := 2) (by norm_num) fun u hu ↦ ?_
    rw [coneUnitSphere_Ici_real, mem_singleton_iff] at hu
    subst hu
    have hscale1 :
        coneNehariScale hilbertNehariFunctional (fun w ↦ w - hilbertGradient E w) 1 = 1 :=
      (coneNehariScale_eq_iff hc1 zero_le_one one_ne_zero one_pos).2 (by
        rw [one_smul]
        have h1 : (1 : ℝ) - hilbertGradient E 1 = 2 / (1 + (1 : ℝ) ^ 2) := congrFun hT_eq 1
        rw [h1]
        norm_num [hilbertNehariFunctional_apply, RCLike.inner_apply])
    rw [hscale1]
    constructor <;> norm_num
  have hf0 : fderiv ℝ E 0 ≠ 0 := by
    intro hzero
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) ((hderiv 0).hasFDerivAt.fderiv.symm.trans hzero)
    norm_num at h1
  obtain ⟨u, huK, hhas, hfderiv, -, hno0⟩ :=
    exists_criticalPoint_nehariHilbert hK hE hT_cc hT_maps hc1 hc2
  exact ⟨K, E, hK, hE, hT_cc, hT_maps, hc1, hc2, hf0, u, huK, hhas, hfderiv, hno0 hf0⟩

/-- Non-vacuity witness for `exists_fixedPoint_nehariSchaefer`: with $K_1 = [0, \infty)$,
$R = 1$, $T_1(u, v) = (2 + v^2) / (1 + u)$, and $T_2(u, v) = -2 v$ (which does not preserve
$B_1$ since $T_2(0, 1) = -2 \notin [-1, 1]$), every hypothesis including the Leray--Schauder
boundary condition holds, yielding the nontrivial fixed point $(1, 0) \in U_b$. -/
theorem exists_witness_nehariSchaefer :
    ∃ (K₁ : Set ℝ) (R : ℝ) (T₁ T₂ : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ),
      0 < R ∧ IsNondegenerateCone K₁ ∧
        FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ Set.univ) ∧ MapsTo T₁ (K₁ ×ˢ Set.univ) K₁ ∧
        FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ Metric.closedBall (0 : ℝ) R) ∧
        ContinuousOn F (K₁ ×ˢ K₁) ∧ HasScalingZeroProperty K₁ F ∧
        Bornology.IsBounded (T₂ '' (K₁ ×ˢ Metric.closedBall (0 : ℝ) R)) ∧
        HasUniqueNehariScale K₁ (Metric.closedBall (0 : ℝ) R) F T₁ ∧
        HasSphereScaleBounds K₁ (Metric.closedBall (0 : ℝ) R) F T₁ ∧
        (∀ u ∈ K₁, ∀ v ∈ Metric.sphere (0 : ℝ) R,
          ∀ lam ∈ Set.Ioo (0 : ℝ) 1, v ≠ lam • T₂ (u, v)) ∧
        (¬ MapsTo T₂ (K₁ ×ˢ Metric.closedBall (0 : ℝ) R) (Metric.closedBall (0 : ℝ) R)) ∧
        (∃ u ∈ K₁, ∃ v ∈ Metric.closedBall (0 : ℝ) R,
          T₁ (u, v) = u ∧ T₂ (u, v) = v ∧
          (u, v) ∈ nehariBoundary K₁ (Metric.closedBall (0 : ℝ) R) F T₁) := by
  let K₁ : Set ℝ := Set.Ici 0
  let R : ℝ := 1
  let T₁ : ℝ × ℝ → ℝ := fun p ↦ (2 + p.2 ^ 2) / (1 + p.1)
  let T₂ : ℝ × ℝ → ℝ := fun p ↦ -2 * p.2
  let F : ℝ × ℝ → ℝ := hilbertNehariFunctional
  have hR : 0 < R := one_pos
  have hK₁ : IsNondegenerateCone K₁ := isNondegenerateCone_Ici_real
  have hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ Set.univ) := by
    have hcont : ContinuousOn T₁ (K₁ ×ˢ Set.univ) :=
      (continuousOn_const.add (continuousOn_snd.pow 2)).div
        (continuousOn_const.add continuousOn_fst) fun p hp ↦ by
          have : 0 ≤ p.1 := hp.1
          linarith
    refine ⟨hcont, fun B hB hBb ↦ ?_⟩
    have hBb_img : Bornology.IsBounded (T₁ '' B) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hBb
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2 + max C 0 ^ 2, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : 0 ≤ p.1 := (hB hp).1
      have hp2 : |p.2| ≤ max C 0 := by
        have := (norm_snd_le p).trans (hC p hp)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left C 0)
      have hsq : p.2 ^ 2 ≤ max C 0 ^ 2 := by
        rw [← sq_abs p.2]
        nlinarith [abs_nonneg p.2, le_max_right C 0]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_iff₀ (by linarith)]
      nlinarith
    exact hBb_img.isCompact_closure
  have hT₁_maps : MapsTo T₁ (K₁ ×ˢ Set.univ) K₁ := fun p hp ↦ by
    have : 0 ≤ p.1 := hp.1
    exact div_nonneg (by positivity) (by linarith)
  have hT₂_cc :
      FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ Metric.closedBall (0 : ℝ) R) := by
    refine ⟨(continuous_const.mul continuous_snd).continuousOn, fun B hB _ ↦ ?_⟩
    have hBb : Bornology.IsBounded (T₂ '' B) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp2 : |p.2| ≤ 1 := by
        simpa [R, Real.norm_eq_abs] using mem_closedBall_zero_iff.1 (hB hp).2
      rw [Real.norm_eq_abs, abs_mul]
      norm_num
      linarith
    exact hBb.isCompact_closure
  have ha1 : Bornology.IsBounded (T₂ '' (K₁ ×ˢ Metric.closedBall (0 : ℝ) R)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp2 : |p.2| ≤ 1 := by
      simpa [R, Real.norm_eq_abs] using mem_closedBall_zero_iff.1 hp.2
    rw [Real.norm_eq_abs, abs_mul]
    norm_num
    linarith
  have hB_bnd : ∀ v ∈ Metric.closedBall (0 : ℝ) R, (2 : ℝ) ≤ 2 + v ^ 2 ∧ 2 + v ^ 2 ≤ 3 := by
    intro v hv
    have hv1 : |v| ≤ 1 := by simpa [R, Real.norm_eq_abs] using mem_closedBall_zero_iff.1 hv
    have hsq : v ^ 2 ≤ 1 := by
      rw [← sq_abs v]
      nlinarith [abs_nonneg v]
    exact ⟨by linarith [sq_nonneg v], by linarith⟩
  have ha2 := hasUniqueNehariScale_witness_rational fun v hv ↦
    ⟨by linarith [(hB_bnd v hv).1], (hB_bnd v hv).2⟩
  have ha3 := nehariScale_witness_rational_bounds (nonempty_closedBall.2 hR.le) hB_bnd
  have hLS : ∀ u ∈ K₁, ∀ v ∈ Metric.sphere (0 : ℝ) R,
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, v ≠ lam • T₂ (u, v) := by
    intro _ _ v hv lam hlam hveq
    rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs] at hv
    have hveq' : v = -(2 * lam) * v := by
      dsimp only [T₂, smul_eq_mul] at hveq
      linarith
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hv
      linarith
    have : 1 = -(2 * lam) := mul_right_cancel₀ hv_ne (by linarith)
    linarith [hlam.1]
  have hnot_inv : ¬ MapsTo T₂ (K₁ ×ˢ Metric.closedBall (0 : ℝ) R)
      (Metric.closedBall (0 : ℝ) R) := by
    intro hmaps
    have hmem := hmaps (⟨le_rfl, by simp [R]⟩ : ((0 : ℝ), (1 : ℝ)) ∈
      K₁ ×ˢ Metric.closedBall (0 : ℝ) R)
    simp only [T₂, R, mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    norm_num at hmem
  have hno0 : ∀ v' ∈ Metric.closedBall (0 : ℝ) R, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v' := by
    intro v' _
    left
    dsimp only [T₁]
    have : (0 : ℝ) < (2 + v' ^ 2) / (1 + 0) := by positivity
    exact this.ne'
  refine ⟨K₁, R, T₁, T₂, F, hR, hK₁, hT₁_cc, hT₁_maps, hT₂_cc,
    continuous_hilbertNehariFunctional.continuousOn,
    hasScalingZeroProperty_hilbertNehariFunctional K₁, ha1, ha2, ha3, hLS, hnot_inv, ?_⟩
  exact exists_fixedPoint_nehariBoundary_nehariSchaefer hR hK₁ hT₁_cc hT₁_maps hT₂_cc
    continuous_hilbertNehariFunctional.continuousOn
    (hasScalingZeroProperty_hilbertNehariFunctional K₁) ha1 ha2 ha3 hLS hno0

end Witnesses

end Papers.arxiv_2512_05054
