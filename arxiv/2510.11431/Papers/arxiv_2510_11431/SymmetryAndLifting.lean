module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Fu, "A minimal and universal
   representation of fermionic wavefunctions (fermions = bosons + one)", arXiv:2510.11431 (v1),
   https://arxiv.org/abs/2510.11431. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Fermion–Boson Transformation and Two-Sheeted Lifting

This module formalizes Section 1 of Liang Fu, *"A minimal and universal representation of
fermionic wavefunctions (fermions = bosons + one)"* (`arXiv:2510.11431v1`).

## Main declarations

* `Papers.arxiv_2510_11431.permAction`: coordinate permutation action of `Equiv.Perm (Fin N)` on
  $N$-particle configurations.
* `Papers.arxiv_2510_11431.HasCollision`: coincidence of at least two particle coordinates.
* `Papers.arxiv_2510_11431.IsSymmetricOn`, `Papers.arxiv_2510_11431.IsAntisymmetricOn`:
  bosonic (permutation-invariant) and fermionic (permutation-antisymmetric) functions on an
  $S_N$-invariant domain.
* `Papers.arxiv_2510_11431.IsSignatureEncoderOn`: continuous antisymmetric feature map
  $\bm\eta$ vanishing only on collision configurations (Properties 1 and 2).
* `Papers.arxiv_2510_11431.twoSheetGraph`, `Papers.arxiv_2510_11431.sheetLiftedFun`:
  two-sheeted opposite embeddings $(\bm R, \pm\bm\eta(\bm R))$ and the lifted function $\Psi$.
* `Papers.arxiv_2510_11431.fermion_boson_lifting`: every continuous antisymmetric function on a
  compact $S_N$-invariant domain lifts to a continuous function on the enlarged space that is
  permutation-invariant in particle coordinates, odd in the auxiliary coordinates, and decomposes
  as an odd superposition of a permutation-invariant function.
* `Papers.arxiv_2510_11431.restrict_lifted_isAntisymmetric`: restricting any function that is
  permutation-invariant in particle coordinates and odd in the auxiliary coordinates to the
  physical sector $\bm\eta = \bm\eta(\bm R)$ yields an antisymmetric function.

## Source correspondence

* `main.tex` (`arXiv:2510.11431v1`), Eq. `\eqref{antisymmetry}`
  (line 56), Section 1 Eqs. `\eqref{psi-Psi}`–`\eqref{Psi-even}` (lines 100–160), and Section 3
  Eq. `\eqref{eq:tPsi}` (lines 264–271).
-/

public section

namespace Papers.arxiv_2510_11431

open Equiv Set Topology

section Definitions

/-- Coordinate permutation action of $\sigma \in S_N$ on $N$-particle configurations
$(\mathbf{r}_1, \dots, \mathbf{r}_N) \mapsto (\mathbf{r}_{\sigma(1)}, \dots,
\mathbf{r}_{\sigma(N)})$. -/
@[expose] def permAction {α : Type*} {N : ℕ} (σ : Perm (Fin N)) (R : Fin N → α) : Fin N → α :=
  fun i ↦ R (σ i)

@[simp]
lemma permAction_apply {α : Type*} {N : ℕ} (σ : Perm (Fin N)) (R : Fin N → α) (i : Fin N) :
    permAction σ R i = R (σ i) :=
  rfl

@[simp]
lemma permAction_one {α : Type*} {N : ℕ} (R : Fin N → α) :
    permAction (1 : Perm (Fin N)) R = R :=
  rfl

lemma permAction_mul {α : Type*} {N : ℕ} (σ τ : Perm (Fin N)) (R : Fin N → α) :
    permAction (σ * τ) R = permAction τ (permAction σ R) :=
  rfl

lemma continuous_permAction {α : Type*} [TopologicalSpace α] {N : ℕ} (σ : Perm (Fin N)) :
    Continuous (permAction (α := α) σ) :=
  continuous_pi fun i ↦ continuous_apply (σ i)

/-- A configuration domain $\Omega \subseteq \alpha^N$ is invariant under particle permutations. -/
@[expose] def IsPermInvariantSet {α : Type*} {N : ℕ} (Ω : Set (Fin N → α)) : Prop :=
  ∀ (σ : Perm (Fin N)) {R : Fin N → α}, R ∈ Ω → permAction σ R ∈ Ω

@[simp]
lemma isPermInvariantSet_univ {α : Type*} {N : ℕ} :
    IsPermInvariantSet (univ : Set (Fin N → α)) :=
  fun _ _ _ ↦ trivial

/-- A configuration $\bm R = (\mathbf{r}_1, \dots, \mathbf{r}_N)$ contains a collision when
$\mathbf{r}_i = \mathbf{r}_j$ for some $i \ne j$. -/
@[expose] def HasCollision {α : Type*} {N : ℕ} (R : Fin N → α) : Prop :=
  ¬ Function.Injective R

lemma hasCollision_iff_exists_ne {α : Type*} {N : ℕ} (R : Fin N → α) :
    HasCollision R ↔ ∃ i j : Fin N, i ≠ j ∧ R i = R j := by
  unfold HasCollision Function.Injective
  push Not
  exact ⟨fun ⟨i, j, hR, hij⟩ ↦ ⟨i, j, hij, hR⟩, fun ⟨i, j, hij, hR⟩ ↦ ⟨i, j, hR, hij⟩⟩

/-- A function $\phi$ is symmetric (bosonic) on $\Omega$ when
$\phi(\mathbf{r}_{\sigma(1)}, \dots, \mathbf{r}_{\sigma(N)}) = \phi(\mathbf{r}_1, \dots,
\mathbf{r}_N)$ for all $\sigma \in S_N$ and $\bm R \in \Omega$. -/
@[expose] def IsSymmetricOn {α E : Type*} {N : ℕ} (Ω : Set (Fin N → α))
    (φ : (Fin N → α) → E) : Prop :=
  ∀ (σ : Perm (Fin N)) {R : Fin N → α}, R ∈ Ω → φ (permAction σ R) = φ R

/-- A function $\psi$ into a $\mathbb{Z}$-module $E$ is antisymmetric (fermionic) on $\Omega$
when $\psi(\mathbf{r}_1, \dots, \mathbf{r}_N) = (-1)^\sigma \psi(\mathbf{r}_{\sigma(1)}, \dots,
\mathbf{r}_{\sigma(N)})$ for all $\sigma \in S_N$ and $\bm R \in \Omega$. -/
@[expose] def IsAntisymmetricOn {α E : Type*} [AddCommGroup E] {N : ℕ}
    (Ω : Set (Fin N → α)) (ψ : (Fin N → α) → E) : Prop :=
  ∀ (σ : Perm (Fin N)) {R : Fin N → α}, R ∈ Ω →
    ψ R = (Perm.sign σ : ℤ) • ψ (permAction σ R)

/-- A continuous signature encoder $\bm\eta : \Omega \to V$ satisfies Property 1 (continuity and
antisymmetry on $\Omega$) and Property 2 ($\bm\eta(\bm R) = 0$ only if $\bm R$ contains a
collision). -/
structure IsSignatureEncoderOn {α V : Type*} [TopologicalSpace α] [AddCommGroup V]
    [TopologicalSpace V] {N : ℕ} (Ω : Set (Fin N → α)) (η : (Fin N → α) → V) : Prop where
  /-- Continuity of $\bm\eta$ on $\Omega$. -/
  continuousOn : ContinuousOn η Ω
  /-- Property 1: antisymmetry of $\bm\eta$ under particle permutations on $\Omega$. -/
  antisymmetricOn : IsAntisymmetricOn Ω η
  /-- Property 2: $\bm\eta(\bm R) = 0$ implies $\bm R$ has a collision. -/
  eq_zero_imp_collision : ∀ {R : Fin N → α}, R ∈ Ω → η R = 0 → HasCollision R

/-- Union of the two opposite embeddings $(\bm R, \bm\eta(\bm R))$ and $(\bm R, -\bm\eta(\bm R))$
for $\bm R \in \Omega$. -/
def twoSheetGraph {α V : Type*} [Neg V] {N : ℕ} (Ω : Set (Fin N → α))
    (η : (Fin N → α) → V) : Set ((Fin N → α) × V) :=
  (fun R ↦ (R, η R)) '' Ω ∪ (fun R ↦ (R, -η R)) '' Ω

/-- The lifted function $\Psi$ defined on the union of the two opposite embeddings
$(\bm R, \bm\eta(\bm R)) \mapsto \psi(\bm R)$ and $(\bm R, -\bm\eta(\bm R)) \mapsto -\psi(\bm R)$,
extended by $0$ outside the two sheets. -/
noncomputable def sheetLiftedFun {α V E : Type*} [AddCommGroup V] [AddCommGroup E] {N : ℕ}
    (Ω : Set (Fin N → α)) (η : (Fin N → α) → V) (ψ : (Fin N → α) → E)
    (p : (Fin N → α) × V) : E := by
  classical
  exact if p.1 ∈ Ω ∧ p.2 = η p.1 then ψ p.1
    else if p.1 ∈ Ω ∧ p.2 = -η p.1 then -ψ p.1
    else 0

end Definitions

section BasicProperties

lemma isAntisymmetricOn_iff_permAction_eq {α E : Type*} [AddCommGroup E] {N : ℕ}
    {Ω : Set (Fin N → α)} {ψ : (Fin N → α) → E} :
    IsAntisymmetricOn Ω ψ ↔
      ∀ (σ : Perm (Fin N)) {R : Fin N → α}, R ∈ Ω →
        ψ (permAction σ R) = (Perm.sign σ : ℤ) • ψ R := by
  constructor
  · intro h σ R hR
    have h1 := h σ hR
    have hsq : (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 := by
      cases Int.units_eq_one_or (Perm.sign σ) with
      | inl hpos => simp [hpos]
      | inr hneg => simp [hneg]
    calc
      ψ (permAction σ R) = (1 : ℤ) • ψ (permAction σ R) := (one_zsmul _).symm
      _ = ((Perm.sign σ : ℤ) * (Perm.sign σ : ℤ)) • ψ (permAction σ R) := by rw [hsq]
      _ = (Perm.sign σ : ℤ) • ((Perm.sign σ : ℤ) • ψ (permAction σ R)) := mul_smul _ _ _
      _ = (Perm.sign σ : ℤ) • ψ R := by rw [← h1]
  · intro h σ R hR
    have h1 := h σ hR
    have hsq : (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 := by
      cases Int.units_eq_one_or (Perm.sign σ) with
      | inl hpos => simp [hpos]
      | inr hneg => simp [hneg]
    calc
      ψ R = (1 : ℤ) • ψ R := (one_zsmul _).symm
      _ = ((Perm.sign σ : ℤ) * (Perm.sign σ : ℤ)) • ψ R := by rw [hsq]
      _ = (Perm.sign σ : ℤ) • ((Perm.sign σ : ℤ) • ψ R) := mul_smul _ _ _
      _ = (Perm.sign σ : ℤ) • ψ (permAction σ R) := by rw [← h1]

/-- Any antisymmetric function into a torsion-free additive group vanishes at every collision. -/
theorem IsAntisymmetricOn.eq_zero_of_hasCollision {α E : Type*} [AddCommGroup E]
    [NoZeroSMulDivisors ℤ E] {N : ℕ} {Ω : Set (Fin N → α)} {ψ : (Fin N → α) → E}
    (hψ : IsAntisymmetricOn Ω ψ) {R : Fin N → α} (hR : R ∈ Ω) (hcol : HasCollision R) :
    ψ R = 0 := by
  rw [hasCollision_iff_exists_ne] at hcol
  rcases hcol with ⟨i, j, hij, hRij⟩
  have hfix : permAction (swap i j) R = R := by
    ext k
    simp only [permAction_apply, swap_apply_def]
    split_ifs with hki hkj
    · subst hki; exact hRij.symm
    · subst hkj; exact hRij
    · rfl
  have hanti := hψ (swap i j) hR
  rw [hfix, Perm.sign_swap hij] at hanti
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hanti
  have htwo : (2 : ℤ) • ψ R = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hanti
  exact (smul_eq_zero.mp htwo).resolve_left (by decide)

/-- A signature encoder vanishes on $\Omega$ if and only if the configuration has a collision. -/
theorem IsSignatureEncoderOn.eq_zero_iff_hasCollision {α V : Type*} [TopologicalSpace α]
    [AddCommGroup V] [TopologicalSpace V] [NoZeroSMulDivisors ℤ V] {N : ℕ}
    {Ω : Set (Fin N → α)} {η : (Fin N → α) → V}
    (hη : IsSignatureEncoderOn Ω η) {R : Fin N → α} (hR : R ∈ Ω) :
    η R = 0 ↔ HasCollision R :=
  ⟨hη.eq_zero_imp_collision hR, hη.antisymmetricOn.eq_zero_of_hasCollision hR⟩

/-- At a collision-free configuration, a signature encoder takes distinct opposite values
$\bm\eta(\bm R) \ne -\bm\eta(\bm R)$ and changes sign according to permutation parity. -/
theorem IsSignatureEncoderOn.ne_neg_of_not_hasCollision {α V : Type*} [TopologicalSpace α]
    [AddCommGroup V] [TopologicalSpace V] [NoZeroSMulDivisors ℤ V] {N : ℕ}
    {Ω : Set (Fin N → α)} {η : (Fin N → α) → V}
    (hη : IsSignatureEncoderOn Ω η) {R : Fin N → α} (hR : R ∈ Ω) (hnc : ¬ HasCollision R) :
    η R ≠ -η R := by
  intro heq
  have htwo : (2 : ℤ) • η R = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp heq
  have hzero : η R = 0 := (smul_eq_zero.mp htwo).resolve_left (by decide)
  exact hnc (hη.eq_zero_imp_collision hR hzero)

lemma mem_twoSheetGraph_iff {α V : Type*} [Neg V] {N : ℕ} {Ω : Set (Fin N → α)}
    {η : (Fin N → α) → V} {p : (Fin N → α) × V} :
    p ∈ twoSheetGraph Ω η ↔ p.1 ∈ Ω ∧ (p.2 = η p.1 ∨ p.2 = -η p.1) := by
  simp only [twoSheetGraph, mem_union, mem_image]
  constructor
  · rintro (⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩)
    · exact ⟨hR, Or.inl rfl⟩
    · exact ⟨hR, Or.inr rfl⟩
  · rintro ⟨hR, h1 | h2⟩
    · left; refine ⟨p.1, hR, Prod.ext rfl h1.symm⟩
    · right; refine ⟨p.1, hR, Prod.ext rfl h2.symm⟩

/-- Well-definedness on the positive sheet: $\Psi(\bm R, \bm\eta(\bm R)) = \psi(\bm R)$. -/
theorem sheetLiftedFun_pos {α V E : Type*} [AddCommGroup V] [AddCommGroup E] {N : ℕ}
    {Ω : Set (Fin N → α)} {η : (Fin N → α) → V} {ψ : (Fin N → α) → E}
    {R : Fin N → α} (hR : R ∈ Ω) :
    sheetLiftedFun Ω η ψ (R, η R) = ψ R := by
  classical
  simp [sheetLiftedFun, hR]

/-- Well-definedness on the negative sheet: $\Psi(\bm R, -\bm\eta(\bm R)) = -\psi(\bm R)$,
using consistency on collisions where $\bm\eta(\bm R) = 0$ and $\psi(\bm R) = 0$. -/
theorem sheetLiftedFun_neg {α V E : Type*} [AddCommGroup V] [TopologicalSpace α]
    [TopologicalSpace V] [NoZeroSMulDivisors ℤ V] [AddCommGroup E] [NoZeroSMulDivisors ℤ E]
    {N : ℕ} {Ω : Set (Fin N → α)} {η : (Fin N → α) → V} {ψ : (Fin N → α) → E}
    (hη : IsSignatureEncoderOn Ω η) (hψ : IsAntisymmetricOn Ω ψ)
    {R : Fin N → α} (hR : R ∈ Ω) :
    sheetLiftedFun Ω η ψ (R, -η R) = -ψ R := by
  classical
  simp only [sheetLiftedFun, hR, true_and, ite_true]
  split_ifs with heq
  · have htwo : (2 : ℤ) • η R = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp heq.symm
    have hη0 : η R = 0 := (smul_eq_zero.mp htwo).resolve_left (by decide)
    have hcol : HasCollision R := hη.eq_zero_imp_collision hR hη0
    have hψ0 : ψ R = 0 := hψ.eq_zero_of_hasCollision hR hcol
    simp [hψ0]
  · rfl

/-- Property 3 on the two-sheeted graph: $\Psi(\bm R, -\bm\eta) = -\Psi(\bm R, \bm\eta)$. -/
theorem sheetLiftedFun_odd_aux {α V E : Type*} [AddCommGroup V] [TopologicalSpace α]
    [TopologicalSpace V] [NoZeroSMulDivisors ℤ V] [AddCommGroup E] [NoZeroSMulDivisors ℤ E]
    {N : ℕ} {Ω : Set (Fin N → α)} {η : (Fin N → α) → V} {ψ : (Fin N → α) → E}
    (hη : IsSignatureEncoderOn Ω η) (hψ : IsAntisymmetricOn Ω ψ)
    {p : (Fin N → α) × V} (hp : p ∈ twoSheetGraph Ω η) :
    sheetLiftedFun Ω η ψ (p.1, -p.2) = -sheetLiftedFun Ω η ψ p := by
  rcases mem_twoSheetGraph_iff.mp hp with ⟨hR, h1 | h2⟩
  · have hp_eq : p = (p.1, η p.1) := Prod.ext rfl h1
    rw [hp_eq]
    simp only
    rw [sheetLiftedFun_pos hR, sheetLiftedFun_neg hη hψ hR]
  · have hp_eq : p = (p.1, -η p.1) := Prod.ext rfl h2
    rw [hp_eq]
    simp only [neg_neg]
    rw [sheetLiftedFun_pos hR, sheetLiftedFun_neg hη hψ hR, neg_neg]

/-- Property 4 on the two-sheeted graph: $\Psi(\sigma \cdot \bm R, \bm\eta) =
\Psi(\bm R, \bm\eta)$ for all $\sigma \in S_N$ when $\Omega$ is $S_N$-invariant. -/
theorem sheetLiftedFun_perm_invariant {α V E : Type*} [AddCommGroup V] [TopologicalSpace α]
    [TopologicalSpace V] [NoZeroSMulDivisors ℤ V] [AddCommGroup E] [NoZeroSMulDivisors ℤ E]
    {N : ℕ} {Ω : Set (Fin N → α)} (hΩ : IsPermInvariantSet Ω)
    {η : (Fin N → α) → V} {ψ : (Fin N → α) → E}
    (hη : IsSignatureEncoderOn Ω η) (hψ : IsAntisymmetricOn Ω ψ)
    (σ : Perm (Fin N)) {p : (Fin N → α) × V} (hp : p ∈ twoSheetGraph Ω η) :
    sheetLiftedFun Ω η ψ (permAction σ p.1, p.2) = sheetLiftedFun Ω η ψ p := by
  rcases mem_twoSheetGraph_iff.mp hp with ⟨hR, h1 | h2⟩
  · have hσR : permAction σ p.1 ∈ Ω := hΩ σ hR
    have hησ : η (permAction σ p.1) = (Perm.sign σ : ℤ) • η p.1 :=
      (isAntisymmetricOn_iff_permAction_eq.mp hη.antisymmetricOn) σ hR
    have hψσ : ψ (permAction σ p.1) = (Perm.sign σ : ℤ) • ψ p.1 :=
      (isAntisymmetricOn_iff_permAction_eq.mp hψ) σ hR
    have hp_eq : p = (p.1, η p.1) := Prod.ext rfl h1
    rw [hp_eq]
    simp only
    rw [sheetLiftedFun_pos hR]
    cases Int.units_eq_one_or (Perm.sign σ) with
    | inl hpos =>
      rw [hpos, Units.val_one, one_zsmul] at hησ hψσ
      rw [← hησ, sheetLiftedFun_pos hσR, hψσ]
    | inr hneg =>
      rw [hneg, Units.val_neg, Units.val_one, neg_smul, one_zsmul] at hησ hψσ
      have hη_eq : η p.1 = -η (permAction σ p.1) := by rw [hησ, neg_neg]
      rw [hη_eq, sheetLiftedFun_neg hη hψ hσR, hψσ, neg_neg]
  · have hσR : permAction σ p.1 ∈ Ω := hΩ σ hR
    have hησ : η (permAction σ p.1) = (Perm.sign σ : ℤ) • η p.1 :=
      (isAntisymmetricOn_iff_permAction_eq.mp hη.antisymmetricOn) σ hR
    have hψσ : ψ (permAction σ p.1) = (Perm.sign σ : ℤ) • ψ p.1 :=
      (isAntisymmetricOn_iff_permAction_eq.mp hψ) σ hR
    have hp_eq : p = (p.1, -η p.1) := Prod.ext rfl h2
    rw [hp_eq]
    simp only
    rw [sheetLiftedFun_neg hη hψ hR]
    cases Int.units_eq_one_or (Perm.sign σ) with
    | inl hpos =>
      rw [hpos, Units.val_one, one_zsmul] at hησ hψσ
      rw [← hησ, sheetLiftedFun_neg hη hψ hσR, hψσ]
    | inr hneg =>
      rw [hneg, Units.val_neg, Units.val_one, neg_smul, one_zsmul] at hησ hψσ
      have hη_eq : -η p.1 = η (permAction σ p.1) := by rw [hησ]
      rw [hη_eq, sheetLiftedFun_pos hσR, hψσ]

/-- Continuity of the lifted function on the two-sheeted graph when $\Omega$ is compact and
$\alpha, V$ are Hausdorff. -/
theorem continuousOn_sheetLiftedFun {α V E : Type*} [TopologicalSpace α] [T2Space α]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
    [NoZeroSMulDivisors ℤ V] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [NoZeroSMulDivisors ℤ E] {N : ℕ} {Ω : Set (Fin N → α)} (hΩ : IsCompact Ω)
    {η : (Fin N → α) → V} {ψ : (Fin N → α) → E}
    (hη : IsSignatureEncoderOn Ω η) (hψ_anti : IsAntisymmetricOn Ω ψ)
    (hψ_cont : ContinuousOn ψ Ω) :
    ContinuousOn (sheetLiftedFun Ω η ψ) (twoSheetGraph Ω η) := by
  let S₁ : Set ((Fin N → α) × V) := (fun R ↦ (R, η R)) '' Ω
  let S₂ : Set ((Fin N → α) × V) := (fun R ↦ (R, -η R)) '' Ω
  have hS₁_comp : IsCompact S₁ :=
    hΩ.image_of_continuousOn (continuousOn_id.prodMk hη.continuousOn)
  have hS₂_comp : IsCompact S₂ :=
    hΩ.image_of_continuousOn (continuousOn_id.prodMk hη.continuousOn.neg)
  have hS₁_closed : IsClosed S₁ := hS₁_comp.isClosed
  have hS₂_closed : IsClosed S₂ := hS₂_comp.isClosed
  have hcont₁ : ContinuousOn (sheetLiftedFun Ω η ψ) S₁ := by
    have heq : EqOn (sheetLiftedFun Ω η ψ) (fun p ↦ ψ p.1) S₁ := by
      rintro p ⟨R, hR, rfl⟩
      exact sheetLiftedFun_pos hR
    refine (hψ_cont.comp continuousOn_fst ?_).congr heq
    rintro p ⟨R, hR, rfl⟩
    exact hR
  have hcont₂ : ContinuousOn (sheetLiftedFun Ω η ψ) S₂ := by
    have heq : EqOn (sheetLiftedFun Ω η ψ) (fun p ↦ -ψ p.1) S₂ := by
      rintro p ⟨R, hR, rfl⟩
      exact sheetLiftedFun_neg hη hψ_anti hR
    refine (hψ_cont.neg.comp continuousOn_fst ?_).congr heq
    rintro p ⟨R, hR, rfl⟩
    exact hR
  exact hcont₁.union_of_isClosed hcont₂ hS₁_closed hS₂_closed

end BasicProperties

section MainTheorem

/-- **Fermion–Boson Lifting Theorem** (`main.tex` Section 1, Eqs. `\eqref{psi-Psi}`–
`\eqref{Psi-even}`, and Section 3 Eq. `\eqref{eq:tPsi}`).

Given a compact $S_N$-invariant domain $\Omega$ in a metric configuration space, a continuous
signature encoder $\bm\eta : \Omega \to V$ into a normed real vector space $V$,
and a continuous antisymmetric wavefunction $\psi : \Omega \to \mathbb{C}$, there exist globally
continuous functions $\Psi, \Psi_0 : \Omega \times V \to \mathbb{C}$ such that:
1. $\Psi(\bm R, \bm\eta(\bm R)) = \psi(\bm R)$ for all $\bm R \in \Omega$ (restriction to the
   physical sector recovers $\psi$),
2. $\Psi(\bm R, -\bm\eta) = -\Psi(\bm R, \bm\eta)$ for all $(\bm R, \bm\eta) \in \Omega \times V$
   (oddness in the auxiliary coordinate),
3. $\Psi(\sigma \cdot \bm R, \bm\eta) = \Psi(\bm R, \bm\eta)$ for all $\sigma \in S_N$ and
   $(\bm R, \bm\eta) \in \Omega \times V$ (permutation invariance in particle coordinates),
4. $\Psi_0(\sigma \cdot \bm R, \bm\eta) = \Psi_0(\bm R, \bm\eta)$ and
   $\Psi(\bm R, \bm\eta) = \frac{1}{2}(\Psi_0(\bm R, \bm\eta) - \Psi_0(\bm R, -\bm\eta))$. -/
theorem fermion_boson_lifting {α V : Type*} [PseudoMetricSpace α] [T2Space α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {Ω : Set (Fin N → α)} (hΩ_comp : IsCompact Ω) (hΩ_inv : IsPermInvariantSet Ω)
    {η : (Fin N → α) → V} (hη : IsSignatureEncoderOn Ω η)
    {ψ : (Fin N → α) → ℂ} (hψ_anti : IsAntisymmetricOn Ω ψ)
    (hψ_cont : ContinuousOn ψ Ω) :
    ∃ Ψ Ψ₀ : Ω × V → ℂ,
      Continuous Ψ ∧ Continuous Ψ₀ ∧
      (∀ (R : Fin N → α) (hR : R ∈ Ω), Ψ (⟨R, hR⟩, η R) = ψ R) ∧
      (∀ (R : Ω) (v : V), Ψ (R, -v) = -Ψ (R, v)) ∧
      (∀ (σ : Perm (Fin N)) (R : Fin N → α) (hR : R ∈ Ω) (v : V),
        Ψ (⟨permAction σ R, hΩ_inv σ hR⟩, v) = Ψ (⟨R, hR⟩, v)) ∧
      (∀ (σ : Perm (Fin N)) (R : Fin N → α) (hR : R ∈ Ω) (v : V),
        Ψ₀ (⟨permAction σ R, hΩ_inv σ hR⟩, v) = Ψ₀ (⟨R, hR⟩, v)) ∧
      (∀ (R : Ω) (v : V), Ψ (R, v) = (Ψ₀ (R, v) - Ψ₀ (R, -v)) / 2) := by
  have : NoZeroSMulDivisors ℤ V := ⟨by
    intro c v hcv
    rw [← Int.cast_smul_eq_zsmul ℝ c v, smul_eq_zero] at hcv
    exact hcv.imp Int.cast_eq_zero.mp id⟩
  let emb : Ω × V → (Fin N → α) × V := fun p ↦ (p.1.1, p.2)
  let G₀ : Set (Ω × V) := emb ⁻¹' twoSheetGraph Ω η
  have hG_comp : IsCompact (twoSheetGraph Ω η) :=
    (hΩ_comp.image_of_continuousOn (continuousOn_id.prodMk hη.continuousOn)).union
      (hΩ_comp.image_of_continuousOn (continuousOn_id.prodMk hη.continuousOn.neg))
  have hG₀_closed : IsClosed G₀ :=
    hG_comp.isClosed.preimage (continuous_subtype_val.prodMap continuous_id)
  have hG₀_cont : ContinuousOn (fun p : Ω × V ↦ sheetLiftedFun Ω η ψ (emb p)) G₀ :=
    (continuousOn_sheetLiftedFun hΩ_comp hη hψ_anti hψ_cont).comp
      (continuous_subtype_val.prodMap continuous_id).continuousOn (fun _ hp ↦ hp)
  let f₀ : C(G₀, ℂ) := ⟨G₀.domRestrict (fun p ↦ sheetLiftedFun Ω η ψ (emb p)), hG₀_cont.domRestrict⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hG₀_closed
  let Ψ₀ : Ω × V → ℂ := fun p ↦
    ((Nat.factorial N : ℂ)⁻¹) *
      ∑ σ : Perm (Fin N), g (⟨permAction σ p.1.1, hΩ_inv σ p.1.2⟩, p.2)
  let Ψ : Ω × V → ℂ := fun p ↦ (Ψ₀ p - Ψ₀ (p.1, -p.2)) / 2
  have hact_cont : ∀ σ : Perm (Fin N),
      Continuous
        (fun p : Ω × V ↦ (⟨permAction σ p.1.1, hΩ_inv σ p.1.2⟩, p.2) : Ω × V → Ω × V) := by
    intro σ
    refine Continuous.prodMk ?_ continuous_snd
    exact ((continuous_permAction σ).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hsum_cont : Continuous
      (fun p : Ω × V ↦ ∑ σ : Perm (Fin N), g (⟨permAction σ p.1.1, hΩ_inv σ p.1.2⟩, p.2)) := by
    classical
    refine Finset.induction_on Finset.univ ?_ ?_
    · simpa using continuous_const
    · intro σ s hσs ih
      simp only [Finset.sum_insert hσs]
      exact (g.continuous.comp (hact_cont σ)).add ih
  have hΨ₀_cont : Continuous Ψ₀ := continuous_const.mul hsum_cont
  have hΨ_cont : Continuous Ψ :=
    (hΨ₀_cont.sub (hΨ₀_cont.comp (continuous_fst.prodMk continuous_snd.neg))).div_const 2
  have hΨ₀_symm : ∀ (σ : Perm (Fin N)) (R : Fin N → α) (hR : R ∈ Ω) (v : V),
      Ψ₀ (⟨permAction σ R, hΩ_inv σ hR⟩, v) = Ψ₀ (⟨R, hR⟩, v) := by
    intro σ R hR v
    dsimp only [Ψ₀]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
    rfl
  have hg_eq : ∀ (p : Ω × V), emb p ∈ twoSheetGraph Ω η →
      g p = sheetLiftedFun Ω η ψ (emb p) := by
    intro p hp
    exact DFunLike.congr_fun hg ⟨p, hp⟩
  have hΨ₀_on_G : ∀ (p : Ω × V), emb p ∈ twoSheetGraph Ω η →
      Ψ₀ p = sheetLiftedFun Ω η ψ (emb p) := by
    intro p hp
    have hsum : ∑ σ : Perm (Fin N), g (⟨permAction σ p.1.1, hΩ_inv σ p.1.2⟩, p.2) =
        ∑ _σ : Perm (Fin N), sheetLiftedFun Ω η ψ (emb p) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hmem : emb (⟨permAction σ p.1.1, hΩ_inv σ p.1.2⟩, p.2) ∈ twoSheetGraph Ω η := by
        rcases mem_twoSheetGraph_iff.mp hp with ⟨hR, h1 | h2⟩
        · have hησ : η (permAction σ p.1.1) = (Perm.sign σ : ℤ) • η p.1.1 :=
            (isAntisymmetricOn_iff_permAction_eq.mp hη.antisymmetricOn) σ hR
          rw [mem_twoSheetGraph_iff]
          refine ⟨hΩ_inv σ hR, ?_⟩
          cases Int.units_eq_one_or (Perm.sign σ) with
          | inl hpos =>
            rw [hpos, Units.val_one, one_zsmul] at hησ
            left
            exact h1.trans hησ.symm
          | inr hneg =>
            rw [hneg, Units.val_neg, Units.val_one, neg_smul, one_zsmul] at hησ
            right
            change p.2 = -η (permAction σ p.1.1)
            rw [hησ, neg_neg]
            exact h1
        · have hησ : η (permAction σ p.1.1) = (Perm.sign σ : ℤ) • η p.1.1 :=
            (isAntisymmetricOn_iff_permAction_eq.mp hη.antisymmetricOn) σ hR
          rw [mem_twoSheetGraph_iff]
          refine ⟨hΩ_inv σ hR, ?_⟩
          cases Int.units_eq_one_or (Perm.sign σ) with
          | inl hpos =>
            rw [hpos, Units.val_one, one_zsmul] at hησ
            right
            change p.2 = -η (permAction σ p.1.1)
            rw [hησ]
            exact h2
          | inr hneg =>
            rw [hneg, Units.val_neg, Units.val_one, neg_smul, one_zsmul] at hησ
            left
            change p.2 = η (permAction σ p.1.1)
            rw [hησ]
            exact h2
      rw [hg_eq _ hmem]
      exact sheetLiftedFun_perm_invariant hΩ_inv hη hψ_anti σ hp
    have hfac : ((Nat.factorial N : ℂ)⁻¹) * (Fintype.card (Perm (Fin N)) : ℂ) = 1 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      have hne : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      exact inv_mul_cancel₀ hne
    simp only [Ψ₀, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, hfac, one_mul]
  refine ⟨Ψ, Ψ₀, hΨ_cont, hΨ₀_cont, ?_, ?_, ?_, hΨ₀_symm, fun _ _ ↦ rfl⟩
  · intro R hR
    have hp₁ : emb (⟨R, hR⟩, η R) ∈ twoSheetGraph Ω η :=
      mem_twoSheetGraph_iff.mpr ⟨hR, Or.inl rfl⟩
    have hp₂ : emb (⟨R, hR⟩, -η R) ∈ twoSheetGraph Ω η :=
      mem_twoSheetGraph_iff.mpr ⟨hR, Or.inr rfl⟩
    simp only [Ψ]
    rw [hΨ₀_on_G _ hp₁, hΨ₀_on_G _ hp₂]
    change (sheetLiftedFun Ω η ψ (R, η R) - sheetLiftedFun Ω η ψ (R, -η R)) / 2 = ψ R
    rw [sheetLiftedFun_pos hR, sheetLiftedFun_neg hη hψ_anti hR]
    ring
  · intro R v
    simp only [Ψ, neg_neg]
    ring
  · intro σ R hR v
    simp only [Ψ]
    rw [hΨ₀_symm σ R hR v, hΨ₀_symm σ R hR (-v)]

/-- **Converse of Fermion–Boson Lifting** (`main.tex` lines 155–156): restricting any function
$\Psi(\bm R, \bm\eta)$ that is odd in $\bm\eta$ (Property 3) and permutation-invariant in $\bm R$
(Property 4) to the physical sector $\bm\eta = \bm\eta(\bm R)$ yields an antisymmetric function
$\psi(\bm R) = \Psi(\bm R, \bm\eta(\bm R))$. -/
theorem restrict_lifted_isAntisymmetric {α V E : Type*} [AddCommGroup V] [AddCommGroup E]
    {N : ℕ} {Ω : Set (Fin N → α)} (hΩ_inv : IsPermInvariantSet Ω)
    {η : (Fin N → α) → V} (hη_anti : IsAntisymmetricOn Ω η)
    {Ψ : (Fin N → α) × V → E}
    (hΨ_odd : ∀ {R : Fin N → α} (v : V), R ∈ Ω → Ψ (R, -v) = -Ψ (R, v))
    (hΨ_perm : ∀ (σ : Perm (Fin N)) {R : Fin N → α} (v : V),
      R ∈ Ω → Ψ (permAction σ R, v) = Ψ (R, v)) :
    IsAntisymmetricOn Ω (fun R ↦ Ψ (R, η R)) := by
  rw [isAntisymmetricOn_iff_permAction_eq]
  intro σ R hR
  have hησ : η (permAction σ R) = (Perm.sign σ : ℤ) • η R :=
    (isAntisymmetricOn_iff_permAction_eq.mp hη_anti) σ hR
  rw [hησ]
  cases Int.units_eq_one_or (Perm.sign σ) with
  | inl hpos =>
    simp only [hpos, Units.val_one, one_zsmul]
    exact hΨ_perm σ (η R) hR
  | inr hneg =>
    simp only [hneg, Units.val_neg, Units.val_one, neg_smul, one_zsmul]
    rw [hΨ_odd (η R) (hΩ_inv σ hR), hΨ_perm σ (η R) hR]

end MainTheorem

end Papers.arxiv_2510_11431
