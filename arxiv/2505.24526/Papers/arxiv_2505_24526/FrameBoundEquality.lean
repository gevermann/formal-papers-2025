module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.FrameBound
public import Papers.arxiv_2505_24526.ZonotopeInclusion

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.Compact

/-!
# Equality Conditions for the Tight-Frame Coherence Bound and Uniform-Weight Attainment

This module completes the tight-frame coherence characterization by establishing exact necessary
and sufficient conditions for equality in the König–Tomczak-Jaegermann bound over any `RCLike`
scalar field `𝕜` and arbitrary index type `ι`, specializing to finite frames (`Fin N`), sequences
(`ℕ`), and uniform weights (`\mu_{\mathbb{K}}(n, N)`), and proving the sign-weighted frame
reconstruction identity for maximal tight frames, for Tomasz Kobos, *Spaces with the maximal
projection constant revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.frameEquiangularFiber`: the fiber of nonzero frame indices `i : ι`
  whose normalized vector `(‖u i‖⁻¹ : ℝ) • u i` is a unimodular scalar multiple `η • w` of `w`.
- `Papers.arxiv_2505_24526.SatisfiesFrameBoundEquality`: the equality condition characterizing
  saturation of `konigTomczakBound 𝕜 n`: zero-support equivalence `t i = 0 ↔ u i = 0`, projective
  alignment of all nonzero `u i` onto a maximal ETF `w` with equal fiber `ℓ₂`-weight
  `1 / Matrix.gerzonBound 𝕜 n`, and norm proportionality `‖u i‖ = √n * t i`.
- `Papers.arxiv_2505_24526.frame_coherence_tsum_eq_konigTomczakBound_iff`,
  `Papers.arxiv_2505_24526.frame_coherence_sum_eq_konigTomczakBound_iff`,
  `Papers.arxiv_2505_24526.frame_coherence_nat_tsum_eq_konigTomczakBound_iff`,
  `Papers.arxiv_2505_24526.frame_coherence_uniform_sum_eq_konigTomczakBound_iff`: equality
  characterizations across arbitrary index types, `Fin N`, `ℕ`, and uniform weights.
- `Papers.arxiv_2505_24526.quasimaxRelProjectionConstant_le_konigTomczakBound`,
  `Papers.arxiv_2505_24526.quasimaxRelProjectionConstant_eq_konigTomczakBound_iff`: uniform
  upper bound $\mu_{\mathbb{K}}(n, N) \le \delta_{\mathbb{K}}(n)$ and divisibility
  characterization $\mu_{\mathbb{K}}(n, N) = \delta_{\mathbb{K}}(n) \iff d_{\mathbb{K}}(n) \mid N$
  via compactness of the space of `1`-tight frames of length `N`.
- `Papers.arxiv_2505_24526.eq_smul_tsum_scalarSign_of_eq`,
  `Papers.arxiv_2505_24526.eq_smul_sum_scalarSign_of_eq`: sign-weighted reconstruction formula
  for `1`-tight frames attaining `konigTomczakBound 𝕜 n`.

## Source correspondence

Corresponds to Theorem 1.1 (`\label{twrbound}`, lines 113–129), Section 2 (lines 254–297), Remark
2.1 (`\label{remprojconst}`, lines 298–302), and Lemma 3.3 (`\label{lemtiui}`, lines 413–419) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open Matrix
open scoped InnerProductSpace ComplexConjugate

/-! ### 1. Projective Fibers and the Repaired Frame-Bound Equality Condition -/

section EqualityPredicate

/-- The fiber of nonzero indices `i : ι` whose normalized frame vector `(‖u i‖⁻¹ : ℝ) • u i`
equals `η • w` for some unimodular scalar `η : 𝕜` (`‖η‖ = 1`). -/
def frameEquiangularFiber (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {ι : Type*}
    (u : ι → EuclideanSpace 𝕜 (Fin n)) (w : EuclideanSpace 𝕜 (Fin n)) : Set ι :=
  {i : ι | u i ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ (‖u i‖⁻¹ : ℝ) • u i = η • w}

/-- Defining formula for `frameEquiangularFiber`. -/
theorem frameEquiangularFiber_def (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {ι : Type*}
    (u : ι → EuclideanSpace 𝕜 (Fin n)) (w : EuclideanSpace 𝕜 (Fin n)) :
    frameEquiangularFiber 𝕜 u w =
      {i : ι | u i ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ (‖u i‖⁻¹ : ℝ) • u i = η • w} := by rfl

@[simp, grind =]
theorem mem_frameEquiangularFiber_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} {w : EuclideanSpace 𝕜 (Fin n)} {i : ι} :
    i ∈ frameEquiangularFiber 𝕜 u w ↔
      u i ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ (‖u i‖⁻¹ : ℝ) • u i = η • w := Iff.rfl

/-- Two vectors of a maximal ETF (`2 ≤ n`) cannot share a unimodular scalar multiple. -/
theorem IsMaximalETF.eq_of_smul_eq_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {j₁ j₂ : Fin (Matrix.gerzonBound 𝕜 n)} {η₁ η₂ : 𝕜} (hη₁ : ‖η₁‖ = 1) (hη₂ : ‖η₂‖ = 1)
    (heq : η₁ • w j₁ = η₂ • w j₂) : j₁ = j₂ := by
  by_contra hne
  have h1 : ‖⟪η₁ • w j₁, η₂ • w j₂⟫_𝕜‖ = Matrix.welchMaxCoherence 𝕜 n := by
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hη₁, hη₂,
      one_mul, one_mul, hw.norm_inner_of_ne hne]
  have h2 : ‖⟪η₁ • w j₁, η₂ • w j₂⟫_𝕜‖ = 1 := by
    rw [heq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, norm_smul, hη₂, hw.norm_eq_one j₂,
      mul_one, one_pow, RCLike.ofReal_one, norm_one]
  linarith [Matrix.welchMaxCoherence_lt_one 𝕜 (by omega : 1 ≤ n)]

/-- In dimension `2 ≤ n`, any index `i : ι` belongs to at most one equiangular fiber of a
maximal ETF `w`. -/
theorem IsMaximalETF.eq_of_mem_frameEquiangularFiber {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {i : ι} {j₁ j₂ : Fin (Matrix.gerzonBound 𝕜 n)}
    (hj₁ : i ∈ frameEquiangularFiber 𝕜 u (w j₁))
    (hj₂ : i ∈ frameEquiangularFiber 𝕜 u (w j₂)) : j₁ = j₂ := by
  rcases mem_frameEquiangularFiber_iff.mp hj₁ with ⟨_, η₁, hη₁, h₁⟩
  rcases mem_frameEquiangularFiber_iff.mp hj₂ with ⟨_, η₂, hη₂, h₂⟩
  exact hw.eq_of_smul_eq_smul hn hη₁ hη₂ (h₁.symm.trans h₂)

/-- Distinct equiangular fibers of a maximal ETF (`2 ≤ n`) are disjoint. -/
theorem IsMaximalETF.disjoint_frameEquiangularFiber {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} (u : ι → EuclideanSpace 𝕜 (Fin n))
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {j₁ j₂ : Fin (Matrix.gerzonBound 𝕜 n)} (hne : j₁ ≠ j₂) :
    Disjoint (frameEquiangularFiber 𝕜 u (w j₁)) (frameEquiangularFiber 𝕜 u (w j₂)) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (hw.eq_of_mem_frameEquiangularFiber hn h₁ h₂)

/-- The repaired equality characterization for attaining `konigTomczakBound 𝕜 n` on a `1`-tight
frame `u` with weights `t`: zero-support equivalence, projective alignment of all nonzero `u i`
onto a maximal ETF `w` with equal `ℓ₂`-weight `1 / Matrix.gerzonBound 𝕜 n` on each projective
fiber, and norm proportionality `‖u i‖ = √n * t i`. -/
def SatisfiesFrameBoundEquality (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {ι : Type*}
    (u : ι → EuclideanSpace 𝕜 (Fin n)) (t : ι → ℝ) : Prop :=
  (∀ i, t i = 0 ↔ u i = 0) ∧
  (∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w ∧
    (∀ i, u i ≠ 0 → ∃ j, i ∈ frameEquiangularFiber 𝕜 u (w j)) ∧
    (∀ j, HasSum (fun i : frameEquiangularFiber 𝕜 u (w j) ↦ (t i.1) ^ 2)
      (1 / (Matrix.gerzonBound 𝕜 n : ℝ)))) ∧
  (∀ i, ‖u i‖ = √(n : ℝ) * t i)

/-- Defining formula for `SatisfiesFrameBoundEquality`. -/
theorem satisfiesFrameBoundEquality_def (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {ι : Type*}
    (u : ι → EuclideanSpace 𝕜 (Fin n)) (t : ι → ℝ) :
    SatisfiesFrameBoundEquality 𝕜 u t =
      ((∀ i, t i = 0 ↔ u i = 0) ∧
      (∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w ∧
        (∀ i, u i ≠ 0 → ∃ j, i ∈ frameEquiangularFiber 𝕜 u (w j)) ∧
        (∀ j, HasSum (fun i : frameEquiangularFiber 𝕜 u (w j) ↦ (t i.1) ^ 2)
          (1 / (Matrix.gerzonBound 𝕜 n : ℝ)))) ∧
      (∀ i, ‖u i‖ = √(n : ℝ) * t i)) := by rfl

@[simp, grind =]
theorem satisfiesFrameBoundEquality_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} {t : ι → ℝ} :
    SatisfiesFrameBoundEquality 𝕜 u t ↔
      (∀ i, t i = 0 ↔ u i = 0) ∧
      (∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w ∧
        (∀ i, u i ≠ 0 → ∃ j, i ∈ frameEquiangularFiber 𝕜 u (w j)) ∧
        (∀ j, HasSum (fun i : frameEquiangularFiber 𝕜 u (w j) ↦ (t i.1) ^ 2)
          (1 / (Matrix.gerzonBound 𝕜 n : ℝ)))) ∧
      (∀ i, ‖u i‖ = √(n : ℝ) * t i) := Iff.rfl

/-- For `1 ≤ n`, every projective fiber in `SatisfiesFrameBoundEquality` is nonempty. -/
theorem SatisfiesFrameBoundEquality.nonempty_frameEquiangularFiber {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 1 ≤ n) {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} {t : ι → ℝ}
    (hsat : SatisfiesFrameBoundEquality 𝕜 u t) :
    ∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w ∧
      (∀ i, u i ≠ 0 → ∃ j, i ∈ frameEquiangularFiber 𝕜 u (w j)) ∧
      (∀ j, (frameEquiangularFiber 𝕜 u (w j)).Nonempty) ∧
      (∀ j, HasSum (fun i : frameEquiangularFiber 𝕜 u (w j) ↦ (t i.1) ^ 2)
        (1 / (Matrix.gerzonBound 𝕜 n : ℝ))) := by
  obtain ⟨_, ⟨w, hw, hcov, hfib⟩, _⟩ := hsat
  refine ⟨w, hw, hcov, fun j ↦ ?_, hfib⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have _ : IsEmpty (frameEquiangularFiber 𝕜 u (w j)) :=
    ⟨fun ⟨i, hi⟩ ↦ by simp [hemp] at hi⟩
  have hsum := (hfib j).tsum_eq
  rw [tsum_empty] at hsum
  have hd_pos : (0 : ℝ) < Matrix.gerzonBound 𝕜 n := by
    have := Matrix.self_le_gerzonBound 𝕜 n
    exact Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 1 / (Matrix.gerzonBound 𝕜 n : ℝ) := one_div_pos.mpr hd_pos
  linarith

/-- Any finite index type satisfying `SatisfiesFrameBoundEquality` for `2 ≤ n` has cardinality at
least `Matrix.gerzonBound 𝕜 n`. -/
theorem SatisfiesFrameBoundEquality.gerzonBound_le_card {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace 𝕜 (Fin n)} {t : ι → ℝ}
    (hsat : SatisfiesFrameBoundEquality 𝕜 u t) : Matrix.gerzonBound 𝕜 n ≤ Fintype.card ι := by
  classical
  obtain ⟨w, hw, _, hne, _⟩ := hsat.nonempty_frameEquiangularFiber (by omega)
  choose f hf using hne
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦
    hw.eq_of_mem_frameEquiangularFiber hn (hf j₁) (heq ▸ hf j₂)
  exact Fintype.card_le_of_injective f hf_inj |>.trans_eq' (Fintype.card_fin _)

end EqualityPredicate

/-! ### 2. Summability and Sigma-Partition Helpers -/

section Helpers

private lemma hasSum_sigma_fintype {κ : Type*} [Fintype κ] {B : κ → Type*} {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {h : (Σ k : κ, B k) → E} {g : κ → E}
    (hf : ∀ k : κ, HasSum (fun x : B k ↦ h ⟨k, x⟩) (g k)) :
    HasSum h (∑ k : κ, g k) := by
  classical
  let S (k : κ) : Set (Σ k', B k') := Set.range (Sigma.mk k)
  let hk (k : κ) (p : Σ k', B k') : E := if p ∈ S k then h p else 0
  have hmem (k : κ) : HasSum (hk k) (g k) := by
    let ek : B k ≃ S k := Equiv.ofInjective (Sigma.mk k) sigma_mk_injective
    have hcomp : (fun y : S k ↦ hk k y.1) ∘ ek = fun x : B k ↦ h ⟨k, x⟩ := by
      ext x
      have hx : (ek x).1 = ⟨k, x⟩ := rfl
      simp [hk, S, hx]
    have hsub : HasSum (fun y : S k ↦ hk k y.1) (g k) := (ek.hasSum_iff).mp (hcomp.symm ▸ hf k)
    refine (hasSum_subtype_iff_of_support_subset (s := S k) ?_).mp hsub
    intro p hp
    by_contra hpS
    exact hp (by simp [hk, hpS])
  have hsum := hasSum_sum (s := (Finset.univ : Finset κ)) fun k _ ↦ hmem k
  refine hsum.congr_fun fun ⟨k₀, x⟩ ↦ ?_
  rw [Finset.sum_eq_single k₀]
  · simp [hk, S]
  · intro k _ hkk₀
    have hnot : (⟨k₀, x⟩ : Σ k', B k') ∉ S k := by
      rintro ⟨y, hy⟩
      exact hkk₀ (congrArg Sigma.fst hy)
    simp [hk, hnot]
  · intro hnot
    exact (hnot (Finset.mem_univ k₀)).elim

private lemma hasSum_nonneg_eq_zero_forall {α : Type*} {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : HasSum f 0) (a : α) : f a = 0 := by
  have hle : f a ≤ 0 := by
    have hsum := hf.summable.sum_le_tsum ({a} : Finset α) fun b _ ↦ hf0 b
    simpa [hf.tsum_eq] using hsum
  exact le_antisymm hle (hf0 a)

private lemma sum_rankOneMatrix_eq_conjTranspose_mul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    [Fintype ι] (w : ι → EuclideanSpace 𝕜 (Fin n)) :
    ∑ j : ι, rankOneMatrix (w j) = vectorMatrix w * (vectorMatrix w)ᴴ := by
  ext r s
  simp only [Matrix.sum_apply, rankOneMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    vectorMatrix_apply]

private lemma inner_single_one_right {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) (s : Fin n) :
    ⟪v, EuclideanSpace.single s (1 : 𝕜)⟫_𝕜 = star (v s) := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    simp [hrs]
  · intro hrs
    exact (hrs (Finset.mem_univ s)).elim

private lemma hermitianSubmodule_val_sum {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {κ : Type*}
    (s : Finset κ) (f : κ → hermitianSubmodule 𝕜 n) :
    ((∑ k ∈ s, f k : hermitianSubmodule 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜) =
      ∑ k ∈ s, (f k : Matrix (Fin n) (Fin n) 𝕜) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Submodule.coe_add, ih, Finset.sum_insert ha]

private lemma sigma_subtype_ext {α β : Type*} (P : α → Set β) {j₁ j₂ : α} {x : β}
    (h₁ : x ∈ P j₁) (h₂ : x ∈ P j₂) (hj : j₁ = j₂) :
    (⟨j₁, ⟨x, h₁⟩⟩ : Σ j, P j) = ⟨j₂, ⟨x, h₂⟩⟩ := by
  subst hj
  rfl

private noncomputable def exists_mem_frameEquiangularFiber_equiv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    (hcov : ∀ i, u i ≠ 0 → ∃ j, i ∈ frameEquiangularFiber 𝕜 u (w j)) :
    {i : ι // u i ≠ 0} ≃ Σ j : Fin (Matrix.gerzonBound 𝕜 n), frameEquiangularFiber 𝕜 u (w j) := by
  classical
  refine
    { toFun := fun i ↦
        ⟨Classical.choose (hcov i.1 i.2), ⟨i.1, Classical.choose_spec (hcov i.1 i.2)⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨j, i, hi⟩ ↦ ?_ }
  exact sigma_subtype_ext (fun k ↦ frameEquiangularFiber 𝕜 u (w k)) _ hi
    (hw.eq_of_mem_frameEquiangularFiber hn (Classical.choose_spec (hcov i hi.1)) hi)

end Helpers

/-! ### 3. Necessity and Sufficiency for Theorem 1.1 (`konigTomczakBound`) -/

section FrameBoundEqualityThm

private lemma rankOneMatrix_eq_zero_of_sum_smul_of_isMaximalETF {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (hn : 2 ≤ n) {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    (hw : IsMaximalETF 𝕜 w) {g : Fin (Matrix.gerzonBound 𝕜 n) → ℝ}
    (hg : ∑ k : Fin (Matrix.gerzonBound 𝕜 n), g k • rankOneMatrix (w k) = 0)
    (j : Fin (Matrix.gerzonBound 𝕜 n)) : g j = 0 := by
  have heq : Matrix.IsEquiangular (vectorMatrix w) 1 (Matrix.welchMaxCoherence 𝕜 n) :=
    (isMaximalETF_iff.mp hw).isEquiangular
  have hφ_lt : Matrix.welchMaxCoherence 𝕜 n < 1 :=
    Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  have hli := heq.linearIndependent_rankOne_of_lt hφ_lt
  have hli' : LinearIndependent 𝕜 (fun k ↦ rankOneMatrix (w k)) := by
    convert hli using 1
    ext k r s
    simp [rankOneMatrix_apply, vectorMatrix_apply, Matrix.vecMulVec_apply]
  rw [linearIndependent_iff'] at hli'
  have hg' : ∑ k ∈ Finset.univ, (g k : 𝕜) • rankOneMatrix (w k) = 0 := by
    calc ∑ k ∈ Finset.univ, (g k : 𝕜) • rankOneMatrix (w k)
        = ∑ k : Fin (Matrix.gerzonBound 𝕜 n), g k • rankOneMatrix (w k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
      _ = 0 := hg
  exact RCLike.ofReal_eq_zero.mp (hli' Finset.univ (fun k ↦ (g k : 𝕜)) hg' j (Finset.mem_univ j))

private lemma sum_smul_rankOneMatrix_of_isMaximalETF {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    ∑ j : Fin (Matrix.gerzonBound 𝕜 n),
      (((n : ℝ) / Matrix.gerzonBound 𝕜 n : ℝ)) • rankOneMatrix (w j) = 1 := by
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hd_gt : d ≥ n := Matrix.self_le_gerzonBound 𝕜 n
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmat : vectorMatrix w * (vectorMatrix w)ᴴ = (((d : ℝ) / n : ℝ) : 𝕜) • 1 :=
    (isMaximalETF_iff.mp hw).isTightFrameMatrix.2
  calc ∑ j : Fin d, ((n : ℝ) / d) • rankOneMatrix (w j)
      = ((n : ℝ) / d) • ∑ j : Fin d, rankOneMatrix (w j) := Finset.smul_sum.symm
    _ = (((n : ℝ) / d : ℝ) : 𝕜) • (vectorMatrix w * (vectorMatrix w)ᴴ) := by
        rw [sum_rankOneMatrix_eq_conjTranspose_mul, ← algebraMap_smul 𝕜 ((n : ℝ) / d),
          RCLike.algebraMap_eq_ofReal]
    _ = ((((n : ℝ) / d) * ((d : ℝ) / n) : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
        rw [hmat, smul_smul, RCLike.ofReal_mul]
    _ = 1 := by
        rw [show ((n : ℝ) / d) * ((d : ℝ) / n) = 1 by field_simp [hn_pos.ne', hd_pos.ne'],
          RCLike.ofReal_one, one_smul]

private lemma sum_smul_rankOneMatrix_eq_one_imp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {c : Fin (Matrix.gerzonBound 𝕜 n) → ℝ}
    (hc : ∑ j : Fin (Matrix.gerzonBound 𝕜 n), ((n : ℝ) * c j) • rankOneMatrix (w j) = 1)
    (j : Fin (Matrix.gerzonBound 𝕜 n)) :
    c j = 1 / (Matrix.gerzonBound 𝕜 n : ℝ) := by
  have hmat_etf := sum_smul_rankOneMatrix_of_isMaximalETF (by omega : 1 ≤ n) hw
  have hdiff0 : ∑ k : Fin (Matrix.gerzonBound 𝕜 n),
      (((n : ℝ) * c k) - ((n : ℝ) / Matrix.gerzonBound 𝕜 n)) • rankOneMatrix (w k) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hc, hmat_etf, sub_self]
  have hli := rankOneMatrix_eq_zero_of_sum_smul_of_isMaximalETF hn hw hdiff0 j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmul : (n : ℝ) * c j = (n : ℝ) * (1 / (Matrix.gerzonBound 𝕜 n : ℝ)) := by
    simpa [div_eq_mul_inv] using sub_eq_zero.mp hli
  exact mul_left_cancel₀ hn_pos.ne' hmul

private lemma satisfiesFrameBoundEquality_of_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : HasSum (fun i ↦ (t i) ^ 2) 1)
    (heq : (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) = konigTomczakBound 𝕜 n) :
    SatisfiesFrameBoundEquality 𝕜 u t := by
  classical
  let I := {i : ι // u i ≠ 0}
  let φ := Matrix.welchMaxCoherence 𝕜 n
  let d := Matrix.gerzonBound 𝕜 n
  let v : I → EuclideanSpace 𝕜 (Fin n) := fun i ↦ (‖u i.1‖⁻¹ : ℝ) • u i.1
  let w_wt : I → ℝ := fun i ↦ t i.1 * ‖u i.1‖
  let W_sub : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
    Submodule.span ℝ (insert (oneHermitian 𝕜 n) (Set.range fun i : I ↦ rankOneHermitian (v i)))
  let r : ℕ := Module.finrank ℝ W_sub
  let d_term : I × I → ℝ := fun p ↦
    w_wt p.1 * w_wt p.2 *
      ((‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2)
  obtain ⟨⟨hr_pos, hr_le⟩, hd_nonneg, hd_sum, hsand⟩ :=
    coherence_bukhCox_sandwich hn hu ht_nonneg ht_norm.summable
  change 2 * φ * (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) +
      (∑' p : I × I, d_term p) +
      ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * (∑' i : I, w_wt i) ^ 2 ≤
    (∑' i : I, (t i.1) ^ 2) + (φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)) * (∑' i : I, w_wt i) ^ 2 at hsand
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  let β := φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)
  have hβ_pos : 0 < β := bukhCox_coeff_pos 𝕜 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ⟨ht_sq_I, hSt_le⟩ :=
    summable_subtype_of_nonneg (fun _ ↦ sq_nonneg _) ht_norm.summable (fun i ↦ u i ≠ 0)
  rw [ht_norm.tsum_eq] at hSt_le
  set S_t : ℝ := ∑' i : I, (t i.1) ^ 2
  set W_sum : ℝ := ∑' i : I, w_wt i
  have hu_I : HasTightFrameConstant 𝕜 1 (fun i : I ↦ u i.1) :=
    hasTightFrameConstant_subtype_ne_zero hu
  have hW_sq_le : W_sum ^ 2 ≤ S_t * (n : ℝ) :=
    sq_tsum_mul_norm_le_of_hasTightFrameConstant hu_I (fun i ↦ ht_nonneg i.1) ht_sq_I
  have hD_nonneg : 0 ≤ ∑' p : I × I, d_term p := tsum_nonneg hd_nonneg
  have hr_gap_nonneg : 0 ≤ ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * W_sum ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
      (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hr_le))) (sq_nonneg _)
  have hW_le_n : W_sum ^ 2 ≤ (n : ℝ) :=
    hW_sq_le.trans (by simpa using mul_le_mul_of_nonneg_right hSt_le hn_pos.le)
  have hW_β : β * W_sum ^ 2 ≤ β * (n : ℝ) := mul_le_mul_of_nonneg_left hW_le_n hβ_pos.le
  have hKT : 2 * φ * konigTomczakBound 𝕜 n = 1 + β * (n : ℝ) := by
    have hkt : konigTomczakBound 𝕜 n = 1 / (2 * φ) + ((n : ℝ) / (2 * φ)) * β :=
      konigTomczakBound_eq_bukhCox_formula 𝕜 hn
    rw [hkt]; field_simp [hφ_pos.ne']
  rw [heq, hKT] at hsand
  have hSt_eq : S_t = 1 := by
    have h1 : 1 + β * (n : ℝ) ≤ S_t + β * (S_t * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hW_sq_le hβ_pos.le
      linarith
    have h2 : (1 + β * (n : ℝ)) * (1 - S_t) ≤ 0 := by linarith
    have h3 : 0 < 1 + β * (n : ℝ) := by positivity
    nlinarith
  have hW_sq_eq : W_sum ^ 2 = (n : ℝ) := by nlinarith
  have hW_nonneg : 0 ≤ W_sum := tsum_nonneg fun i ↦ mul_nonneg (ht_nonneg i.1) (norm_nonneg _)
  have hW_eq : W_sum = √(n : ℝ) := by
    rw [← Real.sqrt_sq hW_nonneg, hW_sq_eq]
  have hD_zero : (∑' p : I × I, d_term p) = 0 := by linarith
  have hr_gap_zero : ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * W_sum ^ 2 = 0 := by
    linarith
  have hr_eq : r = d := by
    rw [hW_sq_eq] at hr_gap_zero
    have hsub0 : (1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ) = 0 :=
      (mul_eq_zero.mp hr_gap_zero).resolve_right hn_pos.ne'
    have h1φ_pos : 0 < (1 - φ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hφ_lt)
    have hdiv : (1 - φ) ^ 2 / (r : ℝ) = (1 - φ) ^ 2 / (d : ℝ) := sub_eq_zero.mp hsub0
    have hcast : (r : ℝ) = (d : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
      have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
      have := (div_eq_div_iff hr0 hd0).mp hdiv
      exact mul_left_cancel₀ h1φ_pos.ne' (by linarith)
    exact Nat.cast_injective hcast
  have hSt_has : HasSum (fun i : I ↦ (t i.1) ^ 2) 1 := hSt_eq ▸ ht_sq_I.hasSum
  have ht_zero_of_u_zero : ∀ i : ι, u i = 0 → t i = 0 := by
    let g_nz : ι → ℝ := fun i ↦ if u i ≠ 0 then (t i) ^ 2 else 0
    have hgnz_sub : HasSum (fun i : I ↦ g_nz i.1) 1 :=
      hSt_has.congr_fun fun i ↦ by dsimp [g_nz]; simp [i.2]
    have hgnz_hasSum : HasSum g_nz 1 := by
      refine (hasSum_subtype_iff_of_support_subset (s := {i : ι | u i ≠ 0}) ?_).mp hgnz_sub
      intro i hi
      by_contra h0
      have hi0 : u i = 0 := by simpa using h0
      exact hi (by simp [g_nz, hi0])
    let g_z : ι → ℝ := fun i ↦ if u i = 0 then (t i) ^ 2 else 0
    have hgz_hasSum : HasSum g_z 0 := by
      have hsub : HasSum (fun i ↦ (t i) ^ 2 - g_nz i) 0 := by
        simpa using ht_norm.sub hgnz_hasSum
      refine hsub.congr_fun fun i ↦ ?_
      by_cases hi : u i = 0 <;> simp [g_z, g_nz, hi]
    intro i hi
    have h0 := hasSum_nonneg_eq_zero_forall (fun j ↦ by dsimp [g_z]; split_ifs <;> positivity)
      hgz_hasSum i
    have hsq0 : (t i) ^ 2 = 0 := by simpa [g_z, hi] using h0
    exact sq_eq_zero_iff.mp hsq0
  have hnorm_I : ∀ i : I, ‖u i.1‖ = √(n : ℝ) * t i.1 := by
    let f_diff : I → ℝ := fun i ↦ (√(n : ℝ) * t i.1 - ‖u i.1‖) ^ 2
    have hf_hasSum : HasSum f_diff 0 := by
      have h1 : HasSum (fun i : I ↦ (n : ℝ) * (t i.1) ^ 2) (n : ℝ) := by
        simpa using hSt_has.mul_left (n : ℝ)
      have hw_sum : Summable w_wt :=
        summable_mul_norm_of_hasTightFrameConstant hu_I (fun i ↦ ht_nonneg i.1) ht_sq_I
      have h2 : HasSum (fun i : I ↦ 2 * √(n : ℝ) * w_wt i) (2 * (n : ℝ)) := by
        have hmul := hw_sum.hasSum.mul_left (2 * √(n : ℝ))
        rwa [show 2 * √(n : ℝ) * W_sum = 2 * (n : ℝ) by
          rw [hW_eq, mul_assoc, Real.mul_self_sqrt hn_pos.le]] at hmul
      have h3 : HasSum (fun i : I ↦ ‖u i.1‖ ^ 2) (n : ℝ) := hu_I.hasSum_norm_sq
      have hcomb : HasSum (fun i : I ↦ (n : ℝ) * (t i.1) ^ 2 - 2 * √(n : ℝ) * w_wt i +
          ‖u i.1‖ ^ 2) ((n : ℝ) - 2 * (n : ℝ) + (n : ℝ)) := (h1.sub h2).add h3
      rw [show (n : ℝ) - 2 * (n : ℝ) + (n : ℝ) = 0 by ring] at hcomb
      refine hcomb.congr_fun fun i ↦ ?_
      dsimp [f_diff, w_wt]
      have hnsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      linear_combination (t i.1) ^ 2 * hnsq
    intro i
    have h0 := hasSum_nonneg_eq_zero_forall (fun j ↦ sq_nonneg _) hf_hasSum i
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm
  have hnorm_all : ∀ i : ι, ‖u i‖ = √(n : ℝ) * t i := by
    intro i
    by_cases hi : u i = 0
    · rw [hi, norm_zero, ht_zero_of_u_zero i hi, mul_zero]
    · exact hnorm_I ⟨i, hi⟩
  have ht_zero_iff : ∀ i : ι, t i = 0 ↔ u i = 0 := by
    refine fun i ↦ ⟨fun hti ↦ ?_, ht_zero_of_u_zero i⟩
    have hni := hnorm_all i
    rw [hti, mul_zero] at hni
    exact norm_eq_zero.mp hni
  have hw_pos : ∀ i : I, 0 < w_wt i := by
    intro i
    have hni : 0 < ‖u i.1‖ := norm_pos_iff.mpr i.2
    have hti : 0 < t i.1 := by
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      nlinarith [hnorm_I i]
    exact mul_pos hti hni
  have hv_unit : ∀ i : I, ‖v i‖ = 1 := fun i ↦ norm_inv_norm_smul i.2
  have hc_dichot : ∀ p : I × I, ‖⟪v p.2, v p.1⟫_𝕜‖ = φ ∨ ‖⟪v p.2, v p.1⟫_𝕜‖ = 1 := by
    intro p
    have hd_hasSum : HasSum d_term 0 := hD_zero ▸ hd_sum.hasSum
    have hp0 := hasSum_nonneg_eq_zero_forall hd_nonneg hd_hasSum p
    dsimp [d_term] at hp0
    have hwp : 0 < w_wt p.1 * w_wt p.2 := mul_pos (hw_pos p.1) (hw_pos p.2)
    have hdef0 :
        (‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 -
          ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 = 0 :=
      (mul_eq_zero.mp hp0).resolve_left hwp.ne'
    rw [bukhCox_defect_eq _ φ hφ_pos] at hdef0
    have hden_pos : 0 < (1 + φ) ^ 2 := by positivity
    have hfac_pos : 0 < 1 + ‖⟪v p.2, v p.1⟫_𝕜‖ + 2 * φ := by
      have := norm_nonneg ⟪v p.2, v p.1⟫_𝕜
      linarith
    have hnum0 : (‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 * (1 - ‖⟪v p.2, v p.1⟫_𝕜‖) = 0 := by
      have := (div_eq_zero_iff.mp hdef0).resolve_right hden_pos.ne'
      exact (mul_eq_zero.mp this).resolve_right hfac_pos.ne'
    rcases mul_eq_zero.mp hnum0 with hsq0 | hsub0
    · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    · exact Or.inr (sub_eq_zero.mp hsub0).symm
  let rel : I → I → Prop := fun i j ↦ ‖⟪v i, v j⟫_𝕜‖ = 1
  have hsetoid : Equivalence rel :=
      { refl := fun i ↦ by
          dsimp [rel]
          rw [inner_self_eq_norm_sq_to_K, hv_unit i, RCLike.ofReal_one, one_pow, norm_one]
        symm := fun {i j} hij ↦ by dsimp [rel] at hij ⊢; rwa [norm_inner_symm]
        trans := fun {i j k} hij hjk ↦ by
          rcases (norm_inner_unit_eq_one_iff (hv_unit i) (hv_unit j)).mp hij with ⟨η₁, hη₁, h₁⟩
          rcases (norm_inner_unit_eq_one_iff (hv_unit j) (hv_unit k)).mp hjk with ⟨η₂, hη₂, h₂⟩
          refine (norm_inner_unit_eq_one_iff (hv_unit i) (hv_unit k)).mpr
            ⟨η₁ * η₂, by rw [norm_mul, hη₁, hη₂, mul_one], ?_⟩
          rw [h₁, h₂, smul_smul] }
  let S_I : Setoid I := ⟨rel, hsetoid⟩
  let Q := Quotient S_I
  let rep : Q → EuclideanSpace 𝕜 (Fin n) := fun q ↦ v (Quotient.out q)
  have hrep_unit : ∀ q : Q, ‖rep q‖ = 1 := fun q ↦ hv_unit (Quotient.out q)
  have hrep_equi : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → ‖⟪rep q₁, rep q₂⟫_𝕜‖ = φ := by
    intro q₁ q₂ hne
    have hnot : ¬ S_I.r (Quotient.out q₁) (Quotient.out q₂) := fun hrel ↦
      hne (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound hrel)
    rcases hc_dichot (Quotient.out q₂, Quotient.out q₁) with hφ | h1
    · exact hφ
    · exact (hnot h1).elim
  have hcard_inj : ∀ {m : ℕ} (f : Fin m → Q), Function.Injective f → m ≤ d := by
    intro m f hf
    let M : Matrix (Fin n) (Fin m) 𝕜 := vectorMatrix (fun k ↦ rep (f k))
    have heqM : Matrix.IsEquiangular M 1 φ := by
      refine ⟨zero_lt_one, hφ_pos.le, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
      · simp [M, hrep_unit (f k)]
      · simp [M, hrep_equi (f j) (f k) (hf.ne hjk)]
    have hle := heqM.card_le_gerzonBound_of_lt hφ_lt
    simpa only [Fintype.card_fin] using hle
  have hQ_fin : Finite Q := by
    by_contra hnot
    have _ : Infinite Q := not_finite_iff_infinite.mp hnot
    let f : Fin (d + 1) → Q := fun k ↦ Infinite.natEmbedding Q k
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext ((Infinite.natEmbedding Q).injective hab)
    have hle := hcard_inj f hf_inj
    omega
  cases nonempty_fintype Q
  have hQ_le_d : Fintype.card Q ≤ d :=
    hcard_inj (Fintype.equivFin Q).symm (Fintype.equivFin Q).symm.injective
  let fib (q : Q) := {i : I // Quotient.mk S_I i = q}
  let S_fib (q : Q) : ℝ := ∑' i : fib q, (t i.1.1) ^ 2
  have hreconstruct : ∀ x : EuclideanSpace 𝕜 (Fin n),
      x = ∑ q : Q, ((n : ℝ) * S_fib q) • (⟪rep q, x⟫_𝕜 • rep q) := by
    intro x
    have hq_sum : ∀ q : Q,
        HasSum (fun i : fib q ↦ (1 : 𝕜) • ⟪u i.1.1, x⟫_𝕜 • u i.1.1)
          (((n : ℝ) * S_fib q) • (⟪rep q, x⟫_𝕜 • rep q)) := by
      intro q
      have hfib_sq : Summable (fun i : fib q ↦ (t i.1.1) ^ 2) := by
        let emb : fib q ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
        exact ht_sq_I.comp_injective emb.injective
      have hterm : ∀ i : fib q,
          (1 : 𝕜) • ⟪u i.1.1, x⟫_𝕜 • u i.1.1 =
            ((n : ℝ) * (t i.1.1) ^ 2) • (⟪rep q, x⟫_𝕜 • rep q) := by
        intro i
        have hrel : ‖⟪v i.1, rep q⟫_𝕜‖ = 1 := by
          have hmk : Quotient.mk S_I i.1 = Quotient.mk S_I (Quotient.out q) :=
            i.2.trans (Quotient.out_eq q).symm
          exact Quotient.exact hmk
        obtain ⟨η, hη, hv_eq⟩ := (norm_inner_unit_eq_one_iff (hv_unit i.1) (hrep_unit q)).mp hrel
        have hu_eq : u i.1.1 = (‖u i.1.1‖ : ℝ) • v i.1 := by
          dsimp [v]
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr i.1.2), one_smul]
        have hη_sq : star η * η = 1 := by
          rw [RCLike.star_def, RCLike.conj_mul, hη, RCLike.ofReal_one, one_pow]
        have hinner_v : ⟪v i.1, x⟫_𝕜 • v i.1 = ⟪rep q, x⟫_𝕜 • rep q := by
          rw [hv_eq, inner_smul_left, smul_smul]
          congr 1
          rw [← RCLike.star_def]
          linear_combination ⟪rep q, x⟫_𝕜 * hη_sq
        have hnorm_sq : ‖u i.1.1‖ ^ 2 = (n : ℝ) * (t i.1.1) ^ 2 := by
          rw [hnorm_I i.1, mul_pow, Real.sq_sqrt hn_pos.le]
        have hu_k : u i.1.1 = ((‖u i.1.1‖ : ℝ) : 𝕜) • v i.1 := by
          rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
          exact hu_eq
        calc (1 : 𝕜) • ⟪u i.1.1, x⟫_𝕜 • u i.1.1
            = ⟪((‖u i.1.1‖ : ℝ) : 𝕜) • v i.1, x⟫_𝕜 • (((‖u i.1.1‖ : ℝ) : 𝕜) • v i.1) := by
              rw [one_smul]
              conv_lhs => rw [hu_k]
          _ = ((‖u i.1.1‖ ^ 2 : ℝ) : 𝕜) • (⟪v i.1, x⟫_𝕜 • v i.1) := by
              rw [inner_smul_left, RCLike.conj_ofReal, smul_smul, smul_smul, RCLike.ofReal_pow]
              congr 1; ring
          _ = ((n : ℝ) * (t i.1.1) ^ 2) • (⟪rep q, x⟫_𝕜 • rep q) := by
              rw [hinner_v, hnorm_sq, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
      have hhas := (hfib_sq.hasSum.mul_left (n : ℝ)).smul_const (⟪rep q, x⟫_𝕜 • rep q)
      simpa only [S_fib, ← hterm] using hhas
    have hsigma : HasSum (fun p : Σ q : Q, fib q ↦ (1 : 𝕜) • ⟪u p.2.1.1, x⟫_𝕜 • u p.2.1.1)
        (∑ q : Q, ((n : ℝ) * S_fib q) • (⟪rep q, x⟫_𝕜 • rep q)) :=
      hasSum_sigma_fintype hq_sum
    let eI : I ≃ Σ q : Q, fib q :=
      { toFun := fun i ↦ ⟨Quotient.mk S_I i, ⟨i, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨q, i, hi⟩ ↦ by subst hi; rfl }
    have hu_sigma : HasSum (fun p : Σ q : Q, fib q ↦ (1 : 𝕜) • ⟪u p.2.1.1, x⟫_𝕜 • u p.2.1.1) x :=
      (eI.hasSum_iff).mp ((hasTightFrameConstant_iff.mp hu_I) x)
    exact hu_sigma.unique hsigma
  have hone_eq : ∑ q : Q, ((n : ℝ) * S_fib q) • rankOneHermitian (rep q) = oneHermitian 𝕜 n := by
    apply Subtype.ext
    rw [hermitianSubmodule_val_sum, oneHermitian_coe]
    ext r₀ s₀
    have hx := congrArg (fun z : EuclideanSpace 𝕜 (Fin n) ↦ z r₀)
      (hreconstruct (EuclideanSpace.single s₀ (1 : 𝕜)))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply] at hx
    simp only [Matrix.sum_apply, Submodule.coe_smul, Matrix.smul_apply, rankOneHermitian_coe,
      rankOneMatrix_apply, Matrix.one_apply]
    rw [hx]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_single_one_right (rep q) s₀, mul_comm (star (rep q s₀)) (rep q r₀)]
  let spanQ : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
    Submodule.span ℝ (Set.range fun q : Q ↦ rankOneHermitian (rep q))
  have hW_le_spanQ : W_sub ≤ spanQ := by
    refine Submodule.span_le.mpr ?_
    rintro X (rfl | ⟨i, rfl⟩)
    · rw [← hone_eq]
      exact Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
    · let q := Quotient.mk S_I i
      have hrel : ‖⟪v i, rep q⟫_𝕜‖ = 1 :=
        Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨η, hη, hv_eq⟩ := (norm_inner_unit_eq_one_iff (hv_unit i) (hrep_unit q)).mp hrel
      have heq_herm : rankOneHermitian (v i) = rankOneHermitian (rep q) := by
        apply Subtype.ext
        rw [rankOneHermitian_coe, rankOneHermitian_coe, hv_eq,
          rankOneMatrix_smul_of_norm_eq_one hη]
      dsimp only
      rw [heq_herm]
      exact Submodule.subset_span ⟨q, rfl⟩
  have hd_le_card : d ≤ Fintype.card Q := by
    have hfin_span : Module.finrank ℝ spanQ ≤ Fintype.card Q := by
      have hle := finrank_span_le_card (R := ℝ) (Set.range fun q : Q ↦ rankOneHermitian (rep q))
      have hcard : (Set.range fun q : Q ↦ rankOneHermitian (rep q)).toFinset.card ≤
          Fintype.card Q := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
      exact hle.trans hcard
    calc d = r := hr_eq.symm
      _ ≤ Module.finrank ℝ spanQ := Submodule.finrank_mono hW_le_spanQ
      _ ≤ Fintype.card Q := hfin_span
  have hQ_eq_d : Fintype.card Q = d := le_antisymm hQ_le_d hd_le_card
  let eQ : Fin d ≃ Q := (finCongr hQ_eq_d.symm).trans (Fintype.equivFin Q).symm
  let w : Fin d → EuclideanSpace 𝕜 (Fin n) := fun j ↦ rep (eQ j)
  have hw_etf : IsMaximalETF 𝕜 w :=
    isMaximalETF_of_unit_equiangular hn hφ_pos.le hφ_lt (fun j ↦ hrep_unit (eQ j))
      fun j₁ j₂ hne ↦ hrep_equi (eQ j₁) (eQ j₂) (eQ.injective.ne hne)
  have hcov : ∀ i : ι, u i ≠ 0 → ∃ j : Fin d, i ∈ frameEquiangularFiber 𝕜 u (w j) := by
    intro i hi
    let q := Quotient.mk S_I ⟨i, hi⟩
    let j := eQ.symm q
    have hrel : ‖⟪v ⟨i, hi⟩, w j⟫_𝕜‖ = 1 := by
      have hjq : eQ j = q := eQ.apply_symm_apply q
      change ‖⟪v ⟨i, hi⟩, rep (eQ j)⟫_𝕜‖ = 1
      rw [hjq]
      exact Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨η, hη, hv_eq⟩ :=
      (norm_inner_unit_eq_one_iff (hv_unit ⟨i, hi⟩) (hw_etf.norm_eq_one j)).mp hrel
    exact ⟨j, hi, η, hη, hv_eq⟩
  have hfib_sum : ∀ j : Fin d,
      HasSum (fun i : frameEquiangularFiber 𝕜 u (w j) ↦ (t i.1) ^ 2) (1 / (d : ℝ)) := by
    have hmat_sum : ∑ j : Fin (Matrix.gerzonBound 𝕜 n),
        ((n : ℝ) * S_fib (eQ j)) • rankOneMatrix (w j) = 1 := by
      have hmat' := congrArg Subtype.val hone_eq
      rw [hermitianSubmodule_val_sum, oneHermitian_coe] at hmat'
      simp only [Submodule.coe_smul, rankOneHermitian_coe] at hmat'
      rw [← eQ.sum_comp (fun q ↦ ((n : ℝ) * S_fib q) • rankOneMatrix (rep q))] at hmat'
      exact hmat'
    intro j
    have hSj : S_fib (eQ j) = 1 / (d : ℝ) :=
      sum_smul_rankOneMatrix_eq_one_imp hn hw_etf hmat_sum j
    let ef : fib (eQ j) ≃ frameEquiangularFiber 𝕜 u (w j) :=
      { toFun := fun i ↦ ⟨i.1.1, by
          have hrel : ‖⟪v i.1, w j⟫_𝕜‖ = 1 := by
            have hmk : Quotient.mk S_I i.1 = Quotient.mk S_I (Quotient.out (eQ j)) :=
              i.2.trans (Quotient.out_eq (eQ j)).symm
            exact Quotient.exact hmk
          obtain ⟨η, hη, hv_eq⟩ :=
            (norm_inner_unit_eq_one_iff (hv_unit i.1) (hw_etf.norm_eq_one j)).mp hrel
          exact ⟨i.1.2, η, hη, hv_eq⟩⟩
        invFun := fun i ↦ ⟨⟨i.1, i.2.1⟩, by
          rcases i.2 with ⟨hi, η, hη, hv_eq⟩
          have hrel : ‖⟪v ⟨i.1, hi⟩, rep (eQ j)⟫_𝕜‖ = 1 :=
            (norm_inner_unit_eq_one_iff (hv_unit ⟨i.1, hi⟩) (hrep_unit (eQ j))).mpr
              ⟨η, hη, hv_eq⟩
          exact Quotient.sound hrel |>.trans (Quotient.out_eq (eQ j))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfib_summable : Summable (fun i : fib (eQ j) ↦ (t i.1.1) ^ 2) :=
      ht_sq_I.comp_injective Subtype.val_injective
    have hhas : HasSum (fun i : fib (eQ j) ↦ (t i.1.1) ^ 2) (1 / (d : ℝ)) := by
      rw [← hSj]; exact hfib_summable.hasSum
    exact (ef.hasSum_iff).mp hhas
  exact ⟨ht_zero_iff, ⟨w, hw_etf, hcov, hfib_sum⟩, hnorm_all⟩

private lemma eq_of_satisfiesFrameBoundEquality {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} {t : ι → ℝ}
    (hsat : SatisfiesFrameBoundEquality 𝕜 u t) :
    (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) = konigTomczakBound 𝕜 n := by
  obtain ⟨_, ⟨w, hw, hcov, hfib⟩, hnorm⟩ := hsat
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let I := {i : ι // u i ≠ 0}
  let A : Fin d → Type _ := fun j ↦ frameEquiangularFiber 𝕜 u (w j)
  let eI : I ≃ Σ j : Fin d, A j := exists_mem_frameEquiangularFiber_equiv hn hw hcov
  let eSigmaProd : (Σ j : Fin d, A j) × (Σ j : Fin d, A j) ≃
      Σ p : Fin d × Fin d, A p.1 × A p.2 :=
    { toFun := fun ⟨⟨j₁, x₁⟩, ⟨j₂, x₂⟩⟩ ↦ ⟨(j₁, j₂), (x₁, x₂)⟩
      invFun := fun ⟨⟨j₁, j₂⟩, ⟨x₁, x₂⟩⟩ ↦ (⟨j₁, x₁⟩, ⟨j₂, x₂⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let eProd : I × I ≃ Σ p : Fin d × Fin d, A p.1 × A p.2 :=
    (eI.prodCongr eI).trans eSigmaProd
  let f : ι × ι → ℝ := fun p ↦ t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖
  have hpair_eq : ∀ (p : Fin d × Fin d) (q : A p.1 × A p.2),
      f (q.1.1, q.2.1) =
        ((n : ℝ) * (if p.1 = p.2 then 1 else φ)) * ((t q.1.1) ^ 2 * (t q.2.1) ^ 2) := by
    rintro ⟨j₁, j₂⟩ ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
    rcases mem_frameEquiangularFiber_iff.mp hi₁ with ⟨h1_ne, η₁, hη₁, hv₁⟩
    rcases mem_frameEquiangularFiber_iff.mp hi₂ with ⟨h2_ne, η₂, hη₂, hv₂⟩
    have hu₁ : u i₁ = (√(n : ℝ) * t i₁ : ℝ) • (η₁ • w j₁) := by
      rw [← hnorm i₁, ← hv₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1_ne), one_smul]
    have hu₂ : u i₂ = (√(n : ℝ) * t i₂ : ℝ) • (η₂ • w j₂) := by
      rw [← hnorm i₂, ← hv₂, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2_ne), one_smul]
    have ht₁_nonneg : 0 ≤ t i₁ := by
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      nlinarith [norm_nonneg (u i₁), hnorm i₁]
    have ht₂_nonneg : 0 ≤ t i₂ := by
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      nlinarith [norm_nonneg (u i₂), hnorm i₂]
    have hinner : ‖⟪u i₂, u i₁⟫_𝕜‖ =
        (√(n : ℝ) * t i₂) * (√(n : ℝ) * t i₁) * ‖⟪w j₂, w j₁⟫_𝕜‖ := by
      rw [hu₁, hu₂, ← algebraMap_smul 𝕜 (√(n : ℝ) * t i₂),
        ← algebraMap_smul 𝕜 (√(n : ℝ) * t i₁), RCLike.algebraMap_eq_ofReal, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, norm_mul, norm_mul, norm_mul,
        norm_mul, RCLike.conj_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_conj,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht₂_nonneg),
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht₁_nonneg), hη₁, hη₂]
      ring
    have hw_inner : ‖⟪w j₂, w j₁⟫_𝕜‖ = if j₁ = j₂ then 1 else φ := by
      by_cases hjj : j₁ = j₂
      · subst hjj
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hw.norm_eq_one j₁, one_pow,
          RCLike.ofReal_one, norm_one]
      · dsimp only [φ]
        simp only [hjj, ↓reduceIte, hw.norm_inner_of_ne (Ne.symm hjj)]
    dsimp [f]
    rw [hinner, hw_inner]
    have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    linear_combination (t i₁) ^ 2 * (t i₂) ^ 2 * (if j₁ = j₂ then (1 : ℝ) else φ) * hnsq
  have hfiber_sum : ∀ p : Fin d × Fin d,
      HasSum (fun q : A p.1 × A p.2 ↦ f (q.1.1, q.2.1))
        (((n : ℝ) * (if p.1 = p.2 then 1 else φ)) * (1 / (d : ℝ) ^ 2)) := by
    intro p
    have h1 := (hfib p.1).summable
    have h2 := (hfib p.2).summable
    have hprod_sum : Summable (fun q : A p.1 × A p.2 ↦ (t q.1.1) ^ 2 * (t q.2.1) ^ 2) :=
      Summable.mul_of_nonneg h1 h2 (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    have hprod_tsum :
        (∑' q : A p.1 × A p.2, (t q.1.1) ^ 2 * (t q.2.1) ^ 2) = 1 / (d : ℝ) ^ 2 := by
      rw [← h1.tsum_mul_tsum h2 hprod_sum, (hfib p.1).tsum_eq, (hfib p.2).tsum_eq]
      ring
    have hprod : HasSum (fun q : A p.1 × A p.2 ↦ (t q.1.1) ^ 2 * (t q.2.1) ^ 2)
        (1 / (d : ℝ) ^ 2) := hprod_tsum ▸ hprod_sum.hasSum
    exact (hprod.mul_left ((n : ℝ) * (if p.1 = p.2 then 1 else φ))).congr_fun
      fun q ↦ hpair_eq p q
  have hsigma : HasSum
      (fun s : Σ p : Fin d × Fin d, A p.1 × A p.2 ↦ f (s.2.1.1, s.2.2.1))
      (∑ p : Fin d × Fin d, ((n : ℝ) * (if p.1 = p.2 then 1 else φ)) * (1 / (d : ℝ) ^ 2)) :=
    hasSum_sigma_fintype (h := fun s : Σ p : Fin d × Fin d, A p.1 × A p.2 ↦ f (s.2.1.1, s.2.2.1))
      hfiber_sum
  have hI_prod : HasSum (fun q : I × I ↦ f (q.1.1, q.2.1))
      (∑ p : Fin d × Fin d, ((n : ℝ) * (if p.1 = p.2 then 1 else φ)) * (1 / (d : ℝ) ^ 2)) :=
    ((eProd.hasSum_iff).mpr hsigma).congr_fun fun ⟨_, _⟩ ↦ rfl
  rw [tsum_frame_coherence_eq_subtype, hI_prod.tsum_eq, Fintype.sum_prod_type]
  have hsum_inner : ∀ j₁ : Fin d,
      ∑ j₂ : Fin d, ((n : ℝ) * (if j₁ = j₂ then 1 else φ)) * (1 / (d : ℝ) ^ 2) =
        ((n : ℝ) / (d : ℝ) ^ 2) * (((d : ℝ) - 1) * φ + 1) := by
    intro j₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
    simp only [↓reduceIte]
    have herase : ∑ j₂ ∈ Finset.univ.erase j₁,
        ((n : ℝ) * (if j₁ = j₂ then 1 else φ)) * (1 / (d : ℝ) ^ 2) =
        ((n : ℝ) / (d : ℝ) ^ 2) * (((d : ℝ) - 1) * φ) := by
      have hcongr : ∑ j₂ ∈ Finset.univ.erase j₁,
          ((n : ℝ) * (if j₁ = j₂ then 1 else φ)) * (1 / (d : ℝ) ^ 2) =
          ∑ _j₂ ∈ Finset.univ.erase j₁, ((n : ℝ) / (d : ℝ) ^ 2) * φ := by
        refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
        simp only [Ne.symm (Finset.ne_of_mem_erase hj₂), ↓reduceIte]
        ring
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    rw [herase]
    ring
  simp_rw [hsum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [konigTomczakBound_eq_etf_formula 𝕜 hn]
  dsimp only [d, φ]
  field_simp [hd_pos.ne']

/-- **Tight-frame coherence equality characterization**: for `2 ≤ n`, a `1`-tight frame
`u : ι → EuclideanSpace 𝕜 (Fin n)` and nonnegative weights `t : ι → ℝ` with
`HasSum (fun i ↦ (t i) ^ 2) 1` saturate `konigTomczakBound 𝕜 n` if and only if
`SatisfiesFrameBoundEquality 𝕜 u t`. -/
theorem frame_coherence_tsum_eq_konigTomczakBound_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : HasSum (fun i ↦ (t i) ^ 2) 1) :
    (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) = konigTomczakBound 𝕜 n ↔
      SatisfiesFrameBoundEquality 𝕜 u t :=
  ⟨satisfiesFrameBoundEquality_of_eq hn hu ht_nonneg ht_norm,
    eq_of_satisfiesFrameBoundEquality hn⟩

/-- Finite-frame specialization (`ι = Fin N`) of
`frame_coherence_tsum_eq_konigTomczakBound_iff`. -/
theorem frame_coherence_sum_eq_konigTomczakBound_iff {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : 2 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : ∑ i : Fin N, (t i) ^ 2 = 1) :
    (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) = konigTomczakBound 𝕜 n ↔
      SatisfiesFrameBoundEquality 𝕜 u t := by
  have hts : HasSum (fun i : Fin N ↦ (t i) ^ 2) 1 := ht_norm ▸ hasSum_fintype _
  have hiff := frame_coherence_tsum_eq_konigTomczakBound_iff hn hu ht_nonneg hts
  rwa [tsum_fintype, Fintype.sum_prod_type] at hiff

/-- Sequence specialization (`ι = ℕ`) of `frame_coherence_tsum_eq_konigTomczakBound_iff`. -/
theorem frame_coherence_nat_tsum_eq_konigTomczakBound_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {u : ℕ → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ℕ → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : HasSum (fun i : ℕ ↦ (t i) ^ 2) 1) :
    (∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) = konigTomczakBound 𝕜 n ↔
      SatisfiesFrameBoundEquality 𝕜 u t :=
  frame_coherence_tsum_eq_konigTomczakBound_iff hn hu ht_nonneg ht_norm

/-- Uniform-weight (`t i = 1 / √N`) equality characterization for a `1`-tight frame of length
`N ≥ 1`. -/
theorem frame_coherence_uniform_sum_eq_konigTomczakBound_iff {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : 2 ≤ n) (hN : 1 ≤ N) {u : Fin N → EuclideanSpace 𝕜 (Fin n)}
    (hu : HasTightFrameConstant 𝕜 1 u) :
    (1 / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖) = konigTomczakBound 𝕜 n ↔
      SatisfiesFrameBoundEquality 𝕜 u (fun _ ↦ 1 / √(N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let t : Fin N → ℝ := fun _ ↦ 1 / √(N : ℝ)
  have ht_nonneg (i : Fin N) : 0 ≤ t i := by positivity
  have ht_norm : ∑ i : Fin N, (t i) ^ 2 = 1 := by
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      one_pow, Real.sq_sqrt hN_pos.le]
    exact mul_one_div_cancel hN_pos.ne'
  have hlhs : (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [t]
    calc 1 / √(N : ℝ) * (1 / √(N : ℝ)) * ‖⟪u j, u i⟫_𝕜‖
        = (1 / (√(N : ℝ) * √(N : ℝ))) * ‖⟪u j, u i⟫_𝕜‖ := by ring
      _ = (1 / (N : ℝ)) * ‖⟪u j, u i⟫_𝕜‖ := by rw [Real.mul_self_sqrt hN_pos.le]
  rw [← hlhs]
  exact frame_coherence_sum_eq_konigTomczakBound_iff hn hu ht_nonneg ht_norm

end FrameBoundEqualityThm

/-! ### 4. Quasimaximal Relative Projection Constant Attainment (Remark 2.1) -/

section QuasimaximalAttainment

/-- Unconditional König–Tomczak-Jaegermann upper bound
$\mu_{\mathbb{K}}(n, N) \le \delta_{\mathbb{K}}(n)$ for all `2 ≤ n` and `N : ℕ`. -/
theorem quasimaxRelProjectionConstant_le_konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) (N : ℕ) :
    quasimaxRelProjectionConstant 𝕜 n N ≤ konigTomczakBound 𝕜 n := by
  rw [quasimaxRelProjectionConstant_def]
  set S : Set ℝ := {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
    HasTightFrameConstant 𝕜 1 u ∧
    r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖}
  by_cases hS : S.Nonempty
  · refine csSup_le hS ?_
    rintro r ⟨u, hu, rfl⟩
    exact frame_coherence_uniform_sum_le_konigTomczakBound hn hu
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact (konigTomczakBound_pos 𝕜 (by omega)).le

private lemma exists_max_quasimaxRelProjectionConstant {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hnonempty : {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
      HasTightFrameConstant 𝕜 1 u ∧
      r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖}.Nonempty) :
    ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n), HasTightFrameConstant 𝕜 1 u ∧
      quasimaxRelProjectionConstant 𝕜 n N =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ := by
  let K : Set (Fin N → EuclideanSpace 𝕜 (Fin n)) := {u | HasTightFrameConstant 𝕜 1 u}
  have hK_ne : K.Nonempty := by
    obtain ⟨_, u, hu, _⟩ := hnonempty
    exact ⟨u, hu⟩
  have hK_sub : K ⊆ Set.pi Set.univ fun _ ↦
      Metric.closedBall (0 : EuclideanSpace 𝕜 (Fin n)) √(n : ℝ) := by
    intro u hu i _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u i‖ ^ 2 ≤ (n : ℝ) := by
      have hle := Finset.single_le_sum (f := fun j : Fin N ↦ ‖u j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rwa [hu.sum_norm_sq] at hle
    exact Real.le_sqrt_of_sq_le hsq
  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ x : EuclideanSpace 𝕜 (Fin n),
        {u : Fin N → EuclideanSpace 𝕜 (Fin n) | ∑ i : Fin N, (1 : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hasTightFrameConstant_fintype_iff, K]
    rw [hK_eq]
    refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
    fun_prop
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 √(n : ℝ)).of_isClosed_subset
      hK_closed hK_sub
  let F : (Fin N → EuclideanSpace 𝕜 (Fin n)) → ℝ :=
    fun u ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖
  have hF_cont : Continuous F := by fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hF_cont.continuousOn
  refine ⟨u₀, hu₀_mem, ?_⟩
  rw [quasimaxRelProjectionConstant_def]
  refine le_antisymm (csSup_le hnonempty ?_)
    (le_csSup (bddAbove_quasimaxRelProjectionConstant_set 𝕜 n N) ⟨u₀, hu₀_mem, rfl⟩)
  rintro r ⟨u, hu, rfl⟩
  exact hu₀_max hu

/-- Attainment characterization for $\mu_{\mathbb{K}}(n, N)$ without pre-assuming
`ExistsMaximalETF`: for `2 ≤ n` and `1 ≤ N`, $\mu_{\mathbb{K}}(n, N) = \delta_{\mathbb{K}}(n)$
if and only if a maximal ETF exists in $\mathbb{K}^n$ and $d_{\mathbb{K}}(n) \mid N$. -/
theorem quasimaxRelProjectionConstant_eq_konigTomczakBound_iff' {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : 2 ≤ n) (hN : 1 ≤ N) :
    quasimaxRelProjectionConstant 𝕜 n N = konigTomczakBound 𝕜 n ↔
      ExistsMaximalETF 𝕜 n ∧ Matrix.gerzonBound 𝕜 n ∣ N := by
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro heq
    have hnonempty : {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
        HasTightFrameConstant 𝕜 1 u ∧
        r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [quasimaxRelProjectionConstant_def, hemp, Real.sSup_empty] at heq
      have hpos : 0 < konigTomczakBound 𝕜 n := konigTomczakBound_pos 𝕜 (by omega)
      linarith
    obtain ⟨u, hu, hmu⟩ := exists_max_quasimaxRelProjectionConstant hnonempty
    have hsum_eq : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ =
        konigTomczakBound 𝕜 n := hmu.symm.trans heq
    obtain ⟨_, ⟨w, hw, _, hfib⟩, _⟩ :=
      (frame_coherence_uniform_sum_eq_konigTomczakBound_iff hn hN hu).mp hsum_eq
    refine ⟨existsMaximalETF_iff.mpr ⟨w, hw⟩, ?_⟩
    let j₀ : Fin d := ⟨0, by omega⟩
    have hhas := hfib j₀
    classical
    cases nonempty_fintype (frameEquiangularFiber 𝕜 u (w j₀))
    have hcard_eq := (hasSum_fintype _).unique hhas
    have hterm : (∑ _i : frameEquiangularFiber 𝕜 u (w j₀), (1 / √(N : ℝ)) ^ 2) =
        (Fintype.card (frameEquiangularFiber 𝕜 u (w j₀)) : ℝ) * (1 / (N : ℝ)) := by
      simp [Real.sq_sqrt hN_pos.le]
    rw [hterm, mul_one_div, div_eq_div_iff hN_pos.ne' hd_pos.ne'] at hcard_eq
    have hmul_real :
        (Fintype.card (frameEquiangularFiber 𝕜 u (w j₀)) : ℝ) * (d : ℝ) = (N : ℝ) := by
      linarith
    have hmul_nat : Fintype.card (frameEquiangularFiber 𝕜 u (w j₀)) * d = N := by
      exact_mod_cast hmul_real
    exact ⟨Fintype.card (frameEquiangularFiber 𝕜 u (w j₀)), by linarith⟩
  · rintro ⟨hex, k, hN_eq⟩
    obtain ⟨w, hw⟩ := existsMaximalETF_iff.mp hex
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hN_eq; omega
      · exact hk
    let e : Fin N ≃ Fin d × Fin k := (finCongr hN_eq).trans finProdFinEquiv.symm
    let u : Fin N → EuclideanSpace 𝕜 (Fin n) := fun i ↦ √((n : ℝ) / (N : ℝ)) • w (e i).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_sq : √((n : ℝ) / (N : ℝ)) ^ 2 = (n : ℝ) / (N : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hu : HasTightFrameConstant 𝕜 1 u := by
      rw [hasTightFrameConstant_fintype_iff]
      intro x
      dsimp only [u]
      rw [e.sum_comp (fun p : Fin d × Fin k ↦ (1 : 𝕜) • ⟪√((n : ℝ) / N) • w p.1, x⟫_𝕜 •
        √((n : ℝ) / N) • w p.1), Fintype.sum_prod_type]
      have hinner : ∀ j : Fin d,
          ∑ _m : Fin k, (1 : 𝕜) • ⟪√((n : ℝ) / N) • w j, x⟫_𝕜 • √((n : ℝ) / N) • w j =
            (((n : ℝ) / (d : ℝ) : ℝ) : 𝕜) • ⟪w j, x⟫_𝕜 • w j := by
        intro j
        have hterm : (1 : 𝕜) • ⟪√((n : ℝ) / N) • w j, x⟫_𝕜 • √((n : ℝ) / N) • w j =
            (((n : ℝ) / (N : ℝ) : ℝ) : 𝕜) • ⟪w j, x⟫_𝕜 • w j := by
          rw [one_smul, ← algebraMap_smul 𝕜 √((n : ℝ) / N), RCLike.algebraMap_eq_ofReal,
            inner_smul_left, RCLike.conj_ofReal, smul_smul, smul_smul]
          congr 1
          rw [mul_comm (↑√((n : ℝ) / N) : 𝕜) ⟪w j, x⟫_𝕜, mul_assoc, ← RCLike.ofReal_mul, ← sq,
            hsqrt_sq, mul_comm ⟪w j, x⟫_𝕜]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ k,
          ← algebraMap_smul 𝕜 (k : ℝ), RCLike.algebraMap_eq_ofReal, smul_smul,
          ← RCLike.ofReal_mul]
        congr 2
        have hN_real : (N : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hN_eq
        rw [hN_real]
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
        field_simp [hd_pos.ne', hk_ne]
      simp_rw [hinner]
      exact (hasTightFrameConstant_fintype_iff.mp (hw.hasTightFrameConstant (by omega))) x
    have hcoherence :
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ = konigTomczakBound 𝕜 n := by
      have hdouble : ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ =
          ∑ p₁ : Fin d × Fin k, ∑ p₂ : Fin d × Fin k,
            ((n : ℝ) / (N : ℝ)) * ‖⟪w p₂.1, w p₁.1⟫_𝕜‖ := by
        dsimp only [u]
        rw [e.sum_comp (fun p₁ : Fin d × Fin k ↦
          ∑ j : Fin N, ‖⟪√((n : ℝ) / N) • w (e j).1, √((n : ℝ) / N) • w p₁.1⟫_𝕜‖)]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [e.sum_comp (fun p₂ : Fin d × Fin k ↦
          ‖⟪√((n : ℝ) / N) • w p₂.1, √((n : ℝ) / N) • w p₁.1⟫_𝕜‖)]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        simp_rw [← algebraMap_smul 𝕜 √((n : ℝ) / N), RCLike.algebraMap_eq_ofReal]
        rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
          RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, ← sq, hsqrt_sq]
      rw [hdouble]
      simp_rw [Fintype.sum_prod_type]
      have hconst_k : ∀ j₁ : Fin d,
          ∑ _m₁ : Fin k, ∑ j₂ : Fin d, ∑ _m₂ : Fin k, ((n : ℝ) / N) * ‖⟪w j₂, w j₁⟫_𝕜‖ =
            (k : ℝ) ^ 2 * ((n : ℝ) / N) * ∑ j₂ : Fin d, ‖⟪w j₂, w j₁⟫_𝕜‖ := by
        intro j₁
        have hinner : ∑ j₂ : Fin d, ∑ _m₂ : Fin k, ((n : ℝ) / N) * ‖⟪w j₂, w j₁⟫_𝕜‖ =
            (k : ℝ) * ((n : ℝ) / N) * ∑ j₂ : Fin d, ‖⟪w j₂, w j₁⟫_𝕜‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc]
          rw [← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinner]
        ring
      simp_rw [hconst_k, ← Finset.mul_sum]
      have hsum_w : ∑ j₁ : Fin d, ∑ j₂ : Fin d, ‖⟪w j₂, w j₁⟫_𝕜‖ =
          (d : ℝ) * (((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1) := by
        have hrow : ∀ j₁ : Fin d,
            ∑ j₂ : Fin d, ‖⟪w j₂, w j₁⟫_𝕜‖ =
              ((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1 := by
          intro j₁
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
            inner_self_eq_norm_sq_to_K, hw.norm_eq_one j₁]
          simp only [one_pow, RCLike.ofReal_one, norm_one]
          have herase : ∑ j₂ ∈ Finset.univ.erase j₁, ‖⟪w j₂, w j₁⟫_𝕜‖ =
              ((d : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n := by
            have hc : ∑ j₂ ∈ Finset.univ.erase j₁, ‖⟪w j₂, w j₁⟫_𝕜‖ =
                ∑ _j₂ ∈ Finset.univ.erase j₁, Matrix.welchMaxCoherence 𝕜 n :=
              Finset.sum_congr rfl fun j₂ hj₂ ↦
                hw.norm_inner_of_ne (Finset.ne_of_mem_erase hj₂)
            rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [herase]; ring
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_w, konigTomczakBound_eq_etf_formula 𝕜 hn]
      have hN_real : (N : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hN_eq
      rw [hN_real]
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
      dsimp only [d]
      field_simp [hd_pos.ne', hk_ne]
    exact le_antisymm (quasimaxRelProjectionConstant_le_konigTomczakBound 𝕜 hn N)
      (hcoherence ▸ le_quasimaxRelProjectionConstant hu)

/-- **Uniform-weight attainment characterization**: assuming `ExistsMaximalETF 𝕜 n` (`2 ≤ n`),
`quasimaxRelProjectionConstant 𝕜 n N = konigTomczakBound 𝕜 n` (`1 ≤ N`) if and only if
`Matrix.gerzonBound 𝕜 n ∣ N`. -/
theorem quasimaxRelProjectionConstant_eq_konigTomczakBound_iff {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hex : ExistsMaximalETF 𝕜 n) (hn : 2 ≤ n) (hN : 1 ≤ N) :
    quasimaxRelProjectionConstant 𝕜 n N = konigTomczakBound 𝕜 n ↔ Matrix.gerzonBound 𝕜 n ∣ N :=
  (quasimaxRelProjectionConstant_eq_konigTomczakBound_iff' hn hN).trans (and_iff_right hex)

end QuasimaximalAttainment

/-! ### 5. Sign-Weighted Reconstruction at Equality -/

section SignReconstruction

/-- Sign-weighted reconstruction for any `1`-tight frame `u` and nonnegative weights `t` attaining
`konigTomczakBound 𝕜 n` (`2 ≤ n`) over an arbitrary index type `ι`. -/
theorem eq_smul_tsum_scalarSign_of_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : HasSum (fun i ↦ (t i) ^ 2) 1)
    (heq : (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) = konigTomczakBound 𝕜 n)
    (j : ι) :
    HasSum
      (fun i : ι ↦
        ((((n : ℝ) * t j / konigTomczakBound 𝕜 n : ℝ) : 𝕜) * (t i : 𝕜) *
          scalarSign ⟪u j, u i⟫_𝕜) • u i)
      (u j) := by
  let f : ι → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    ((((n : ℝ) * t j / konigTomczakBound 𝕜 n : ℝ) : 𝕜) * (t i : 𝕜) *
      scalarSign ⟪u j, u i⟫_𝕜) • u i
  obtain ⟨htz, ⟨w, hw, hcov, hfib⟩, hnorm⟩ :=
    (frame_coherence_tsum_eq_konigTomczakBound_iff hn hu ht_nonneg ht_norm).mp heq
  by_cases hj : u j = 0
  · have htj : t j = 0 := (htz j).mpr hj
    have hf0 : f = fun _ ↦ 0 := funext fun i ↦ by dsimp only [f]; rw [htj]; simp
    change HasSum f (u j)
    rw [hf0, hj]
    exact hasSum_zero
  · let d : ℕ := Matrix.gerzonBound 𝕜 n
    let δ : ℝ := konigTomczakBound 𝕜 n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
    obtain ⟨k₀, hk₀⟩ := hcov j hj
    rcases mem_frameEquiangularFiber_iff.mp hk₀ with ⟨_, η₀, hη₀, hv₀⟩
    have htj_pos : 0 < t j := by
      have hnj : 0 < ‖u j‖ := norm_pos_iff.mpr hj
      nlinarith [hnorm j]
    have huj_eq : u j = ((√(n : ℝ) * t j : ℝ) : 𝕜) • (η₀ • w k₀) := by
      calc u j = ‖u j‖ • ((‖u j‖⁻¹ : ℝ) • u j) := by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hj), one_smul]
        _ = (√(n : ℝ) * t j : ℝ) • (η₀ • w k₀) := by rw [hv₀, hnorm j]
        _ = ((√(n : ℝ) * t j : ℝ) : 𝕜) • (η₀ • w k₀) := by
              rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
    let A : Fin d → Type _ := fun k ↦ frameEquiangularFiber 𝕜 u (w k)
    let g : Fin d → EuclideanSpace 𝕜 (Fin n) := fun k ↦
      ((((n : ℝ) * t j * √(n : ℝ) / ((d : ℝ) * δ) : ℝ) : 𝕜) * η₀ *
        scalarSign ⟪w k₀, w k⟫_𝕜) • w k
    have hfib_sum : ∀ k : Fin d, HasSum (fun i : A k ↦ f i.1) (g k) := by
      intro k
      have hterm : ∀ i : A k,
          f i.1 = (((t i.1) ^ 2 : ℝ) : 𝕜) •
            ((((n : ℝ) * t j * √(n : ℝ) / δ : ℝ) : 𝕜) * η₀ *
              scalarSign ⟪w k₀, w k⟫_𝕜) • w k := by
        intro i
        rcases mem_frameEquiangularFiber_iff.mp i.2 with ⟨hi_ne, η, hη, hvi⟩
        have hti_pos : 0 < t i.1 := by
          have hni : 0 < ‖u i.1‖ := norm_pos_iff.mpr hi_ne
          nlinarith [hnorm i.1]
        have hui_eq : u i.1 = ((√(n : ℝ) * t i.1 : ℝ) : 𝕜) • (η • w k) := by
          calc u i.1 = ‖u i.1‖ • ((‖u i.1‖⁻¹ : ℝ) • u i.1) := by
                  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hi_ne), one_smul]
            _ = (√(n : ℝ) * t i.1 : ℝ) • (η • w k) := by rw [hvi, hnorm i.1]
            _ = ((√(n : ℝ) * t i.1 : ℝ) : 𝕜) • (η • w k) := by
                  rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
        have hpos_scale : 0 < (√(n : ℝ) * t i.1) * (√(n : ℝ) * t j) :=
          mul_pos (mul_pos hsqrt_pos hti_pos) (mul_pos hsqrt_pos htj_pos)
        have hinner_ji : ⟪u j, u i.1⟫_𝕜 =
            (((√(n : ℝ) * t i.1) * (√(n : ℝ) * t j) : ℝ) : 𝕜) *
              ((star η₀ * η) * ⟪w k₀, w k⟫_𝕜) := by
          rw [huj_eq, hui_eq, inner_smul_left, inner_smul_right, inner_smul_left,
            inner_smul_right, RCLike.conj_ofReal, ← RCLike.star_def]
          simp only [RCLike.ofReal_mul]
          ring
        have hη_prod_norm : ‖star η₀ * η‖ = 1 := by
          rw [norm_mul, norm_star, hη₀, hη, mul_one]
        have hw_ne : ⟪w k₀, w k⟫_𝕜 ≠ 0 := by
          by_cases hkk₀ : k₀ = k
          · subst hkk₀
            rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one k₀]
            simp
          · intro h0
            have hnorm0 := hw.norm_inner_of_ne hkk₀
            rw [h0, norm_zero] at hnorm0
            linarith [Matrix.welchMaxCoherence_pos 𝕜 n]
        have hsgn_ji : scalarSign ⟪u j, u i.1⟫_𝕜 =
            (star η * η₀) * scalarSign ⟪w k₀, w k⟫_𝕜 := by
          rw [hinner_ji, scalarSign_mul_ofReal_pos hpos_scale,
            scalarSign_mul_of_norm_eq_one hη_prod_norm hw_ne, star_mul, star_star]
        have hη_sq : star η * η = 1 := by
          rw [RCLike.star_def, RCLike.conj_mul, hη, RCLike.ofReal_one, one_pow]
        dsimp only [f]
        rw [hsgn_ji, hui_eq]
        simp_rw [smul_smul]
        congr 1
        calc (((n : ℝ) * t j / δ : ℝ) : 𝕜) * (t i.1 : 𝕜) *
                ((star η * η₀) * scalarSign ⟪w k₀, w k⟫_𝕜) *
                (((√(n : ℝ) * t i.1 : ℝ) : 𝕜) * η)
            = (((n : ℝ) * t j * √(n : ℝ) / δ * (t i.1) ^ 2 : ℝ) : 𝕜) *
                ((star η * η) * η₀ * scalarSign ⟪w k₀, w k⟫_𝕜) := by
              simp only [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_div]
              ring
          _ = (((t i.1) ^ 2 : ℝ) : 𝕜) *
                ((((n : ℝ) * t j * √(n : ℝ) / δ : ℝ) : 𝕜) * η₀ *
                  scalarSign ⟪w k₀, w k⟫_𝕜) := by
              rw [hη_sq, one_mul]
              simp only [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_div]
              ring
      let V : EuclideanSpace 𝕜 (Fin n) :=
        ((((n : ℝ) * t j * √(n : ℝ) / δ : ℝ) : 𝕜) * η₀ * scalarSign ⟪w k₀, w k⟫_𝕜) • w k
      have hhas := ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasSum (hfib k)).smul_const V
      simp only [RCLike.ofRealCLM_apply] at hhas
      have hg_eq : ((1 / (d : ℝ) : ℝ) : 𝕜) • V = g k := by
        dsimp [V, g]
        rw [smul_smul]
        congr 1
        have hcoeff : (1 / (d : ℝ)) * ((n : ℝ) * t j * √(n : ℝ) / δ) =
            (n : ℝ) * t j * √(n : ℝ) / ((d : ℝ) * δ) := by
          field_simp [hd_pos.ne', hδ_pos.ne']
        calc ((1 / (d : ℝ) : ℝ) : 𝕜) *
              ((((n : ℝ) * t j * √(n : ℝ) / δ : ℝ) : 𝕜) * η₀ * scalarSign ⟪w k₀, w k⟫_𝕜)
            = (((1 / (d : ℝ)) * ((n : ℝ) * t j * √(n : ℝ) / δ) : ℝ) : 𝕜) *
                η₀ * scalarSign ⟪w k₀, w k⟫_𝕜 := by
              rw [RCLike.ofReal_mul]; ring
          _ = (((n : ℝ) * t j * √(n : ℝ) / ((d : ℝ) * δ) : ℝ) : 𝕜) *
                η₀ * scalarSign ⟪w k₀, w k⟫_𝕜 := by rw [hcoeff]
      rw [hg_eq] at hhas
      refine hhas.congr_fun fun i ↦ ?_
      dsimp only [V]
      exact hterm i
    have hsigma := hasSum_sigma_fintype (h := fun p : Σ k : Fin d, A k ↦ f p.2.1) hfib_sum
    let I := {i : ι // u i ≠ 0}
    let eI : I ≃ Σ k : Fin d, A k := exists_mem_frameEquiangularFiber_equiv hn hw hcov
    have hI_has : HasSum (fun i : I ↦ f i.1) (∑ k : Fin d, g k) :=
      (eI.hasSum_iff).mpr hsigma
    have hsum_g : ∑ k : Fin d, g k = u j := by
      have hcomb : ∑ k : Fin d, g k =
          ((((t j * √(n : ℝ) : ℝ) : 𝕜) * η₀) •
            ((((n : ℝ) / ((d : ℝ) * δ) : ℝ) : 𝕜) •
              ∑ k : Fin d, scalarSign ⟪w k₀, w k⟫_𝕜 • w k)) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [g]
        rw [smul_smul, smul_smul]
        congr 1
        simp only [RCLike.ofReal_mul, RCLike.ofReal_div]
        ring
      rw [hcomb, ← hw.eq_smul_sum_scalarSign hn k₀, huj_eq, smul_smul, mul_comm (t j) √(n : ℝ),
        RCLike.ofReal_mul]
    rw [hsum_g] at hI_has
    refine (hasSum_subtype_iff_of_support_subset (s := {i : ι | u i ≠ 0}) ?_).mp hI_has
    intro i hfi hui
    exact hfi (by simp [hui])

/-- Finite-frame specialization (`ι = Fin N`) of `eq_smul_tsum_scalarSign_of_eq`. -/
theorem eq_smul_sum_scalarSign_of_eq {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (hn : 2 ≤ n)
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : ∑ i : Fin N, (t i) ^ 2 = 1)
    (heq : (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) = konigTomczakBound 𝕜 n)
    (j : Fin N) :
    u j =
      ((((n : ℝ) * t j / konigTomczakBound 𝕜 n : ℝ) : 𝕜)) •
        ∑ i : Fin N, (t i : 𝕜) • scalarSign ⟪u j, u i⟫_𝕜 • u i := by
  have hts : HasSum (fun i : Fin N ↦ (t i) ^ 2) 1 := ht_norm ▸ hasSum_fintype _
  have heq' : (∑' p : Fin N × Fin N, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) =
      konigTomczakBound 𝕜 n := by
    rwa [tsum_fintype, Fintype.sum_prod_type]
  have hhas := eq_smul_tsum_scalarSign_of_eq hn hu ht_nonneg hts heq' j
  have hsum := (hasSum_fintype _).unique hhas
  nth_rw 1 [← hsum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, mul_assoc]

end SignReconstruction

end Papers.arxiv_2505_24526
