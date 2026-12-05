module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots

import Mathlib.RingTheory.Ideal.Span
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Idempotents and Torus Orbits in Root Monoids

Formalization of Section 7 of Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), classifying all idempotents $E_\gamma$ in each torus orbit $O_\gamma$ of a
root monoid $X_\sigma$.

## Main declarations

- **Idempotents and orthogonality**: `IsRootIdempotent`, `rootIdempotents`, `orbitIdempotents`,
  `isZariskiClosed_rootIdempotents`, `RayNotInFace`, `MemConePerp`, `memConePerp_iff_forall_ray`.
- **Face and dual semigroup lemmas**: `lemma_7_2_sup_isFaceOf`,
  `lemma_7_2_cone_tau_gamma_isFaceOf`, `lemma_7_3_exists_mem_perp_pair_one`.
- **Orbit idempotent classification**: `theorem_7_1_part1`, `theorem_7_1_part2a`,
  `theorem_7_1_part2b`, `theorem_7_1_part2`, `theorem_7_1_part3`, `theorem_7_1_orbit_idempotents`.
-/

public section

open scoped TensorProduct
open TauCeti.Toric

namespace Papers.arxiv_2510_16638

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

section IdempotentDefs

/-- A $K$-point $x \in X_\sigma(K)$ is an idempotent of the root monoid ($x * x = x$) if
$\chi^u(x * x) = \chi^u(x)$ for every $u \in S_\sigma$. -/
def IsRootIdempotent {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (x : ToricPoint K hi σ) : Prop :=
  ∀ u : dualSemigroup hi σ, rootMulVal hcomp x x u = x (charMonomial K u)

/-- Definitional unfolding of `IsRootIdempotent`. -/
theorem isRootIdempotent_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {x : ToricPoint K hi σ} :
    IsRootIdempotent hcomp x ↔
      ∀ u : dualSemigroup hi σ, rootMulVal hcomp x x u = x (charMonomial K u) := by
  rfl

/-- The set of all idempotents in $X_\sigma(K)$ for the root monoid structure determined by
`hcomp`. -/
def rootIdempotents (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] : Set (ToricPoint K hi σ) :=
  {x | IsRootIdempotent hcomp x}

/-- Definitional unfolding of `rootIdempotents`. -/
theorem rootIdempotents_def (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] :
    rootIdempotents K hcomp = {x | IsRootIdempotent hcomp x} := by
  rfl

@[simp]
theorem mem_rootIdempotents_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {x : ToricPoint K hi σ} :
    x ∈ rootIdempotents K hcomp ↔ IsRootIdempotent hcomp x := by
  rfl

/-- The set $E_\gamma = O_\gamma \cap \{x \in X_\sigma(K) \mid x * x = x\}$ of idempotents lying
in the torus orbit $O_\gamma$. -/
def orbitIdempotents (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (γ : PointedCone ℝ V) : Set (ToricPoint K hi σ) :=
  torusOrbit K hi σ γ ∩ rootIdempotents K hcomp

/-- Definitional unfolding of `orbitIdempotents`. -/
theorem orbitIdempotents_def (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (γ : PointedCone ℝ V) :
    orbitIdempotents K hcomp γ = torusOrbit K hi σ γ ∩ rootIdempotents K hcomp := by
  rfl

@[simp]
theorem mem_orbitIdempotents_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {γ : PointedCone ℝ V} {x : ToricPoint K hi σ} :
    x ∈ orbitIdempotents K hcomp γ ↔
      x ∈ torusOrbit K hi σ γ ∧ IsRootIdempotent hcomp x := by
  rfl

/-- The set of idempotents of a root monoid is Zariski-closed in $X_\sigma(K)$, cut out by the
ideal generated by $\mu(\Delta(\chi^u)) - \chi^u$ for $u \in S_\sigma$. -/
theorem isZariskiClosed_rootIdempotents (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] :
    IsZariskiClosed (rootIdempotents K hcomp) := by
  rw [isZariskiClosed_iff]
  let f : dualSemigroup hi σ → ToricRing K hi σ := fun u =>
    Algebra.TensorProduct.lmul' K (rootComulLinear K hcomp (charMonomial K u)) -
      charMonomial K u
  refine ⟨Ideal.span (Set.range f), ?_⟩
  ext x
  have hval : ∀ u : dualSemigroup hi σ,
      x (f u) = rootMulVal hcomp x x u - x (charMonomial K u) := by
    intro u
    simp only [f, map_sub, rootComulLinear_charMonomial, map_sum, map_smul,
      Algebra.TensorProduct.lmul'_apply_tmul, map_mul, smul_eq_mul, rootMulVal_def]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [mem_rootIdempotents_iff, isRootIdempotent_iff, mem_zariskiZeroLocus_iff]
  constructor
  · intro hx g hg
    have hle : Ideal.span (Set.range f) ≤ RingHom.ker x.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨u, rfl⟩
      change x (f u) = 0
      rw [hval u, hx u, sub_self]
    exact hle hg
  · intro hx u
    have h0 : x (f u) = 0 := hx (f u) (Ideal.subset_span ⟨u, rfl⟩)
    rw [hval u, sub_eq_zero] at h0
    exact h0

/-- A ray $\rho \in \mathrm{Ray}(\tau)$ does not lie in a face $\gamma$ when its primitive
generator satisfies $p_\rho \notin \gamma$. -/
def RayNotInFace (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) (γ : PointedCone ℝ V) (ρ : ToricRay τ) : Prop :=
  i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∉ γ

/-- Definitional unfolding of `RayNotInFace`. -/
theorem rayNotInFace_iff (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) (γ : PointedCone ℝ V) (ρ : ToricRay τ) :
    RayNotInFace hi hσ hτ γ ρ ↔ i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∉ γ := by
  rfl

/-- A lattice character $e \in M = \mathrm{Hom}(N, \mathbb{Z})$ lies in the orthogonal complement
$\gamma^\perp$ of a cone $\gamma \subseteq V$. -/
def MemConePerp (hi : IsIntegralLattice i) (γ : PointedCone ℝ V) (e : N →+ ℤ) : Prop :=
  ∀ y ∈ γ, hi.realCharacter e y = 0

/-- Definitional unfolding of `MemConePerp`. -/
theorem memConePerp_iff (hi : IsIntegralLattice i) (γ : PointedCone ℝ V) (e : N →+ ℤ) :
    MemConePerp hi γ e ↔ ∀ y ∈ γ, hi.realCharacter e y = 0 := by
  rfl

/-- For a face $\gamma \preceq \sigma$ of a toric cone, $e \in \gamma^\perp$ holds if and only if
$e$ vanishes on the primitive generator of every ray of $\gamma$. -/
theorem memConePerp_iff_forall_ray {hi : IsIntegralLattice i} {σ γ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hγ : γ.IsFaceOf σ) (e : N →+ ℤ) :
    MemConePerp hi γ e ↔
      ∀ q : ToricRay γ, e (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) = 0 := by
  rw [memConePerp_iff]
  constructor
  · intro h q
    have hmem : i (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) ∈ γ :=
      q.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hγ) q)
    have h0 := h _ hmem
    rw [hi.realCharacter_apply] at h0
    exact_mod_cast h0
  · intro h y hy
    have hγc : IsToricCone i γ := hσ.of_isFaceOf hγ
    have hhull : γ = PointedCone.hull ℝ (i '' Set.range (primitiveGenerator hi hγc)) :=
      (hγc.hull_primitiveGenerator hi).symm
    rw [hhull] at hy
    have hsub : PointedCone.hull ℝ (i '' Set.range (primitiveGenerator hi hγc)) ≤
        PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter e)) := by
      rw [PointedCone.hull, Submodule.span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      simp [LinearMap.mem_ker, hi.realCharacter_apply, h q]
    exact hsub hy

end IdempotentDefs

section AuxiliaryHelpers

private theorem demazure_nonneg {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    {ρ' : ToricRay σ} (hne : ρ' ≠ ρ) :
    0 ≤ e (primitiveGenerator hi hσ ρ') :=
  ((isDemazureRoot_iff hi hσ ρ e).mp he).2 ρ' hne

private theorem torusOrbit_char_ne_zero {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ)
    {u : dualSemigroup hi σ} (hu : u ∈ dualSemigroupPerp hi σ γ) :
    x (charMonomial K u) ≠ 0 :=
  (mem_torusOrbit_iff.mp hx u).mp hu

private theorem torusOrbit_char_eq_zero {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ)
    {u : dualSemigroup hi σ} (hu : u ∉ dualSemigroupPerp hi σ γ) :
    x (charMonomial K u) = 0 := by
  by_contra hne
  exact hu ((mem_torusOrbit_iff.mp hx u).mpr hne)

private theorem faceEmbedding_ne_of_rayNotInFace {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {hγ : γ.IsFaceOf σ} {ρ : ToricRay τ} (hρ : RayNotInFace hi hσ hτ γ ρ) (q : ToricRay γ) :
    ToricRay.faceEmbedding hγ q ≠ ToricRay.faceEmbedding hτ ρ := by
  intro heq
  apply hρ
  have hp : primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ =
      primitiveGenerator hi (hσ.of_isFaceOf hγ) q := by
    rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ, ← heq,
      primitiveGenerator_faceEmbedding hi hσ hγ q]
  rw [hp]
  exact q.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hγ) q)

private theorem exists_ray_pos_of_not_memConePerp {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    (hγ : γ.IsFaceOf σ) {e₁ e₂ : ToricRay τ → (N →+ ℤ)}
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) {ρ : ToricRay τ}
    (hρ : RayNotInFace hi hσ hτ γ ρ) (he : ¬ MemConePerp hi γ (e₁ ρ)) :
    ∃ q : ToricRay γ,
      0 < e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) ∧
      ∀ ρ' : ToricRay τ,
        0 ≤ e₁ ρ' (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) ∧
        0 ≤ e₂ ρ' (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by
  rw [memConePerp_iff_forall_ray hσ hγ] at he
  push Not at he
  rcases he with ⟨q, hq_ne⟩
  have hne_ρ := faceEmbedding_ne_of_rayNotInFace (hγ := hγ) hρ q
  have hnonneg : 0 ≤ e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by
    rw [← primitiveGenerator_faceEmbedding hi hσ hγ q]
    exact demazure_nonneg (hcomp.isDemazureRoot_fst ρ) hne_ρ
  have hpos : 0 < e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by omega
  refine ⟨q, hpos, fun ρ' => ?_⟩
  have hne' : ToricRay.faceEmbedding hγ q ≠ ToricRay.faceEmbedding hτ ρ' := by
    intro heq
    have hp : primitiveGenerator hi (hσ.of_isFaceOf hγ) q =
        primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ' := by
      rw [← primitiveGenerator_faceEmbedding hi hσ hγ q, heq,
        primitiveGenerator_faceEmbedding hi hσ hτ ρ']
    rw [hp] at hpos
    by_cases hrr : ρ' = ρ
    · subst hrr; have := hcomp.pairing_fst_self ρ'; omega
    · have := hcomp.pairing_fst_ne ρ ρ' hrr; omega
  refine ⟨?_, ?_⟩
  · rw [← primitiveGenerator_faceEmbedding hi hσ hγ q]
    exact demazure_nonneg (hcomp.isDemazureRoot_fst ρ') hne'
  · rw [← primitiveGenerator_faceEmbedding hi hσ hγ q]
    exact demazure_nonneg (hcomp.isDemazureRoot_snd ρ') hne'

private theorem choose_perp_root {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) {ρ : ToricRay τ}
    (h : MemConePerp hi γ (e₁ ρ) ∨ MemConePerp hi γ (e₂ ρ)) :
    ∃ e : N →+ ℤ,
      IsDemazureRoot hi hσ (ToricRay.faceEmbedding hτ ρ) e ∧
      e (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = -1 ∧
      (∀ ρ' : ToricRay τ, ρ' ≠ ρ →
        e (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0) ∧
      MemConePerp hi γ e := by
  rcases h with h1 | h2
  · exact ⟨e₁ ρ, hcomp.isDemazureRoot_fst ρ, hcomp.pairing_fst_self ρ,
      hcomp.pairing_fst_ne ρ, h1⟩
  · exact ⟨e₂ ρ, hcomp.isDemazureRoot_snd ρ, hcomp.pairing_snd_self ρ,
      hcomp.pairing_snd_ne ρ, h2⟩

private theorem eval_sum_nsmul {α : Type*} [Fintype α] (c : α → ℕ) (f : α → (N →+ ℤ)) (n : N) :
    (∑ a : α, c a • f a) n = ∑ a : α, (c a : ℤ) * f a n := by
  change AddMonoidHom.eval n (∑ a : α, c a • f a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [AddMonoidHom.smul_apply]

private theorem rootShiftSnd_pairing {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) (ρ₀ : ToricRay τ) :
    (rootShiftSnd hcomp u c).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) =
      u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) - (c ρ₀ : ℤ) := by
  rw [rootShiftSnd_coe hcomp hc, AddMonoidHom.add_apply, eval_sum_nsmul,
    Finset.sum_eq_single ρ₀]
  · rw [hcomp.pairing_snd_self ρ₀]; ring
  · intro ρ _ hne; simp [hcomp.pairing_snd_ne ρ ρ₀ (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ₀) h

private theorem rootShiftFstCompl_pairing {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) (ρ₀ : ToricRay τ) :
    (rootShiftFstCompl hcomp u c).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) =
      (c ρ₀ : ℤ) := by
  rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply, eval_sum_nsmul,
    Finset.sum_eq_single ρ₀]
  · have hu0 : 0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) := by
      rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ₀]
      exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _
    have hle := mem_rootIndexBox_iff.mp hc ρ₀
    rw [hcomp.pairing_fst_self ρ₀]
    omega
  · intro ρ _ hne; simp [hcomp.pairing_fst_ne ρ ρ₀ (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ₀) h

private theorem not_mem_perp_of_sum_pos {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hγ : γ.IsFaceOf σ}
    {v : dualSemigroup hi σ} {q : ToricRay γ}
    (hvq : 0 < v.1 (primitiveGenerator hi (hσ.of_isFaceOf hγ) q)) :
    v ∉ dualSemigroupPerp hi σ γ := by
  rw [mem_dualSemigroupPerp_iff_forall_ray hσ hγ]
  intro hall
  have := hall q
  omega

private theorem sum_mul_pos_of_pos_term {α : Type*} [Fintype α] {a : α → ℕ} {b : α → ℤ}
    (hb : ∀ x, 0 ≤ b x) {x₀ : α} (ha₀ : 0 < a x₀) (hb₀ : 0 < b x₀) :
    0 < ∑ x : α, (a x : ℤ) * b x := by
  have hterm : 0 < (a x₀ : ℤ) * b x₀ := by positivity
  have hle : (a x₀ : ℤ) * b x₀ ≤ ∑ x : α, (a x : ℤ) * b x :=
    Finset.single_le_sum (f := fun x => (a x : ℤ) * b x)
      (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hb x)) (Finset.mem_univ x₀)
  linarith

private theorem rootMulVal_of_mem_perp_tau {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (x y : ToricPoint K hi σ) {u : dualSemigroup hi σ}
    (hu : u ∈ dualSemigroupPerp hi σ τ) :
    rootMulVal hcomp x y u = x (charMonomial K u) * y (charMonomial K u) := by
  have hu0 : ∀ ρ : ToricRay τ, u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 0 :=
    (mem_dualSemigroupPerp_iff_forall_ray hσ hτ u).mp hu
  have h0mem : (0 : ToricRay τ → ℕ) ∈ rootIndexBox hi hσ hτ u := by
    rw [mem_rootIndexBox_iff]; intro ρ; simp [hu0 ρ]
  rw [rootMulVal_def, Finset.sum_eq_single (0 : ToricRay τ → ℕ)]
  · have hbinom : rootBinomCoeff hi hσ hτ u 0 = 1 := by
      simp [rootBinomCoeff_def, hu0]
    have hsnd : rootShiftSnd hcomp u 0 = u := by
      ext n; simp [rootShiftSnd_coe hcomp h0mem]
    have hfst : rootShiftFstCompl hcomp u 0 = u := by
      ext n; simp [rootShiftFstCompl_coe hcomp h0mem, hu0]
    rw [hbinom, hsnd, hfst]
    simp
  · intro c hc hne
    exfalso; apply hne; ext ρ
    have hle := mem_rootIndexBox_iff.mp hc ρ
    rw [hu0 ρ] at hle
    exact Nat.le_zero.mp hle
  · intro h; exact absurd h0mem h

private theorem rootMulVal_eq_zero_of_ray_in_gamma_pos {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ}
    {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ) {u : dualSemigroup hi σ}
    {ρ₀ : ToricRay τ} (hρ₀ : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) ∈ γ)
    (hu : u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) ≠ 0) :
    rootMulVal hcomp x x u = 0 := by
  rw [rootMulVal_def]
  apply Finset.sum_eq_zero
  intro c hc
  by_cases hc0 : c ρ₀ = 0
  · have hnot : rootShiftSnd hcomp u c ∉ dualSemigroupPerp hi σ γ := by
      intro hmem
      have h0 := mem_dualSemigroupPerp_iff.mp hmem _ hρ₀
      rw [hi.realCharacter_apply, rootShiftSnd_pairing hcomp hc ρ₀, hc0] at h0
      have h0' : u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) - (0 : ℤ) = 0 := by
        exact_mod_cast h0
      omega
    rw [torusOrbit_char_eq_zero hx hnot, mul_zero, zero_mul]
  · have hnot : rootShiftFstCompl hcomp u c ∉ dualSemigroupPerp hi σ γ := by
      intro hmem
      have h0 := mem_dualSemigroupPerp_iff.mp hmem _ hρ₀
      rw [hi.realCharacter_apply, rootShiftFstCompl_pairing hcomp hc ρ₀] at h0
      have h0' : (c ρ₀ : ℤ) = 0 := by exact_mod_cast h0
      omega
    rw [torusOrbit_char_eq_zero hx hnot, mul_zero]

private theorem rootMulVal_swap_diag {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (P : ToricRay τ → Prop) [DecidablePred P]
    (hcomp' : IsCompatibleRootFamily hi hσ hτ
      (fun ρ => if P ρ then e₂ ρ else e₁ ρ) (fun ρ => if P ρ then e₁ ρ else e₂ ρ))
    (x : ToricPoint K hi σ) (u : dualSemigroup hi σ) :
    rootMulVal hcomp' x x u = rootMulVal hcomp x x u := by
  let d : ToricRay τ → ℕ := fun ρ =>
    (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  let φ : (ToricRay τ → ℕ) → (ToricRay τ → ℕ) := fun c ρ =>
    if P ρ then d ρ - c ρ else c ρ
  have hφ_mem : ∀ {c}, c ∈ rootIndexBox hi hσ hτ u → φ c ∈ rootIndexBox hi hσ hτ u := by
    intro c hc
    rw [mem_rootIndexBox_iff] at hc ⊢
    intro ρ; dsimp only [φ]
    split_ifs
    · exact Nat.sub_le (d ρ) (c ρ)
    · exact hc ρ
  rw [rootMulVal_def, rootMulVal_def]
  refine Finset.sum_bij (fun c _ => φ c) (fun _ hc => hφ_mem hc) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ hEq
    rw [mem_rootIndexBox_iff] at hc₁ hc₂
    funext ρ
    have hρ := congr_fun hEq ρ
    dsimp only [φ] at hρ
    split_ifs at hρ with hP
    · have h1 := hc₁ ρ; have h2 := hc₂ ρ
      dsimp only [d] at hρ; omega
    · exact hρ
  · intro c hc
    refine ⟨φ c, hφ_mem hc, ?_⟩
    rw [mem_rootIndexBox_iff] at hc
    funext ρ; dsimp only [φ]
    split_ifs with hP
    · exact Nat.sub_sub_self (hc ρ)
    · rfl
  · intro c hc
    have hφc := hφ_mem hc
    have hbinom : rootBinomCoeff hi hσ hτ u c = rootBinomCoeff hi hσ hτ u (φ c) := by
      rw [rootBinomCoeff_def, rootBinomCoeff_def]
      apply Finset.prod_congr rfl
      intro ρ _; dsimp only [φ]
      split_ifs with hP
      · exact (Nat.choose_symm (mem_rootIndexBox_iff.mp hc ρ)).symm
      · rfl
    have hsum : rootShiftSnd hcomp' u c + rootShiftFstCompl hcomp' u c =
        rootShiftSnd hcomp u (φ c) + rootShiftFstCompl hcomp u (φ c) := by
      ext n
      rw [AddSubmonoid.coe_add, AddSubmonoid.coe_add, rootShiftSnd_coe hcomp' hc,
        rootShiftFstCompl_coe hcomp' hc, rootShiftSnd_coe hcomp hφc,
        rootShiftFstCompl_coe hcomp hφc]
      simp only [AddMonoidHom.add_apply, eval_sum_nsmul]
      have h1 :
          (∑ ρ : ToricRay τ, (c ρ : ℤ) * (if P ρ then e₁ ρ else e₂ ρ) n) +
            (∑ ρ : ToricRay τ, ((d ρ - c ρ : ℕ) : ℤ) * (if P ρ then e₂ ρ else e₁ ρ) n) =
          (∑ ρ : ToricRay τ, (φ c ρ : ℤ) * e₂ ρ n) +
            (∑ ρ : ToricRay τ, ((d ρ - φ c ρ : ℕ) : ℤ) * e₁ ρ n) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ρ _
        have hle := mem_rootIndexBox_iff.mp hc ρ
        dsimp only [φ]
        split_ifs with hP
        · rw [Nat.sub_sub_self hle, add_comm]
        · rfl
      change u.1 n + (∑ ρ : ToricRay τ, (c ρ : ℤ) * (if P ρ then e₁ ρ else e₂ ρ) n) +
          (u.1 n + (∑ ρ : ToricRay τ, ((d ρ - c ρ : ℕ) : ℤ) * (if P ρ then e₂ ρ else e₁ ρ) n)) =
        u.1 n + (∑ ρ : ToricRay τ, (φ c ρ : ℤ) * e₂ ρ n) +
          (u.1 n + (∑ ρ : ToricRay τ, ((d ρ - φ c ρ : ℕ) : ℤ) * e₁ ρ n))
      linarith
    rw [hbinom, mul_assoc, mul_assoc]
    congr 1
    rw [← map_mul, ← charMonomial_add, hsum, charMonomial_add, map_mul]

end AuxiliaryHelpers

section Lemmas72And73

/-- Lemma 7.2: If $\gamma \preceq \sigma$ is a face such that for every ray
$\rho \in \mathrm{Ray}(\tau)$ with $p_\rho \notin \gamma$ at least one of $e_1^{(\rho)}$,
$e_2^{(\rho)}$ lies in $\gamma^\perp$, then for any finite set $S$ of rays of $\tau$ not in
$\gamma$, the cone generated by $\gamma$ and $\{p_\rho \mid \rho \in S\}$ is a face of
$\sigma$. -/
theorem lemma_7_2_sup_isFaceOf {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (hγ : γ.IsFaceOf σ)
    (hmem : ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
      MemConePerp hi γ (e₁ ρ) ∨ MemConePerp hi γ (e₂ ρ))
    (S : Finset (ToricRay τ)) (hS : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ) :
    (γ ⊔ PointedCone.hull ℝ
      (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
        (S : Set (ToricRay τ))))).IsFaceOf σ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa [PointedCone.hull] using hγ
  | @insert ρ S hρS ih =>
    have hS_sub : ∀ ρ' ∈ S, RayNotInFace hi hσ hτ γ ρ' :=
      fun ρ' hρ' => hS ρ' (Finset.mem_insert_of_mem hρ')
    set γS : PointedCone ℝ V := γ ⊔ PointedCone.hull ℝ
      (i '' ((fun ρ' => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') ''
        (S : Set (ToricRay τ))))
    have hγS : γS.IsFaceOf σ := ih hS_sub
    have hstep_eq :
        γ ⊔ PointedCone.hull ℝ
          (i '' ((fun ρ' => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') ''
            ((insert ρ S : Finset (ToricRay τ)) : Set (ToricRay τ)))) =
        γS ⊔ PointedCone.hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)} := by
      simp only [Finset.coe_insert, Set.image_insert_eq, PointedCone.hull, Submodule.span_insert,
        γS]
      rw [sup_left_comm, sup_comm (Submodule.span {c : ℝ // 0 ≤ c} _)]
    rw [hstep_eq]
    obtain ⟨m, hm_mem, hm_eq⟩ :=
      IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hγS
    obtain ⟨e, he_dem, he_self, he_ne, he_γ⟩ :=
      choose_perp_root hcomp (hmem ρ (hS ρ (Finset.mem_insert_self ρ S)))
    have he_γS : MemConePerp hi γS e := by
      rw [memConePerp_iff]
      intro y hy
      have hsub : γS ≤ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter e)) := by
        apply sup_le
        · intro z hz; exact he_γ z hz
        · rw [PointedCone.hull, Submodule.span_le]
          rintro _ ⟨_, ⟨ρ', hρ', rfl⟩, rfl⟩
          have hne : ρ' ≠ ρ := fun h => hρS (h ▸ hρ')
          simp [LinearMap.mem_ker, hi.realCharacter_apply, he_ne ρ' hne]
      exact hsub hy
    have hp_not_γS : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∉ γS := by
      intro hp_mem
      have h0 := he_γS _ hp_mem
      rw [hi.realCharacter_apply, he_self] at h0
      norm_num at h0
    have hp_σ : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ∈ σ :=
      hτ.le (ρ.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ))
    have hm_pos : 0 < m (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
      have hm_nonneg : 0 ≤ m (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
        rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
        exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ m).mp hm_mem _
      have hm_ne : m (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ≠ 0 := by
        intro h0
        apply hp_not_γS
        rw [← hm_eq]
        refine ⟨hp_σ, ?_⟩
        simp [PointedCone.ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, h0]
      omega
    set α : ℕ := (m (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
    set m' : N →+ ℤ := m + α • e
    have hm'_mem : m' ∈ dualSemigroup hi σ := by
      rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ m']
      intro q
      rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
      by_cases hq : q = ToricRay.faceEmbedding hτ ρ
      · subst hq
        rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ, he_self]
        omega
      · have hmq : 0 ≤ m (primitiveGenerator hi hσ q) :=
          (mem_dualSemigroup_iff_primitiveGenerator hi hσ m).mp hm_mem q
        have heq : 0 ≤ e (primitiveGenerator hi hσ q) := demazure_nonneg he_dem hq
        nlinarith
    have hF' : (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m'))).IsFaceOf σ :=
      PointedCone.isFaceOf_inf_ker (fun _ hx => (mem_dualSemigroup hi m').mp hm'_mem hx)
    have hF'_eq :
        σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m')) =
        γS ⊔ PointedCone.hull ℝ {i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)} := by
      apply le_antisymm
      · set F' := σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m'))
        have hF'c : IsToricCone i F' := hσ.of_isFaceOf hF'
        refine le_trans (hF'c.hull_primitiveGenerator hi).ge ?_
        rw [PointedCone.hull, Submodule.span_le]
        rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        set q : ToricRay σ := ToricRay.faceEmbedding hF' r
        have hpr : primitiveGenerator hi hF'c r = primitiveGenerator hi hσ q :=
          (primitiveGenerator_faceEmbedding hi hσ hF' r).symm
        rw [hpr]
        by_cases hq : q = ToricRay.faceEmbedding hτ ρ
        · rw [hq, primitiveGenerator_faceEmbedding hi hσ hτ ρ]
          exact Submodule.mem_sup_right (PointedCone.subset_hull (Set.mem_singleton _))
        · have hmemF' : i (primitiveGenerator hi hσ q) ∈ F' := by
            rw [← hpr]
            exact r.1.2.le (primitiveGenerator_mem hi hF'c r)
          have hm'q : m' (primitiveGenerator hi hσ q) = 0 := by
            have h0 : hi.realCharacter m' (i (primitiveGenerator hi hσ q)) = 0 := hmemF'.2
            rw [hi.realCharacter_apply] at h0
            exact_mod_cast h0
          have hmq0 : 0 ≤ m (primitiveGenerator hi hσ q) :=
            (mem_dualSemigroup_iff_primitiveGenerator hi hσ m).mp hm_mem q
          have heq0 : 0 ≤ e (primitiveGenerator hi hσ q) := demazure_nonneg he_dem hq
          have hmq : m (primitiveGenerator hi hσ q) = 0 := by
            simp only [m', AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul] at hm'q
            nlinarith
          have hq_γS : i (primitiveGenerator hi hσ q) ∈ γS := by
            rw [← hm_eq]
            refine ⟨hmemF'.1, ?_⟩
            simp [PointedCone.ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, hmq]
          exact Submodule.mem_sup_left hq_γS
      · apply le_inf
        · apply sup_le hγS.le
          rw [PointedCone.hull, Submodule.span_le, Set.singleton_subset_iff]
          exact hp_σ
        · apply sup_le
          · intro y hy
            have hmy : hi.realCharacter m y = 0 := by rw [← hm_eq] at hy; exact hy.2
            have hey : hi.realCharacter e y = 0 := he_γS y hy
            simp [PointedCone.ofSubmodule, LinearMap.mem_ker, m', map_add, map_nsmul, hmy, hey]
          · rw [PointedCone.hull, Submodule.span_le, Set.singleton_subset_iff]
            have hm'p : m' (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 0 := by
              simp only [m', AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul,
                he_self]
              omega
            simp [PointedCone.ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, hm'p]
    rwa [← hF'_eq]

/-- Corollary of Lemma 7.2: Under the same hypothesis, $\mathrm{cone}(\tau, \gamma) = \tau \sqcup
\gamma$ is a face of $\sigma$. -/
theorem lemma_7_2_cone_tau_gamma_isFaceOf {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (hγ : γ.IsFaceOf σ)
    (hmem : ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
      MemConePerp hi γ (e₁ ρ) ∨ MemConePerp hi γ (e₂ ρ)) :
    (τ ⊔ γ).IsFaceOf σ := by
  classical
  have : Finite (ToricRay τ) := ToricRay.finite_of_fg (hσ.of_isFaceOf hτ).fg
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
  let S : Finset (ToricRay τ) := Finset.univ.filter (fun ρ => RayNotInFace hi hσ hτ γ ρ)
  have hS : ∀ ρ ∈ S, RayNotInFace hi hσ hτ γ ρ := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hface := lemma_7_2_sup_isFaceOf hcomp hγ hmem S hS
  have heq :
      γ ⊔ PointedCone.hull ℝ
        (i '' ((fun ρ => primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ''
          (S : Set (ToricRay τ)))) = τ ⊔ γ := by
    apply le_antisymm
    · apply sup_le le_sup_right
      rw [PointedCone.hull, Submodule.span_le]
      rintro _ ⟨_, ⟨ρ, _, rfl⟩, rfl⟩
      exact Submodule.mem_sup_left (ρ.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ))
    · apply sup_le _ le_sup_left
      refine le_trans ((hσ.of_isFaceOf hτ).hull_primitiveGenerator hi).ge ?_
      rw [PointedCone.hull, Submodule.span_le]
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      by_cases hρ : RayNotInFace hi hσ hτ γ ρ
      · exact Submodule.mem_sup_right (PointedCone.subset_hull
          ⟨_, ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρ⟩, rfl⟩, rfl⟩)
      · rw [rayNotInFace_iff, not_not] at hρ
        exact Submodule.mem_sup_left hρ
  rwa [← heq]

/-- Lemma 7.3: Under the hypothesis of Lemma 7.2, for any ray
$\rho \in \mathrm{Ray}(\tau)$ with $p_\rho \notin \gamma$, there exists
$u \in \gamma^\perp \cap S_\sigma$ such that $\langle p_\rho, u \rangle = 1$ and
$\langle p_{\rho'}, u \rangle = 0$ for all $\rho' \ne \rho$ in $\mathrm{Ray}(\tau)$. -/
theorem lemma_7_3_exists_mem_perp_pair_one {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (hγ : γ.IsFaceOf σ)
    (hmem : ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
      MemConePerp hi γ (e₁ ρ) ∨ MemConePerp hi γ (e₂ ρ))
    (ρ : ToricRay τ) (hρ : RayNotInFace hi hσ hτ γ ρ) :
    ∃ u : dualSemigroup hi σ,
      u ∈ dualSemigroupPerp hi σ γ ∧
      u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 1 ∧
      ∀ ρ' : ToricRay τ, ρ' ≠ ρ → u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := by
  classical
  obtain ⟨e, _, he_self, he_ne, he_γ⟩ := choose_perp_root hcomp (hmem ρ hρ)
  have hτγ : (τ ⊔ γ).IsFaceOf σ := lemma_7_2_cone_tau_gamma_isFaceOf hcomp hγ hmem
  obtain ⟨w, hw_mem, hw_eq⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hτγ
  have hw_perp : ∀ y ∈ τ ⊔ γ, hi.realCharacter w y = 0 := by
    intro y hy; rw [← hw_eq] at hy; exact hy.2
  have hw_τ : ∀ ρ' : ToricRay τ, w (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := by
    intro ρ'
    have hmem' : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') ∈ τ ⊔ γ :=
      Submodule.mem_sup_left (ρ'.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ'))
    have h0 := hw_perp _ hmem'
    rw [hi.realCharacter_apply] at h0
    exact_mod_cast h0
  have hnege_nonneg : ∀ y ∈ τ ⊔ γ, 0 ≤ hi.realCharacter (-e) y := by
    intro y hy
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [map_add]
    have hy₂0 : hi.realCharacter (-e) y₂ = 0 := by
      rw [map_neg, LinearMap.neg_apply, he_γ y₂ hy₂, neg_zero]
    rw [hy₂0, add_zero]
    have hy₁' : y₁ ∈ Submodule.span {c : ℝ // 0 ≤ c}
        (i '' Set.range (primitiveGenerator hi (hσ.of_isFaceOf hτ))) := by
      change y₁ ∈ PointedCone.hull ℝ (i '' Set.range (primitiveGenerator hi (hσ.of_isFaceOf hτ)))
      rwa [(hσ.of_isFaceOf hτ).hull_primitiveGenerator hi]
    refine Submodule.span_induction
      (p := fun z _ => 0 ≤ hi.realCharacter (-e) z) ?_ ?_ ?_ ?_ hy₁'
    · rintro _ ⟨_, ⟨ρ', rfl⟩, rfl⟩
      rw [hi.realCharacter_apply, AddMonoidHom.neg_apply]
      by_cases hrr : ρ' = ρ
      · subst hrr; simp [he_self]
      · simp [he_ne ρ' hrr]
    · simp
    · intro a b _ _ ha hb; rw [map_add]; linarith
    · intro c a _ ha
      change 0 ≤ hi.realCharacter (-e) ((c : ℝ) • a)
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg c.2 ha
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  set α : ℕ := Finset.univ.sup (fun q : ToricRay σ => (e (primitiveGenerator hi hσ q)).toNat)
  set u₀ : N →+ ℤ := -e + α • w
  have hu₀_mem : u₀ ∈ dualSemigroup hi σ := by
    rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ u₀]
    intro q
    rw [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
    by_cases hq : i (primitiveGenerator hi hσ q) ∈ τ ⊔ γ
    · have h1 : 0 ≤ (-e) (primitiveGenerator hi hσ q) := by
        have h := hnege_nonneg _ hq
        rw [hi.realCharacter_apply] at h
        exact_mod_cast h
      have h2 : 0 ≤ w (primitiveGenerator hi hσ q) :=
        (mem_dualSemigroup_iff_primitiveGenerator hi hσ w).mp hw_mem q
      rw [AddMonoidHom.neg_apply] at h1
      nlinarith
    · have hwq_pos : 1 ≤ w (primitiveGenerator hi hσ q) := by
        have hwq0 : 0 ≤ w (primitiveGenerator hi hσ q) :=
          (mem_dualSemigroup_iff_primitiveGenerator hi hσ w).mp hw_mem q
        have hwq_ne : w (primitiveGenerator hi hσ q) ≠ 0 := by
          intro h0; apply hq; rw [← hw_eq]
          refine ⟨q.1.2.le (primitiveGenerator_mem hi hσ q), ?_⟩
          simp [PointedCone.ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, h0]
        omega
      have hα : (e (primitiveGenerator hi hσ q)).toNat ≤ α :=
        Finset.le_sup (f := fun q : ToricRay σ => (e (primitiveGenerator hi hσ q)).toNat)
          (Finset.mem_univ q)
      have he_le : e (primitiveGenerator hi hσ q) ≤ (α : ℤ) := by omega
      nlinarith
  refine ⟨⟨u₀, hu₀_mem⟩, ?_, ?_, ?_⟩
  · rw [mem_dualSemigroupPerp_iff]
    intro y hy
    have hwy : hi.realCharacter w y = 0 := hw_perp y (Submodule.mem_sup_right hy)
    simp [u₀, map_add, map_neg, map_nsmul, he_γ y hy, hwy]
  · simp [u₀, he_self, hw_τ ρ]
  · intro ρ' hne
    simp [u₀, he_ne ρ' hne, hw_τ ρ']

end Lemmas72And73

section Theorem71

/-- Theorem 7.1(1): If $\tau \subseteq \gamma$, then $E_\gamma =
\{x_\gamma\}$ consists solely of the distinguished point $x_\gamma$. -/
theorem theorem_7_1_part1 {K : Type*} [CommRing K] [IsDomain K] {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ) (hτγ : τ ≤ γ) :
    orbitIdempotents K hcomp γ = {distinguishedPoint K hi σ γ hγ.le} := by
  ext x
  rw [mem_orbitIdempotents_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_orb, hx_idem⟩
    apply toricPoint_ext
    intro u
    by_cases hu : u ∈ dualSemigroupPerp hi σ γ
    · rw [distinguishedPoint_charMonomial_of_mem hγ.le hu]
      have hu_τ : u ∈ dualSemigroupPerp hi σ τ := dualSemigroupPerp_anti hi σ hτγ hu
      have hsq : x (charMonomial K u) * x (charMonomial K u) = x (charMonomial K u) := by
        rw [← rootMulVal_of_mem_perp_tau hcomp x x hu_τ, hx_idem u]
      exact mul_left_cancel₀ (torusOrbit_char_ne_zero hx_orb hu) (by rw [mul_one]; exact hsq)
    · rw [distinguishedPoint_charMonomial_of_notMem hγ.le hu]
      exact torusOrbit_char_eq_zero hx_orb hu
  · rintro rfl
    refine ⟨distinguishedPoint_mem_torusOrbit hγ.le, ?_⟩
    intro u
    by_cases hu_τ : u ∈ dualSemigroupPerp hi σ τ
    · rw [rootMulVal_of_mem_perp_tau hcomp _ _ hu_τ]
      by_cases hu_γ : u ∈ dualSemigroupPerp hi σ γ
      · simp [distinguishedPoint_charMonomial_of_mem hγ.le hu_γ]
      · simp [distinguishedPoint_charMonomial_of_notMem hγ.le hu_γ]
    · have hu_γ : u ∉ dualSemigroupPerp hi σ γ :=
        fun h => hu_τ (dualSemigroupPerp_anti hi σ hτγ h)
      rw [distinguishedPoint_charMonomial_of_notMem hγ.le hu_γ]
      rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ] at hu_τ
      push Not at hu_τ
      rcases hu_τ with ⟨ρ₀, hρ₀_ne⟩
      have hρ₀_mem : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) ∈ γ :=
        hτγ (ρ₀.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ₀))
      exact rootMulVal_eq_zero_of_ray_in_gamma_pos hcomp
        (distinguishedPoint_mem_torusOrbit hγ.le) hρ₀_mem hρ₀_ne

/-- Theorem 7.1(2.1): If there exists a ray $\rho \in \mathrm{Ray}(\tau)$ with $p_\rho \notin
\gamma$ such that neither $e_1^{(\rho)}$ nor $e_2^{(\rho)}$ lies in $\gamma^\perp$, then
$E_\gamma = \varnothing$. -/
theorem theorem_7_1_part2a {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (h : ∃ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ ∧
      ¬ MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) :
    orbitIdempotents K hcomp γ = ∅ := by
  rcases h with ⟨ρ, hρ, he₁, he₂⟩
  obtain ⟨q₁, hq₁_pos, hq₁_all⟩ := exists_ray_pos_of_not_memConePerp hγ hcomp hρ he₁
  have hswap : IsCompatibleRootFamily hi hσ hτ e₂ e₁ :=
    ⟨hcomp.isDemazureRoot_snd, hcomp.isDemazureRoot_fst, hcomp.pairing_snd_ne, hcomp.pairing_fst_ne⟩
  obtain ⟨q₂, hq₂_pos, hq₂_all⟩ := exists_ray_pos_of_not_memConePerp hγ hswap hρ he₂
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hγ
  let u : dualSemigroup hi σ := ⟨u₀, hu₀_mem⟩
  have hu_γ : u ∈ dualSemigroupPerp hi σ γ := by
    rw [mem_dualSemigroupPerp_iff]
    intro y hy; rw [← hu₀_eq] at hy; exact hy.2
  have hu_ρ_pos : 0 < u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
    have hnonneg : 0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
      rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
      exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _
    have hne : u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) ≠ 0 := by
      intro h0; apply hρ; rw [← hu₀_eq]
      refine ⟨hτ.le (ρ.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ)), ?_⟩
      simp [PointedCone.ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, u, h0]
    omega
  ext x
  simp only [mem_orbitIdempotents_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx_orb hx_idem
  have hmul0 : rootMulVal hcomp x x u = 0 := by
    rw [rootMulVal_def]
    apply Finset.sum_eq_zero
    intro c hc
    by_cases hcρ : 0 < c ρ
    · have hnot : rootShiftSnd hcomp u c ∉ dualSemigroupPerp hi σ γ := by
        apply not_mem_perp_of_sum_pos (hσ := hσ) (hγ := hγ) (q := q₂)
        rw [rootShiftSnd_coe hcomp hc, AddMonoidHom.add_apply,
          (mem_dualSemigroupPerp_iff_forall_ray hσ hγ u).mp hu_γ q₂, zero_add, eval_sum_nsmul]
        exact sum_mul_pos_of_pos_term (fun ρ' => (hq₂_all ρ').1) hcρ hq₂_pos
      rw [torusOrbit_char_eq_zero hx_orb hnot, mul_zero, zero_mul]
    · have hnot : rootShiftFstCompl hcomp u c ∉ dualSemigroupPerp hi σ γ := by
        apply not_mem_perp_of_sum_pos (hσ := hσ) (hγ := hγ) (q := q₁)
        rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply,
          (mem_dualSemigroupPerp_iff_forall_ray hσ hγ u).mp hu_γ q₁, zero_add, eval_sum_nsmul]
        exact sum_mul_pos_of_pos_term (fun ρ' => (hq₁_all ρ').1) (by omega) hq₁_pos
      rw [torusOrbit_char_eq_zero hx_orb hnot, mul_zero]
  have hxu : x (charMonomial K u) = 0 := by rw [← hx_idem u, hmul0]
  exact torusOrbit_char_ne_zero hx_orb hu_γ hxu

/-- Theorem 7.1(2.2): If there exists a ray $\rho \in \mathrm{Ray}(\tau)$ with $p_\rho \notin
\gamma$ such that both $e_1^{(\rho)}$ and $e_2^{(\rho)}$ lie in $\gamma^\perp$, then
$E_\gamma = \varnothing$. -/
theorem theorem_7_1_part2b {K : Type*} [CommRing K] [IsDomain K] {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (h : ∃ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ ∧
      MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ)) :
    orbitIdempotents K hcomp γ = ∅ := by
  classical
  by_cases h2a : ∃ ρ' : ToricRay τ, RayNotInFace hi hσ hτ γ ρ' ∧
      ¬ MemConePerp hi γ (e₁ ρ') ∧ ¬ MemConePerp hi γ (e₂ ρ')
  · exact theorem_7_1_part2a hcomp hγ h2a
  · rcases h with ⟨ρ, hρ, he₁, he₂⟩
    have hmem : ∀ ρ' : ToricRay τ, RayNotInFace hi hσ hτ γ ρ' →
        MemConePerp hi γ (e₁ ρ') ∨ MemConePerp hi γ (e₂ ρ') := by
      intro ρ' hρ'; by_contra hnot; push Not at hnot
      exact h2a ⟨ρ', hρ', hnot.1, hnot.2⟩
    obtain ⟨u, hu_γ, hu_ρ, hu_ne⟩ := lemma_7_3_exists_mem_perp_pair_one hcomp hγ hmem ρ hρ
    let c₀ : ToricRay τ → ℕ := fun _ => 0
    let c₁ : ToricRay τ → ℕ := Function.update (fun _ => 0) ρ 1
    have hc₀ : c₀ ∈ rootIndexBox hi hσ hτ u := by
      rw [mem_rootIndexBox_iff]; intro ρ'; simp [c₀]
    have hc₁ : c₁ ∈ rootIndexBox hi hσ hτ u := by
      rw [mem_rootIndexBox_iff]; intro ρ'
      by_cases hrr : ρ' = ρ
      · subst hrr; simp [c₁, hu_ρ]
      · simp [c₁, hrr]
    have hc_ne : c₀ ≠ c₁ := fun heq => by have := congr_fun heq ρ; simp [c₀, c₁] at this
    have hbox : rootIndexBox hi hσ hτ u = {c₀, c₁} := by
      ext c
      simp only [mem_rootIndexBox_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        have hcρ : c ρ ≤ 1 := by simpa [hu_ρ] using hc ρ
        have hcne : ∀ ρ' : ToricRay τ, ρ' ≠ ρ → c ρ' = 0 := fun ρ' hne => by
          have h0 := hc ρ'
          rw [hu_ne ρ' hne] at h0
          exact Nat.le_zero.mp h0
        by_cases h0 : c ρ = 0
        · left; funext ρ'
          by_cases hrr : ρ' = ρ
          · subst hrr; exact h0
          · exact hcne ρ' hrr
        · right; funext ρ'
          by_cases hrr : ρ' = ρ
          · subst hrr; simp [c₁]; omega
          · simp [c₁, hrr, hcne ρ' hrr]
      · rintro (rfl | rfl)
        · exact mem_rootIndexBox_iff.mp hc₀
        · exact mem_rootIndexBox_iff.mp hc₁
    have hbinom₀ : rootBinomCoeff hi hσ hτ u c₀ = 1 := by
      simp [rootBinomCoeff_def, c₀]
    have hbinom₁ : rootBinomCoeff hi hσ hτ u c₁ = 1 := by
      rw [rootBinomCoeff_def]
      apply Finset.prod_eq_one
      intro ρ' _
      by_cases hrr : ρ' = ρ
      · subst hrr; simp [c₁, hu_ρ]
      · simp [c₁, hrr]
    have hsnd₀ : rootShiftSnd hcomp u c₀ = u := by
      ext n; simp [rootShiftSnd_coe hcomp hc₀, c₀]
    have hfst₁ : rootShiftFstCompl hcomp u c₁ = u := by
      ext n
      rw [rootShiftFstCompl_coe hcomp hc₁, AddMonoidHom.add_apply]
      have hzero :
          (∑ ρ' : ToricRay τ,
              ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')).toNat - c₁ ρ') •
                e₁ ρ') = 0 := by
        apply Finset.sum_eq_zero; intro ρ' _
        by_cases hrr : ρ' = ρ
        · subst hrr; simp [c₁, hu_ρ]
        · simp [c₁, hrr, hu_ne ρ' hrr]
      simp [hzero]
    let v₁ : dualSemigroup hi σ := rootShiftFstCompl hcomp u c₀
    let v₂ : dualSemigroup hi σ := rootShiftSnd hcomp u c₁
    have hv₁_coe : v₁.1 = u.1 + e₁ ρ := by
      ext n
      rw [rootShiftFstCompl_coe hcomp hc₀, AddMonoidHom.add_apply, AddMonoidHom.add_apply]
      congr 1
      have hsum :
          (∑ ρ' : ToricRay τ,
              ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')).toNat - c₀ ρ') • e₁ ρ') =
            e₁ ρ := by
        rw [Finset.sum_eq_single ρ]
        · simp [c₀, hu_ρ]
        · intro ρ' _ hne; simp [c₀, hu_ne ρ' hne]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      rw [hsum]
    have hv₂_coe : v₂.1 = u.1 + e₂ ρ := by
      ext n
      rw [rootShiftSnd_coe hcomp hc₁, AddMonoidHom.add_apply, AddMonoidHom.add_apply]
      congr 1
      have hsum : (∑ ρ' : ToricRay τ, c₁ ρ' • e₂ ρ') = e₂ ρ := by
        rw [Finset.sum_eq_single ρ]
        · simp [c₁]
        · intro ρ' _ hne; simp [c₁, hne]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      rw [hsum]
    have hv₁_τ : v₁ ∈ dualSemigroupPerp hi σ τ := by
      rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ]; intro ρ'
      rw [hv₁_coe, AddMonoidHom.add_apply]
      by_cases hrr : ρ' = ρ
      · subst hrr; rw [hu_ρ, hcomp.pairing_fst_self]; ring
      · rw [hu_ne ρ' hrr, hcomp.pairing_fst_ne ρ ρ' hrr, add_zero]
    have hv₂_τ : v₂ ∈ dualSemigroupPerp hi σ τ := by
      rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ]; intro ρ'
      rw [hv₂_coe, AddMonoidHom.add_apply]
      by_cases hrr : ρ' = ρ
      · subst hrr; rw [hu_ρ, hcomp.pairing_snd_self]; ring
      · rw [hu_ne ρ' hrr, hcomp.pairing_snd_ne ρ ρ' hrr, add_zero]
    have hv₁_γ : v₁ ∈ dualSemigroupPerp hi σ γ := by
      rw [mem_dualSemigroupPerp_iff]; intro y hy
      rw [hv₁_coe, map_add, LinearMap.add_apply, mem_dualSemigroupPerp_iff.mp hu_γ y hy,
        he₁ y hy, add_zero]
    have hv₂_γ : v₂ ∈ dualSemigroupPerp hi σ γ := by
      rw [mem_dualSemigroupPerp_iff]; intro y hy
      rw [hv₂_coe, map_add, LinearMap.add_apply, mem_dualSemigroupPerp_iff.mp hu_γ y hy,
        he₂ y hy, add_zero]
    ext x
    simp only [mem_orbitIdempotents_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx_orb hx_idem
    have hx_v₁ : x (charMonomial K v₁) = 1 := by
      have hsq : x (charMonomial K v₁) * x (charMonomial K v₁) = x (charMonomial K v₁) := by
        rw [← rootMulVal_of_mem_perp_tau hcomp x x hv₁_τ, hx_idem v₁]
      exact mul_left_cancel₀ (torusOrbit_char_ne_zero hx_orb hv₁_γ) (by rw [mul_one]; exact hsq)
    have hx_v₂ : x (charMonomial K v₂) = 1 := by
      have hsq : x (charMonomial K v₂) * x (charMonomial K v₂) = x (charMonomial K v₂) := by
        rw [← rootMulVal_of_mem_perp_tau hcomp x x hv₂_τ, hx_idem v₂]
      exact mul_left_cancel₀ (torusOrbit_char_ne_zero hx_orb hv₂_γ) (by rw [mul_one]; exact hsq)
    have hmul : rootMulVal hcomp x x u = x (charMonomial K u) + x (charMonomial K u) := by
      rw [rootMulVal_def, hbox, Finset.sum_pair hc_ne, hbinom₀, hbinom₁, hsnd₀, hfst₁]
      simp only [Nat.cast_one, one_mul]
      change x (charMonomial K u) * x (charMonomial K v₁) +
        x (charMonomial K v₂) * x (charMonomial K u) = _
      rw [hx_v₁, hx_v₂, mul_one, one_mul]
    have hadd : x (charMonomial K u) + x (charMonomial K u) = x (charMonomial K u) := by
      rw [← hmul, hx_idem u]
    have hzero : x (charMonomial K u) = 0 := by linear_combination hadd
    exact torusOrbit_char_ne_zero hx_orb hu_γ hzero

/-- Theorem 7.1(2): If there exists a ray $\rho \in \mathrm{Ray}(\tau)$
with $p_\rho \notin \gamma$ such that either both $e_1^{(\rho)}, e_2^{(\rho)} \notin \gamma^\perp$
or both $e_1^{(\rho)}, e_2^{(\rho)} \in \gamma^\perp$, then $E_\gamma = \varnothing$. -/
theorem theorem_7_1_part2 {K : Type*} [CommRing K] [IsDomain K] {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (h : ∃ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ ∧
      ((¬ MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) ∨
        (MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ)))) :
    orbitIdempotents K hcomp γ = ∅ := by
  rcases h with ⟨ρ, hρ, h1 | h2⟩
  · exact theorem_7_1_part2a hcomp hγ ⟨ρ, hρ, h1⟩
  · exact theorem_7_1_part2b hcomp hγ ⟨ρ, hρ, h2⟩

private theorem theorem_7_1_part3_normalized {K : Type*} [CommRing K] [IsDomain K]
    {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ}
    {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (hγ : γ.IsFaceOf σ)
    (h : ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
      ¬ MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ)) :
    orbitIdempotents K hcomp γ =
      {x ∈ torusOrbit K hi σ γ |
        ∀ u ∈ dualSemigroupPerp hi σ (τ ⊔ γ), x (charMonomial K u) = 1} := by
  ext x
  simp only [mem_orbitIdempotents_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_orb, hx_idem⟩
    refine ⟨hx_orb, fun u hu => ?_⟩
    rw [dualSemigroupPerp_sup, AddSubmonoid.mem_inf] at hu
    have hsq : x (charMonomial K u) * x (charMonomial K u) = x (charMonomial K u) := by
      rw [← rootMulVal_of_mem_perp_tau hcomp x x hu.1, hx_idem u]
    exact mul_left_cancel₀ (torusOrbit_char_ne_zero hx_orb hu.2) (by rw [mul_one]; exact hsq)
  · rintro ⟨hx_orb, hx_one⟩
    refine ⟨hx_orb, fun u => ?_⟩
    by_cases hu_γ : u ∈ dualSemigroupPerp hi σ γ
    · let cMax : ToricRay τ → ℕ := fun ρ =>
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
      have hcMax : cMax ∈ rootIndexBox hi hσ hτ u := by
        rw [mem_rootIndexBox_iff]; intro ρ; exact le_refl _
      have hmul : rootMulVal hcomp x x u =
          x (charMonomial K (rootShiftSnd hcomp u cMax)) * x (charMonomial K u) := by
        rw [rootMulVal_def, Finset.sum_eq_single cMax]
        · have hbinom : rootBinomCoeff hi hσ hτ u cMax = 1 := by
            simp [rootBinomCoeff_def, cMax]
          have hfst : rootShiftFstCompl hcomp u cMax = u := by
            ext n; simp [rootShiftFstCompl_coe hcomp hcMax, cMax]
          rw [hbinom, hfst]; simp
        · intro c hc hne
          have hex : ∃ ρ₀ : ToricRay τ, c ρ₀ < cMax ρ₀ := by
            by_contra hall; push Not at hall; apply hne; funext ρ
            have hle := mem_rootIndexBox_iff.mp hc ρ
            have hge := hall ρ; dsimp only [cMax] at hge ⊢; omega
          rcases hex with ⟨ρ₀, hlt⟩
          have hρ₀_not : RayNotInFace hi hσ hτ γ ρ₀ := by
            intro hmem_γ
            have h0 := mem_dualSemigroupPerp_iff.mp hu_γ _ hmem_γ
            rw [hi.realCharacter_apply] at h0
            have h0' : u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) = 0 := by
              exact_mod_cast h0
            simp only [cMax, h0'] at hlt; omega
          obtain ⟨q₀, hq₀_pos, hq₀_all⟩ :=
            exists_ray_pos_of_not_memConePerp hγ hcomp hρ₀_not (h ρ₀ hρ₀_not).1
          have hnot : rootShiftFstCompl hcomp u c ∉ dualSemigroupPerp hi σ γ := by
            apply not_mem_perp_of_sum_pos (hσ := hσ) (hγ := hγ) (q := q₀)
            rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply,
              (mem_dualSemigroupPerp_iff_forall_ray hσ hγ u).mp hu_γ q₀, zero_add, eval_sum_nsmul]
            exact sum_mul_pos_of_pos_term (fun ρ' => (hq₀_all ρ').1)
              (Nat.sub_pos_of_lt hlt) hq₀_pos
          rw [torusOrbit_char_eq_zero hx_orb hnot, mul_zero]
        · intro hmem; exact absurd hcMax hmem
      have hw_mem : rootShiftSnd hcomp u cMax ∈ dualSemigroupPerp hi σ (τ ⊔ γ) := by
        rw [dualSemigroupPerp_sup, AddSubmonoid.mem_inf]
        constructor
        · rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ]; intro ρ
          rw [rootShiftSnd_pairing hcomp hcMax ρ]
          have hu0 : 0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
            rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
            exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _
          dsimp only [cMax]; omega
        · rw [mem_dualSemigroupPerp_iff]; intro y hy
          rw [rootShiftSnd_coe hcomp hcMax, map_add, LinearMap.add_apply,
            mem_dualSemigroupPerp_iff.mp hu_γ y hy, zero_add, map_sum, LinearMap.sum_apply]
          apply Finset.sum_eq_zero; intro ρ _
          rw [map_nsmul, LinearMap.smul_apply]
          by_cases hρ : RayNotInFace hi hσ hτ γ ρ
          · rw [(h ρ hρ).2 y hy, smul_zero]
          · rw [rayNotInFace_iff, not_not] at hρ
            have h0 := mem_dualSemigroupPerp_iff.mp hu_γ _ hρ
            rw [hi.realCharacter_apply] at h0
            have h0' : u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 0 := by
              exact_mod_cast h0
            simp [cMax, h0']
      rw [hmul, hx_one _ hw_mem, one_mul]
    · rw [torusOrbit_char_eq_zero hx_orb hu_γ]
      by_cases hτ0 : ∃ ρ₀ : ToricRay τ,
          i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) ∈ γ ∧
          u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) ≠ 0
      · rcases hτ0 with ⟨ρ₀, hρ₀_mem, hρ₀_ne⟩
        exact rootMulVal_eq_zero_of_ray_in_gamma_pos hcomp hx_orb hρ₀_mem hρ₀_ne
      · push Not at hτ0
        rw [mem_dualSemigroupPerp_iff_forall_ray hσ hγ] at hu_γ
        push Not at hu_γ
        rcases hu_γ with ⟨q, hq_ne⟩
        have hq_pos : 0 < u.1 (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by
          have h0 : 0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by
            rw [← primitiveGenerator_faceEmbedding hi hσ hγ q]
            exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _
          omega
        have hq_nonneg : ∀ ρ' : ToricRay τ,
            0 ≤ e₁ ρ' (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by
          intro ρ'
          have hne : ToricRay.faceEmbedding hγ q ≠ ToricRay.faceEmbedding hτ ρ' := by
            intro heq
            have hp : primitiveGenerator hi (hσ.of_isFaceOf hγ) q =
                primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ' := by
              rw [← primitiveGenerator_faceEmbedding hi hσ hγ q, heq,
                primitiveGenerator_faceEmbedding hi hσ hτ ρ']
            have hmem_γ : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') ∈ γ := by
              rw [← hp]
              exact q.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hγ) q)
            have h0 := hτ0 ρ' hmem_γ
            rw [← hp] at h0
            exact hq_ne h0
          rw [← primitiveGenerator_faceEmbedding hi hσ hγ q]
          exact demazure_nonneg (hcomp.isDemazureRoot_fst ρ') hne
        rw [rootMulVal_def]
        apply Finset.sum_eq_zero
        intro c hc
        have hnot : rootShiftFstCompl hcomp u c ∉ dualSemigroupPerp hi σ γ := by
          apply not_mem_perp_of_sum_pos (hσ := hσ) (hγ := hγ) (q := q)
          rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply, eval_sum_nsmul]
          have hsum_nonneg :
              0 ≤ ∑ ρ' : ToricRay τ,
                (((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')).toNat - c ρ' : ℕ) : ℤ) *
                  e₁ ρ' (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) :=
            Finset.sum_nonneg fun ρ' _ => mul_nonneg (Nat.cast_nonneg _) (hq_nonneg ρ')
          linarith
        rw [torusOrbit_char_eq_zero hx_orb hnot, mul_zero]

/-- Theorem 7.1(3): If for every ray $\rho \in \mathrm{Ray}(\tau)$ with
$p_\rho \notin \gamma$ exactly one of $e_1^{(\rho)}$, $e_2^{(\rho)}$ lies in $\gamma^\perp$, then
$E_\gamma = O_\gamma \cap \{x \mid \forall u \in \mathrm{cone}(\tau, \gamma)^\perp \cap S_\sigma,\;
\chi^u(x) = 1\}$. -/
theorem theorem_7_1_part3 {K : Type*} [CommRing K] [IsDomain K] {hi : IsIntegralLattice i}
    {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (hγ : γ.IsFaceOf σ)
    (h : ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
      (MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) ∨
        (¬ MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ))) :
    orbitIdempotents K hcomp γ =
      {x ∈ torusOrbit K hi σ γ |
        ∀ u ∈ dualSemigroupPerp hi σ (τ ⊔ γ), x (charMonomial K u) = 1} := by
  classical
  let P : ToricRay τ → Prop := fun ρ => MemConePerp hi γ (e₁ ρ)
  let e₁' : ToricRay τ → (N →+ ℤ) := fun ρ => if P ρ then e₂ ρ else e₁ ρ
  let e₂' : ToricRay τ → (N →+ ℤ) := fun ρ => if P ρ then e₁ ρ else e₂ ρ
  have hcomp' : IsCompatibleRootFamily hi hσ hτ e₁' e₂' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ; dsimp only [e₁']; split_ifs
      · exact hcomp.isDemazureRoot_snd ρ
      · exact hcomp.isDemazureRoot_fst ρ
    · intro ρ; dsimp only [e₂']; split_ifs
      · exact hcomp.isDemazureRoot_fst ρ
      · exact hcomp.isDemazureRoot_snd ρ
    · intro ρ ρ' hne; dsimp only [e₁']; split_ifs
      · exact hcomp.pairing_snd_ne ρ ρ' hne
      · exact hcomp.pairing_fst_ne ρ ρ' hne
    · intro ρ ρ' hne; dsimp only [e₂']; split_ifs
      · exact hcomp.pairing_fst_ne ρ ρ' hne
      · exact hcomp.pairing_snd_ne ρ ρ' hne
  have hnorm : ∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
      ¬ MemConePerp hi γ (e₁' ρ) ∧ MemConePerp hi γ (e₂' ρ) := by
    intro ρ hρ; dsimp only [e₁', e₂', P]
    rcases h ρ hρ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have heq : orbitIdempotents K hcomp γ = orbitIdempotents K hcomp' γ := by
    ext x
    simp only [mem_orbitIdempotents_iff, isRootIdempotent_iff]
    refine and_congr_right fun _ => forall_congr' fun u => ?_
    rw [rootMulVal_swap_diag hcomp P hcomp' x u]
  rw [heq]
  exact theorem_7_1_part3_normalized hcomp' hγ hnorm

/-- Theorem 7.1: Complete classification of idempotents $E_\gamma$ in each
torus orbit $O_\gamma$ of a root monoid $X_\sigma$. -/
theorem theorem_7_1_orbit_idempotents {K : Type*} [CommRing K] [IsDomain K]
    {hi : IsIntegralLattice i} {σ τ γ : PointedCone ℝ V} {hσ : IsToricCone i σ}
    {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (hγ : γ.IsFaceOf σ) :
    (τ ≤ γ → orbitIdempotents K hcomp γ = {distinguishedPoint K hi σ γ hγ.le}) ∧
    ((∃ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ ∧
        ((¬ MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) ∨
          (MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ)))) →
      orbitIdempotents K hcomp γ = ∅) ∧
    ((∀ ρ : ToricRay τ, RayNotInFace hi hσ hτ γ ρ →
        (MemConePerp hi γ (e₁ ρ) ∧ ¬ MemConePerp hi γ (e₂ ρ)) ∨
          (¬ MemConePerp hi γ (e₁ ρ) ∧ MemConePerp hi γ (e₂ ρ))) →
      orbitIdempotents K hcomp γ =
        {x ∈ torusOrbit K hi σ γ |
          ∀ u ∈ dualSemigroupPerp hi σ (τ ⊔ γ), x (charMonomial K u) = 1}) :=
  ⟨theorem_7_1_part1 hcomp hγ, theorem_7_1_part2 hcomp hγ, theorem_7_1_part3 hcomp hγ⟩

end Theorem71

end Papers.arxiv_2510_16638
