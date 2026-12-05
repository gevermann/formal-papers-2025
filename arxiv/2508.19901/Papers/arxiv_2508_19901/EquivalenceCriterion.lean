module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Heering, Vladislav Taranchuk,
   "Line-parallelisms of PG$(n, 2)$ from Preparata-like codes", arXiv:2508.19901,
   https://arxiv.org/abs/2508.19901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CrookedFunction
public import PaperLib.FieldTheory.Finite.GoldFunction
public import PaperLib.LinearAlgebra.Projectivization.Parallelism
public import Papers.arxiv_2508_19901.CrookedParallelism

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equivalence Criterion for Crooked Line-Parallelisms

This module formalizes Section 5 (and the concluding linear-accomplice remark of Section 6) of
Philipp Heering and Vladislav Taranchuk, *Line-parallelisms of $\mathrm{PG}(n, 2)$ from
Preparata-like codes* (`arXiv:2508.19901`):

1. **Block representation of binary collineations and intertwining characterization
   (`blockLinearMap`, `exists_blockLinearMap_of_collineation`,
   `collineation_stabilizes_specialHyperplane_iff`,
   `areEquivalentParallelisms_crookedParallelism_iff`,
   `areEquivalentParallelisms_of_areLinearlyEquivalent`)**:
   every collineation of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ decomposes uniquely in
   $2 \times 2$ block form $(x, x_1) \mapsto (A x + x_1 \alpha, B x + \beta x_1)$; stabilizing the
   special hyperplane $\mathcal{H} = F \times \{0\}$ forces $B = 0$, $\beta = 1$, and $A$
   invertible; equivalence of $\Pi_f$ and $\Pi_{f'}$ is equivalent to the existence of a
   zero-fixing permutation $\sigma$ of $F$ and a collineation $\kappa$ satisfying
   $\sigma \circ c_{f'} = c_f \circ \kappa$, which immediately yields $\Pi_f \simeq \Pi_{f'}$
   for linearly equivalent crooked functions.
2. **Hyperplane color images and codimension-two spread configuration
   (`crookedColoring_specialHyperplane_image`, `exists_spread_mem_codimTwo_not_subset`)**:
   on $\mathcal{H}$, each nonzero point $x$ determines a distinct $(n - 1)$-dimensional subspace
   $\mathcal{H}_x = \{c_f((x, 0), (y, 0)) \mid y \in F\} \le F$, and for quadratic crooked $f$
   in degree $n > 3$, every codimension-two subspace $\mathcal{C} \le \mathcal{H}$ meets some
   spread $S \in \Pi_f$ in at least one line without containing all lines of $S$ in $\mathcal{H}$.
3. **Invariance of $\mathcal{H}$, intersecting lines in $\mathcal{H}$, and linearity of $\sigma$
   (`collineation_mapSubspace_specialHyperplane_eq`,
   `not_exists_line_le_specialHyperplane_zmodTwo`,
   `exists_intersecting_lines_le_specialHyperplane`, `sigma_linearEquiv_of_intertwine`)**:
   for quadratic crooked $f, f'$ in degree $n > 3$, any collineation intertwining $c_f$ and
   $c_{f'}$ preserves $\mathcal{H}$, any two spreads of $\Pi_f$ (for $n > 1$) admit intersecting
   lines inside $\mathcal{H}$ (with an explicit $n = 1$ sharpness witness on $\mathbb{F}_2$), and
   the color permutation $\sigma$ is $\mathbb{F}_2$-linear.
4. **Affine-equivalence theorem, linear accomplices, and concrete witnesses
   (`areEquivalentParallelisms_iff_exists_linear_shift`,
   `areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent`,
   `areEAEquivalent_add_linear`, `not_areEquivalentParallelisms_of_not_areAffineEquivalent`,
   `natCard_crookedParallelism_goldFunction_galoisField_three`,
   `areEquivalentParallelisms_goldFunction_shift_galoisField_five`)**:
   for quadratic crooked functions in degree $n > 3$, $\Pi_f \simeq \Pi_{f'}$ if and only if $f$
   and $f'$ are affine equivalent; adding an $\mathbb{F}_2$-linear map preserves EA-equivalence
   while producing inequivalent parallelisms whenever affine equivalence fails; and explicit
   Gold-function witnesses instantiate the theory over $\mathbb{F}_8$ and $\mathbb{F}_{32}$.

## Main declarations

* `Papers.arxiv_2508_19901.blockLinearMap`,
  `Papers.arxiv_2508_19901.exists_blockLinearMap_of_collineation`,
  `Papers.arxiv_2508_19901.collineation_stabilizes_specialHyperplane_iff`
* `Papers.arxiv_2508_19901.areEquivalentParallelisms_crookedParallelism_iff`,
  `Papers.arxiv_2508_19901.areEquivalentParallelisms_of_areLinearlyEquivalent`
* `Papers.arxiv_2508_19901.crookedColoring_specialHyperplane_image`,
  `Papers.arxiv_2508_19901.exists_spread_mem_codimTwo_not_subset`
* `Papers.arxiv_2508_19901.collineation_mapSubspace_specialHyperplane_eq`,
  `Papers.arxiv_2508_19901.exists_intersecting_lines_le_specialHyperplane`,
  `Papers.arxiv_2508_19901.sigma_linearEquiv_of_intertwine`
* `Papers.arxiv_2508_19901.areEquivalentParallelisms_iff_exists_linear_shift`
* `Papers.arxiv_2508_19901.areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent`

## Source correspondence

* Block representation of collineations (lines 582–590): `blockLinearMap`,
  `exists_blockLinearMap_of_collineation`, `collineation_stabilizes_specialHyperplane_iff`.
* Remark on intertwining collineations (lines 594–595):
  `areEquivalentParallelisms_crookedParallelism_iff`.
* Theorem 1.8(1) `\label{T: main equivalence}` and Lemma 5.1 (lines 265–268, 600–617):
  `areEquivalentParallelisms_of_areLinearlyEquivalent`.
* Lemma 5.2 `\label{L: images}` (lines 624–630): `crookedColoring_specialHyperplane_image`.
* Lemma 5.3 `\label{L: geometric configuration}` (lines 635–647):
  `exists_spread_mem_codimTwo_not_subset`.
* Lemma 5.4 `\label{L: K(H)=H}` (lines 653–700): `collineation_mapSubspace_specialHyperplane_eq`.
* Lemma 5.5 `\label{L: intersecting lines in H}` (lines 706–717):
  `not_exists_line_le_specialHyperplane_zmodTwo`,
  `exists_intersecting_lines_le_specialHyperplane`.
* Lemma 5.6 `\label{L: sigma linear}` (lines 721–743): `sigma_linearEquiv_of_intertwine`.
* Proposition 5.7 `\label{P: }` and Theorem 1.8(2) `\label{T: main equivalence}`
  (lines 269–273, 748–795): `areEquivalentParallelisms_iff_exists_linear_shift`,
  `areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent`.
* Concluding linear-accomplice remark (lines 819–821): `areEAEquivalent_add_linear`,
  `not_areEquivalentParallelisms_of_not_areAffineEquivalent`.

## Formalization Notes

None for the results in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_19901

open Projectivization
open scoped LinearAlgebra.Projectivization

section BlockAndIntertwining

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F]

private lemma zmodTwo_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

omit [Module (ZMod 2) F] in
private lemma two_eq_zero_F : (2 : F) = 0 :=
  CharTwo.two_eq_zero

omit [CharP F 2] in
/-- The $2 \times 2$ block $\mathbb{F}_2$-linear map on $F \times \mathbb{F}_2$ sending
$(x, x_1)$ to $(A x + x_1 \cdot \alpha, B x + \beta x_1)$. -/
def blockLinearMap (A : F →ₗ[ZMod 2] F) (α : F) (B : F →ₗ[ZMod 2] ZMod 2) (β : ZMod 2) :
    (F × ZMod 2) →ₗ[ZMod 2] (F × ZMod 2) where
  toFun p := (A p.1 + p.2 • α, B p.1 + β * p.2)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
      abel
  map_smul' r p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply, smul_eq_mul,
        mul_smul]
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
      ring

omit [CharP F 2] in
/-- Definitional unfolding of `blockLinearMap`. -/
lemma blockLinearMap_def (A : F →ₗ[ZMod 2] F) (α : F) (B : F →ₗ[ZMod 2] ZMod 2) (β : ZMod 2)
    (p : F × ZMod 2) :
    blockLinearMap A α B β p = (A p.1 + p.2 • α, B p.1 + β * p.2) := by
  rfl

omit [CharP F 2] in
/-- Coordinatewise evaluation of `blockLinearMap` on $(x, x_1)$. -/
@[simp]
lemma blockLinearMap_apply (A : F →ₗ[ZMod 2] F) (α : F) (B : F →ₗ[ZMod 2] ZMod 2) (β : ZMod 2)
    (x : F) (x₁ : ZMod 2) :
    blockLinearMap A α B β (x, x₁) = (A x + x₁ • α, B x + β * x₁) := by
  rfl

omit [CharP F 2] in
/-- Every binary projective collineation $\kappa$ of $\mathbb{P}(\mathbb{F}_2, F \times
\mathbb{F}_2)$ admits a unique block decomposition
$(x, x_1) \mapsto (A x + x_1 \cdot \alpha, B x + \beta x_1)$. -/
theorem exists_blockLinearMap_of_collineation (κ : Collineation (ZMod 2) (F × ZMod 2)) :
    ∃ (A : F →ₗ[ZMod 2] F) (α : F) (B : F →ₗ[ZMod 2] ZMod 2) (β : ZMod 2),
      (Collineation.linearEquivZModTwo κ).toLinearMap = blockLinearMap A α B β ∧
        ∀ (A' : F →ₗ[ZMod 2] F) (α' : F) (B' : F →ₗ[ZMod 2] ZMod 2) (β' : ZMod 2),
          (Collineation.linearEquivZModTwo κ).toLinearMap = blockLinearMap A' α' B' β' →
            A' = A ∧ α' = α ∧ B' = B ∧ β' = β := by
  let M : (F × ZMod 2) →ₗ[ZMod 2] (F × ZMod 2) := (Collineation.linearEquivZModTwo κ).toLinearMap
  let inl : F →ₗ[ZMod 2] F × ZMod 2 := LinearMap.inl (ZMod 2) F (ZMod 2)
  let A : F →ₗ[ZMod 2] F := (LinearMap.fst (ZMod 2) F (ZMod 2)).comp (M.comp inl)
  let B : F →ₗ[ZMod 2] ZMod 2 := (LinearMap.snd (ZMod 2) F (ZMod 2)).comp (M.comp inl)
  let α : F := (M (0, 1)).1
  let β : ZMod 2 := (M (0, 1)).2
  have hM : M = blockLinearMap A α B β := by
    apply LinearMap.ext
    rintro ⟨x, x₁⟩
    have hdecomp : ((x, x₁) : F × ZMod 2) = (x, 0) + x₁ • ((0 : F), (1 : ZMod 2)) := by
      ext <;> simp
    ext
    · calc (M (x, x₁)).1
          = (M ((x, 0) + x₁ • (0, 1))).1 := by rw [← hdecomp]
        _ = (M (x, 0)).1 + x₁ • (M (0, 1)).1 := by rw [map_add, map_smul]; rfl
        _ = (blockLinearMap A α B β (x, x₁)).1 := rfl
    · calc (M (x, x₁)).2
          = (M ((x, 0) + x₁ • (0, 1))).2 := by rw [← hdecomp]
        _ = B x + x₁ * β := by rw [map_add, map_smul]; rfl
        _ = (blockLinearMap A α B β (x, x₁)).2 := by
            simp only [blockLinearMap_apply]
            ring
  refine ⟨A, α, B, β, hM, fun A' α' B' β' hM' ↦ ?_⟩
  have heq : blockLinearMap A' α' B' β' = blockLinearMap A α B β := hM'.symm.trans hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simpa [blockLinearMap_def] using congrArg (fun L ↦ (L (x, 0)).1) heq
  · simpa [blockLinearMap_def] using congrArg (fun L ↦ (L (0, 1)).1) heq
  · ext x
    simpa [blockLinearMap_def] using congrArg (fun L ↦ (L (x, 0)).2) heq
  · simpa [blockLinearMap_def] using congrArg (fun L ↦ (L (0, 1)).2) heq

omit [CharP F 2] in
private lemma collineation_mk_eq_mk_linearEquivZModTwo (κ : Collineation (ZMod 2) (F × ZMod 2))
    {p : F × ZMod 2} (hp : p ≠ 0) :
    κ (Projectivization.mk (ZMod 2) p hp) =
      Projectivization.mk (ZMod 2) (Collineation.linearEquivZModTwo κ p)
        ((Collineation.linearEquivZModTwo κ).map_ne_zero_iff.mpr hp) := by
  have hrep := Collineation.linearEquivZModTwo_apply_of_ne κ hp
  have hmk := mk_rep (κ (Projectivization.mk (ZMod 2) p hp))
  exact (by simp_rw [hrep]; exact hmk.symm)

omit [CharP F 2] in
private lemma linearEquivZModTwo_symm_collineation (κ : Collineation (ZMod 2) (F × ZMod 2)) :
    Collineation.linearEquivZModTwo κ.symm = (Collineation.linearEquivZModTwo κ).symm := by
  have hinv : κ.symm = κ⁻¹ := rfl
  rw [hinv, map_inv]
  rfl

omit [CharP F 2] in
/-- Over a finite field $F$ of characteristic $2$, a collineation $\kappa$ stabilizes the special
hyperplane $\mathcal{H} = F \times \{0\}$ if and only if its linear representation has the upper
triangular form $(x, x_1) \mapsto (A x + x_1 \cdot \alpha, x_1)$ for an $\mathbb{F}_2$-linear
automorphism $A : F \simeq_{\mathbb{F}_2} F$ and a vector $\alpha \in F$. -/
theorem collineation_stabilizes_specialHyperplane_iff [Finite F]
    (κ : Collineation (ZMod 2) (F × ZMod 2)) :
    κ.mapSubspace (specialHyperplane F) = specialHyperplane F ↔
      ∃ (A : F ≃ₗ[ZMod 2] F) (α : F),
        ∀ (x : F) (x₁ : ZMod 2),
          Collineation.linearEquivZModTwo κ (x, x₁) = (A x + x₁ • α, x₁) := by
  constructor
  · intro hstab
    obtain ⟨A₀, α, B, β, hM, _⟩ := exists_blockLinearMap_of_collineation κ
    set e := Collineation.linearEquivZModTwo κ
    have he_apply : ∀ (x : F) (x₁ : ZMod 2), e (x, x₁) = (A₀ x + x₁ • α, B x + β * x₁) :=
      fun x x₁ ↦ (DFunLike.congr_fun hM (x, x₁)).trans (blockLinearMap_apply A₀ α B β x x₁)
    have hB : ∀ x : F, B x = 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; exact map_zero B
      · have hp : ((x, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
        have hpH : Projectivization.mk (ZMod 2) (x, 0) hp ∈ specialHyperplane F := by simp
        have hκp : κ (Projectivization.mk (ZMod 2) (x, 0) hp) ∈
            κ.mapSubspace (specialHyperplane F) := by
          rw [Collineation.mem_mapSubspace_iff, κ.symm_apply_apply]
          exact hpH
        rw [hstab, collineation_mk_eq_mk_linearEquivZModTwo κ hp,
          mem_specialHyperplane_iff] at hκp
        simpa [e, he_apply x 0] using hκp
    have hβ : β = 1 := by
      rcases zmodTwo_eq_zero_or_one β with hβ0 | hβ1
      · exfalso
        obtain ⟨⟨x, x₁⟩, hx⟩ := e.surjective (0, 1)
        have h := congrArg Prod.snd hx
        simp [he_apply x x₁, hB x, hβ0] at h
      · exact hβ1
    have hA_inj : Function.Injective A₀ := by
      intro x y hxy
      have heq : e (x, 0) = e (y, 0) := by rw [he_apply, he_apply, hxy, hB x, hB y]
      exact congrArg Prod.fst (e.injective heq)
    have hA_bij : Function.Bijective A₀ := Finite.injective_iff_bijective.mp hA_inj
    refine ⟨LinearEquiv.ofBijective A₀ hA_bij, α, fun x x₁ ↦ ?_⟩
    rw [he_apply, hB x, hβ, zero_add, one_mul]
    rfl
  · rintro ⟨A, α, hA⟩
    set e := Collineation.linearEquivZModTwo κ
    have he_snd : ∀ p : F × ZMod 2, (e p).2 = p.2 := fun ⟨x, x₁⟩ ↦ by rw [hA]
    have he_symm_snd : ∀ q : F × ZMod 2, (e.symm q).2 = q.2 := fun q ↦ by
      have h1 := he_snd (e.symm q)
      rw [e.apply_symm_apply] at h1
      exact h1.symm
    apply SetLike.ext
    intro p
    induction p using Projectivization.ind with | h v hv =>
    rw [Collineation.mem_mapSubspace_iff, mem_specialHyperplane_iff v hv,
      collineation_mk_eq_mk_linearEquivZModTwo κ.symm hv, mem_specialHyperplane_iff,
      linearEquivZModTwo_symm_collineation, he_symm_snd]

private noncomputable def crookedColorClass [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    (c : { c : F // c ≠ 0 }) : Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2)) :=
  { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
    ∃ hL : IsLine L, crookedLineColoring hf ⟨L, hL⟩ = c }

private lemma crookedParallelism_eq_range [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f) :
    crookedParallelism hf = Set.range (crookedColorClass hf) := by
  rfl

private lemma crookedLineColoring_mapLine_eq [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    (κ : Collineation (ZMod 2) (F × ZMod 2))
    {L : Projectivization.Line (ZMod 2) (F × ZMod 2)}
    {p q : F × ZMod 2} {hp : p ≠ 0} {hq : q ≠ 0}
    (hpL : Projectivization.mk (ZMod 2) p hp ∈ L)
    (hqL : Projectivization.mk (ZMod 2) q hq ∈ L) (hpq : p ≠ q) :
    (crookedLineColoring hf (κ.mapLine L)).1 =
      crookedColoring f (Collineation.linearEquivZModTwo κ p)
        (Collineation.linearEquivZModTwo κ q) := by
  set M := Collineation.linearEquivZModTwo κ
  have hMp : M p ≠ 0 := M.map_ne_zero_iff.mpr hp
  have hMq : M q ≠ 0 := M.map_ne_zero_iff.mpr hq
  have hMpq : M p ≠ M q := M.injective.ne hpq
  have hp_map : Projectivization.mk (ZMod 2) (M p) hMp ∈ κ.mapLine L := by
    rw [← collineation_mk_eq_mk_linearEquivZModTwo κ hp, Collineation.mem_mapLine_iff,
      κ.symm_apply_apply]
    exact hpL
  have hq_map : Projectivization.mk (ZMod 2) (M q) hMq ∈ κ.mapLine L := by
    rw [← collineation_mk_eq_mk_linearEquivZModTwo κ hq, Collineation.mem_mapLine_iff,
      κ.symm_apply_apply]
    exact hqL
  exact crookedLineColoring_coe_of_mem hf hp_map hq_map hMpq

/-- Two crooked functions $f, f' : F \to F$ induce equivalent parallelisms $\Pi_f$ and $\Pi_{f'}$
if and only if there exist a zero-fixing permutation $\sigma$ of $F$ and a collineation $\kappa$
of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ such that
$\sigma(c_{f'}(p, q)) = c_f(\kappa(p), \kappa(q))$ for all $p, q \in F \times \mathbb{F}_2$. -/
theorem areEquivalentParallelisms_crookedParallelism_iff [Finite F] {f f' : F → F}
    (hf : FiniteField.IsCrooked f) (hf' : FiniteField.IsCrooked f') :
    AreEquivalentParallelisms (crookedParallelism hf) (crookedParallelism hf') ↔
      ∃ (σ : Equiv.Perm F) (κ : Collineation (ZMod 2) (F × ZMod 2)),
        σ 0 = 0 ∧ ∀ p q : F × ZMod 2,
          σ (crookedColoring f' p q) =
            crookedColoring f (Collineation.linearEquivZModTwo κ p)
              (Collineation.linearEquivZModTwo κ q) := by
  classical
  have hinj_f := (isLineParallelism_crookedParallelism hf).2
  have hinj_f' := (isLineParallelism_crookedParallelism hf').2
  constructor
  · rintro ⟨κ₀, hpar⟩
    let κ := κ₀.symm
    have hκ₀ : κ₀ = κ.symm := rfl
    rw [hκ₀, crookedParallelism_eq_range hf, crookedParallelism_eq_range hf'] at hpar
    have himg_inj : Function.Injective
        (Set.image κ.symm.mapSubspace :
          Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2)) →
            Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2))) := by
      intro S₁ S₂ hS
      ext L
      have hiff : κ.symm.mapSubspace L ∈ κ.symm.mapSubspace '' S₁ ↔
          κ.symm.mapSubspace L ∈ κ.symm.mapSubspace '' S₂ := by rw [hS]
      simp only [Set.mem_image] at hiff
      refine ⟨fun hL ↦ ?_, fun hL ↦ ?_⟩
      · obtain ⟨L', hL', heq⟩ := hiff.mp ⟨L, hL, rfl⟩
        have hLL' : L' = L := by simpa using congrArg κ.mapSubspace heq
        exact hLL' ▸ hL'
      · obtain ⟨L', hL', heq⟩ := hiff.mpr ⟨L, hL, rfl⟩
        have hLL' : L' = L := by simpa using congrArg κ.mapSubspace heq
        exact hLL' ▸ hL'
    have hfwd : ∀ c' : { c : F // c ≠ 0 },
        ∃ c : { c : F // c ≠ 0 },
          κ.symm.mapSubspace '' crookedColorClass hf c = crookedColorClass hf' c' := by
      intro c'
      have hmem : crookedColorClass hf' c' ∈ Set.range (crookedColorClass hf') := ⟨c', rfl⟩
      rw [← hpar] at hmem
      rcases hmem with ⟨_, ⟨c, rfl⟩, hcc⟩
      exact ⟨c, hcc⟩
    have hbwd : ∀ c : { c : F // c ≠ 0 },
        ∃ c' : { c : F // c ≠ 0 },
          κ.symm.mapSubspace '' crookedColorClass hf c = crookedColorClass hf' c' := by
      intro c
      have hmem : κ.symm.mapSubspace '' crookedColorClass hf c ∈
          (Set.image κ.symm.mapSubspace) '' Set.range (crookedColorClass hf) :=
        ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [hpar] at hmem
      rcases hmem with ⟨c', hc'⟩
      exact ⟨c', hc'.symm⟩
    let σ_nz : { c : F // c ≠ 0 } ≃ { c : F // c ≠ 0 } :=
      { toFun := fun c' ↦ (hfwd c').choose
        invFun := fun c ↦ (hbwd c).choose
        left_inv := fun c' ↦ hinj_f' ((hbwd (hfwd c').choose).choose_spec.symm.trans
          (hfwd c').choose_spec)
        right_inv := fun c ↦ hinj_f (himg_inj ((hfwd (hbwd c).choose).choose_spec.trans
          (hbwd c).choose_spec.symm)) }
    have hσ_nz_spec : ∀ c' : { c : F // c ≠ 0 },
        κ.symm.mapSubspace '' crookedColorClass hf (σ_nz c') = crookedColorClass hf' c' :=
      fun c' ↦ (hfwd c').choose_spec
    let σ : Equiv.Perm F :=
      { toFun := fun x ↦ if hx : x = 0 then 0 else (σ_nz ⟨x, hx⟩).1
        invFun := fun x ↦ if hx : x = 0 then 0 else (σ_nz.symm ⟨x, hx⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x = 0
          · simp [hx]
          · simp only [hx, ↓reduceDIte]
            have hnz : (σ_nz ⟨x, hx⟩).1 ≠ 0 := (σ_nz ⟨x, hx⟩).2
            simp only [hnz, ↓reduceDIte, Subtype.coe_eta, σ_nz.symm_apply_apply]
        right_inv := fun x ↦ by
          by_cases hx : x = 0
          · simp [hx]
          · simp only [hx, ↓reduceDIte]
            have hnz : (σ_nz.symm ⟨x, hx⟩).1 ≠ 0 := (σ_nz.symm ⟨x, hx⟩).2
            simp only [hnz, ↓reduceDIte, Subtype.coe_eta, σ_nz.apply_symm_apply] }
    have hσ0 : σ 0 = 0 := by simp [σ]
    refine ⟨σ, κ, hσ0, fun p q ↦ ?_⟩
    set M := Collineation.linearEquivZModTwo κ
    by_cases hp : p = 0
    · subst hp
      rw [(crookedColoring_eq_zero_iff hf' 0 q).mpr (Or.inl rfl), M.map_zero,
        (crookedColoring_eq_zero_iff hf 0 (M q)).mpr (Or.inl rfl), hσ0]
    · by_cases hq : q = 0
      · subst hq
        rw [(crookedColoring_eq_zero_iff hf' p 0).mpr (Or.inr (Or.inl rfl)), M.map_zero,
          (crookedColoring_eq_zero_iff hf (M p) 0).mpr (Or.inr (Or.inl rfl)), hσ0]
      · by_cases hpq : p = q
        · subst hpq
          rw [(crookedColoring_eq_zero_iff hf' p p).mpr (Or.inr (Or.inr rfl)),
            (crookedColoring_eq_zero_iff hf (M p) (M p)).mpr (Or.inr (Or.inr rfl)), hσ0]
        · have hmk : Projectivization.mk (ZMod 2) p hp ≠ Projectivization.mk (ZMod 2) q hq :=
            mt (zmodTwo_mk_eq_mk_iff p q hp hq).mp hpq
          let L := lineOfPoints hmk
          set c' := crookedLineColoring hf' L
          have hL_mem : L.1 ∈ crookedColorClass hf' c' := ⟨L.2, rfl⟩
          rw [← hσ_nz_spec c'] at hL_mem
          rcases hL_mem with ⟨L₀, ⟨hL₀, hc₀⟩, hmap⟩
          have hL₀_eq : ⟨L₀, hL₀⟩ = κ.mapLine L := by
            ext1
            simpa [Collineation.coe_mapLine] using congrArg κ.mapSubspace hmap
          have hcol_eq : crookedLineColoring hf (κ.mapLine L) = σ_nz c' := hL₀_eq ▸ hc₀
          have hval_f' : c'.1 = crookedColoring f' p q :=
            crookedLineColoring_coe_lineOfPoints hf' hmk
          have hval_f : (crookedLineColoring hf (κ.mapLine L)).1 =
              crookedColoring f (M p) (M q) :=
            crookedLineColoring_mapLine_eq hf κ (mem_lineOfPoints_left hmk)
              (mem_lineOfPoints_right hmk) hpq
          have hσ_c' : σ c'.1 = (σ_nz c').1 := by
            dsimp [σ]
            split_ifs with h0
            · exact absurd h0 c'.2
            · rfl
          rw [← hval_f', hσ_c', ← hcol_eq, hval_f]
  · rintro ⟨σ, κ, hσ0, hinter⟩
    refine ⟨κ.symm, ?_⟩
    rw [crookedParallelism_eq_range hf, crookedParallelism_eq_range hf']
    have hline_col : ∀ L : Projectivization.Line (ZMod 2) (F × ZMod 2),
        (crookedLineColoring hf (κ.mapLine L)).1 = σ (crookedLineColoring hf' L).1 := by
      intro L
      have hfin : Module.Finite (ZMod 2) L.1.submodule :=
        Module.finite_of_finrank_eq_succ L.isLine'
      let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
        Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
      let p : F × ZMod 2 := (b 0 : F × ZMod 2)
      let q : F × ZMod 2 := (b 1 : F × ZMod 2)
      have hp : p ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
      have hq : q ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
      have hpq : p ≠ q := Subtype.coe_injective.ne (b.injective.ne (by decide))
      have hpL : Projectivization.mk (ZMod 2) p hp ∈ L :=
        (Subspace.mem_submodule_iff L.1 hp).mp (b 0).2
      have hqL : Projectivization.mk (ZMod 2) q hq ∈ L :=
        (Subspace.mem_submodule_iff L.1 hq).mp (b 1).2
      rw [crookedLineColoring_mapLine_eq hf κ hpL hqL hpq,
        crookedLineColoring_coe_of_mem hf' hpL hqL hpq, hinter]
    have hclass : ∀ c' : { c : F // c ≠ 0 },
        κ.symm.mapSubspace '' crookedColorClass hf
          ⟨σ c'.1, fun h0 ↦ c'.2 (σ.injective (h0.trans hσ0.symm))⟩ =
          crookedColorClass hf' c' := by
      intro c'
      ext L'
      simp only [Set.mem_image, crookedColorClass, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨L, ⟨hL, hc⟩, rfl⟩
        have hL' : IsLine (κ.symm.mapSubspace L) := κ.symm.isLine_mapSubspace hL
        refine ⟨hL', Subtype.ext ?_⟩
        have hmap : κ.mapLine ⟨κ.symm.mapSubspace L, hL'⟩ = ⟨L, hL⟩ := by
          ext1; simp
        have h := hline_col ⟨κ.symm.mapSubspace L, hL'⟩
        rw [hmap, hc] at h
        exact σ.injective h.symm
      · rintro ⟨hL', hc'⟩
        refine ⟨κ.mapSubspace L', ⟨κ.isLine_mapSubspace hL', Subtype.ext ?_⟩,
          κ.mapSubspace_symm_mapSubspace L'⟩
        have h := hline_col ⟨L', hL'⟩
        rwa [hc'] at h
    ext S
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      have hnz : σ.symm c.1 ≠ 0 := fun h0 ↦ c.2 (by rw [← σ.apply_symm_apply c.1, h0, hσ0])
      refine ⟨⟨σ.symm c.1, hnz⟩, ?_⟩
      have hc_eq : (⟨σ (σ.symm c.1),
          fun h0 ↦ hnz (σ.injective (h0.trans hσ0.symm))⟩ : { x : F // x ≠ 0 }) = c :=
        Subtype.ext (σ.apply_symm_apply c.1)
      simpa [hc_eq] using (hclass ⟨σ.symm c.1, hnz⟩).symm
    · rintro ⟨c', rfl⟩
      exact ⟨_, ⟨⟨σ c'.1, fun h0 ↦ c'.2 (σ.injective (h0.trans hσ0.symm))⟩, rfl⟩, hclass c'⟩

/-- Linearly equivalent crooked functions $f, f' : F \to F$ induce equivalent parallelisms
$\Pi_f$ and $\Pi_{f'}$ of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$. -/
theorem areEquivalentParallelisms_of_areLinearlyEquivalent [Finite F] {f f' : F → F}
    (hf : FiniteField.IsCrooked f) (hf' : FiniteField.IsCrooked f')
    (hlin : FiniteField.AreLinearlyEquivalent f f') :
    AreEquivalentParallelisms (crookedParallelism hf) (crookedParallelism hf') := by
  obtain ⟨L₁, L₂, hff'⟩ := hlin
  rw [areEquivalentParallelisms_crookedParallelism_iff hf hf']
  let e : (F × ZMod 2) ≃ₗ[ZMod 2] (F × ZMod 2) :=
    LinearEquiv.prodCongr L₂ (LinearEquiv.refl (ZMod 2) (ZMod 2))
  refine ⟨L₁.symm.toEquiv, Collineation.linearEquivZModTwo.symm e, L₁.symm.map_zero, ?_⟩
  rintro ⟨x, x₁⟩ ⟨y, y₁⟩
  rw [Collineation.linearEquivZModTwo.apply_symm_apply]
  have he : ∀ (u : F) (u₁ : ZMod 2), e (u, u₁) = (L₂ u, u₁) := fun _ _ ↦ rfl
  rw [he, he]
  apply L₁.injective
  have hsymm : L₁ (L₁.symm.toEquiv (crookedColoring f' (x, x₁) (y, y₁))) =
      crookedColoring f' (x, x₁) (y, y₁) := L₁.apply_symm_apply _
  rw [hsymm, crookedColoring_apply, crookedColoring_apply, hff', hff', hff', hff',
    map_add L₂, map_add L₁, map_add L₁, map_add L₁]
  congr 1
  congr 1
  have hite : L₂ ((if x₁ = 0 then 0 else y) + (if y₁ = 0 then 0 else x)) =
      (if x₁ = 0 then 0 else L₂ y) + (if y₁ = 0 then 0 else L₂ x) := by
    rcases zmodTwo_eq_zero_or_one x₁ with rfl | rfl <;>
      rcases zmodTwo_eq_zero_or_one y₁ with rfl | rfl <;> simp [map_add]
  rw [hite]

end BlockAndIntertwining

section HyperplaneImagesAndCodimTwo

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] [Finite F]

/-- For a crooked function $f : F \to F$ and any nonzero $x \in F$, the set of colors
$\{c_f((x, 0), (y, 0)) \mid y \in F\}$ along $\mathcal{H}$ coincides with the complement
$\mathrm{Im}(D_x f)^c$, forms a unique $([F : \mathbb{F}_2] - 1)$-dimensional
$\mathbb{F}_2$-subspace of $F$, and uniquely determines $x$. -/
theorem crookedColoring_specialHyperplane_image {f : F → F} (hf : FiniteField.IsCrooked f)
    {x : F} (hx : x ≠ 0) :
    { z : F | ∃ y : F, crookedColoring f (x, 0) (y, 0) = z } =
        (FiniteField.diffImage f x)ᶜ ∧
      (∃! K : Submodule (ZMod 2) F,
        (K : Set F) = { z : F | ∃ y : F, crookedColoring f (x, 0) (y, 0) = z } ∧
          Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) F - 1) ∧
      ∀ ⦃x' : F⦄, x' ≠ 0 →
        { z : F | ∃ y : F, crookedColoring f (x, 0) (y, 0) = z } =
          { z : F | ∃ y : F, crookedColoring f (x', 0) (y, 0) = z } →
        x = x' := by
  have himg : ∀ {u : F}, u ≠ 0 →
      { z : F | ∃ y : F, crookedColoring f (u, 0) (y, 0) = z } =
        (FiniteField.diffImage f u)ᶜ := by
    intro u hu
    simp_rw [crookedColoring_zero_zero hf.map_zero]
    exact (hf.diffImage_compl_eq_crookedBilin hu).symm
  refine ⟨himg hx, ?_, ?_⟩
  · obtain ⟨K, hKset, hKdim⟩ := hf.diffImage_compl_eq_submodule hx
    refine ⟨K, ⟨hKset.trans (himg hx).symm, hKdim⟩, fun K' ⟨hK'set, _⟩ ↦ ?_⟩
    exact SetLike.coe_injective (hK'set.trans ((himg hx).trans hKset.symm))
  · intro x' hx' heq
    by_contra hne
    have hcompl : (FiniteField.diffImage f x)ᶜ = (FiniteField.diffImage f x')ᶜ :=
      (himg hx).symm.trans (heq.trans (himg hx'))
    exact ((FiniteField.isCrooked_iff_diffImage hf.map_zero).mp hf).1 x x' hx hx' hne
      (compl_inj_iff.mp hcompl)

omit [CharP F 2] [Finite F] in
private lemma lineOfPoints_le_of_mem {C : Projectivization.Subspace (ZMod 2) (F × ZMod 2)}
    {p q : ℙ (ZMod 2) (F × ZMod 2)} (hpq : p ≠ q) (hp : p ∈ C) (hq : q ∈ C) :
    (lineOfPoints hpq).1 ≤ C := by
  rw [← Subspace.submodule.le_iff_le, lineOfPoints_def, Subspace.submodule.apply_symm_apply,
    Submodule.span_le]
  rintro v (rfl | rfl)
  · exact (Subspace.mem_submodule_iff C p.rep_ne_zero).mpr (by rwa [mk_rep])
  · exact (Subspace.mem_submodule_iff C q.rep_ne_zero).mpr (by rwa [mk_rep])

private lemma sum_four_pow_mul_three (m : ℕ) :
    (∑ i ∈ Finset.range m, 2 ^ (2 * i)) * 3 = 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
    have hpow : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
      rw [mul_add, pow_add]; rfl
    omega

private lemma natCard_ne_zero_submodule (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] :
    Nat.card { v : V // v ≠ 0 } = 2 ^ Module.finrank (ZMod 2) V - 1 := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite { v : V // v ≠ 0 }
  let e : V ≃ Option { v : V // v ≠ 0 } :=
    { toFun := fun v ↦ if hv : v = 0 then none else some ⟨v, hv⟩
      invFun := fun o ↦ match o with | none => 0 | some v => v.1
      left_inv := fun v ↦ by by_cases hv : v = 0 <;> simp [hv]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some v => simp [v.2] }
  have hV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hopt : Nat.card (Option { v : V // v ≠ 0 }) = Nat.card { v : V // v ≠ 0 } + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e, hopt] at hV
  omega

/-- For a quadratic crooked function $f : F \to F$ with $[F : \mathbb{F}_2] > 3$ and any
codimension-two projective subspace $\mathcal{C} \le \mathcal{H}$ of
$\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$, there exists a line-spread $S \in \Pi_f$
containing at least one line in $\mathcal{C}$ such that not every line of $S$ in $\mathcal{H}$
is contained in $\mathcal{C}$. -/
theorem exists_spread_mem_codimTwo_not_subset {f : F → F}
    (hf : FiniteField.IsQuadraticCrooked f) (hn : 3 < Module.finrank (ZMod 2) F)
    {C : Projectivization.Subspace (ZMod 2) (F × ZMod 2)}
    (hC_codim : IsCodimTwo C) (hCH : C ≤ specialHyperplane F) :
    ∃ S ∈ crookedParallelism hf.1,
      (∃ L ∈ S, L ≤ C) ∧ ¬ ∀ L ∈ S, L ≤ specialHyperplane F → L ≤ C := by
  classical
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have : FiniteDimensional (ZMod 2) (F × ZMod 2) := Module.Finite.of_finite
  set n := Module.finrank (ZMod 2) F with hn_def
  obtain ⟨m, hm⟩ := hf.1.odd_finrank
  have hm_ge : 2 ≤ m := by omega
  have hn5 : 5 ≤ n := by omega
  have hdimV : Module.finrank (ZMod 2) (F × ZMod 2) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self (ZMod 2)]
  have hdimC : Module.finrank (ZMod 2) C.submodule = n - 1 := by
    have h := isCodimTwo_iff.mp hC_codim
    omega
  let inl : F →ₗ[ZMod 2] F × ZMod 2 := LinearMap.inl (ZMod 2) F (ZMod 2)
  let W : Submodule (ZMod 2) F := C.submodule.comap inl
  have hC_snd : ∀ p ∈ C.submodule, p.2 = 0 := by
    intro p hpC
    by_cases hp0 : p = 0
    · subst hp0; rfl
    · have hp_mem : Projectivization.mk (ZMod 2) p hp0 ∈ C :=
        (Subspace.mem_submodule_iff C hp0).mp hpC
      exact (mem_specialHyperplane_iff p hp0).mp (hCH hp_mem)
  have hW_map : W.map inl = C.submodule := by
    ext p
    simp only [W, Submodule.mem_map, Submodule.mem_comap]
    refine ⟨fun ⟨x, hxC, hxp⟩ ↦ hxp ▸ hxC, fun hpC ↦ ?_⟩
    have hp_eq : (p.1, (0 : ZMod 2)) = p := Prod.ext rfl (hC_snd p hpC).symm
    exact ⟨p.1, hp_eq.symm ▸ hpC, hp_eq⟩
  have hinl_inj : Function.Injective inl := LinearMap.inl_injective
  have hdimW : Module.finrank (ZMod 2) W = n - 1 := by
    rw [(W.equivMapOfInjective inl hinl_inj).finrank_eq, hW_map, hdimC]
  have hcardC : Nat.card C = 2 ^ (n - 1) - 1 := by
    let eCW : ↥C ≃ { w : W // w ≠ 0 } :=
      { toFun := fun q ↦
          ⟨⟨q.1.rep.1, by
            have hrepC : q.1.rep ∈ C.submodule :=
              (Subspace.mem_submodule_iff C q.1.rep_ne_zero).mpr (by rw [mk_rep]; exact q.2)
            have hpair : (q.1.rep.1, (0 : ZMod 2)) = q.1.rep :=
              Prod.ext rfl (hC_snd q.1.rep hrepC).symm
            change (q.1.rep.1, (0 : ZMod 2)) ∈ C.submodule
            rwa [hpair]⟩,
            fun h0 ↦ q.1.rep_ne_zero (Prod.ext (congrArg Subtype.val h0)
              (hC_snd q.1.rep ((Subspace.mem_submodule_iff C q.1.rep_ne_zero).mpr
                (by rw [mk_rep]; exact q.2))))⟩
        invFun := fun w ↦
          have hw0 : ((w.1.1, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 :=
            fun h ↦ w.2 (Subtype.ext (congrArg Prod.fst h))
          ⟨Projectivization.mk (ZMod 2) (w.1.1, 0) hw0,
            (Subspace.mem_submodule_iff C hw0).mp w.1.2⟩
        left_inv := fun q ↦ by
          ext1
          dsimp only
          have hrepC : q.1.rep ∈ C.submodule :=
            (Subspace.mem_submodule_iff C q.1.rep_ne_zero).mpr (by rw [mk_rep]; exact q.2)
          have hpair : ((q.1.rep.1, (0 : ZMod 2)) : F × ZMod 2) = q.1.rep :=
            Prod.ext rfl (hC_snd q.1.rep hrepC).symm
          exact (by simp_rw [hpair]; exact mk_rep q.1)
        right_inv := fun w ↦ by
          ext1; ext1
          dsimp only
          have hw0 : ((w.1.1, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 :=
            fun h ↦ w.2 (Subtype.ext (congrArg Prod.fst h))
          exact congrArg Prod.fst (zmodTwo_mk_rep (w.1.1, (0 : ZMod 2)) hw0) }
    rw [Nat.card_congr eCW, natCard_ne_zero_submodule W, hdimW]
  by_contra! hall
  have hfinProj : Finite (ℙ (ZMod 2) (F × ZMod 2)) :=
    Finite.of_surjective
      (fun v : { v : F × ZMod 2 // v ≠ 0 } ↦ Projectivization.mk (ZMod 2) v.1 v.2)
      (fun p ↦ ⟨⟨p.rep, p.rep_ne_zero⟩, mk_rep p⟩)
  have hfinSub : Finite (Projectivization.Subspace (ZMod 2) (F × ZMod 2)) :=
    Finite.of_injective Subspace.submodule Subspace.submodule.injective
  have hcover : ∀ {S : Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2))},
      S ∈ crookedParallelism hf.1 → (∃ L ∈ S, L ≤ C) → ∀ q ∈ C, ∃ L ∈ S, L ≤ C ∧ q ∈ L := by
    intro S hS_mem hex
    have hS : IsLineSpread S := (isLineParallelism_crookedParallelism hf.1).1.isLineSpread hS_mem
    have hallS := hall S hS_mem hex
    let SC := { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) // L ∈ S ∧ L ≤ C }
    let SH :=
      { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) // L ∈ S ∧ L ≤ specialHyperplane F }
    let eCH : SC ≃ SH :=
      Equiv.subtypeEquivRight fun L ↦
        ⟨fun ⟨hLS, hLC⟩ ↦ ⟨hLS, hLC.trans hCH⟩, fun ⟨hLS, hLH⟩ ↦ ⟨hLS, hallS L hLS hLH⟩⟩
    have hcard_SC : Nat.card SC * 3 = Nat.card C := by
      rw [Nat.card_congr eCH,
        hS.natCard_filter_le_hyperplane isHyperplane_specialHyperplane hdimV (by omega),
        Nat.card_zmod, (by omega : (n - 1) / 2 = m), sum_four_pow_mul_three,
        (by omega : 2 * m = n - 1), hcardC]
    have hfinSC : Finite SC := Subtype.finite
    have hfinC : Finite ↥C := Subtype.finite
    have hfinL : ∀ a : SC, Finite ↥a.1 := fun _ ↦ Subtype.finite
    have hfinSig : Finite (Σ L : SC, ↥L.1) := Finite.instSigma
    let _ := Fintype.ofFinite SC
    let _ := Fintype.ofFinite (Σ L : SC, ↥L.1)
    let _ := Fintype.ofFinite ↥C
    let φ : (Σ L : SC, ↥L.1) → ↥C := fun ⟨L, p⟩ ↦ ⟨p.1, L.2.2 p.2⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨L₁, hL₁S, hL₁C⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨L₂, hL₂S, hL₂C⟩, ⟨p₂, hp₂⟩⟩ hpeq
      have hp : p₁ = p₂ := congrArg Subtype.val hpeq
      subst hp
      have hL_eq : L₁ = L₂ :=
        (hS.existsUnique_mem p₁).unique ⟨hL₁S, hp₁⟩ ⟨hL₂S, hp₂⟩
      subst hL_eq
      rfl
    have hcard_dom : Nat.card (Σ L : SC, ↥L.1) = Nat.card SC * 3 := by
      rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
        ← Finset.sum_const]
      refine Finset.sum_congr rfl fun L _ ↦ zmodTwo_natCard_line (hS.isLine L.2.1)
    have hcard_eq : Fintype.card (Σ L : SC, ↥L.1) = Fintype.card ↥C := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_SC]
    have hφ_surj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩).surjective
    intro q hqC
    obtain ⟨⟨⟨L, hLS, hLC⟩, ⟨p₀, hpL⟩⟩, hp_eq⟩ := hφ_surj ⟨q, hqC⟩
    have hp₀ : p₀ = q := congrArg Subtype.val hp_eq
    exact ⟨L, hLS, hLC, hp₀ ▸ hpL⟩
  let B : F →ₗ[ZMod 2] F →ₗ[ZMod 2] F := FiniteField.crookedBilinLinearMap f hf.2
  have hmap_le : ∀ {x x' : F}, x ∈ W → x ≠ 0 → x' ∈ W → x' ≠ 0 → W.map (B x) ≤ W.map (B x') := by
    intro x x' hxW hx0 hx'W hx'0 c hcW
    by_cases hc0 : c = 0
    · subst hc0; exact Submodule.zero_mem _
    · rcases hcW with ⟨y, hyW, hxy⟩
      change FiniteField.crookedBilin f x y = c at hxy
      have hcol_xy : crookedColoring f (x, 0) (y, 0) = c :=
        (crookedColoring_zero_zero hf.1.map_zero x y).trans hxy
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact hc0 (hcol_xy.symm.trans
          ((crookedColoring_eq_zero_iff hf.1 _ _).mpr (Or.inr (Or.inl rfl))))
      have hxy_ne : x ≠ y := by
        rintro rfl
        exact hc0 (hcol_xy.symm.trans
          ((crookedColoring_eq_zero_iff hf.1 _ _).mpr (Or.inr (Or.inr rfl))))
      have hpx0 : ((x, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hx0 (congrArg Prod.fst h)
      have hpy0 : ((y, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hy0 (congrArg Prod.fst h)
      have hpx'0 : ((x', (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hx'0 (congrArg Prod.fst h)
      have hmk_xy : Projectivization.mk (ZMod 2) (x, 0) hpx0 ≠
          Projectivization.mk (ZMod 2) (y, 0) hpy0 :=
        mt (zmodTwo_mk_eq_mk_iff _ _ hpx0 hpy0).mp (fun h ↦ hxy_ne (congrArg Prod.fst h))
      have hpxC : Projectivization.mk (ZMod 2) (x, 0) hpx0 ∈ C :=
        (Subspace.mem_submodule_iff C hpx0).mp hxW
      have hpyC : Projectivization.mk (ZMod 2) (y, 0) hpy0 ∈ C :=
        (Subspace.mem_submodule_iff C hpy0).mp hyW
      have hpx'C : Projectivization.mk (ZMod 2) (x', 0) hpx'0 ∈ C :=
        (Subspace.mem_submodule_iff C hpx'0).mp hx'W
      let L₀ := lineOfPoints hmk_xy
      let Sc := crookedColorClass hf.1 ⟨c, hc0⟩
      have hSc_mem : Sc ∈ crookedParallelism hf.1 := by
        rw [crookedParallelism_eq_range]; exact ⟨⟨c, hc0⟩, rfl⟩
      have hL₀_Sc : L₀.1 ∈ Sc :=
        ⟨L₀.2, Subtype.ext ((crookedLineColoring_coe_lineOfPoints hf.1 hmk_xy).trans hcol_xy)⟩
      obtain ⟨L', hL'Sc, hL'C, hpx'L'⟩ :=
        hcover hSc_mem ⟨L₀.1, hL₀_Sc, lineOfPoints_le_of_mem hmk_xy hpxC hpyC⟩ _ hpx'C
      obtain ⟨hL'_line, hL'_col⟩ := hL'Sc
      have hfinL' : Module.Finite (ZMod 2) L'.submodule :=
        Module.finite_of_finrank_eq_succ hL'_line
      let b : Module.Basis (Fin 2) (ZMod 2) L'.submodule :=
        Module.finBasisOfFinrankEq (ZMod 2) L'.submodule hL'_line
      have hq'_ex : ∃ q : F × ZMod 2, ∃ hq : q ≠ 0,
          Projectivization.mk (ZMod 2) q hq ∈ (⟨L', hL'_line⟩ : Line (ZMod 2) (F × ZMod 2)) ∧
            (x', (0 : ZMod 2)) ≠ q := by
        let u : F × ZMod 2 := (b 0 : F × ZMod 2)
        let v : F × ZMod 2 := (b 1 : F × ZMod 2)
        have hu : u ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
        have hv : v ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
        have huv : u ≠ v := Subtype.coe_injective.ne (b.injective.ne (by decide))
        by_cases hxu : (x', (0 : ZMod 2)) = u
        · exact ⟨v, hv, (Subspace.mem_submodule_iff L' hv).mp (b 1).2, hxu.symm ▸ huv⟩
        · exact ⟨u, hu, (Subspace.mem_submodule_iff L' hu).mp (b 0).2, hxu⟩
      obtain ⟨⟨y', y'₁⟩, hq'0, hq'L', hne'⟩ := hq'_ex
      have hq'C : Projectivization.mk (ZMod 2) (y', y'₁) hq'0 ∈ C := hL'C hq'L'
      have hq'_sub : (y', y'₁) ∈ C.submodule := (Subspace.mem_submodule_iff C hq'0).mpr hq'C
      have hy'₁ : y'₁ = 0 := hC_snd (y', y'₁) hq'_sub
      subst hy'₁
      have hy'W : y' ∈ W := hq'_sub
      have hce : c = crookedColoring f (x', 0) (y', 0) := by
        have h1 := crookedLineColoring_coe_of_mem hf.1
          (L := ⟨L', hL'_line⟩) hpx'L' hq'L' hne'
        rw [hL'_col] at h1
        exact h1
      rw [crookedColoring_zero_zero hf.1.map_zero] at hce
      exact ⟨y', hy'W, hce.symm⟩
  have hW_pos : 0 < Module.finrank (ZMod 2) W := by omega
  have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos hW_pos
  obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : W)
  have hx₀W : w₀.1 ∈ W := w₀.2
  have hx₀0 : w₀.1 ≠ 0 := Subtype.coe_injective.ne hw₀_ne
  let X : Submodule (ZMod 2) F := W.map (B w₀.1)
  have hX_eq : ∀ {x : F}, x ∈ W → x ≠ 0 → W.map (B x) = X := fun hxW hx0 ↦
    le_antisymm (hmap_le hxW hx0 hx₀W hx₀0) (hmap_le hx₀W hx₀0 hxW hx0)
  have hdimX : Module.finrank (ZMod 2) X = n - 2 := by
    let f₀ : W →ₗ[ZMod 2] F := (B w₀.1).comp W.subtype
    have hrange : LinearMap.range f₀ = X := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker : LinearMap.ker f₀ = (ZMod 2) ∙ w₀ := by
      ext u
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      change FiniteField.crookedBilin f w₀.1 u.1 = 0 ↔ ∃ a : ZMod 2, a • w₀ = u
      rw [← crookedColoring_zero_zero hf.1.map_zero, crookedColoring_eq_zero_iff hf.1]
      constructor
      · rintro (h0 | h0 | heq)
        · exact absurd (congrArg Prod.fst h0) hx₀0
        · refine ⟨0, ?_⟩
          rw [zero_smul]
          exact Subtype.ext (congrArg Prod.fst h0).symm
        · refine ⟨1, ?_⟩
          rw [one_smul]
          exact Subtype.ext (congrArg Prod.fst heq)
      · rintro ⟨a, rfl⟩
        rcases zmodTwo_eq_zero_or_one a with rfl | rfl
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr (by simp))
    have hrk := LinearMap.finrank_range_add_finrank_ker f₀
    rw [hrange, hker, finrank_span_singleton hw₀_ne, hdimW] at hrk
    omega
  let Hx : { w : W // w ≠ 0 } →
      { K : Submodule (ZMod 2) F //
        X ≤ K ∧ K ≤ ⊤ ∧ Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) X + 1 } :=
    fun w ↦ by
      have hw0 : w.1.1 ≠ 0 := Subtype.coe_injective.ne w.2
      have hset : (LinearMap.range (B w.1.1) : Set F) =
          { z : F | ∃ y : F, crookedColoring f (w.1.1, 0) (y, 0) = z } := by
        ext z
        simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq,
          crookedColoring_zero_zero hf.1.map_zero]
        rfl
      have himg := crookedColoring_specialHyperplane_image hf.1 hw0
      have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range (B w.1.1)) = n - 1 := by
        obtain ⟨K₁, hK₁_set, hK₁_dim⟩ := hf.1.diffImage_compl_eq_submodule hw0
        have heqK : LinearMap.range (B w.1.1) = K₁ :=
          SetLike.coe_injective (hset.trans (himg.1.trans hK₁_set.symm))
        rw [heqK, hK₁_dim]
      refine ⟨LinearMap.range (B w.1.1), ?_, le_top, by omega⟩
      rw [← hX_eq w.1.2 hw0]
      rintro _ ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
  have hHx_inj : Function.Injective Hx := by
    intro w₁ w₂ heq
    have hw₁0 : w₁.1.1 ≠ 0 := Subtype.coe_injective.ne w₁.2
    have hw₂0 : w₂.1.1 ≠ 0 := Subtype.coe_injective.ne w₂.2
    have hset_eq : (LinearMap.range (B w₁.1.1) : Set F) = (LinearMap.range (B w₂.1.1) : Set F) :=
      congrArg (fun p ↦ (p.1 : Set F)) heq
    have hcol_eq : { z : F | ∃ y : F, crookedColoring f (w₁.1.1, 0) (y, 0) = z } =
        { z : F | ∃ y : F, crookedColoring f (w₂.1.1, 0) (y, 0) = z } := by
      ext z
      have hz := Set.ext_iff.mp hset_eq z
      simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq,
        crookedColoring_zero_zero hf.1.map_zero] at hz ⊢
      exact hz
    have hx_eq := (crookedColoring_specialHyperplane_image hf.1 hw₁0).2.2 hw₂0 hcol_eq
    exact Subtype.ext (Subtype.ext hx_eq)
  have hcard_dom : Nat.card { w : W // w ≠ 0 } = 2 ^ (n - 1) - 1 := by
    rw [natCard_ne_zero_submodule W, hdimW]
  have hcard_cod : Nat.card { K : Submodule (ZMod 2) F //
      X ≤ K ∧ K ≤ ⊤ ∧ Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) X + 1 } = 3 := by
    rw [Submodule.natCard_le_and_le_and_finrank_eq (F := ZMod 2) (V := F)
      (le_top : X ≤ ⊤) 1, Nat.card_zmod, finrank_top, ← hn_def, hdimX,
      (by omega : n - (n - 2) = 2)]
    decide
  let _ := Fintype.ofFinite { w : W // w ≠ 0 }
  let _ := Fintype.ofFinite { K : Submodule (ZMod 2) F //
    X ≤ K ∧ K ≤ ⊤ ∧ Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) X + 1 }
  have hle : Nat.card { w : W // w ≠ 0 } ≤ Nat.card { K : Submodule (ZMod 2) F //
      X ≤ K ∧ K ≤ ⊤ ∧ Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) X + 1 } := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Hx hHx_inj
  rw [hcard_dom, hcard_cod] at hle
  have h16 : 2 ^ 4 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end HyperplaneImagesAndCodimTwo

section HyperplaneInvarianceAndLinearity

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] [Finite F]

/-- For quadratic crooked functions $f, f' : F \to F$ with $[F : \mathbb{F}_2] > 3$, any
collineation $\kappa$ of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ intertwining $c_f$ and
$c_{f'}$ via a permutation $\sigma$ of $F$ stabilizes the special hyperplane $\mathcal{H}$. -/
theorem collineation_mapSubspace_specialHyperplane_eq {f f' : F → F}
    (hf : FiniteField.IsQuadraticCrooked f) (hf' : FiniteField.IsQuadraticCrooked f')
    (hn : 3 < Module.finrank (ZMod 2) F)
    {σ : Equiv.Perm F} {κ : Collineation (ZMod 2) (F × ZMod 2)}
    (hinter : ∀ p q : F × ZMod 2,
      σ (crookedColoring f p q) =
        crookedColoring f' (Collineation.linearEquivZModTwo κ p)
          (Collineation.linearEquivZModTwo κ q)) :
    κ.mapSubspace (specialHyperplane F) = specialHyperplane F := by
  classical
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have : FiniteDimensional (ZMod 2) (F × ZMod 2) := Module.Finite.of_finite
  set n := Module.finrank (ZMod 2) F
  have hn1 : 1 ≤ n := by omega
  have hdimV : Module.finrank (ZMod 2) (F × ZMod 2) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self (ZMod 2)]
  let H := specialHyperplane F
  set H' := κ.symm.mapSubspace H
  set M := Collineation.linearEquivZModTwo κ
  by_contra hne_map
  have hH'ne : H' ≠ H := fun heq ↦ hne_map <| by
    have h := congrArg κ.mapSubspace heq
    dsimp only [H'] at h
    exact h.symm.trans (κ.mapSubspace_mapSubspace_symm H)
  have hsymm2 : κ.symm.symm = κ := by ext p; rfl
  have hmem_H' : ∀ v : F × ZMod 2, v ∈ H'.submodule ↔ (M v).2 = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · rw [Subspace.mem_submodule_iff H' hv, Collineation.mem_mapSubspace_iff, hsymm2,
        collineation_mk_eq_mk_linearEquivZModTwo κ hv, mem_specialHyperplane_iff]
  have hH'_sub_eq : H'.submodule = H.submodule.comap M.toLinearMap := by
    ext v
    rw [hmem_H', Submodule.mem_comap]
    by_cases hv : M v = 0
    · simp [hv]
    · change (M v).2 = 0 ↔ M v ∈ H.submodule
      rw [Subspace.mem_submodule_iff H hv, mem_specialHyperplane_iff]
  have hdimH : Module.finrank (ZMod 2) H.submodule = n := by
    have h := isHyperplane_iff.mp (isHyperplane_specialHyperplane (F := F))
    change Module.finrank (ZMod 2) H.submodule + 1 = _ at h
    omega
  have hdimH' : Module.finrank (ZMod 2) H'.submodule = n := by
    have heq_map : H'.submodule.map M.toLinearMap = H.submodule := by
      rw [hH'_sub_eq, Submodule.map_comap_eq_of_surjective M.surjective]
    rw [(H'.submodule.equivMapOfInjective M.toLinearMap M.injective).finrank_eq, heq_map, hdimH]
  have hH'_hyp : IsHyperplane H' := by
    rw [isHyperplane_iff, hdimH', hdimV]
  have hadd_H' : ∀ {u v w : F × ZMod 2},
      u ∈ H'.submodule → v ∈ H'.submodule → w ∈ H'.submodule →
        σ (crookedColoring f u (v + w)) =
          σ (crookedColoring f u v) + σ (crookedColoring f u w) := by
    intro u v w hu hv hw
    have hu2 : (M u).2 = 0 := (hmem_H' u).mp hu
    have hv2 : (M v).2 = 0 := (hmem_H' v).mp hv
    have hw2 : (M w).2 = 0 := (hmem_H' w).mp hw
    have hMu : M u = ((M u).1, 0) := Prod.ext rfl hu2
    have hMv : M v = ((M v).1, 0) := Prod.ext rfl hv2
    have hMw : M w = ((M w).1, 0) := Prod.ext rfl hw2
    have hMvw : M (v + w) = ((M v).1 + (M w).1, 0) := by
      rw [map_add, hMv, hMw]; simp
    rw [hinter, hinter, hinter, hMu, hMvw, hMv, hMw,
      crookedColoring_zero_zero hf'.1.map_zero, crookedColoring_zero_zero hf'.1.map_zero,
      crookedColoring_zero_zero hf'.1.map_zero]
    exact hf'.2.add_right (M u).1 (M v).1 (M w).1
  let C := (H.submodule ⊓ H'.submodule).projectivization
  have hnot_le : ¬ H.submodule ≤ H'.submodule := fun hle ↦
    hH'ne (Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq hle
      (hdimH.trans hdimH'.symm)).symm)
  have hsup_dim : Module.finrank (ZMod 2) ↥(H.submodule ⊔ H'.submodule) = n + 1 := by
    have hlt : Module.finrank (ZMod 2) H'.submodule <
        Module.finrank (ZMod 2) ↥(H.submodule ⊔ H'.submodule) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right fun heq ↦
        hnot_le (heq ▸ le_sup_left))
    have hle : Module.finrank (ZMod 2) ↥(H.submodule ⊔ H'.submodule) ≤ n + 1 :=
      hdimV ▸ Submodule.finrank_le _
    omega
  have hC_codim : IsCodimTwo C := by
    rw [isCodimTwo_iff, Subspace.submodule.apply_symm_apply]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H.submodule H'.submodule
    omega
  have hCH : C ≤ H := by
    rw [← Subspace.submodule.le_iff_le, Subspace.submodule.apply_symm_apply]
    exact inf_le_left
  have hCH' : C ≤ H' := by
    rw [← Subspace.submodule.le_iff_le, Subspace.submodule.apply_symm_apply]
    exact inf_le_right
  have hle_C_iff : ∀ L : Projectivization.Subspace (ZMod 2) (F × ZMod 2),
      L ≤ C ↔ L ≤ H ∧ L ≤ H' := fun L ↦ by
    simp only [← Subspace.submodule.le_iff_le, C, Subspace.submodule.apply_symm_apply, le_inf_iff]
  obtain ⟨S, hS_mem, ⟨L₁, hL₁S, hL₁C⟩, hnot_all⟩ :=
    exists_spread_mem_codimTwo_not_subset hf hn hC_codim hCH
  push Not at hnot_all
  obtain ⟨L_H, hL_HS, hL_HH, hL_HnotC⟩ := hnot_all
  have hS : IsLineSpread S := (isLineParallelism_crookedParallelism hf.1).1.isLineSpread hS_mem
  have hfinSub : Finite (Projectivization.Subspace (ZMod 2) (F × ZMod 2)) :=
    Finite.of_injective Subspace.submodule Subspace.submodule.injective
  have hex_L₂ : ∃ L₂ ∈ S, L₂ ≤ H' ∧ ¬ L₂ ≤ C := by
    by_contra! hall'
    let SH := { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) // L ∈ S ∧ L ≤ H }
    let SH' := { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) // L ∈ S ∧ L ≤ H' }
    have hcard_eq : Nat.card SH = Nat.card SH' := by
      rw [hS.natCard_filter_le_hyperplane isHyperplane_specialHyperplane hdimV hn1,
        hS.natCard_filter_le_hyperplane hH'_hyp hdimV hn1]
    let _ := Fintype.ofFinite SH
    let _ := Fintype.ofFinite SH'
    let ι : SH' → SH := fun ⟨L, hLS, hLH'⟩ ↦ ⟨L, hLS, ((hle_C_iff L).mp (hall' L hLS hLH')).1⟩
    have hι_inj : Function.Injective ι := fun x₁ x₂ h ↦
      Subtype.ext (congrArg (fun p : SH ↦ p.1) h)
    have hbij : Function.Bijective ι := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
      exact (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hι_inj, hcard_eq.symm⟩
    obtain ⟨⟨L', hL'S, hL'H'⟩, heq⟩ := hbij.surjective ⟨L_H, hL_HS, hL_HH⟩
    have hLL' : L' = L_H := congrArg Subtype.val heq
    subst hLL'
    exact hL_HnotC ((hle_C_iff L').mpr ⟨hL_HH, hL'H'⟩)
  obtain ⟨L₂, hL₂S, hL₂H', hL₂notC⟩ := hex_L₂
  have hL₂notH : ¬ L₂ ≤ H := fun hL₂H ↦ hL₂notC ((hle_C_iff L₂).mpr ⟨hL₂H, hL₂H'⟩)
  have hL₁_line : IsLine L₁ := hS.isLine hL₁S
  have hL₂_line : IsLine L₂ := hS.isLine hL₂S
  have hfinL₁ : Module.Finite (ZMod 2) L₁.submodule := Module.finite_of_finrank_eq_succ hL₁_line
  let b₁ : Module.Basis (Fin 2) (ZMod 2) L₁.submodule :=
    Module.finBasisOfFinrankEq (ZMod 2) L₁.submodule hL₁_line
  let p₁ : F × ZMod 2 := (b₁ 0 : F × ZMod 2)
  let q₁ : F × ZMod 2 := (b₁ 1 : F × ZMod 2)
  have hp₁0 : p₁ ≠ 0 := Subtype.coe_injective.ne (b₁.ne_zero 0)
  have hq₁0 : q₁ ≠ 0 := Subtype.coe_injective.ne (b₁.ne_zero 1)
  have hpq₁ : p₁ ≠ q₁ := Subtype.coe_injective.ne (b₁.injective.ne (by decide))
  have hp₁L₁ : Projectivization.mk (ZMod 2) p₁ hp₁0 ∈ L₁ :=
    (Subspace.mem_submodule_iff L₁ hp₁0).mp (b₁ 0).2
  have hq₁L₁ : Projectivization.mk (ZMod 2) q₁ hq₁0 ∈ L₁ :=
    (Subspace.mem_submodule_iff L₁ hq₁0).mp (b₁ 1).2
  have hp₁2 : p₁.2 = 0 := (mem_specialHyperplane_iff p₁ hp₁0).mp (hCH (hL₁C hp₁L₁))
  have hq₁2 : q₁.2 = 0 := (mem_specialHyperplane_iff q₁ hq₁0).mp (hCH (hL₁C hq₁L₁))
  set x := p₁.1
  set y := q₁.1
  have hp₁_eq : p₁ = (x, 0) := Prod.ext rfl hp₁2
  have hq₁_eq : q₁ = (y, 0) := Prod.ext rfl hq₁2
  have hx0 : x ≠ 0 := fun h ↦ hp₁0 (hp₁_eq.trans (Prod.ext h rfl))
  have hxH' : ((x, (0 : ZMod 2)) : F × ZMod 2) ∈ H'.submodule :=
    hp₁_eq ▸ (Subspace.mem_submodule_iff H' hp₁0).mpr (hCH' (hL₁C hp₁L₁))
  have hyH' : ((y, (0 : ZMod 2)) : F × ZMod 2) ∈ H'.submodule :=
    hq₁_eq ▸ (Subspace.mem_submodule_iff H' hq₁0).mpr (hCH' (hL₁C hq₁L₁))
  obtain ⟨pz, ⟨hpzL₂, hpzH⟩, _⟩ :=
    (hL₂_line.le_or_existsUnique_mem_inf_of_isHyperplane
      isHyperplane_specialHyperplane).resolve_left hL₂notH
  have hnot_sub : ¬ L₂.submodule ≤ H.submodule :=
    fun h ↦ hL₂notH (Subspace.submodule.le_iff_le.mp h)
  obtain ⟨pw_vec, hpw_sub, hpw_notH⟩ := Set.not_subset.mp hnot_sub
  have hpw0 : pw_vec ≠ 0 := fun h ↦ hpw_notH (h ▸ H.submodule.zero_mem)
  have hpwL₂ : Projectivization.mk (ZMod 2) pw_vec hpw0 ∈ L₂ :=
    (Subspace.mem_submodule_iff L₂ hpw0).mp hpw_sub
  have hpw2 : pw_vec.2 = 1 := by
    rcases zmodTwo_eq_zero_or_one pw_vec.2 with h0 | h1
    · exfalso
      apply hpw_notH
      exact (Subspace.mem_submodule_iff H hpw0).mpr
        ((mem_specialHyperplane_iff pw_vec hpw0).mpr h0)
    · exact h1
  have hpz2 : pz.rep.2 = 0 :=
    (mem_specialHyperplane_iff pz.rep pz.rep_ne_zero).mp (by rwa [mk_rep])
  set z := pz.rep.1
  set w := pw_vec.1
  have hpz_eq : pz.rep = (z, 0) := Prod.ext rfl hpz2
  have hpw_eq : pw_vec = (w, 1) := Prod.ext rfl hpw2
  have hz0 : z ≠ 0 := fun h ↦ pz.rep_ne_zero (hpz_eq.trans (Prod.ext h rfl))
  have hzH' : ((z, (0 : ZMod 2)) : F × ZMod 2) ∈ H'.submodule :=
    hpz_eq ▸ (Subspace.mem_submodule_iff H' pz.rep_ne_zero).mpr
      (by rw [mk_rep]; exact hL₂H' hpzL₂)
  have hwH' : ((w, (1 : ZMod 2)) : F × ZMod 2) ∈ H'.submodule :=
    hpw_eq ▸ (Subspace.mem_submodule_iff H' hpw0).mpr (hL₂H' hpwL₂)
  have hL₁_ne_L₂ : L₁ ≠ L₂ := fun h ↦ hL₂notC (h ▸ hL₁C)
  have hxz : x ≠ z := by
    intro hxz_eq
    have hpz_p₁ : pz = Projectivization.mk (ZMod 2) p₁ hp₁0 := by
      rw [← mk_rep pz, zmodTwo_mk_eq_mk_iff]
      exact hpz_eq.trans (hxz_eq ▸ hp₁_eq.symm)
    exact hL₁_ne_L₂ ((hS.existsUnique_mem pz).unique ⟨hL₁S, hpz_p₁ ▸ hp₁L₁⟩ ⟨hL₂S, hpzL₂⟩)
  rw [crookedParallelism_eq_range] at hS_mem
  obtain ⟨cS, rfl⟩ := hS_mem
  obtain ⟨_, hcL₁⟩ := hL₁S
  obtain ⟨_, hcL₂⟩ := hL₂S
  have hc1 : cS.1 = crookedColoring f (x, 0) (y, 0) := by
    have h := crookedLineColoring_coe_of_mem hf.1 (L := ⟨L₁, hL₁_line⟩) hp₁L₁ hq₁L₁ hpq₁
    rw [hcL₁, hp₁_eq, hq₁_eq] at h
    exact h
  have hpz_ne_pw : pz.rep ≠ pw_vec := by
    rw [hpz_eq, hpw_eq]
    intro h
    exact zero_ne_one (congrArg Prod.snd h)
  have hpzL₂' : Projectivization.mk (ZMod 2) pz.rep pz.rep_ne_zero ∈ L₂ := by rwa [mk_rep]
  have hc2 : cS.1 = crookedColoring f (z, 0) (w, 1) := by
    have h := crookedLineColoring_coe_of_mem hf.1 (L := ⟨L₂, hL₂_line⟩) hpzL₂' hpwL₂ hpz_ne_pw
    rw [hcL₂, hpz_eq, hpw_eq] at h
    exact h
  have hcol12 : crookedColoring f (x, 0) (y, 0) = crookedColoring f (z, 0) (w, 1) :=
    hc1.symm.trans hc2
  have hσ_m1 : σ (crookedColoring f (x, 0) (w + y, 1)) =
      σ (crookedColoring f (x, 0) (w, 1)) + σ (crookedColoring f (x, 0) (y, 0)) := by
    have hsum : ((w + y, (1 : ZMod 2)) : F × ZMod 2) = (w, 1) + (y, 0) := by ext <;> simp
    rw [hsum]
    exact hadd_H' hxH' hwH' hyH'
  have hσ_m2 : σ (crookedColoring f (w, 1) (z + x, 0)) =
      σ (crookedColoring f (w, 1) (z, 0)) + σ (crookedColoring f (w, 1) (x, 0)) := by
    have hsum : ((z + x, (0 : ZMod 2)) : F × ZMod 2) = (z, 0) + (x, 0) := by ext <;> simp
    rw [hsum]
    exact hadd_H' hwH' hzH' hxH'
  have hm12 : crookedColoring f (x, 0) (w + y, 1) = crookedColoring f (w, 1) (z + x, 0) := by
    apply σ.injective
    rw [hσ_m1, hσ_m2, crookedColoring_symm f (w, 1) (z, 0), ← hcol12,
      crookedColoring_symm f (w, 1) (x, 0), add_comm]
  rw [crookedColoring_zero_one, crookedColoring_one_zero] at hm12
  rw [crookedColoring_zero_zero hf.1.map_zero, crookedColoring_zero_one,
    FiniteField.crookedBilin_apply] at hcol12
  have hb1 := hf.2.add_right x w y
  have hb2 := hf.2 z x w
  simp only [FiniteField.crookedBilin_apply] at hb1 hb2
  have harg1 : f (w + (z + x)) = f (z + x + w) := congrArg f (by ring)
  rw [harg1] at hm12
  have hfxz : f z + f x + f (z + x) = 0 := by
    linear_combination hm12 - hb1 + hb2 - hcol12 + (f z + f x) * two_eq_zero_F (F := F)
  have hcol_zx : crookedColoring f (z, 0) (x, 0) = 0 := by
    rw [crookedColoring_zero_zero hf.1.map_zero, FiniteField.crookedBilin_apply]
    exact hfxz
  rcases (crookedColoring_eq_zero_iff hf.1 (z, 0) (x, 0)).mp hcol_zx with h0 | h0 | heq
  · exact hz0 (congrArg Prod.fst h0)
  · exact hx0 (congrArg Prod.fst h0)
  · exact hxz (congrArg Prod.fst heq).symm

/-- At degree $n = 1$ ($F = \mathbb{F}_2$), $\mathrm{id} : \mathbb{F}_2 \to \mathbb{F}_2$ is
quadratic crooked, yet the special hyperplane $\mathcal{H} \subset \mathbb{P}(\mathbb{F}_2,
\mathbb{F}_2 \times \mathbb{F}_2)$ is a single point and contains no projective lines. -/
theorem not_exists_line_le_specialHyperplane_zmodTwo :
    FiniteField.IsQuadraticCrooked (id : ZMod 2 → ZMod 2) ∧
      ¬ ∃ L : Projectivization.Subspace (ZMod 2) (ZMod 2 × ZMod 2),
        IsLine L ∧ L ≤ specialHyperplane (ZMod 2) := by
  refine ⟨⟨FiniteField.isCrooked_id_zmod_two, fun x y z ↦ ?_⟩, ?_⟩
  · revert x y z; decide
  · rintro ⟨L, hL, hLH⟩
    have hle := Submodule.finrank_mono (Subspace.submodule.le_iff_le.mpr hLH)
    have hH := isHyperplane_iff.mp (isHyperplane_specialHyperplane (F := ZMod 2))
    rw [Module.finrank_prod, Module.finrank_self (ZMod 2)] at hH
    rw [isLine_iff.mp hL] at hle
    omega

/-- Specialization of `not_exists_line_le_specialHyperplane_zmodTwo` to the unique spread of
$\Pi_{\mathrm{id}}$ over $\mathbb{F}_2$, showing that $[F : \mathbb{F}_2] > 1$ is indispensable
for the existence of lines of spreads inside $\mathcal{H}$. -/
theorem not_exists_intersecting_lines_le_specialHyperplane_zmodTwo :
    ∃ S ∈ crookedParallelism FiniteField.isCrooked_id_zmod_two,
      ¬ ∃ L₁ ∈ S, ∃ L₂ ∈ S,
        L₁ ≤ specialHyperplane (ZMod 2) ∧ L₂ ≤ specialHyperplane (ZMod 2) ∧
          ∃ p : ℙ (ZMod 2) (ZMod 2 × ZMod 2), p ∈ L₁ ∧ p ∈ L₂ := by
  refine ⟨crookedColorClass FiniteField.isCrooked_id_zmod_two ⟨1, one_ne_zero⟩, ?_, ?_⟩
  · rw [crookedParallelism_eq_range]
    exact ⟨⟨1, one_ne_zero⟩, rfl⟩
  · rintro ⟨L₁, hL₁S, _, _, hL₁H, _, _⟩
    have hS : IsLineSpread
        (crookedColorClass FiniteField.isCrooked_id_zmod_two ⟨1, one_ne_zero⟩) :=
      (isLineParallelism_crookedParallelism FiniteField.isCrooked_id_zmod_two).1.isLineSpread
        (by rw [crookedParallelism_eq_range]; exact ⟨⟨1, one_ne_zero⟩, rfl⟩)
    exact not_exists_line_le_specialHyperplane_zmodTwo.2 ⟨L₁, hS.isLine hL₁S, hL₁H⟩

private lemma exists_common_specialHyperplane_preimage {f : F → F}
    (hf : FiniteField.IsCrooked f) (hn : 1 < Module.finrank (ZMod 2) F) (c₁ c₂ : F) :
    ∃ x : F, x ≠ 0 ∧ ∃ y₁ y₂ : F,
      crookedColoring f (x, 0) (y₁, 0) = c₁ ∧ crookedColoring f (x, 0) (y₂, 0) = c₂ := by
  classical
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  set n := Module.finrank (ZMod 2) F with hn_def
  obtain ⟨m, hm⟩ := hf.odd_finrank
  have hn3 : 3 ≤ n := by omega
  let U : Submodule (ZMod 2) F := Submodule.span (ZMod 2) {c₁, c₂}
  have hspan_le : ∀ u : F, Module.finrank (ZMod 2) ((ZMod 2) ∙ u) ≤ 1 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu
      rw [Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hu]
  have hU_dim : Module.finrank (ZMod 2) U ≤ 2 := by
    have hU_sup : U = ((ZMod 2) ∙ c₁) ⊔ ((ZMod 2) ∙ c₂) := Submodule.span_insert c₁ {c₂}
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq ((ZMod 2) ∙ c₁) ((ZMod 2) ∙ c₂)
    have h1 := hspan_le c₁
    have h2 := hspan_le c₂
    rw [hU_sup]
    omega
  have hcard_T_pos : 0 < Nat.card { T : Submodule (ZMod 2) F //
      U ≤ T ∧ T ≤ ⊤ ∧
        Module.finrank (ZMod 2) T =
          Module.finrank (ZMod 2) U + (n - 1 - Module.finrank (ZMod 2) U) } := by
    rw [Submodule.natCard_le_and_le_and_finrank_eq (F := ZMod 2) (V := F) (le_top : U ≤ ⊤),
      Nat.card_zmod, finrank_top, ← hn_def]
    exact Nat.qBinom_pos 2 (by omega)
  obtain ⟨⟨T, hUT, _, hT_dim⟩⟩ := Nat.card_pos_iff.mp hcard_T_pos
  have hT_dim' : Module.finrank (ZMod 2) T = n - 1 := by omega
  let ψ : { x : F // x ≠ 0 } →
      { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K = n - 1 } :=
    fun x ↦
      ⟨(hf.diffImage_compl_eq_submodule x.2).choose,
        (hf.diffImage_compl_eq_submodule x.2).choose_spec.2⟩
  have hψ_set : ∀ x : { x : F // x ≠ 0 },
      ((ψ x).1 : Set F) = { z : F | ∃ y : F, crookedColoring f (x.1, 0) (y, 0) = z } := by
    intro x
    exact (hf.diffImage_compl_eq_submodule x.2).choose_spec.1.trans
      (crookedColoring_specialHyperplane_image hf x.2).1.symm
  have hψ_inj : Function.Injective ψ := by
    intro x₁ x₂ heq
    have hset : ((ψ x₁).1 : Set F) = ((ψ x₂).1 : Set F) := congrArg (fun p ↦ (p.1 : Set F)) heq
    rw [hψ_set x₁, hψ_set x₂] at hset
    exact Subtype.ext ((crookedColoring_specialHyperplane_image hf x₁.2).2.2 x₂.2 hset)
  have hcard_dom : Nat.card { x : F // x ≠ 0 } = 2 ^ n - 1 := natCard_ne_zero_submodule F
  have hcard_cod :
      Nat.card { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K = n - 1 } = 2 ^ n - 1 := by
    rw [Submodule.natCard_finrank_eq (F := ZMod 2) (V := F) (n - 1), Nat.card_zmod, ← hn_def]
    have hstep := qBinom_succ_self_mul_sub_one 2 (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), (by decide : 2 - 1 = 1), mul_one] at hstep
    exact hstep
  let _ := Fintype.ofFinite { x : F // x ≠ 0 }
  let _ := Fintype.ofFinite { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K = n - 1 }
  have hψ_surj : Function.Surjective ψ := by
    have hceq : Fintype.card { x : F // x ≠ 0 } =
        Fintype.card { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K = n - 1 } := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_cod]
    exact ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hceq⟩).surjective
  obtain ⟨x, hxT⟩ := hψ_surj ⟨T, hT_dim'⟩
  have hT_set : (T : Set F) = { z : F | ∃ y : F, crookedColoring f (x.1, 0) (y, 0) = z } := by
    have h1 : ((ψ x).1 : Set F) = (T : Set F) := congrArg (fun p ↦ (p.1 : Set F)) hxT
    exact h1.symm.trans (hψ_set x)
  have hc₁T : c₁ ∈ (T : Set F) := hUT (Submodule.subset_span (by simp))
  have hc₂T : c₂ ∈ (T : Set F) := hUT (Submodule.subset_span (by simp))
  rw [hT_set] at hc₁T hc₂T
  obtain ⟨y₁, hy₁⟩ := hc₁T
  obtain ⟨y₂, hy₂⟩ := hc₂T
  exact ⟨x.1, x.2, y₁, y₂, hy₁, hy₂⟩

/-- For any crooked function $f : F \to F$ over a finite field of characteristic $2$ with
$[F : \mathbb{F}_2] > 1$ and any two spreads $S_1, S_2 \in \Pi_f$, there exist intersecting
projective lines $L_1 \in S_1$ and $L_2 \in S_2$ both contained in $\mathcal{H}$. -/
theorem exists_intersecting_lines_le_specialHyperplane {f : F → F}
    (hf : FiniteField.IsCrooked f) (hn : 1 < Module.finrank (ZMod 2) F)
    {S₁ S₂ : Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2))}
    (hS₁ : S₁ ∈ crookedParallelism hf) (hS₂ : S₂ ∈ crookedParallelism hf) :
    ∃ L₁ ∈ S₁, ∃ L₂ ∈ S₂,
      L₁ ≤ specialHyperplane F ∧ L₂ ≤ specialHyperplane F ∧
        ∃ p : ℙ (ZMod 2) (F × ZMod 2), p ∈ L₁ ∧ p ∈ L₂ := by
  rw [crookedParallelism_eq_range] at hS₁ hS₂
  obtain ⟨c₁, rfl⟩ := hS₁
  obtain ⟨c₂, rfl⟩ := hS₂
  obtain ⟨x, hx0, y₁, y₂, hy₁, hy₂⟩ :=
    exists_common_specialHyperplane_preimage hf hn c₁.1 c₂.1
  have hy₁0 : y₁ ≠ 0 := by
    rintro rfl
    exact c₁.2 (hy₁.symm.trans ((crookedColoring_eq_zero_iff hf _ _).mpr (Or.inr (Or.inl rfl))))
  have hxy₁ : x ≠ y₁ := by
    rintro rfl
    exact c₁.2 (hy₁.symm.trans ((crookedColoring_eq_zero_iff hf _ _).mpr (Or.inr (Or.inr rfl))))
  have hy₂0 : y₂ ≠ 0 := by
    rintro rfl
    exact c₂.2 (hy₂.symm.trans ((crookedColoring_eq_zero_iff hf _ _).mpr (Or.inr (Or.inl rfl))))
  have hxy₂ : x ≠ y₂ := by
    rintro rfl
    exact c₂.2 (hy₂.symm.trans ((crookedColoring_eq_zero_iff hf _ _).mpr (Or.inr (Or.inr rfl))))
  have hpx : ((x, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hx0 (congrArg Prod.fst h)
  have hpy₁ : ((y₁, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hy₁0 (congrArg Prod.fst h)
  have hpy₂ : ((y₂, (0 : ZMod 2)) : F × ZMod 2) ≠ 0 := fun h ↦ hy₂0 (congrArg Prod.fst h)
  have hmk₁ : Projectivization.mk (ZMod 2) (x, 0) hpx ≠
      Projectivization.mk (ZMod 2) (y₁, 0) hpy₁ :=
    mt (zmodTwo_mk_eq_mk_iff _ _ hpx hpy₁).mp (fun h ↦ hxy₁ (congrArg Prod.fst h))
  have hmk₂ : Projectivization.mk (ZMod 2) (x, 0) hpx ≠
      Projectivization.mk (ZMod 2) (y₂, 0) hpy₂ :=
    mt (zmodTwo_mk_eq_mk_iff _ _ hpx hpy₂).mp (fun h ↦ hxy₂ (congrArg Prod.fst h))
  let L₁ := lineOfPoints hmk₁
  let L₂ := lineOfPoints hmk₂
  refine ⟨L₁.1, ⟨L₁.2, Subtype.ext ((crookedLineColoring_coe_lineOfPoints hf hmk₁).trans hy₁)⟩,
    L₂.1, ⟨L₂.2, Subtype.ext ((crookedLineColoring_coe_lineOfPoints hf hmk₂).trans hy₂)⟩,
    lineOfPoints_le_of_mem hmk₁ (by simp) (by simp),
    lineOfPoints_le_of_mem hmk₂ (by simp) (by simp),
    Projectivization.mk (ZMod 2) (x, 0) hpx,
    mem_lineOfPoints_left hmk₁, mem_lineOfPoints_left hmk₂⟩

/-- For quadratic crooked functions $f, f' : F \to F$ with $[F : \mathbb{F}_2] > 3$, any
permutation $\sigma$ of $F$ satisfying $\sigma \circ c_f = c_{f'} \circ \kappa$ for a collineation
$\kappa$ of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ is an $\mathbb{F}_2$-linear
automorphism of $F$. -/
theorem sigma_linearEquiv_of_intertwine {f f' : F → F}
    (hf : FiniteField.IsQuadraticCrooked f) (hf' : FiniteField.IsQuadraticCrooked f')
    (hn : 3 < Module.finrank (ZMod 2) F)
    (σ : Equiv.Perm F)
    {κ : Collineation (ZMod 2) (F × ZMod 2)}
    (hinter : ∀ p q : F × ZMod 2,
      σ (crookedColoring f p q) =
        crookedColoring f' (Collineation.linearEquivZModTwo κ p)
          (Collineation.linearEquivZModTwo κ q)) :
    ∃ L : F ≃ₗ[ZMod 2] F, ∀ u : F, σ u = L u := by
  have hσ0 : σ 0 = 0 := by
    have h := hinter 0 0
    rwa [(crookedColoring_eq_zero_iff hf.1 0 0).mpr (Or.inl rfl),
      (Collineation.linearEquivZModTwo κ).map_zero,
      (crookedColoring_eq_zero_iff hf'.1 0 0).mpr (Or.inl rfl)] at h
  have hstab := collineation_mapSubspace_specialHyperplane_eq hf hf' hn hinter
  obtain ⟨A, α, hA⟩ := (collineation_stabilizes_specialHyperplane_iff κ).mp hstab
  have hM0 : ∀ w : F, Collineation.linearEquivZModTwo κ (w, 0) = (A w, 0) :=
    fun w ↦ by simpa using hA w 0
  have hadd : ∀ u v : F, σ (u + v) = σ u + σ v := by
    intro u v
    obtain ⟨y, _, x, z, hxy, hzy⟩ :=
      exists_common_specialHyperplane_preimage hf.1 (by omega) u v
    have huv : u + v = crookedColoring f (y, 0) (x + z, 0) := by
      rw [← hxy, ← hzy, crookedColoring_zero_zero hf.1.map_zero,
        crookedColoring_zero_zero hf.1.map_zero, crookedColoring_zero_zero hf.1.map_zero,
        ← hf.2.add_right y x z]
    rw [huv, hinter, hM0 y, hM0 (x + z), map_add A, crookedColoring_zero_zero hf'.1.map_zero,
      hf'.2.add_right (A y) (A x) (A z), ← crookedColoring_zero_zero hf'.1.map_zero,
      ← crookedColoring_zero_zero hf'.1.map_zero, ← hM0 y, ← hM0 x, ← hM0 z,
      ← hinter, ← hinter, hxy, hzy]
  refine ⟨{
    toFun := σ
    map_add' := hadd
    map_smul' := fun r u ↦ by
      rcases zmodTwo_eq_zero_or_one r with rfl | rfl <;> simp [hσ0]
    invFun := σ.symm
    left_inv := σ.left_inv
    right_inv := σ.right_inv }, fun _ ↦ rfl⟩

end HyperplaneInvarianceAndLinearity

section MainEquivalenceAndWitnesses

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F]

/-- Explicit linear-shift equivalence criterion for quadratic crooked parallelisms: over a finite
field $F$ of characteristic $2$ with $[F : \mathbb{F}_2] > 3$, $\Pi_f$ and $\Pi_{f'}$ are
equivalent if and only if $f'(x) = L_1(f(A x + \alpha)) + L_1(f(\alpha))$ for some
$\mathbb{F}_2$-linear automorphisms $L_1, A : F \simeq_{\mathbb{F}_2} F$ and shift
$\alpha \in F$. -/
theorem areEquivalentParallelisms_iff_exists_linear_shift [Finite F] {f f' : F → F}
    (hf : FiniteField.IsQuadraticCrooked f) (hf' : FiniteField.IsQuadraticCrooked f')
    (hn : 3 < Module.finrank (ZMod 2) F) :
    AreEquivalentParallelisms (crookedParallelism hf.1) (crookedParallelism hf'.1) ↔
      ∃ (L₁ A : F ≃ₗ[ZMod 2] F) (α : F), ∀ x : F, f' x = L₁ (f (A x + α)) + L₁ (f α) := by
  rw [areEquivalentParallelisms_crookedParallelism_iff hf.1 hf'.1]
  constructor
  · rintro ⟨σ, κ, _, hinter⟩
    have hstab := collineation_mapSubspace_specialHyperplane_eq hf' hf hn hinter
    obtain ⟨A, α, hA⟩ := (collineation_stabilizes_specialHyperplane_iff κ).mp hstab
    obtain ⟨L₀, hL₀⟩ := sigma_linearEquiv_of_intertwine hf' hf hn σ hinter
    refine ⟨L₀.symm, A, α, fun x ↦ ?_⟩
    have h := hinter (x, 1) (0, 1)
    rw [hL₀, hA x 1, hA 0 1, one_smul, map_zero, zero_add, crookedColoring_one_one,
      crookedColoring_one_one, hf'.1.map_zero, add_zero] at h
    calc f' x = L₀.symm (L₀ (f' x)) := (L₀.symm_apply_apply _).symm
      _ = L₀.symm (f (A x + α) + f α) := by rw [h]
      _ = L₀.symm (f (A x + α)) + L₀.symm (f α) := map_add L₀.symm _ _
  · rintro ⟨L₁, A, α, hff'⟩
    let e : (F × ZMod 2) ≃ₗ[ZMod 2] (F × ZMod 2) :=
      { toFun := fun p ↦ (A p.1 + p.2 • α, p.2)
        map_add' := fun p q ↦ by
          ext
          · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
          · rfl
        map_smul' := fun r p ↦ by
          ext
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply,
              smul_eq_mul, mul_smul]
          · rfl
        invFun := fun q ↦ (A.symm (q.1 + q.2 • α), q.2)
        left_inv := fun ⟨x, x₁⟩ ↦ by
          ext
          · dsimp
            have hcancel : A x + x₁ • α + x₁ • α = A x := by
              rcases zmodTwo_eq_zero_or_one x₁ with rfl | rfl
              · simp
              · simp only [one_smul]
                linear_combination α * two_eq_zero_F (F := F)
            rw [hcancel, A.symm_apply_apply]
          · rfl
        right_inv := fun ⟨y, y₁⟩ ↦ by
          ext
          · dsimp
            rw [A.apply_symm_apply]
            rcases zmodTwo_eq_zero_or_one y₁ with rfl | rfl
            · simp
            · simp only [one_smul]
              linear_combination α * two_eq_zero_F (F := F)
          · rfl }
    refine ⟨L₁.symm.toEquiv, Collineation.linearEquivZModTwo.symm e, L₁.symm.map_zero, ?_⟩
    rintro ⟨x, x₁⟩ ⟨y, y₁⟩
    rw [Collineation.linearEquivZModTwo.apply_symm_apply]
    have hL₁_f' : ∀ u : F, L₁.symm (f' u) = f (A u + α) + f α := fun u ↦ by
      rw [hff' u, map_add, L₁.symm_apply_apply, L₁.symm_apply_apply]
    change L₁.symm (crookedColoring f' (x, x₁) (y, y₁)) =
      crookedColoring f (A x + x₁ • α, x₁) (A y + y₁ • α, y₁)
    rcases zmodTwo_eq_zero_or_one x₁ with rfl | rfl <;>
      rcases zmodTwo_eq_zero_or_one y₁ with rfl | rfl
    · simp only [zero_smul, add_zero, crookedColoring_zero_zero hf'.1.map_zero,
        crookedColoring_zero_zero hf.1.map_zero, FiniteField.crookedBilin_apply, map_add,
        hL₁_f', map_add A]
      have hb := hf.2 (A x) (A y) α
      simp only [FiniteField.crookedBilin_apply] at hb
      linear_combination hb +
        (f (A x + α) + f (A y + α) - f (A x + A y) + 2 * f α) * two_eq_zero_F (F := F)
    · simp only [zero_smul, one_smul, add_zero, crookedColoring_zero_one, map_add, hL₁_f',
        map_add A, add_assoc]
      linear_combination f α * two_eq_zero_F (F := F)
    · simp only [one_smul, zero_smul, add_zero, crookedColoring_one_zero, map_add, hL₁_f',
        map_add A]
      have harg : f (A x + α + A y) = f (A x + A y + α) := congrArg f (by ring)
      rw [harg]
      linear_combination f α * two_eq_zero_F (F := F)
    · simp only [one_smul, crookedColoring_one_one, map_add, hL₁_f']
      linear_combination f α * two_eq_zero_F (F := F)

/-- **Main equivalence theorem for quadratic crooked line-parallelisms**: for quadratic crooked
functions $f, f' : F \to F$ over a finite field $F$ of characteristic $2$ with
$[F : \mathbb{F}_2] > 3$, the induced line-parallelisms $\Pi_f$ and $\Pi_{f'}$ are equivalent if
and only if $f$ and $f'$ are affine equivalent. -/
theorem areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent [Finite F]
    {f f' : F → F} (hf : FiniteField.IsQuadraticCrooked f)
    (hf' : FiniteField.IsQuadraticCrooked f') (hn : 3 < Module.finrank (ZMod 2) F) :
    AreEquivalentParallelisms (crookedParallelism hf.1) (crookedParallelism hf'.1) ↔
      FiniteField.AreAffineEquivalent f f' :=
  (areEquivalentParallelisms_iff_exists_linear_shift hf hf' hn).trans
    (FiniteField.areAffineEquivalent_def f f').symm

omit [CharP F 2] in
/-- Adding any $\mathbb{F}_2$-linear map $L : F \to_{\mathbb{F}_2} F$ to $f : F \to F$ yields a
function extended-affine (EA) equivalent to $f$. -/
theorem areEAEquivalent_add_linear (f : F → F) (L : F →ₗ[ZMod 2] F) :
    FiniteField.AreEAEquivalent f (fun x ↦ f x + L x) :=
  ⟨AffineEquiv.refl (ZMod 2) F, AffineEquiv.refl (ZMod 2) F, L.toAffineMap, fun _ ↦ rfl⟩

/-- If $f, f' : F \to F$ are quadratic crooked functions with $[F : \mathbb{F}_2] > 3$ that are
not affine equivalent (in particular when $f' = f + L$ for a linear accomplice $L$ leaving $f'$
crooked and EA-equivalent to $f$ without being affine equivalent), then $\Pi_f$ and $\Pi_{f'}$
are inequivalent line-parallelisms. -/
theorem not_areEquivalentParallelisms_of_not_areAffineEquivalent [Finite F] {f f' : F → F}
    (hf : FiniteField.IsQuadraticCrooked f) (hf' : FiniteField.IsQuadraticCrooked f')
    (hn : 3 < Module.finrank (ZMod 2) F) (hnot : ¬ FiniteField.AreAffineEquivalent f f') :
    ¬ AreEquivalentParallelisms (crookedParallelism hf.1) (crookedParallelism hf'.1) :=
  mt (areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent hf hf' hn).mp hnot

/-- Concrete intended-domain witness in $\mathrm{PG}(3, 2)$ ($F = \mathbb{F}_8$): the Gold
crooked function $x \mapsto x^3$ induces a line-parallelism of cardinality $7$ whose spreads
each consist of $5$ disjoint lines. -/
theorem natCard_crookedParallelism_goldFunction_galoisField_three :
    let hf := FiniteField.isQuadraticCrooked_goldFunction_galoisField_three.1
    IsLineParallelism (crookedParallelism hf) ∧
      Nat.card (crookedParallelism hf) = 7 ∧
      ∀ S ∈ crookedParallelism hf, Nat.card S = 5 := by
  intro hf
  have hfinF : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  have hdimV : Module.finrank (ZMod 2) (GaloisField 2 3 × ZMod 2) = 3 + 1 := by
    rw [Module.finrank_prod, hfinF, Module.finrank_self (ZMod 2)]
  have hpar := (isLineParallelism_crookedParallelism hf).1
  refine ⟨hpar, ?_, fun S hS ↦ ?_⟩
  · rw [hpar.natCard_eq hdimV (by decide), Nat.card_zmod]
    decide
  · rw [(hpar.isLineSpread hS).natCard_eq hdimV, Nat.card_zmod]
    decide

/-- Concrete intended-domain witness in $\mathrm{PG}(5, 2)$ ($F = \mathbb{F}_{32}$,
$[F : \mathbb{F}_2] = 5 > 3$): the Gold function $g_1(x) = x^3$ and its normalized shift
$g_2(x) = (x + 1)^3 + 1$ are both quadratic crooked, affine equivalent, and induce equivalent
line-parallelisms of $\mathrm{PG}(5, 2)$. -/
theorem areEquivalentParallelisms_goldFunction_shift_galoisField_five :
    let g₁ : GaloisField 2 5 → GaloisField 2 5 := FiniteField.goldFunction 1
    let g₂ : GaloisField 2 5 → GaloisField 2 5 := fun x ↦ g₁ (x + 1) + g₁ 1
    3 < Module.finrank (ZMod 2) (GaloisField 2 5) ∧
      ∃ (hg₁ : FiniteField.IsQuadraticCrooked g₁) (hg₂ : FiniteField.IsQuadraticCrooked g₂),
        FiniteField.AreAffineEquivalent g₁ g₂ ∧
          AreEquivalentParallelisms (crookedParallelism hg₁.1) (crookedParallelism hg₂.1) := by
  intro g₁ g₂
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    GaloisField.finrank 2 (by decide)
  have hn : 3 < Module.finrank (ZMod 2) (GaloisField 2 5) := by omega
  have hg₁ : FiniteField.IsQuadraticCrooked g₁ :=
    FiniteField.isQuadraticCrooked_goldFunction_galoisField_five
  have haff : FiniteField.AreAffineEquivalent g₁ g₂ :=
    ⟨LinearEquiv.refl (ZMod 2) _, LinearEquiv.refl (ZMod 2) _, 1, fun _ ↦ rfl⟩
  have hg₂ : FiniteField.IsQuadraticCrooked g₂ := by
    have hbilin_eq : ∀ u v : GaloisField 2 5,
        FiniteField.crookedBilin g₂ u v = FiniteField.crookedBilin g₁ u v := fun u v ↦ by
      have hb := hg₁.2 u v 1
      simp only [FiniteField.crookedBilin_apply, g₂] at hb ⊢
      linear_combination -hb +
        (g₁ (u + v + 1) + g₁ 1 - g₁ u - g₁ v) * two_eq_zero_F (F := GaloisField 2 5)
    refine ⟨hg₁.1.of_areAffineEquivalent haff, fun x y z ↦ ?_⟩
    rw [hbilin_eq, hbilin_eq, hbilin_eq]
    exact hg₁.2 x y z
  exact ⟨hn, hg₁, hg₂, haff,
    (areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent hg₁ hg₂ hn).mpr haff⟩

end MainEquivalenceAndWitnesses

end Papers.arxiv_2508_19901
