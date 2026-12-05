module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Konstantin Storozhuk,
"Disjointly almost trivial unbounded functionals", arXiv:2512.07227 (2025-12-08),
https://arxiv.org/abs/2512.07227. Original paper copyright (c) 2025 Konstantin Storozhuk,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Order.Filter.BoundedUltralimit
public import Papers.arxiv_2512_07227.Codimension

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Disjointly Almost Trivial Unbounded Functionals on `ℓ^p`

This module formalizes the unbounded linear-functional existence theorems and the dichotomy between
`p < ∞` and `p = ∞` for functionals vanishing on `lp.ultrafilterZeroSubmodule`:

1. **Infinite-codimension unbounded extension lemma**: for any real normed space `X` and any
   subspace `V : Submodule ℝ X` of infinite codimension (`¬ Module.Finite ℝ (X ⧸ V)`), there
   exists an unbounded (`¬ Continuous` and violating every operator bound `‖h x‖ ≤ C * ‖x‖`)
   `ℝ`-linear functional `h : X →ₗ[ℝ] ℝ` vanishing on `V` (`V ≤ LinearMap.ker h`).
2. **Disjointly almost trivial unbounded functionals on `ℓ^p`**: combining the infinite-codimension
   extension lemma with `lp.not_finite_quotient_ultrafilterZeroSubmodule_nat` and
   `lp.exists_subspace_infinite_codim_disjoint`, every `ℓ^p(ℕ, ℝ)` and every `ℓ^p(α, ℝ)`
   (`1 ≤ p ≤ ∞`, `Infinite α`) admits an unbounded real linear functional `h` whose kernel
   contains all elements except at most one of every pairwise disjoint subset `A ⊆ ℓ^p(α, ℝ)` (and
   equivalently vanishes at all indices except at most one for any pairwise disjoint indexed
   family).
3. **Discontinuity for `p < ∞` vs. bounded ultralimits for `p = ∞`**:
   - When `1 ≤ p < ∞` (`p ≠ ⊤`) and `F` is a free ultrafilter on `α`,
     `ultrafilterZeroSubmodule α p F` is norm-dense in `ℓ^p(α, ℝ)`, so every nontrivial linear
     functional vanishing on it is discontinuous and unbounded.
   - When `p = ∞` and `F` is a free ultrafilter on an infinite type `α`, the bundled contractive
     continuous linear ultralimit `lp.ultralimitCLM ℝ F : ℓ^∞(α, ℝ) →L[ℝ] ℝ` is nontrivial
     (evaluating to `1` on the constant-`1` sequence, with operator norm `1`) and vanishes
     identically on `lp.ultrafilterZeroSubmodule α ∞ F`.
4. **Concrete intended-domain benchmarks**: explicit witnesses on `ℓ¹(ℕ, ℝ)`, `ℓ²(ℕ, ℝ)`,
   `ℓ^∞(ℕ, ℝ)`, and `ℓ²(ℝ, ℝ)` demonstrating joint satisfiability on the intended Banach lattices.

## Main declarations

- `Papers.arxiv_2512_07227.exists_unbounded_linearMap_ker_le_of_not_finite`
- `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_nat`,
  `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional`,
  `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_indexed`
- `Papers.arxiv_2512_07227.lp.not_continuous_of_ultrafilterZeroSubmodule_le_ker`,
  `Papers.arxiv_2512_07227.lp.unbounded_of_ultrafilterZeroSubmodule_le_ker`
- `Papers.arxiv_2512_07227.lp.ultralimitCLM_ne_zero`,
  `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_le_ker_ultralimitCLM`,
  `Papers.arxiv_2512_07227.lp.exists_nontrivial_continuous_ultralimit_vanishing_on_subspace`
- `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_l1_nat`,
  `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_l2_nat`,
  `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_linfty_nat`,
  `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_l2_real`,
  `Papers.arxiv_2512_07227.lp.exists_nontrivial_continuous_ultralimit_linfty_nat`

## Source correspondence

- `main.tex` (`arXiv:2512.07227`, 2025-12-08):
  - Theorem 2 (existence of an unbounded linear functional $h : l_p \to \mathbb{R}$ vanishing on
    all but at most one member of every disjoint family):
    `Papers.arxiv_2512_07227.exists_unbounded_linearMap_ker_le_of_not_finite`,
    `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_nat`,
    `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional`,
    `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_indexed`.
  - Remark 4 (for $p < \infty$, every nontrivial functional vanishing on $V_{\mathcal{F}}$ is
    discontinuous by density; for $p = \infty$, the $\mathcal{F}$-ultralimit functional is a
    nontrivial bounded linear functional vanishing on $V_{\mathcal{F}}$):
    `Papers.arxiv_2512_07227.lp.not_continuous_of_ultrafilterZeroSubmodule_le_ker`,
    `Papers.arxiv_2512_07227.lp.unbounded_of_ultrafilterZeroSubmodule_le_ker`,
    `Papers.arxiv_2512_07227.lp.ultralimitCLM_ne_zero`,
    `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_le_ker_ultralimitCLM`,
    `Papers.arxiv_2512_07227.lp.exists_nontrivial_continuous_ultralimit_vanishing_on_subspace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ENNReal lp

namespace Papers.arxiv_2512_07227

section UnboundedExtension

/-- For any real normed space `X` and any subspace `V` of infinite codimension
(`¬ Module.Finite ℝ (X ⧸ V)`), there exists an unbounded (`¬ Continuous` and satisfying no linear
bound `‖h x‖ ≤ C * ‖x‖`) real linear functional `h : X →ₗ[ℝ] ℝ` whose kernel contains `V`. -/
theorem exists_unbounded_linearMap_ker_le_of_not_finite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {V : Submodule ℝ X} (hV : ¬ Module.Finite ℝ (X ⧸ V)) :
    ∃ h : X →ₗ[ℝ] ℝ,
      V ≤ LinearMap.ker h ∧ ¬ Continuous h ∧ ¬ ∃ C : ℝ, ∀ x : X, ‖h x‖ ≤ C * ‖x‖ := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ (X ⧸ V)
  have hfin_idx : ¬ Finite (Module.Basis.ofVectorSpaceIndex ℝ (X ⧸ V)) := fun _ ↦
    hV (Module.Finite.of_basis B)
  have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex ℝ (X ⧸ V)) :=
    not_finite_iff_infinite.mp hfin_idx
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℝ (X ⧸ V) :=
    @Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ (X ⧸ V)) hinf_idx
  let u : ℕ → X := fun k ↦ Classical.choose (V.mkQ_surjective (B (e k)))
  have hu : ∀ k : ℕ, V.mkQ (u k) = B (e k) := fun k ↦
    Classical.choose_spec (V.mkQ_surjective (B (e k)))
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k huk ↦
    B.ne_zero (e k) (by rw [← hu k, huk, map_zero])
  let target : Module.Basis.ofVectorSpaceIndex ℝ (X ⧸ V) → ℝ :=
    Function.extend e (fun k : ℕ ↦ (k : ℝ) * ‖u k‖) 0
  let g : (X ⧸ V) →ₗ[ℝ] ℝ := B.constr ℝ target
  let h : X →ₗ[ℝ] ℝ := g.comp V.mkQ
  have hker : V ≤ LinearMap.ker h := by
    intro x hx
    change g (V.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hx, map_zero]
  have heval : ∀ k : ℕ, h (u k) = (k : ℝ) * ‖u k‖ := fun k ↦ by
    change g (V.mkQ (u k)) = (k : ℝ) * ‖u k‖
    rw [hu k]
    simp only [g, Module.Basis.constr_basis, target, e.injective.extend_apply]
  have hunbdd : ¬ ∃ C : ℝ, ∀ x : X, ‖h x‖ ≤ C * ‖x‖ := by
    rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have huk_pos : 0 < ‖u k‖ := norm_pos_iff.mpr (hu_ne k)
    have hle := hC (u k)
    rw [heval k, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) huk_pos.le)] at hle
    exact hk.not_ge ((mul_le_mul_iff_left₀ huk_pos).mp hle)
  have hncont : ¬ Continuous h := fun hcont ↦ by
    obtain ⟨C, _, hC⟩ := SemilinearMapClass.bound_of_continuous h hcont
    exact hunbdd ⟨C, hC⟩
  exact ⟨h, hker, hncont, hunbdd⟩

end UnboundedExtension

namespace lp

section Theorem2

/-- On `ℓ^p(ℕ, ℝ)` (`1 ≤ p ≤ ∞`), there exists an unbounded real linear functional `h` whose
kernel contains all elements except at most one of every pairwise disjoint subset `A ⊆ ℓ^p(ℕ, ℝ)`.
-/
theorem exists_disjointly_almost_trivial_unbounded_functional_nat (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ h : ℓ^p(ℕ, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^p(ℕ, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ A : Set ℓ^p(ℕ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h : Set ℓ^p(ℕ, ℝ))).Subsingleton := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨h, hker, hncont, hunbdd⟩ := exists_unbounded_linearMap_ker_le_of_not_finite
    (not_finite_quotient_ultrafilterZeroSubmodule_nat hp (Ultrafilter.isFree_hyperfilter ℕ))
  refine ⟨h, hncont, hunbdd, fun A hA ↦ ?_⟩
  exact (subsingleton_diff_ultrafilterZeroSubmodule (F := Filter.hyperfilter ℕ) hA).anti
    (Set.sdiff_subset_sdiff_right hker)

/-- On `ℓ^p(α, ℝ)` for any infinite index type `α` and `1 ≤ p ≤ ∞`, there exists an unbounded real
linear functional `h` whose kernel contains all elements except at most one of every pairwise
disjoint subset `A ⊆ ℓ^p(α, ℝ)`. -/
theorem exists_disjointly_almost_trivial_unbounded_functional (α : Type*) [Infinite α]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ h : ℓ^p(α, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^p(α, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ A : Set ℓ^p(α, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h : Set ℓ^p(α, ℝ))).Subsingleton := by
  obtain ⟨V, _, hfin, hdisj⟩ := exists_subspace_infinite_codim_disjoint α p
  obtain ⟨h, hker, hncont, hunbdd⟩ := exists_unbounded_linearMap_ker_le_of_not_finite hfin
  refine ⟨h, hncont, hunbdd, fun A hA ↦ ?_⟩
  exact (hdisj A hA).anti (Set.sdiff_subset_sdiff_right hker)

/-- Indexed-family formulation: on `ℓ^p(α, ℝ)` (`Infinite α`, `1 ≤ p ≤ ∞`), there exists an
unbounded real linear functional `h` such that for any pairwise disjoint family `f : ι → ℓ^p(α, ℝ)`,
at most one index `i` satisfies `h (f i) ≠ 0`. -/
theorem exists_disjointly_almost_trivial_unbounded_functional_indexed (α : Type*) [Infinite α]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ h : ℓ^p(α, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^p(α, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ {ι : Type*} (f : ι → ℓ^p(α, ℝ)),
        (Pairwise fun i j ↦ VectorLattice.Disjoint (f i) (f j)) →
        {i : ι | h (f i) ≠ 0}.Subsingleton := by
  obtain ⟨V, _, hfin, hdisj⟩ := exists_subspace_infinite_codim_disjoint α p
  obtain ⟨h, hker, hncont, hunbdd⟩ := exists_unbounded_linearMap_ker_le_of_not_finite hfin
  refine ⟨h, hncont, hunbdd, fun {ι} f hf i hi j hj ↦ ?_⟩
  by_contra hij
  rcases eq_or_ne (f i) (f j) with hEq | hNe
  · have hself : VectorLattice.Disjoint (f i) (f i) := by
      have hd : VectorLattice.Disjoint (f i) (f j) := hf hij
      rwa [← hEq] at hd
    have hf0 : f i = 0 := VectorLattice.disjoint_self_iff.mp hself
    exact hi (by rw [hf0, map_zero])
  · have hiV : f i ∉ (V : Set ℓ^p(α, ℝ)) := fun hm ↦ hi (hker hm)
    have hjV : f j ∉ (V : Set ℓ^p(α, ℝ)) := fun hm ↦ hj (hker hm)
    have hpair : (Set.range f).Pairwise VectorLattice.Disjoint := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact hf fun hba ↦ hab (congrArg f hba)
    exact hNe (hdisj (Set.range f) hpair ⟨⟨i, rfl⟩, hiV⟩ ⟨⟨j, rfl⟩, hjV⟩)

end Theorem2

section Remark4Dichotomy

/-- For `1 ≤ p < ∞` (`p ≠ ⊤`) and any free ultrafilter `F` on `α`, every nontrivial linear
functional on `ℓ^p(α, ℝ)` whose kernel contains `ultrafilterZeroSubmodule α p F` is
discontinuous. -/
theorem not_continuous_of_ultrafilterZeroSubmodule_le_ker {α : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {F : Ultrafilter α} (hF : F.IsFree) (h : ℓ^p(α, ℝ) →ₗ[ℝ] ℝ)
    (h0 : h ≠ 0) (hker : ultrafilterZeroSubmodule α p F ≤ LinearMap.ker h) :
    ¬ Continuous h := by
  intro hcont
  have heq : (h : ℓ^p(α, ℝ) → ℝ) = (0 : ℓ^p(α, ℝ) → ℝ) :=
    Continuous.ext_on (dense_ultrafilterZeroSubmodule hp hF) hcont continuous_zero
      fun x hx ↦ hker hx
  exact h0 (DFunLike.ext' heq)

/-- For `1 ≤ p < ∞` (`p ≠ ⊤`) and any free ultrafilter `F` on `α`, every nontrivial linear
functional on `ℓ^p(α, ℝ)` whose kernel contains `ultrafilterZeroSubmodule α p F` is
unbounded. -/
theorem unbounded_of_ultrafilterZeroSubmodule_le_ker {α : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {F : Ultrafilter α} (hF : F.IsFree) (h : ℓ^p(α, ℝ) →ₗ[ℝ] ℝ)
    (h0 : h ≠ 0) (hker : ultrafilterZeroSubmodule α p F ≤ LinearMap.ker h) :
    ¬ ∃ C : ℝ, ∀ x : ℓ^p(α, ℝ), ‖h x‖ ≤ C * ‖x‖ := by
  rintro ⟨C, hC⟩
  have hcont : Continuous h :=
    continuous_of_linear_of_bound (fun x y ↦ map_add h x y) (fun c x ↦ map_smul h c x) hC
  exact not_continuous_of_ultrafilterZeroSubmodule_le_ker hp hF h h0 hker hcont

/-- On `ℓ^∞(α, ℝ)`, the bundled continuous linear `F`-ultralimit functional `lp.ultralimitCLM ℝ F`
is nonzero (evaluating to `1` on the constant-`1` sequence). -/
theorem ultralimitCLM_ne_zero {α : Type*} (F : Ultrafilter α) :
    lp.ultralimitCLM ℝ (ι := α) (E := ℝ) F ≠ 0 := by
  intro h0
  let ones : ℓ^∞(α, ℝ) :=
    ⟨Function.const α (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  have hval : lp.ultralimitCLM ℝ F ones = 1 :=
    lp.ultralimitCLM_of_forall_eq ℝ F fun _ ↦ rfl
  have hzero : lp.ultralimitCLM ℝ F ones = 0 := by
    rw [h0]
    rfl
  linarith

/-- On `ℓ^∞(α, ℝ)`, the ultrafilter zero-set subspace `ultrafilterZeroSubmodule α ∞ F` lies in
the kernel of the continuous linear `F`-ultralimit functional `lp.ultralimitCLM ℝ F`. -/
theorem ultrafilterZeroSubmodule_le_ker_ultralimitCLM {α : Type*} (F : Ultrafilter α) :
    ultrafilterZeroSubmodule α ∞ F ≤
      LinearMap.ker (lp.ultralimitCLM ℝ (ι := α) (E := ℝ) F).toLinearMap := by
  intro x hx
  change lp.ultralimitCLM ℝ F x = 0
  rw [lp.ultralimitCLM_apply]
  have h0 : (F : Filter α).limUnder (0 : α → ℝ) = 0 := tendsto_const_nhds.limUnder_eq
  rw [← h0]
  exact Ultrafilter.limUnder_congr_sets hx

/-- On `ℓ^∞(α, ℝ)` for any index type `α` and any ultrafilter `F : Ultrafilter α`, there exists
a nontrivial bounded continuous real linear functional `h : ℓ^∞(α, ℝ) →L[ℝ] ℝ` (of operator norm
`1`, namely the `F`-ultralimit) that vanishes on `ultrafilterZeroSubmodule α ∞ F` and therefore
also vanishes on all but at most one member of every pairwise disjoint family. -/
theorem exists_nontrivial_continuous_ultralimit_vanishing_on_subspace {α : Type*}
    (F : Ultrafilter α) :
    ∃ h : ℓ^∞(α, ℝ) →L[ℝ] ℝ,
      h ≠ 0 ∧
      ‖h‖ = 1 ∧
      ultrafilterZeroSubmodule α ∞ F ≤ LinearMap.ker h.toLinearMap ∧
      ∀ A : Set ℓ^∞(α, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h.toLinearMap : Set ℓ^∞(α, ℝ))).Subsingleton := by
  refine ⟨lp.ultralimitCLM ℝ F, ultralimitCLM_ne_zero F, lp.norm_ultralimitCLM ℝ F,
    ultrafilterZeroSubmodule_le_ker_ultralimitCLM F, fun A hA ↦ ?_⟩
  exact (subsingleton_diff_ultrafilterZeroSubmodule (F := F) hA).anti
    (Set.sdiff_subset_sdiff_right (ultrafilterZeroSubmodule_le_ker_ultralimitCLM F))

end Remark4Dichotomy

section IntendedDomainBenchmarks

/-- Concrete intended-domain witness on `ℓ¹(ℕ, ℝ)` (`p = 1`). -/
theorem exists_disjointly_almost_trivial_unbounded_functional_l1_nat :
    ∃ h : ℓ^1(ℕ, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^1(ℕ, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ A : Set ℓ^1(ℕ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h : Set ℓ^1(ℕ, ℝ))).Subsingleton :=
  exists_disjointly_almost_trivial_unbounded_functional_nat 1

/-- Concrete intended-domain witness on `ℓ²(ℕ, ℝ)` (`p = 2`). -/
theorem exists_disjointly_almost_trivial_unbounded_functional_l2_nat :
    ∃ h : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^2(ℕ, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ A : Set ℓ^2(ℕ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h : Set ℓ^2(ℕ, ℝ))).Subsingleton :=
  exists_disjointly_almost_trivial_unbounded_functional_nat 2

/-- Concrete intended-domain witness on `ℓ^∞(ℕ, ℝ)` (`p = ∞`). -/
theorem exists_disjointly_almost_trivial_unbounded_functional_linfty_nat :
    ∃ h : ℓ^∞(ℕ, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^∞(ℕ, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ A : Set ℓ^∞(ℕ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h : Set ℓ^∞(ℕ, ℝ))).Subsingleton :=
  exists_disjointly_almost_trivial_unbounded_functional_nat ∞

/-- Concrete uncountable-index intended-domain witness on `ℓ²(ℝ, ℝ)`. -/
theorem exists_disjointly_almost_trivial_unbounded_functional_l2_real :
    ∃ h : ℓ^2(ℝ, ℝ) →ₗ[ℝ] ℝ,
      ¬ Continuous h ∧
      (¬ ∃ C : ℝ, ∀ x : ℓ^2(ℝ, ℝ), ‖h x‖ ≤ C * ‖x‖) ∧
      ∀ A : Set ℓ^2(ℝ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h : Set ℓ^2(ℝ, ℝ))).Subsingleton :=
  exists_disjointly_almost_trivial_unbounded_functional ℝ 2

/-- Concrete intended-domain witness for the nontrivial continuous ultralimit functional on
`ℓ^∞(ℕ, ℝ)` along `Filter.hyperfilter ℕ`. -/
theorem exists_nontrivial_continuous_ultralimit_linfty_nat :
    ∃ h : ℓ^∞(ℕ, ℝ) →L[ℝ] ℝ,
      h ≠ 0 ∧
      ‖h‖ = 1 ∧
      ultrafilterZeroSubmodule ℕ ∞ (Filter.hyperfilter ℕ) ≤ LinearMap.ker h.toLinearMap ∧
      ∀ A : Set ℓ^∞(ℕ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (LinearMap.ker h.toLinearMap : Set ℓ^∞(ℕ, ℝ))).Subsingleton :=
  exists_nontrivial_continuous_ultralimit_vanishing_on_subspace (Filter.hyperfilter ℕ)

end IntendedDomainBenchmarks

end lp

end Papers.arxiv_2512_07227
