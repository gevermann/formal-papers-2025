module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.PlanarGeometry
public import TauCeti.Analysis.Normed.Order.GeneralizedLimit

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Domains, $\mathbb{Q}$-Retractions, and Shift Projections (`arXiv:2505.06757v1`)

This module formalizes fundamental domains $\Omega$ for $G/\Gamma$, the periodic-extension
projection $\Pi_{\Omega,\Gamma}$, Lemma 2.2 on periodic solutions to
functional compositions, $\mathbb{Q}$-linear retractions
$\psi : \mathbb{R} \to \mathbb{Q}$ and $\psi : \mathbb{C} \to \mathbb{Q}$, the generalized limit
$\widetilde{\lim}$, and the Cesàro shift-projection operator
$\pi_v : \ell^\infty(G, \mathbb{R}) \to \ell^\infty(G, \mathbb{R})$ from
Section 2 of Rachel Greenfeld and Terence Tao, *Some variants of the periodic tiling conjecture*
(`arXiv:2505.06757v1`). All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.IsRelPeriodic`, `IsFundamentalDomain`, `fundDomProj`,
  `comp_fundDomProj_unique`, `stdBox`, `boxFundDom`, `exists_periodic_comp_eq`,
  `exists_isLatticePeriodicFun_comp_eq`: Definition 2.1 and Lemma 2.2.
* `Papers.arxiv_2505_06757.exists_rat_retraction_real`, `exists_rat_retraction_complex`,
  `ratRetractionReal`, `ratRetractionComplex`: $\mathbb{Q}$-linear retractions on $\mathbb{R}$ and
  $\mathbb{C}$.
* `Papers.arxiv_2505_06757.genLim`, `liminf_le_genLim_and_genLim_le_limsup`, `cesaroBCF`,
  `shiftProj`: generalized limit $\widetilde{\lim}$ and contraction
  shift-projection $\pi_v$.

## Source correspondence

* `ptc_variants.tex:371-389`:
  `IsFundamentalDomain`, `fundDomProj`, `comp_fundDomProj_unique`, `stdBox`, `boxFundDom`,
  `exists_periodic_comp_eq`, `exists_rat_retraction_real`, `exists_rat_retraction_complex`.
* `ptc_variants.tex:394-405`: `genLim`,
  `liminf_le_genLim_and_genLim_le_limsup`, `cesaroBCF`, `shiftProj`.

## Formalization notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2505_06757

/-! ### 1. Fundamental Domains and Lemma 2.2 -/

/-- $\Gamma$-periodicity of a function $f : G \to \alpha$ with respect to an additive subgroup
$\Gamma \le G$. -/
def IsRelPeriodic {G α : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (f : G → α) : Prop :=
  ∀ x : G, ∀ γ ∈ Γ, f (x + γ) = f x

lemma isRelPeriodic_def {G α : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (f : G → α) :
    IsRelPeriodic Γ f = (∀ x : G, ∀ γ ∈ Γ, f (x + γ) = f x) := by
  rfl

@[simp, grind =]
lemma isRelPeriodic_iff {G α : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {f : G → α} :
    IsRelPeriodic Γ f ↔ ∀ x : G, ∀ γ ∈ Γ, f (x + γ) = f x := by
  rfl

/-- Definition 2.1: a subset $\Omega \subseteq G$ is a *fundamental domain*
for $G/\Gamma$ if every coset $x + \Gamma$ meets $\Omega$ in a unique point. -/
def IsFundamentalDomain {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (Ω : Set G) : Prop :=
  ∀ x : G, ∃! ω : G, ω ∈ Ω ∧ x - ω ∈ Γ

lemma isFundamentalDomain_def {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (Ω : Set G) :
    IsFundamentalDomain Γ Ω = (∀ x : G, ∃! ω : G, ω ∈ Ω ∧ x - ω ∈ Γ) := by
  rfl

@[simp, grind =]
lemma isFundamentalDomain_iff {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G} :
    IsFundamentalDomain Γ Ω ↔ ∀ x : G, ∃! ω : G, ω ∈ Ω ∧ x - ω ∈ Γ := by
  rfl

/-- Every additive subgroup $\Gamma \le G$ admits a fundamental domain $\Omega \subseteq G$. -/
theorem exists_isFundamentalDomain {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) :
    ∃ Ω : Set G, IsFundamentalDomain Γ Ω := by
  let s : G ⧸ Γ → G := Function.surjInv QuotientAddGroup.mk_surjective
  have hs : ∀ q : G ⧸ Γ, (s q : G ⧸ Γ) = q := Function.surjInv_eq QuotientAddGroup.mk_surjective
  refine ⟨Set.range s, fun x ↦ ?_⟩
  refine ⟨s (x : G ⧸ Γ), ⟨⟨(x : G ⧸ Γ), rfl⟩, ?_⟩, ?_⟩
  · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, sub_self]
  · rintro y ⟨⟨q, rfl⟩, hxy⟩
    have hmk : (x : G ⧸ Γ) = (s q : G ⧸ Γ) := by
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact hxy
    rw [hs q] at hmk
    rw [hmk]

/-- The fundamental-domain projection $\Pi_{\Omega,\Gamma} : G \to G$,
mapping each $x \in G$ to the unique $\omega \in \Omega$ with $x - \omega \in \Gamma$. -/
noncomputable def fundDomProj {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) (x : G) : G :=
  (hΩ x).choose

theorem fundDomProj_mem {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) (x : G) :
    fundDomProj hΩ x ∈ Ω :=
  (hΩ x).choose_spec.1.1

theorem sub_fundDomProj_mem {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) (x : G) :
    x - fundDomProj hΩ x ∈ Γ :=
  (hΩ x).choose_spec.1.2

theorem fundDomProj_eq_iff {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) {x ω : G} :
    fundDomProj hΩ x = ω ↔ ω ∈ Ω ∧ x - ω ∈ Γ := by
  constructor
  · rintro rfl
    exact ⟨fundDomProj_mem hΩ x, sub_fundDomProj_mem hΩ x⟩
  · intro h
    exact ((hΩ x).choose_spec.2 ω h).symm

@[simp]
theorem fundDomProj_eq_self_of_mem {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) {ω : G} (hω : ω ∈ Ω) :
    fundDomProj hΩ ω = ω :=
  (fundDomProj_eq_iff hΩ).mpr ⟨hω, by simp⟩

/-- $\Pi_{\Omega,\Gamma}$ is $\Gamma$-periodic. -/
theorem isRelPeriodic_fundDomProj {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) :
    IsRelPeriodic Γ (fundDomProj hΩ) := by
  intro x γ hγ
  rw [fundDomProj_eq_iff]
  refine ⟨fundDomProj_mem hΩ x, ?_⟩
  have hsub : x + γ - fundDomProj hΩ x = (x - fundDomProj hΩ x) + γ := by abel
  rw [hsub]
  exact Γ.add_mem (sub_fundDomProj_mem hΩ x) hγ

/-- For any $f : G \to X$, $f \circ \Pi_{\Omega,\Gamma}$ is the unique $\Gamma$-periodic function
agreeing with $f$ on $\Omega$. -/
theorem comp_fundDomProj_unique {G X : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {Ω : Set G}
    (hΩ : IsFundamentalDomain Γ Ω) (f : G → X) :
    IsRelPeriodic Γ (f ∘ fundDomProj hΩ) ∧
      (∀ ω ∈ Ω, (f ∘ fundDomProj hΩ) ω = f ω) ∧
      ∀ f' : G → X, IsRelPeriodic Γ f' → (∀ ω ∈ Ω, f' ω = f ω) →
        f' = f ∘ fundDomProj hΩ := by
  refine ⟨fun x γ hγ ↦ congrArg f (isRelPeriodic_fundDomProj hΩ x γ hγ),
    fun ω hω ↦ by simp [fundDomProj_eq_self_of_mem hΩ hω], ?_⟩
  intro f' hf' hagree
  ext x
  have hmem := sub_fundDomProj_mem hΩ x
  have hx : fundDomProj hΩ x + (x - fundDomProj hΩ x) = x := add_sub_cancel _ _
  calc
    f' x = f' (fundDomProj hΩ x + (x - fundDomProj hΩ x)) := by rw [hx]
    _ = f' (fundDomProj hΩ x) := hf' _ _ hmem
    _ = f (fundDomProj hΩ x) := hagree _ (fundDomProj_mem hΩ x)

/-- Standard interval $[q] = \{0, \dots, q - 1\} \subseteq \mathbb{Z}$. -/
def stdBox (q : ℕ) : Finset ℤ :=
  Finset.Ico 0 (q : ℤ)

/-- Standard two-dimensional box $[q]^2 = \{0, \dots, q - 1\}^2 \subseteq \mathbb{Z}^2$. -/
def boxFundDom (q : ℕ) : Finset (ℤ × ℤ) :=
  stdBox q ×ˢ stdBox q

/-- For $q > 0$, $[q] = \{0, \dots, q - 1\}$ is a fundamental domain for
$\mathbb{Z} / q\mathbb{Z}$. -/
theorem isFundamentalDomain_stdBox {q : ℕ} (hq : 0 < q) :
    IsFundamentalDomain (AddSubgroup.zmultiples (q : ℤ)) (stdBox q : Set ℤ) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  intro x
  refine ⟨x % (q : ℤ), ⟨?_, ?_⟩, ?_⟩
  · simp [stdBox, Int.emod_nonneg x hq'.ne', Int.emod_lt_of_pos x hq']
  · rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨x / (q : ℤ), ?_⟩
    change (x / (q : ℤ)) * (q : ℤ) = x - x % (q : ℤ)
    linarith [Int.emod_add_mul_ediv x (q : ℤ)]
  · rintro ω ⟨hω, k, hk⟩
    simp only [Finset.coe_Ico, Set.mem_Ico, stdBox] at hω
    have hk' : k * (q : ℤ) = x - ω := hk
    have hx : x = ω + (q : ℤ) * k := by linarith
    rw [hx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hω.1 hω.2]

/-- For $q > 0$, $[q]^2$ is a fundamental domain for $(q\mathbb{Z}) \times (q\mathbb{Z})$ in
$\mathbb{Z}^2$. -/
theorem isFundamentalDomain_boxFundDom (q : ℕ+) :
    IsFundamentalDomain (boxLatticeSubgroup q) (boxFundDom q : Set (ℤ × ℤ)) := by
  intro x
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast q.pos
  have h1 := isFundamentalDomain_stdBox q.pos x.1
  have h2 := isFundamentalDomain_stdBox q.pos x.2
  refine ⟨(x.1 % (q : ℤ), x.2 % (q : ℤ)), ⟨?_, ?_⟩, ?_⟩
  · simp [boxFundDom, stdBox, Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq']
  · rw [mem_boxLatticeSubgroup_iff]
    refine ⟨?_, ?_⟩
    · refine ⟨x.1 / (q : ℤ), ?_⟩
      change x.1 - x.1 % (q : ℤ) = (q : ℤ) * (x.1 / (q : ℤ))
      linarith [Int.emod_add_mul_ediv x.1 (q : ℤ)]
    · refine ⟨x.2 / (q : ℤ), ?_⟩
      change x.2 - x.2 % (q : ℤ) = (q : ℤ) * (x.2 / (q : ℤ))
      linarith [Int.emod_add_mul_ediv x.2 (q : ℤ)]
  · rintro ⟨ω₁, ω₂⟩ ⟨hω, hmem⟩
    rw [mem_boxLatticeSubgroup_iff] at hmem
    rcases hmem with ⟨hd₁, hd₂⟩
    simp only [boxFundDom, Finset.coe_product, Set.mem_prod] at hω
    rcases hd₁ with ⟨k₁, hk₁⟩
    rcases hd₂ with ⟨k₂, hk₂⟩
    have hω₁ : ω₁ = x.1 % (q : ℤ) := by
      refine h1.unique ⟨hω.1, AddSubgroup.mem_zmultiples_iff.mpr ⟨k₁, ?_⟩⟩
        ⟨by simp [stdBox, Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'],
          AddSubgroup.mem_zmultiples_iff.mpr ⟨x.1 / (q : ℤ), ?_⟩⟩
      · change k₁ * (q : ℤ) = x.1 - ω₁
        rw [mul_comm, ← hk₁]
        rfl
      · change (x.1 / (q : ℤ)) * (q : ℤ) = x.1 - x.1 % (q : ℤ)
        linarith [Int.emod_add_mul_ediv x.1 (q : ℤ)]
    have hω₂ : ω₂ = x.2 % (q : ℤ) := by
      refine h2.unique ⟨hω.2, AddSubgroup.mem_zmultiples_iff.mpr ⟨k₂, ?_⟩⟩
        ⟨by simp [stdBox, Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'],
          AddSubgroup.mem_zmultiples_iff.mpr ⟨x.2 / (q : ℤ), ?_⟩⟩
      · change k₂ * (q : ℤ) = x.2 - ω₂
        rw [mul_comm, ← hk₂]
        rfl
      · change (x.2 / (q : ℤ)) * (q : ℤ) = x.2 - x.2 % (q : ℤ)
        linarith [Int.emod_add_mul_ediv x.2 (q : ℤ)]
    exact Prod.ext hω₁ hω₂

/-- Lemma 2.2 (`\label{period-extend}`, PTC for composition): if $g : G \to Y$ is $\Gamma$-periodic
and $F \circ a = g$ has a solution $a : G \to X$, then $F \circ a_{\mathrm{p}} = g$ also has a
$\Gamma$-periodic solution $a_{\mathrm{p}} : G \to X$. -/
theorem exists_periodic_comp_eq {G X Y : Type*} [AddCommGroup G]
    (Γ : AddSubgroup G) {g : G → Y} (hg : IsRelPeriodic Γ g)
    (F : X → Y) {a : G → X} (ha : F ∘ a = g) :
    ∃ ap : G → X, IsRelPeriodic Γ ap ∧ F ∘ ap = g := by
  obtain ⟨Ω, hΩ⟩ := exists_isFundamentalDomain Γ
  refine ⟨a ∘ fundDomProj hΩ, (comp_fundDomProj_unique hΩ a).1, ?_⟩
  have hcomp : F ∘ (a ∘ fundDomProj hΩ) = g ∘ fundDomProj hΩ := by
    rw [← Function.comp_assoc, ha]
  rw [hcomp]
  exact ((comp_fundDomProj_unique hΩ g).2.2 g hg (fun _ _ ↦ rfl)).symm

/-- Lattice-periodic specialization of Lemma 2.2. -/
theorem exists_isLatticePeriodicFun_comp_eq {G X Y : Type*} [AddCommGroup G]
    {g : G → Y} (hg : AddCommGroup.IsLatticePeriodicFun G g)
    (F : X → Y) {a : G → X} (ha : F ∘ a = g) :
    ∃ ap : G → X, AddCommGroup.IsLatticePeriodicFun G ap ∧ F ∘ ap = g := by
  rw [AddCommGroup.isLatticePeriodicFun_iff] at hg
  rcases hg with ⟨Γ, hΓ, hper⟩
  obtain ⟨ap, hap_per, hap_eq⟩ := exists_periodic_comp_eq Γ hper F ha
  exact ⟨ap, AddCommGroup.isLatticePeriodicFun_iff.mpr ⟨Γ, hΓ, hap_per⟩, hap_eq⟩

/-! ### 2. $\mathbb{Q}$-Linear Retraction Homomorphisms -/

/-- Existence of a $\mathbb{Q}$-linear retraction $\psi : \mathbb{R} \to \mathbb{Q}$ satisfying
$\psi(q) = q$ for all $q \in \mathbb{Q}$. -/
theorem exists_rat_retraction_real :
    ∃ ψ : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, ψ (q : ℝ) = q := by
  let ι : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hι : Function.Injective ι := Rat.cast_injective
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  exact ⟨LinearMap.linearProjOfIsCompl W ι hι hW,
    fun q ↦ LinearMap.linearProjOfIsCompl_apply_left W ι hι hW q⟩

/-- Existence of a $\mathbb{Q}$-linear retraction $\psi : \mathbb{C} \to \mathbb{Q}$ satisfying
$\psi(q) = q$ for all $q \in \mathbb{Q}$. -/
theorem exists_rat_retraction_complex :
    ∃ ψ : ℂ →ₗ[ℚ] ℚ, ∀ q : ℚ, ψ (q : ℂ) = q := by
  let ι : ℚ →ₗ[ℚ] ℂ := Algebra.linearMap ℚ ℂ
  have hι : Function.Injective ι := Rat.cast_injective
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  exact ⟨LinearMap.linearProjOfIsCompl W ι hι hW,
    fun q ↦ LinearMap.linearProjOfIsCompl_apply_left W ι hι hW q⟩

/-- Chosen $\mathbb{Q}$-linear retraction $\psi : \mathbb{R} \to \mathbb{Q}$. -/
noncomputable def ratRetractionReal : ℝ →ₗ[ℚ] ℚ :=
  exists_rat_retraction_real.choose

@[simp]
theorem ratRetractionReal_ratCast (q : ℚ) : ratRetractionReal (q : ℝ) = q :=
  exists_rat_retraction_real.choose_spec q

/-- Chosen $\mathbb{Q}$-linear retraction $\psi : \mathbb{C} \to \mathbb{Q}$. -/
noncomputable def ratRetractionComplex : ℂ →ₗ[ℚ] ℚ :=
  exists_rat_retraction_complex.choose

@[simp]
theorem ratRetractionComplex_ratCast (q : ℚ) : ratRetractionComplex (q : ℂ) = q :=
  exists_rat_retraction_complex.choose_spec q

/-! ### 3. Generalized Limit and Shift Projection -/

/-- Chosen dilation-invariant generalized limit functional
$\widetilde{\lim} : \ell^\infty(\mathbb{N}, \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def genLim : TauCeti.GeneralizedLimit :=
  TauCeti.GeneralizedLimit.exists_isDilationInvariant.choose

/-- `genLim` is dilation-invariant. -/
theorem genLim_isDilationInvariant : genLim.IsDilationInvariant :=
  TauCeti.GeneralizedLimit.exists_isDilationInvariant.choose_spec

/-- Liminf-limsup sandwich inequality for `genLim`. -/
theorem liminf_le_genLim_and_genLim_le_limsup (s : BoundedContinuousFunction ℕ ℝ) :
    Filter.liminf (⇑s) atTop ≤ genLim s ∧ genLim s ≤ Filter.limsup (⇑s) atTop :=
  ⟨genLim.liminf_le_apply s, genLim.apply_le_limsup s⟩

/-- Bounded sequence of Cesàro shift averages
$N \mapsto \frac{1}{N} \sum_{n=1}^N a(x + n v)$ (with $0 \mapsto a(x)$) in
$\mathbb{N} \to_{\mathrm{b}} \mathbb{R}$. -/
noncomputable def cesaroBCF {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ) (x : G) :
    BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun N : ℕ ↦ if N = 0 then a x else (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (x + n • v))
    (2 * ‖a‖) fun N M ↦ by
      have hbd : ∀ K : ℕ,
          ‖if K = 0 then a x else (K : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 K, a (x + n • v)‖ ≤ ‖a‖ := by
        intro K
        split_ifs with hK
        · exact norm_boundedFun_apply_le a x
        · have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
          rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hKR_pos.le)]
          calc
            (K : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 K, a (x + n • v)‖
              ≤ (K : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 K, ‖a (x + n • v)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hKR_pos.le)
            _ ≤ (K : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 K, ‖a‖ :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun n _ ↦ norm_boundedFun_apply_le a (x + n • v))
                  (inv_nonneg.mpr hKR_pos.le)
            _ = ‖a‖ := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                  ← mul_assoc, inv_mul_cancel₀ hKR_pos.ne', one_mul]
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbd N, hbd M])

@[simp]
lemma cesaroBCF_apply_zero {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ) (x : G) :
    cesaroBCF v a x 0 = a x := by
  simp [cesaroBCF]

lemma cesaroBCF_apply_of_ne_zero {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ)
    (x : G) {N : ℕ} (hN : N ≠ 0) :
    cesaroBCF v a x N = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (x + n • v) := by
  simp [cesaroBCF, hN]

private lemma cesaroBCF_add {G : Type*} [AddCommGroup G] (v : G)
    (a b : BoundedFun G ℝ) (x : G) :
    cesaroBCF v (a + b) x = cesaroBCF v a x + cesaroBCF v b x := by
  ext N
  by_cases hN : N = 0
  · subst hN; simp
  · simp [cesaroBCF_apply_of_ne_zero, hN, Finset.sum_add_distrib, mul_add]

private lemma cesaroBCF_smul {G : Type*} [AddCommGroup G] (v : G)
    (r : ℝ) (a : BoundedFun G ℝ) (x : G) :
    cesaroBCF v (r • a) x = r • cesaroBCF v a x := by
  ext N
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [cesaroBCF_apply_of_ne_zero _ _ _ hN, FunLike.coe_smul,
      Pi.smul_apply, lp.coeFn_smul, smul_eq_mul, ← Finset.mul_sum]
    ring

/-- The one-sided Cesàro shift-projection operator
$\pi_v : \ell^\infty(G, \mathbb{R}) \to_{\mathbb{R}} \ell^\infty(G, \mathbb{R})$, defined by
$(\pi_v a)(x) = \widetilde{\lim}_{N \to \infty} \frac{1}{N} \sum_{n=1}^N a(x + n v)$. -/
noncomputable def shiftProj {G : Type*} [AddCommGroup G] (v : G) :
    BoundedFun G ℝ →ₗ[ℝ] BoundedFun G ℝ where
  toFun a :=
    mkBoundedFun (fun x ↦ genLim (cesaroBCF v a x)) ‖a‖ fun x ↦ by
      have hnorm : ‖cesaroBCF v a x‖ ≤ ‖a‖ :=
        (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr fun N ↦ by
          by_cases hN : N = 0
          · subst hN
            rw [cesaroBCF_apply_zero]
            exact norm_boundedFun_apply_le a x
          · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
            rw [cesaroBCF_apply_of_ne_zero v a x hN, norm_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
            calc
              (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, a (x + n • v)‖
                ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, ‖a‖ :=
                  mul_le_mul_of_nonneg_left
                    ((norm_sum_le _ _).trans
                      (Finset.sum_le_sum fun n _ ↦ norm_boundedFun_apply_le a (x + n • v)))
                    (inv_nonneg.mpr hN_pos.le)
              _ = ‖a‖ := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                    ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      simpa [Real.norm_eq_abs] using (genLim.abs_apply_le_norm (cesaroBCF v a x)).trans hnorm
  map_add' a b := by ext x; simp [mkBoundedFun_apply, cesaroBCF_add, map_add]
  map_smul' r a := by ext x; simp [mkBoundedFun_apply, cesaroBCF_smul, map_smul]

lemma shiftProj_def {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ) :
    (shiftProj v a : G → ℝ) = fun x ↦ genLim (cesaroBCF v a x) := by
  ext x
  change (mkBoundedFun (fun x ↦ genLim (cesaroBCF v a x)) _ _ : G → ℝ) x = _
  rw [mkBoundedFun_apply]

@[simp, grind =]
lemma shiftProj_apply {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ) (x : G) :
    shiftProj v a x = genLim (cesaroBCF v a x) := by
  change (mkBoundedFun (fun x ↦ genLim (cesaroBCF v a x)) _ _ : G → ℝ) x = _
  rw [mkBoundedFun_apply]

/-- $\pi_v$ is a contraction on $\ell^\infty(G, \mathbb{R})$: $\|\pi_v a\| \le \|a\|$. -/
theorem norm_shiftProj_le {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ) :
    ‖shiftProj v a‖ ≤ ‖a‖ :=
  norm_mkBoundedFun_le _ (norm_nonneg a) _

/-- Pointwise lower bounds $c \le a(y)$ pass to $c \le (\pi_v a)(x)$. -/
theorem le_shiftProj_apply_of_forall_le {G : Type*} [AddCommGroup G]
    (v : G) {a : BoundedFun G ℝ} {c : ℝ} (hc : ∀ y : G, c ≤ a y) (x : G) :
    c ≤ shiftProj v a x := by
  rw [shiftProj_apply]
  refine genLim.le_apply_of_eventually_le <| Filter.Eventually.of_forall fun N ↦ ?_
  by_cases hN : N = 0
  · subst hN; simpa using hc x
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [cesaroBCF_apply_of_ne_zero v a x hN]
    calc
      c = (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, c := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (x + n • v) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦ hc (x + n • v)) (inv_nonneg.mpr hN_pos.le)

/-- Pointwise upper bounds $a(y) \le C$ pass to $(\pi_v a)(x) \le C$. -/
theorem shiftProj_apply_le_of_forall_le {G : Type*} [AddCommGroup G]
    (v : G) {a : BoundedFun G ℝ} {C : ℝ} (hC : ∀ y : G, a y ≤ C) (x : G) :
    shiftProj v a x ≤ C := by
  rw [shiftProj_apply]
  refine genLim.apply_le_of_eventually_le <| Filter.Eventually.of_forall fun N ↦ ?_
  by_cases hN : N = 0
  · subst hN; simpa using hC x
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [cesaroBCF_apply_of_ne_zero v a x hN]
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (x + n • v)
        ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, C :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦ hC (x + n • v)) (inv_nonneg.mpr hN_pos.le)
      _ = C := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- If $a$ is $v$-periodic, then $\pi_v a = a$. -/
theorem shiftProj_eq_self_of_isDirPeriodic {G : Type*} [AddCommGroup G]
    {v : G} {a : BoundedFun G ℝ} (ha : IsDirPeriodic v (a : G → ℝ)) :
    shiftProj v a = a := by
  ext x
  have hconst : cesaroBCF v a x = BoundedContinuousFunction.const ℕ (a x) := by
    ext N
    by_cases hN : N = 0
    · subst hN; simp
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      rw [cesaroBCF_apply_of_ne_zero v a x hN, BoundedContinuousFunction.const_apply]
      have hsum : ∑ n ∈ Finset.Icc 1 N, a (x + n • v) = (N : ℝ) * a x := by
        have hterm : ∀ n ∈ Finset.Icc 1 N, a (x + n • v) = a x :=
          fun n _ ↦ isDirPeriodic_iff.mp (ha.nsmul n) x
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hsum, inv_mul_cancel_left₀ hN_pos.ne']
  rw [shiftProj_apply, hconst, genLim.map_const]

/-- For $v = 0$, $\pi_0$ is the identity operator. -/
@[simp]
theorem shiftProj_zero {G : Type*} [AddCommGroup G] (a : BoundedFun G ℝ) :
    shiftProj (0 : G) a = a :=
  shiftProj_eq_self_of_isDirPeriodic (isDirPeriodic_zero _)

@[simp]
theorem shiftProj_constLp {G : Type*} [AddCommGroup G] (v : G) (c : ℝ) :
    shiftProj v (constLp G c) = constLp G c :=
  shiftProj_eq_self_of_isDirPeriodic (isDirPeriodic_iff.mpr fun _ ↦ by simp)

/-- Every image $\pi_v a$ is $v$-invariant: $(\pi_v a)(x + v) = (\pi_v a)(x)$. -/
theorem isDirPeriodic_shiftProj {G : Type*} [AddCommGroup G]
    (v : G) (a : BoundedFun G ℝ) :
    IsDirPeriodic v (shiftProj v a : G → ℝ) := by
  rw [isDirPeriodic_iff]
  intro x
  suffices h0 : genLim (cesaroBCF v a (x + v) - cesaroBCF v a x) = 0 by
    rw [map_sub, sub_eq_zero] at h0
    simpa [shiftProj_apply] using h0
  refine genLim.map_of_tendsto ?_
  have htend : Tendsto (fun N : ℕ ↦ (2 * ‖a‖) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * ‖a‖)
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hN0 : N ≠ 0 := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htel : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.Icc 1 M, a (x + v + n • v)) -
        (∑ n ∈ Finset.Icc 1 M, a (x + n • v)) =
        a (x + (M + 1) • v) - a (x + v) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [succ_nsmul, add_assoc]
    | succ k _ ih =>
        have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [h1, Finset.sum_insert hnot, Finset.sum_insert hnot]
        have hstep : x + v + (k + 1) • v = x + (k + 1 + 1) • v := by
          rw [succ_nsmul v (k + 1)]
          abel
        linarith [congrArg a hstep]
  simp only [FunLike.coe_sub, Pi.sub_apply,
    cesaroBCF_apply_of_ne_zero _ _ _ hN0, ← mul_sub, htel N hN1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hNR_pos), div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hNR_pos.le)
  calc
    |a (x + (N + 1) • v) - a (x + v)|
      ≤ ‖a (x + (N + 1) • v)‖ + ‖a (x + v)‖ := by
        simpa [Real.norm_eq_abs] using norm_sub_le (a (x + (N + 1) • v)) (a (x + v))
    _ ≤ ‖a‖ + ‖a‖ :=
        add_le_add (norm_boundedFun_apply_le a _) (norm_boundedFun_apply_le a _)
    _ = 2 * ‖a‖ := (two_mul ‖a‖).symm

/-- $\partial_v (\pi_v a) = 0$ on $\ell^\infty(G, \mathbb{R})$. -/
@[simp]
theorem diffOpLp_shiftProj_self {G : Type*} [AddCommGroup G]
    (v : G) (a : BoundedFun G ℝ) :
    diffOpLp v (shiftProj v a) = 0 :=
  diffOpLp_eq_zero_iff.mpr (isDirPeriodic_shiftProj v a)

/-- $\pi_v$ is idempotent: $\pi_v (\pi_v a) = \pi_v a$. -/
@[simp]
theorem shiftProj_idem {G : Type*} [AddCommGroup G] (v : G) (a : BoundedFun G ℝ) :
    shiftProj v (shiftProj v a) = shiftProj v a :=
  shiftProj_eq_self_of_isDirPeriodic (isDirPeriodic_shiftProj v a)

/-- $\pi_v$ commutes with argument shifts $S_w$. -/
theorem shiftProj_shiftLp {G : Type*} [AddCommGroup G]
    (v w : G) (a : BoundedFun G ℝ) :
    shiftProj v (shiftLp w a) = shiftLp w (shiftProj v a) := by
  ext x
  have hces : cesaroBCF v (shiftLp w a) x = cesaroBCF v a (x + w) := by
    ext N
    by_cases hN : N = 0
    · subst hN
      rw [cesaroBCF_apply_zero, cesaroBCF_apply_zero, shiftLp_apply]
    · simp only [cesaroBCF_apply_of_ne_zero _ _ _ hN, shiftLp_apply]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcomm : x + n • v + w = x + w + n • v := by abel
      rw [hcomm]
  rw [shiftProj_apply, shiftLp_apply, shiftProj_apply, hces]

/-- $\pi_v$ commutes with difference operators $\partial_w$. -/
theorem shiftProj_diffOpLp {G : Type*} [AddCommGroup G]
    (v w : G) (a : BoundedFun G ℝ) :
    shiftProj v (diffOpLp w a) = diffOpLp w (shiftProj v a) := by
  rw [diffOpLp_def, map_sub, shiftProj_shiftLp, diffOpLp_def]

/-- $\pi_v(\partial_v a) = 0$ for every $a \in \ell^\infty(G, \mathbb{R})$. -/
@[simp]
theorem shiftProj_diffOpLp_self {G : Type*} [AddCommGroup G]
    (v : G) (a : BoundedFun G ℝ) :
    shiftProj v (diffOpLp v a) = 0 := by
  rw [shiftProj_diffOpLp, diffOpLp_shiftProj_self]

/-- $\pi_v$ commutes with convolutions by finitely supported real functions
$f \in \ell^\infty(G, \mathbb{R})_{\mathrm{c}}$. -/
theorem shiftProj_convLp {G : Type*} [AddCommGroup G]
    (v : G) (f : G →₀ ℝ) (a : BoundedFun G ℝ) :
    shiftProj v (convLp f a) = convLp f (shiftProj v a) := by
  have hdecomp : ∀ b : BoundedFun G ℝ,
      convLp f b = ∑ y ∈ f.support, f y • shiftLp (-y) b := by
    intro b; ext x
    rw [convLp_apply]
    have hsum : ∀ s : Finset G, ∀ g : G → BoundedFun G ℝ,
        ((∑ y ∈ s, g y : BoundedFun G ℝ) x) = ∑ y ∈ s, (g y x) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          change ((g a + ∑ y ∈ s, g y : BoundedFun G ℝ) x) = _
          rw [lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
    rw [hsum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change f y * b (x - y) = (f y • shiftLp (-y) b) x
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, shiftLp_apply, sub_eq_add_neg]
  rw [hdecomp a, map_sum]
  have hrhs :
      (∑ y ∈ f.support, (shiftProj v) (f y • shiftLp (-y) a)) =
        ∑ y ∈ f.support, f y • shiftLp (-y) (shiftProj v a) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [LinearMap.map_smul, shiftProj_shiftLp]
  rw [hrhs, ← hdecomp (shiftProj v a)]

/-- $\pi_v$ preserves $w$-periodicity for every $w \in G$. -/
theorem IsDirPeriodic.shiftProj {G : Type*} [AddCommGroup G]
    {w : G} {a : BoundedFun G ℝ} (ha : IsDirPeriodic w (a : G → ℝ)) (v : G) :
    IsDirPeriodic w (Papers.arxiv_2505_06757.shiftProj v a : G → ℝ) := by
  rw [← diffOpLp_eq_zero_iff] at ha ⊢
  rw [← shiftProj_diffOpLp, ha, map_zero]

/-- $\pi_v$ preserves the subgroup $\ell^\infty(G, \mathbb{R})_{\mathrm{p}}$ of lattice-periodic
functions. -/
theorem shiftProj_mem_periodicSubgroup {G : Type*} [AddCommGroup G]
    (v : G) {a : BoundedFun G ℝ} (ha : a ∈ periodicSubgroup G ℝ) :
    shiftProj v a ∈ periodicSubgroup G ℝ := by
  rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff] at ha ⊢
  rcases ha with ⟨Γ, hΓ, hper⟩
  refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
  have hγ_per : IsDirPeriodic γ (a : G → ℝ) := isDirPeriodic_iff.mpr fun y ↦ hper y γ hγ
  exact (isDirPeriodic_iff.mp (hγ_per.shiftProj v)) x

end Papers.arxiv_2505_06757
