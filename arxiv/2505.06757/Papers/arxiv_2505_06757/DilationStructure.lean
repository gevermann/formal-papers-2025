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

public import Papers.arxiv_2505_06757.ShiftProjection
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dilation Lemma, Structure Theorems, and Rank-One Periodicity (`arXiv:2505.06757v1`)

This module formalizes Section 3 and Proposition 1.7 of Rachel Greenfeld and Terence Tao,
*Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`): the dilation operator
$\tau_r f$, Lemma 3.1 (Dilation Lemma), Theorem 3.2 (Structure Theorem), Proposition 1.7
(Periodicity of integer tilings in rank-one groups), Definition 3.3 (`StructuredSolution`,
`IndicatorStructuredSolution`),
Theorem 3.4 (Planar Structure Theorem and Slicing Lemma), and a
genuine indicator-function counterexample demonstrating that the primitive direction set $W$ is
pairwise linearly independent rather than jointly linearly independent. All declarations in this
module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.intToRealBoundedFun`, `cosetSlice`, `dilateFinsupp`: real embedding
  on $\ell^\infty(G, \mathbb{Z})$, coset slices $\mathbf{1}_{x + \langle w \rangle} f$, and
  dilation operators $\tau_r f$.
* `Papers.arxiv_2505_06757.dilation_lemma_homog_norm_bound`, `dilation_lemma_norm_bound`,
  `dilation_lemma`: Lemma 3.1 with uniform $\ell^\infty$-norm modulus dependence.
* `Papers.arxiv_2505_06757.sliceFinsupp`, `sliceSupport`, `structureDirections`,
  `structure_theorem`: Theorem 3.2.
* `Papers.arxiv_2505_06757.rankOne_integer_periodic_tiling`,
  `integerPeriodicTilingConjectureFor_int_prod`: Proposition 1.7.
* `Papers.arxiv_2505_06757.StructuredSolution`, `IndicatorStructuredSolution`,
  `exists_structuredSolution_rat`, `StructuredSolution.slicing_lemma`: Definition 3.3 and
  Theorem 3.4.
* `Papers.arxiv_2505_06757.counterexample_joint_linearIndependent_structuredSolution`:
  indicator-function structured solution witness whose direction set cannot be jointly
  $\mathbb{Z}$-linearly independent.

## Source correspondence

* `ptc_variants.tex:411-434`: `dilateFinsupp`,
  `dilation_lemma_homog_norm_bound`, `dilation_lemma_norm_bound`, `dilation_lemma`.
* `ptc_variants.tex:438-454`: `sliceFinsupp`, `sliceSupport`,
  `structureDirections`, `structure_theorem`.
* `ptc_variants.tex:286-287, 458-463`: `rankOne_integer_periodic_tiling`,
  `integerPeriodicTilingConjectureFor_int_prod`.
* `ptc_variants.tex:467-520`: `StructuredSolution`,
  `IndicatorStructuredSolution`, `exists_structuredSolution_rat`,
  `StructuredSolution.slicing_lemma`.

## Formalization notes

* Pairwise vs. joint linear independence in Theorem 3.2, Definition 3.3, and Theorem 3.4:
  `counterexample_joint_linearIndependent_structuredSolution`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2505_06757

/-! ### 1. Real Embeddings, Coset Slices, and Dilation Operators -/

/-- Canonical inclusion $\ell^\infty(G, \mathbb{Z}) \hookrightarrow \ell^\infty(G, \mathbb{R})$
obtained by composing Figure 1 inclusions $\mathbb{Z} \hookrightarrow \mathbb{Q} \hookrightarrow
\mathbb{R}$. -/
noncomputable def intToRealBoundedFun (G : Type*) : BoundedFun G ℤ →+ BoundedFun G ℝ :=
  (ratToRealBoundedFun G).comp (intToRatBoundedFun G)

lemma intToRealBoundedFun_def (G : Type*) (a : BoundedFun G ℤ) :
    (intToRealBoundedFun G a : G → ℝ) = fun x ↦ (a x : ℝ) := by ext x; simp [intToRealBoundedFun]

@[simp, grind =]
lemma intToRealBoundedFun_apply (G : Type*) (a : BoundedFun G ℤ) (x : G) :
    intToRealBoundedFun G a x = (a x : ℝ) := by simp [intToRealBoundedFun]

theorem intToRealBoundedFun_injective (G : Type*) : Function.Injective (intToRealBoundedFun G) :=
  (ratToRealBoundedFun_injective G).comp (intToRatBoundedFun_injective G)

theorem intToRealBoundedFun_mem_periodicSubgroup_iff {G : Type*} [AddCommGroup G]
    (a : BoundedFun G ℤ) :
    intToRealBoundedFun G a ∈ periodicSubgroup G ℝ ↔ a ∈ periodicSubgroup G ℤ := by
  simp only [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff,
    intToRealBoundedFun_apply]
  exact ⟨fun ⟨Γ, hΓ, h⟩ ↦ ⟨Γ, hΓ, fun x γ hγ ↦ Int.cast_injective (h x γ hγ)⟩,
    fun ⟨Γ, hΓ, h⟩ ↦ ⟨Γ, hΓ, fun x γ hγ ↦ congrArg Int.cast (h x γ hγ)⟩⟩

@[simp]
lemma intToRealBoundedFun_convLp {G : Type*} [AddCommGroup G] (f : G →₀ ℤ) (a : BoundedFun G ℤ) :
    intToRealBoundedFun G (convLp f a) =
      convLp (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) (intToRealBoundedFun G a) := by
  classical
  ext x; simp only [intToRealBoundedFun_apply, convLp_apply, Int.cast_sum, Int.cast_mul]
  exact (Finset.sum_subset Finsupp.support_mapRange fun y _ hy ↦ by
    have : (f y : ℝ) = 0 := by simpa using Finsupp.notMem_support_iff.mp hy
    rw [this, zero_mul]).symm

@[simp]
lemma intToRealBoundedFun_diffOpLp {G : Type*} [AddCommGroup G] (h : G) (a : BoundedFun G ℤ) :
    intToRealBoundedFun G (diffOpLp h a) = diffOpLp h (intToRealBoundedFun G a) := by ext x; simp

@[simp]
lemma intToRealBoundedFun_shiftLp {G : Type*} [AddCommGroup G] (h : G) (a : BoundedFun G ℤ) :
    intToRealBoundedFun G (shiftLp h a) = shiftLp h (intToRealBoundedFun G a) := by ext x; simp

@[simp]
lemma intToRealBoundedFun_constLp (G : Type*) (c : ℤ) :
    intToRealBoundedFun G (constLp G c) = constLp G (c : ℝ) := by ext x; simp

@[simp]
lemma intToRealBoundedFun_indicatorLp (G : Type*) (A : Set G) :
    intToRealBoundedFun G (indicatorLp G ℤ A) = indicatorLp G ℝ A := by
  classical ext x; by_cases hx : x ∈ A <;> simp [hx]

/-- Coset slice $\mathbf{1}_{x + \langle w \rangle} f$ of $f : G \to_0 R$ along the cyclic coset
$x + \langle w \rangle$. -/
noncomputable def cosetSlice {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : G →₀ R) (w x : G) : G →₀ R :=
  @Finsupp.filter G R _ (fun y : G ↦ ∃ k : ℤ, y - x = k • w) (Classical.decPred _) f

lemma cosetSlice_def {G R : Type*} [AddCommGroup G] [Semiring R] (f : G →₀ R) (w x : G) :
    cosetSlice f w x =
      @Finsupp.filter G R _ (fun y : G ↦ ∃ k : ℤ, y - x = k • w) (Classical.decPred _) f := by
  rfl

@[simp, grind =]
lemma cosetSlice_apply {G R : Type*} [AddCommGroup G] [Semiring R] (f : G →₀ R) (w x y : G) :
    cosetSlice f w x y = @ite R (∃ k : ℤ, y - x = k • w) (Classical.dec _) (f y) 0 := by
  classical
  rw [cosetSlice_def]; convert Finsupp.filter_apply (fun z : G ↦ ∃ k : ℤ, z - x = k • w) f y

lemma cosetSlice_mapRange {G R S : Type*} [AddCommGroup G] [Semiring R] [Semiring S]
    (φ : R → S) (hφ : φ 0 = 0) (f : G →₀ R) (w x : G) :
    cosetSlice (f.mapRange φ hφ) w x = (cosetSlice f w x).mapRange φ hφ := by
  classical
  ext y; simp only [cosetSlice_apply, Finsupp.mapRange_apply]; split_ifs <;> simp [hφ]

/-- Dilation operator $\tau_r f = \sum_x f(x) \mathbf{1}_{\{rx\}}$ for $r \in \mathbb{N}$
(`ptc_variants.tex:411-412`). -/
noncomputable def dilateFinsupp {G R : Type*} [AddCommGroup G] [Semiring R]
    (r : ℕ) (f : G →₀ R) : G →₀ R :=
  f.mapDomain (fun x ↦ r • x)

lemma dilateFinsupp_def {G R : Type*} [AddCommGroup G] [Semiring R] (r : ℕ) (f : G →₀ R) :
    dilateFinsupp r f = f.mapDomain (fun x ↦ r • x) := by rfl

@[simp]
lemma dilateFinsupp_zero_right {G R : Type*} [AddCommGroup G] [Semiring R] (r : ℕ) :
    dilateFinsupp r (0 : G →₀ R) = 0 := by simp [dilateFinsupp_def]

lemma dilateFinsupp_add_right {G R : Type*} [AddCommGroup G] [Semiring R]
    (r : ℕ) (f₁ f₂ : G →₀ R) :
    dilateFinsupp r (f₁ + f₂) = dilateFinsupp r f₁ + dilateFinsupp r f₂ := by
  simp [dilateFinsupp_def, Finsupp.mapDomain_add]

lemma dilateFinsupp_neg_right {G R : Type*} [AddCommGroup G] [Ring R] (r : ℕ) (f : G →₀ R) :
    dilateFinsupp r (-f) = -dilateFinsupp r f := eq_neg_of_add_eq_zero_left <| by
  rw [← dilateFinsupp_add_right, neg_add_cancel, dilateFinsupp_zero_right]

lemma dilateFinsupp_sub_right {G R : Type*} [AddCommGroup G] [Ring R] (r : ℕ) (f₁ f₂ : G →₀ R) :
    dilateFinsupp r (f₁ - f₂) = dilateFinsupp r f₁ - dilateFinsupp r f₂ := by
  rw [sub_eq_add_neg, dilateFinsupp_add_right, dilateFinsupp_neg_right, sub_eq_add_neg]

lemma dilateFinsupp_smul_right {G R : Type*} [AddCommGroup G] [CommSemiring R]
    (r : ℕ) (c : R) (f : G →₀ R) : dilateFinsupp r (c • f) = c • dilateFinsupp r f := by
  classical simp only [dilateFinsupp_def]; induction f using Finsupp.induction with
  | zero => simp | single_add x b g _ _ ih => simp [Finsupp.mapDomain_add, smul_add, ih]

@[simp]
lemma dilateFinsupp_single {G R : Type*} [AddCommGroup G] [Semiring R] (r : ℕ) (x : G) (c : R) :
    dilateFinsupp r (Finsupp.single x c) = Finsupp.single (r • x) c := by simp [dilateFinsupp_def]

@[simp]
lemma dilateFinsupp_one {G R : Type*} [AddCommGroup G] [Semiring R] (f : G →₀ R) :
    dilateFinsupp 1 f = f := by simp [dilateFinsupp_def]

lemma dilateFinsupp_mul {G R : Type*} [AddCommGroup G] [Semiring R] (r₁ r₂ : ℕ) (f : G →₀ R) :
    dilateFinsupp (r₁ * r₂) f = dilateFinsupp r₁ (dilateFinsupp r₂ f) := by
  simp only [dilateFinsupp_def, ← Finsupp.mapDomain_comp]
  congr 1; ext x; exact mul_nsmul' x r₁ r₂

lemma dilateFinsupp_mapRange {G R S : Type*} [AddCommGroup G] [Semiring R] [Semiring S]
    (φ : R →+ S) (r : ℕ) (f : G →₀ R) :
    (dilateFinsupp r f).mapRange φ φ.map_zero = dilateFinsupp r (f.mapRange φ φ.map_zero) := by
  classical
  induction f using Finsupp.induction with | zero => simp | single_add x b g _ _ ih =>
    simp [dilateFinsupp_add_right, Finsupp.mapRange_add (fun _ _ ↦ map_add φ _ _), ih]

lemma convFinsupp_dilateFinsupp {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (r : ℕ) (f : G →₀ R) (a : G → M) (x : G) :
    convFinsupp (dilateFinsupp r f) a x = ∑ y ∈ f.support, f y • a (x - r • y) := by
  rw [convFinsupp_apply, dilateFinsupp_def]
  exact Finsupp.sum_mapDomain_index_addMonoidHom (f := fun y : G ↦ r • y) (s := f) fun z ↦
    ⟨⟨fun c ↦ c • a (x - z), zero_smul R _⟩, fun c₁ c₂ ↦ add_smul c₁ c₂ _⟩

private lemma convFinsupp_delta0 {G R : Type*} [AddCommGroup G] [Semiring R] (h : G →₀ R)
    (x : G) : convFinsupp h (fun z ↦ @ite R (z = 0) (Classical.dec _) 1 0) x = h x := by
  classical rw [convFinsupp_apply]; by_cases hx : x ∈ h.support
  · rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [sub_ne_zero.mpr hy.symm]) (absurd hx ·)]
    simp
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact Finset.sum_eq_zero fun y hy ↦ by simp [sub_ne_zero.mpr fun hxy : x = y ↦ hx (hxy ▸ hy)]

lemma mulFinsupp_apply {G R : Type*} [AddCommGroup G] [Semiring R] (f₁ f₂ : G →₀ R) (x : G) :
    mulFinsupp f₁ f₂ x = ∑ u ∈ f₁.support, f₁ u * f₂ (x - u) := by
  classical
  have h := congrFun (convFinsupp_mulFinsupp f₁ f₂ fun z ↦ if z = 0 then (1 : R) else 0) x
  rw [convFinsupp_delta0] at h; rw [h, convFinsupp_apply]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [convFinsupp_delta0, smul_eq_mul]

private lemma mulFinsupp_eq_coeff_addMonoidAlgebra {G R : Type*} [AddCommGroup G] [Semiring R]
    (f₁ f₂ : G →₀ R) :
    mulFinsupp f₁ f₂ = (AddMonoidAlgebra.ofCoeff f₁ * AddMonoidAlgebra.ofCoeff f₂).coeff := by
  classical ext x; rw [mulFinsupp_apply, AddMonoidAlgebra.coeff_mul_apply_left,
    AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_ofCoeff]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [sub_eq_add_neg, add_comm x (-u)]

private lemma powFinsupp_eq_coeff_addMonoidAlgebra {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : G →₀ R) (n : ℕ) : powFinsupp f n = (AddMonoidAlgebra.ofCoeff f ^ n).coeff := by
  induction n with | zero => rw [powFinsupp_zero, pow_zero]; rfl | succ k ih =>
    rw [powFinsupp_succ, mulFinsupp_eq_coeff_addMonoidAlgebra, ih,
      AddMonoidAlgebra.ofCoeff_coeff, pow_succ']

lemma dilateFinsupp_mulFinsupp {G R : Type*} [AddCommGroup G] [Semiring R]
    (r : ℕ) (f₁ f₂ : G →₀ R) :
    dilateFinsupp r (mulFinsupp f₁ f₂) =
      mulFinsupp (dilateFinsupp r f₁) (dilateFinsupp r f₂) := by
  rw [mulFinsupp_eq_coeff_addMonoidAlgebra, mulFinsupp_eq_coeff_addMonoidAlgebra,
    dilateFinsupp_def, dilateFinsupp_def, dilateFinsupp_def]
  exact congrArg AddMonoidAlgebra.coeff <|
    (AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom r)).map_mul
      (AddMonoidAlgebra.ofCoeff f₁) (AddMonoidAlgebra.ofCoeff f₂)

lemma convLp_dilateFinsupp_apply {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (r : ℕ) (f : G →₀ R) (a : BoundedFun G R) (x : G) :
    convLp (dilateFinsupp r f) a x = ∑ y ∈ f.support, f y * a (x - r • y) := by
  simpa [convLp_apply, smul_eq_mul] using convFinsupp_dilateFinsupp r f (a : G → R) x

lemma norm_convLp_dilateFinsupp_apply_le {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (r : ℕ) (f : G →₀ R) (a : BoundedFun G R) (x : G) :
    ‖convLp (dilateFinsupp r f) a x‖ ≤ (∑ y ∈ f.support, ‖f y‖) * ‖a‖ := by
  rw [convLp_dilateFinsupp_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_boundedFun_apply_le a _) (norm_nonneg _)))

lemma norm_convLp_dilateFinsupp_le {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (r : ℕ) (f : G →₀ R) (a : BoundedFun G R) :
    ‖convLp (dilateFinsupp r f) a‖ ≤ (∑ y ∈ f.support, ‖f y‖) * ‖a‖ :=
  lp.norm_le_of_forall_le
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg a))
    (norm_convLp_dilateFinsupp_apply_le r f a)

lemma l1Norm_dilateFinsupp_le {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (r : ℕ) (f : G →₀ R) :
    ∑ z ∈ (dilateFinsupp r f).support, ‖dilateFinsupp r f z‖ ≤ ∑ y ∈ f.support, ‖f y‖ := by
  classical
  induction f using Finsupp.induction with | zero => simp | single_add y b g hy hb ih =>
    have htri (u v : G →₀ R) : ∑ z ∈ (u + v).support, ‖(u + v) z‖ ≤
        (∑ z ∈ u.support, ‖u z‖) + ∑ z ∈ v.support, ‖v z‖ := by
      have hsub (w : G →₀ R) (hs : w.support ⊆ u.support ∪ v.support) :
          ∑ z ∈ w.support, ‖w z‖ = ∑ z ∈ u.support ∪ v.support, ‖w z‖ :=
        Finset.sum_subset hs fun z _ hz ↦ by rw [Finsupp.notMem_support_iff.mp hz, norm_zero]
      rw [hsub u Finset.subset_union_left, hsub v Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun z _ ↦ norm_add_le (u z) (v z)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add
          fun _ _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hrhs : ∑ x ∈ (Finsupp.single y b + g).support, ‖(Finsupp.single y b + g) x‖ =
        ‖b‖ + ∑ x ∈ g.support, ‖g x‖ := by
      rw [Finsupp.support_single_add hy hb, Finset.sum_cons, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hy, add_zero]
      exact congrArg (‖b‖ + ·) <| Finset.sum_congr rfl fun x hx ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h : x = y ↦ hy (h ▸ hx)), zero_add]
    rw [dilateFinsupp_add_right, dilateFinsupp_single, hrhs]
    refine (htri _ _).trans ?_
    rw [Finsupp.support_single _ hb, Finset.sum_singleton, Finsupp.single_eq_same]; linarith

/-! ### 2. Lemma 3.1: Dilation Lemma -/

private lemma zmod_pow_prime (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) : c ^ p = c := by
  have hnat (n : ℕ) : (n : ZMod p) ^ p = (n : ZMod p) := by
    induction n with | zero => simp [hp.out.ne_zero] | succ k ih =>
      obtain ⟨_, hr⟩ := exists_add_pow_prime_eq hp.out (k : ZMod p) 1
      simp [Nat.cast_add, Nat.cast_one, hr, ih]
  rw [← ZMod.natCast_zmod_val c, hnat]

private lemma addMonoidAlgebra_zmod_pow_prime {G : Type*} [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] (x : AddMonoidAlgebra (ZMod p) G) :
    x ^ p = AddMonoidAlgebra.mapDomainRingHom (ZMod p) (nsmulAddMonoidHom p) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_pow hp.out.ne_zero, map_zero]
  | add x y ihx ihy =>
      obtain ⟨_, hr⟩ := exists_add_pow_prime_eq hp.out x y
      have hp0 : (p : AddMonoidAlgebra (ZMod p) G) = 0 := by
        rw [AddMonoidAlgebra.natCast_def, ZMod.natCast_self, AddMonoidAlgebra.single_zero]
      rw [hr, hp0, zero_mul, zero_mul, zero_mul, add_zero, map_add, ihx, ihy]
  | single m c =>
      rw [AddMonoidAlgebra.single_pow, zmod_pow_prime, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, nsmulAddMonoidHom_apply]

/-- Frobenius congruence modulo a prime $p$: $f^{*p} \equiv \tau_p f \pmod{p}$
(`ptc_variants.tex:421`). -/
theorem powFinsupp_mapRange_zmod_prime {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (f : G →₀ ℤ) :
    (powFinsupp f p).mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero =
      dilateFinsupp p (f.mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero) := by
  rw [powFinsupp_eq_coeff_addMonoidAlgebra, dilateFinsupp_def]
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have h1 : (AddMonoidAlgebra.ofCoeff f ^ p).coeff.mapRange Int.cast Int.cast_zero =
      (AddMonoidAlgebra.mapRingHom G φ (AddMonoidAlgebra.ofCoeff f ^ p)).coeff := rfl
  change _ = (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (nsmulAddMonoidHom p)
    (AddMonoidAlgebra.mapRingHom G φ (AddMonoidAlgebra.ofCoeff f))).coeff
  rw [h1, map_pow, addMonoidAlgebra_zmod_pow_prime]

private lemma convLp_powFinsupp_eq_zero {G : Type*} [AddCommGroup G]
    (f : G →₀ ℤ) {a : BoundedFun G ℤ} (ha : convLp f a = 0) :
    ∀ n : ℕ, 1 ≤ n → convLp (powFinsupp f n) a = 0 := fun n hn ↦ by
  induction n, hn using Nat.le_induction with
  | base =>
      rw [powFinsupp_succ, powFinsupp_zero, convLp_mulFinsupp,
        show convLp (Finsupp.single (0 : G) (1 : ℤ)) a = a by ext x; simp, ha]
  | succ k _ ih => rw [powFinsupp_succ, convLp_mulFinsupp, ih, convLp_zero_right]

private lemma convLp_dilateFinsupp_prime_eq_zero {G : Type*} [AddCommGroup G]
    (f : G →₀ ℤ) {a : BoundedFun G ℤ} (ha : convLp f a = 0)
    {p : ℕ} (hp : Nat.Prime p) (hlt : (∑ y ∈ f.support, ‖f y‖) * ‖a‖ < (p : ℝ)) :
    convLp (dilateFinsupp p f) a = 0 := by
  have : Fact p.Prime := ⟨hp⟩; ext x; rw [lp.coeFn_zero, Pi.zero_apply]
  let φ : ℤ →+ ZMod p := (Int.castRingHom (ZMod p)).toAddMonoidHom
  have hcast_conv (h : G →₀ ℤ) : ((convLp h a x : ℤ) : ZMod p) =
      convFinsupp (h.mapRange φ φ.map_zero) (fun z ↦ (a z : ZMod p)) x := by
    classical rw [convLp_apply, convFinsupp_apply, Int.cast_sum]
    refine (Finset.sum_congr rfl fun y _ ↦ Int.cast_mul (h y) (a (x - y))).trans ?_
    refine (Finset.sum_subset Finsupp.support_mapRange
        (f := fun y ↦ (h y : ZMod p) * (a (x - y) : ZMod p)) fun y _ hy ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun y _ ↦ by simp [φ, smul_eq_mul])
    have hy0 : (h y : ZMod p) = 0 := by simpa [Finsupp.notMem_support_iff, φ] using hy
    rw [hy0, zero_mul]
  have hmod : ((convLp (dilateFinsupp p f) a x : ℤ) : ZMod p) =
      ((convLp (powFinsupp f p) a x : ℤ) : ZMod p) := by
    rw [hcast_conv, hcast_conv, dilateFinsupp_mapRange φ]
    exact congrArg (fun g ↦ convFinsupp g (fun z ↦ (a z : ZMod p)) x)
      (powFinsupp_mapRange_zmod_prime p f).symm
  rw [convLp_powFinsupp_eq_zero f ha p hp.one_lt.le, lp.coeFn_zero, Pi.zero_apply, Int.cast_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  have hnat : (convLp (dilateFinsupp p f) a x).natAbs < p := by
    have hnorm :
        ‖convLp (dilateFinsupp p f) a x‖ = ((convLp (dilateFinsupp p f) a x).natAbs : ℝ) := by
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hnorm.symm.trans_lt ((norm_convLp_dilateFinsupp_apply_le p f a x).trans_lt hlt)
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hmod) hnat)

/-- Uniform-norm homogeneous Dilation Lemma (`ptc_variants.tex:420-425`): if
$f \in \ell^\infty(G, \mathbb{Z})_{\mathrm{c}}$ and $B \in \mathbb{R}$, then for sufficiently
divisible $q$, any $a \in \ell^\infty(G, \mathbb{Z})$ with $\|a\| \le B$ and $f * a = 0$ satisfies
$(\tau_r f) * a = 0$ for all $r \ge 1$ coprime to $q$. -/
theorem dilation_lemma_homog_norm_bound {G : Type*} [AddCommGroup G] (f : G →₀ ℤ) (B : ℝ) :
    EventuallyDivisible fun q ↦
      ∀ a : BoundedFun G ℤ, ‖a‖ ≤ B → convLp f a = 0 →
        ∀ r : ℕ, 1 ≤ r → Nat.Coprime r q → convLp (dilateFinsupp r f) a = 0 := by
  classical
  let N : ℕ := Nat.floor ((∑ y ∈ f.support, ‖f y‖) * max B 0) + 1
  rw [eventuallyDivisible_iff]
  refine ⟨((Finset.Icc 1 N).filter Nat.Prime).prod id,
    Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos,
    fun q _ hdvd a haB ha r hr hcop ↦ ?_⟩
  have hlist (L : List ℕ) : ∀ f₀ : G →₀ ℤ, convLp f₀ a = 0 →
      (∑ z ∈ f₀.support, ‖f₀ z‖) ≤ ∑ y ∈ f.support, ‖f y‖ →
      (∀ p ∈ L, Nat.Prime p ∧ N < p) → convLp (dilateFinsupp L.prod f₀) a = 0 := by
    induction L with | nil => intro f₀ hf₀ _ _; simpa using hf₀ | cons p tl ih =>
      intro f₀ hf₀ hl1 hL; obtain ⟨hp_prime, hp_gt⟩ := hL p (by simp)
      have hthresh : (∑ z ∈ f₀.support, ‖f₀ z‖) * ‖a‖ < (p : ℝ) :=
        ((mul_le_mul hl1 (haB.trans (le_max_left B 0)) (norm_nonneg a)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_lt
          (by simpa [N] using Nat.lt_floor_add_one ((∑ y ∈ f.support, ‖f y‖) * max B 0))).trans
          (by exact_mod_cast hp_gt)
      rw [List.prod_cons, mul_comm, dilateFinsupp_mul]
      exact ih (dilateFinsupp p f₀) (convLp_dilateFinsupp_prime_eq_zero f₀ hf₀ hp_prime hthresh)
        ((l1Norm_dilateFinsupp_le p f₀).trans hl1) fun q' hq' ↦ hL q' (by simp [hq'])
  rw [← Nat.prod_primeFactorsList (by omega : r ≠ 0)]
  refine hlist r.primeFactorsList f ha le_rfl fun p hp ↦ ⟨Nat.prime_of_mem_primeFactorsList hp,
    by_contra fun hle ↦ (Nat.prime_of_mem_primeFactorsList hp).not_dvd_one <|
      hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactorsList hp)
        ((Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primeFactorsList hp).one_lt.le, not_lt.mp hle⟩,
          Nat.prime_of_mem_primeFactorsList hp⟩)).trans hdvd)⟩

private lemma boundedFun_finset_sum_apply {G R ι : Type*} [NormedAddCommGroup R]
    (s : Finset ι) (F : ι → BoundedFun G R) (x : G) :
    (∑ i ∈ s, F i : BoundedFun G R) x = ∑ i ∈ s, F i x :=
  map_sum (⟨⟨(· x), rfl⟩, fun _ _ ↦ rfl⟩ : BoundedFun G R →+ R) F s

private noncomputable def foldShiftProj {G : Type*} [AddCommGroup G] :
    List G → (BoundedFun G ℝ →ₗ[ℝ] BoundedFun G ℝ)
  | [] => LinearMap.id
  | v :: vs => (shiftProj v).comp (foldShiftProj vs)

private lemma foldShiftProj_eq_self {G : Type*} [AddCommGroup G] {u : BoundedFun G ℝ}
    (vs : List G) (hper : ∀ v ∈ vs, IsDirPeriodic v (u : G → ℝ)) : foldShiftProj vs u = u := by
  induction vs with | nil => rfl | cons v vs ih =>
    rw [foldShiftProj, LinearMap.comp_apply, ih fun w hw ↦ hper w (by simp [hw]),
      shiftProj_eq_self_of_isDirPeriodic (hper v (by simp))]

private lemma foldShiftProj_diffOpLp {G : Type*} [AddCommGroup G]
    (vs : List G) (w : G) (b : BoundedFun G ℝ) :
    foldShiftProj vs (diffOpLp w b) = diffOpLp w (foldShiftProj vs b) := by
  induction vs with | nil => rfl | cons v vs ih => simp [foldShiftProj, ih, shiftProj_diffOpLp]

private lemma foldShiftProj_diffOpLp_eq_zero {G : Type*} [AddCommGroup G]
    (vs : List G) {w : G} (hw : w ∈ vs) (b : BoundedFun G ℝ) :
    foldShiftProj vs (diffOpLp w b) = 0 := by
  induction vs with | nil => simp at hw | cons v vs ih =>
    simp only [foldShiftProj, LinearMap.comp_apply]
    rcases List.mem_cons.mp hw with rfl | htl
    · rw [foldShiftProj_diffOpLp, shiftProj_diffOpLp_self]
    · rw [ih htl, map_zero]

/-- Uniform-norm inhomogeneous Dilation Lemma (`\label{dil}`, `ptc_variants.tex:417-434`):
for $f \in \ell^\infty(G, \mathbb{Z})_{\mathrm{c}}$,
$g \in \ell^\infty(G, \mathbb{Z})_{\mathrm{p}}$, and norm bound $B$, for sufficiently divisible
$q$, whenever $a \in \ell^\infty(G, \mathbb{Z})$ satisfies $\|a\| \le B$ and $f * a = g$, one
has $(\tau_r f) * a = g$ for all $r \ge 1$ with $r \equiv 1 \pmod{q}$. -/
theorem dilation_lemma_norm_bound {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (f : G →₀ ℤ) {g : BoundedFun G ℤ} (hg : g ∈ periodicSubgroup G ℤ) (B : ℝ) :
    EventuallyDivisible fun q ↦
      ∀ a : BoundedFun G ℤ, ‖a‖ ≤ B → convLp f a = g →
        ∀ r : ℕ, 1 ≤ r → r ≡ 1 [MOD q] → convLp (dilateFinsupp r f) a = g := by
  refine ((isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
    (mem_periodicSubgroup_iff.mp hg)).and (dilation_lemma_homog_norm_bound f (2 * max B 0))).mono
      fun q _ ⟨hgq, hhomq⟩ a haB ha r hr hmod ↦ ?_
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hr).mp hmod.symm
  have hr_eq : r = 1 + q * m := by omega
  have hcop : Nat.Coprime r q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, hr_eq, add_comm, Nat.gcd_mul_left_add_right,
      Nat.gcd_one_right]
  have hdiff_u (h : G) : diffOpLp (q • h) (convLp (dilateFinsupp r f - f) a) = 0 := by
    have hfa_diff : convLp f (diffOpLp (q • h) a) = 0 := by
      rw [← diffOpLp_convLp, ha, diffOpLp_eq_zero_iff.mpr (isDirPeriodic_iff.mpr fun x ↦ hgq x h)]
    rw [convLp_sub_left, map_sub, diffOpLp_convLp, diffOpLp_convLp,
      hhomq (diffOpLp (q • h) a) ((norm_diffOpLp_le (q • h) a).trans
        (mul_le_mul_of_nonneg_left (haB.trans (le_max_left B 0)) (by norm_num)))
        hfa_diff r hr hcop, hfa_diff, sub_zero]
  let u := intToRealBoundedFun G (convLp (dilateFinsupp r f - f) a)
  have hu_per (h : G) : IsDirPeriodic (q • h) (u : G → ℝ) := by
    rw [← diffOpLp_eq_zero_iff, ← intToRealBoundedFun_diffOpLp, hdiff_u h, map_zero]
  have hu_eq : u = ∑ y ∈ f.support,
      (f y : ℝ) • diffOpLp (-(q • (m • y))) (shiftLp (-y) (intToRealBoundedFun G a)) := by
    ext x; rw [boundedFun_finset_sum_apply]
    simp only [u, intToRealBoundedFun_apply, convLp_sub_left, lp.coeFn_sub, Pi.sub_apply]
    rw [convLp_dilateFinsupp_apply, convLp_apply]; push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show x - r • y = (x + (-(q • (m • y)))) + (-y) by
      rw [hr_eq, add_nsmul, one_nsmul, mul_nsmul', sub_add_eq_sub_sub, sub_eq_add_neg (x - y),
        sub_eq_add_neg x y, add_right_comm], sub_eq_add_neg x y]; simp; ring
  let vs : List G := f.support.toList.map fun y ↦ -(q • (m • y))
  have hfix : foldShiftProj vs u = u := foldShiftProj_eq_self vs fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨y, _, rfl⟩; exact (hu_per (m • y)).neg
  have hkill : foldShiftProj vs u = 0 := by
    rw [hu_eq, map_sum]; exact Finset.sum_eq_zero fun y hy ↦ by
      rw [LinearMap.map_smul, foldShiftProj_diffOpLp_eq_zero _
        (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩), smul_zero]
  have hconv0 := intToRealBoundedFun_injective G ((hfix.symm.trans hkill).trans (map_zero _).symm)
  rwa [convLp_sub_left, sub_eq_zero, ha] at hconv0

/-- Dilation Lemma (`\label{dil}`, `ptc_variants.tex:417-434`): if
$f \in \ell^\infty(G, \mathbb{Z})_{\mathrm{c}}$, $g \in \ell^\infty(G, \mathbb{Z})_{\mathrm{p}}$,
and $f * a = g$ for some $a \in \ell^\infty(G, \mathbb{Z})$, then for sufficiently divisible $q$,
$(\tau_r f) * a = g$ for all $r \ge 1$ with $r \equiv 1 \pmod{q}$. -/
theorem dilation_lemma {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (f : G →₀ ℤ) {g : BoundedFun G ℤ} (hg : g ∈ periodicSubgroup G ℤ)
    (a : BoundedFun G ℤ) (ha : convLp f a = g) :
    EventuallyDivisible fun q ↦
      ∀ r : ℕ, 1 ≤ r → r ≡ 1 [MOD q] → convLp (dilateFinsupp r f) a = g :=
  (dilation_lemma_norm_bound f hg ‖a‖).mono fun _ _ hq r hr hmod ↦ hq a le_rfl ha r hr hmod

/-! ### 3. Theorem 3.2: Structure Theorem -/

private lemma convLp_sum_left {G R ι : Type*} [AddCommGroup G] [NormedCommRing R]
    (s : Finset ι) (F : ι → G →₀ R) (a : BoundedFun G R) :
    convLp (∑ i ∈ s, F i) a = ∑ i ∈ s, convLp (F i) a :=
  map_sum (⟨⟨(convLp · a), convLp_zero_left a⟩, (convLp_add_left · · a)⟩ :
    (G →₀ R) →+ BoundedFun G R) F s

private lemma convLp_mapDomain_apply {G G' R : Type*} [AddCommGroup G'] [NormedCommRing R]
    (φ : G → G') (f : G →₀ R) (a : BoundedFun G' R) (x : G') :
    convLp (f.mapDomain φ) a x = ∑ y ∈ f.support, f y * a (x - φ y) := by
  rw [convLp_apply]
  exact Finsupp.sum_mapDomain_index_addMonoidHom (f := φ) (s := f) fun z ↦
    ⟨⟨fun c ↦ c * a (x - z), zero_mul _⟩, fun c₁ c₂ ↦ add_mul c₁ c₂ _⟩

private lemma eq_sub_sum_shiftProj_of_cesaro {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) (v : ι → G) (lhs g : BoundedFun G ℝ) (f : ι → BoundedFun G ℝ)
    (hpt : ∀ (r : ℕ) (x : G), lhs x = g x - ∑ i ∈ s, f i (x + r • v i)) :
    lhs = g - ∑ i ∈ s, shiftProj (v i) (f i) := by
  ext x; rw [lp.coeFn_sub, Pi.sub_apply, boundedFun_finset_sum_apply]
  have hseq : BoundedContinuousFunction.const ℕ (lhs x) =
      BoundedContinuousFunction.const ℕ (g x) - ∑ i ∈ s, cesaroBCF (v i) (f i) x := by
    ext N; rw [sub_apply, BoundedContinuousFunction.const_apply,
      BoundedContinuousFunction.const_apply, FunLike.coe_sum, Finset.sum_apply]
    by_cases hN : N = 0
    · subst hN; rw [Finset.sum_congr rfl fun i _ ↦ cesaroBCF_apply_zero _ _ _]
      have h0 := hpt 0 x; simp only [zero_smul, add_zero] at h0; linarith
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      rw [Finset.sum_congr rfl (fun i _ ↦ cesaroBCF_apply_of_ne_zero _ _ _ hN),
        ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl (fun r _ ↦
          show (∑ i ∈ s, f i (x + r • v i)) = g x - lhs x by linarith [hpt r x]),
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN_pos.ne', one_mul]; ring
  have hlim := congrArg genLim hseq
  rwa [genLim.map_const, map_sub, genLim.map_const, map_sum,
    Finset.sum_congr rfl fun i _ ↦ (shiftProj_apply (v i) (f i) x).symm] at hlim

private lemma natCard_nsmul_eq_zero_finite {H : Type*} [AddCommGroup H] [Finite H] (h : H) :
    Nat.card H • h = 0 := by
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := h)
  rw [Nat.card_eq_fintype_card, hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]

/-- Fiber slice $f_v = \mathbf{1}_{\{v\} \times H} f$ of $f : (\mathbb{Z}^d \times H) \to_0
\mathbb{Z}$ over $v \in \mathbb{Z}^d$ (`ptc_variants.tex:438`). -/
noncomputable def sliceFinsupp {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ)
    (v : Fin d → ℤ) : ((Fin d → ℤ) × H) →₀ ℤ :=
  @Finsupp.filter ((Fin d → ℤ) × H) ℤ _ (fun p ↦ p.1 = v) (Classical.decPred _) f

lemma sliceFinsupp_def {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ) (v : Fin d → ℤ) :
    (sliceFinsupp f v : ((Fin d → ℤ) × H) → ℤ) =
      fun p ↦ @ite ℤ (p.1 = v) (Classical.dec _) (f p) 0 := by
  ext p; rw [sliceFinsupp]
  convert Finsupp.filter_apply (fun q : (Fin d → ℤ) × H ↦ q.1 = v) f p

@[simp, grind =]
lemma sliceFinsupp_apply {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ) (v : Fin d → ℤ)
    (p : (Fin d → ℤ) × H) :
    sliceFinsupp f v p = @ite ℤ (p.1 = v) (Classical.dec _) (f p) 0 :=
  congrFun (sliceFinsupp_def f v) p

/-- Finite set $V \subseteq \mathbb{Z}^d$ of indices $v$ where $f_v \neq 0$
(`ptc_variants.tex:439`). -/
noncomputable def sliceSupport {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ) :
    Finset (Fin d → ℤ) := f.support.image Prod.fst

lemma mem_sliceSupport_iff {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ)
    (v : Fin d → ℤ) : v ∈ sliceSupport f ↔ sliceFinsupp f v ≠ 0 := by
  simp only [sliceSupport, Finset.mem_image, Finsupp.mem_support_iff, ne_eq]
  refine ⟨fun ⟨p, hp, hpe⟩ h0 ↦ hp (by simpa [← hpe] using congrArg (fun g : _ →₀ ℤ ↦ g p) h0),
    fun hne ↦ by_contra fun hnone ↦ hne (Finsupp.ext fun p ↦ ?_)⟩
  simp only [sliceFinsupp_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hp <;> [exact by_contra fun hf0 ↦ hnone ⟨p, hf0, hp⟩; rfl]

lemma sum_sliceFinsupp {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ) :
    ∑ v ∈ sliceSupport f, sliceFinsupp f v = f := by
  classical ext p; rw [Finset.sum_apply']
  by_cases hp : p ∈ f.support
  · have hp1 : p.1 ∈ sliceSupport f := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [Finset.sum_eq_single p.1 (fun _ _ hvp ↦ by simp [hvp.symm]) (absurd hp1 ·)]; simp
  · have hf0 : f p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hf0]; exact Finset.sum_eq_zero fun v _ ↦ by simp [hf0]

/-- Canonical finite set $W_{v_0}(f)$ of pairwise $\mathbb{Z}$-linearly independent primitive
directions in $\mathbb{Z}^d$ associated to $f$ and $v_0$ (`ptc_variants.tex:440`). -/
noncomputable def structureDirections {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ)
    (v₀ : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (sliceSupport f \ {v₀}).image fun v ↦ canonicalPrimitiveVec (v - v₀)

lemma structureDirections_def {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ)
    (v₀ : Fin d → ℤ) :
    structureDirections f v₀ =
      (sliceSupport f \ {v₀}).image fun v ↦ canonicalPrimitiveVec (v - v₀) := by rfl

theorem isIndepPrimitiveSet_structureDirections {d : ℕ} {H : Type*} (f : ((Fin d → ℤ) × H) →₀ ℤ)
    (v₀ : Fin d → ℤ) : IsIndepPrimitiveSet (structureDirections f v₀) := by
  have hne {v : Fin d → ℤ} (hv : v ∈ sliceSupport f \ {v₀}) : v - v₀ ≠ 0 :=
    sub_ne_zero.mpr (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv).2)
  rw [isIndepPrimitiveSet_iff, structureDirections_def]
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne' ↦ ?_⟩
  · rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact (isPrimitiveVec_canonicalPrimitiveVec (hne hv)).1
  · rcases Finset.mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
    exact linearIndependent_canonicalPrimitiveVec_of_ne (hne hv₁) (hne hv₂) hne'

theorem ne_zero_of_mem_structureDirections {d : ℕ} {H : Type*} {f : ((Fin d → ℤ) × H) →₀ ℤ}
    {v₀ w : Fin d → ℤ} (hw : w ∈ structureDirections f v₀) : w ≠ 0 :=
  (isPrimitiveVec_iff.mp
    ((isIndepPrimitiveSet_iff.mp (isIndepPrimitiveSet_structureDirections f v₀)).1 w hw)).1

private lemma dilateFinsupp_sum {G R ι : Type*} [AddCommGroup G] [Semiring R]
    (r : ℕ) (s : Finset ι) (F : ι → G →₀ R) :
    dilateFinsupp r (∑ i ∈ s, F i) = ∑ i ∈ s, dilateFinsupp r (F i) :=
  map_sum (⟨⟨dilateFinsupp r, dilateFinsupp_zero_right r⟩, dilateFinsupp_add_right r⟩ :
    (G →₀ R) →+ (G →₀ R)) F s

private lemma shiftLp_mem_periodicSubgroup {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) {g : BoundedFun G R} (hg : g ∈ periodicSubgroup G R) :
    shiftLp h g ∈ periodicSubgroup G R := by
  rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff] at hg ⊢
  obtain ⟨Γ, hΓ, hper⟩ := hg; exact ⟨Γ, hΓ, fun x γ hγ ↦ by
    rw [shiftLp_apply, shiftLp_apply, add_right_comm x γ h, hper (x + h) γ hγ]⟩

/-- Structure Theorem (`\label{structure-thm}`, `ptc_variants.tex:438-454`): for $G = \mathbb{Z}^d
\times H$ with $H$ finite abelian, $f \in \ell^\infty(G, \mathbb{Z})_{\mathrm{c}}$ and
$g \in \ell^\infty(G, \mathbb{Z})_{\mathrm{p}}$ with $f * a = g$, each slice convolution
$f_{v_0} * a$ decomposes as $g - \sum_{w \in W_{v_0}(f)} \varphi_{v_0, w}$ where each
$\varphi_{v_0, w} \in \ell^\infty(G, \mathbb{R})$ is $(q w, 0)$-periodic for sufficiently
divisible $q$. -/
theorem structure_theorem {d : ℕ} {H : Type*} [AddCommGroup H] [Finite H]
    (f : ((Fin d → ℤ) × H) →₀ ℤ) {g : BoundedFun ((Fin d → ℤ) × H) ℤ}
    (hg : g ∈ periodicSubgroup ((Fin d → ℤ) × H) ℤ)
    (a : BoundedFun ((Fin d → ℤ) × H) ℤ) (ha : convLp f a = g) (v₀ : Fin d → ℤ) :
    ∃ φ : (Fin d → ℤ) → BoundedFun ((Fin d → ℤ) × H) ℝ,
      (∀ w ∈ structureDirections f v₀,
        EventuallyDivisible fun q ↦
          IsDirPeriodic ((q • w, (0 : H)) : (Fin d → ℤ) × H)
            (φ w : (Fin d → ℤ) × H → ℝ)) ∧
      intToRealBoundedFun ((Fin d → ℤ) × H) (convLp (sliceFinsupp f v₀) a) =
        intToRealBoundedFun ((Fin d → ℤ) × H) g -
          ∑ w ∈ structureDirections f v₀, φ w := by
  classical
  let G := (Fin d → ℤ) × H; let t₀ : G := (v₀, 0)
  let f' : G →₀ ℤ := f.mapDomain (fun p ↦ p - t₀); let g' := shiftLp t₀ g
  have hfa' : convLp f' a = g' := by
    ext x; rw [convLp_mapDomain_apply, shiftLp_apply, ← ha, convLp_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [sub_sub_eq_add_sub, add_comm x t₀]
  obtain ⟨q₀, hq₀_pos, hq₀⟩ :=
    eventuallyDivisible_iff.mp (dilation_lemma f' (shiftLp_mem_periodicSubgroup t₀ hg) a hfa')
  have : Nonempty H := ⟨0⟩; let q : ℕ := q₀ * Nat.card H
  have hq_pos : 0 < q := Nat.mul_pos hq₀_pos Nat.card_pos
  have hqH (h : H) : q • h = 0 := by
    dsimp [q]; rw [mul_nsmul', natCard_nsmul_eq_zero_finite h, smul_zero]
  have hdil (r : ℕ) : convLp (dilateFinsupp (1 + q * r) f') a = g' :=
    hq₀ q₀ hq₀_pos dvd_rfl (1 + q * r) (by omega) <| (Nat.modEq_iff_dvd' (by omega)).mpr
      ⟨Nat.card H * r, by dsimp [q]; rw [Nat.add_sub_cancel_left, mul_assoc]⟩ |>.symm
  let fSlice' : (Fin d → ℤ) → (G →₀ ℤ) := fun v ↦ (sliceFinsupp f v).mapDomain (· - t₀)
  have hf'_sum : f' = ∑ v ∈ sliceSupport f, fSlice' v := by
    let φm : (G →₀ ℤ) →+ (G →₀ ℤ) :=
      ⟨⟨(·.mapDomain (· - t₀)), by simp⟩, fun _ _ ↦ Finsupp.mapDomain_add⟩
    change φm f = ∑ v ∈ sliceSupport f, φm (sliceFinsupp f v); rw [← map_sum, sum_sliceFinsupp]
  have hslice_eq (v : Fin d → ℤ) (r : ℕ) (x : G) :
      convLp (dilateFinsupp (1 + q * r) (fSlice' v)) a x =
        convLp (fSlice' v) a (x + r • (-(q • (v - v₀), (0 : H)))) := by
    rw [show dilateFinsupp (1 + q * r) (fSlice' v) =
        (sliceFinsupp f v).mapDomain (fun p ↦ (1 + q * r) • (p - t₀)) by
      dsimp only [fSlice']; rw [dilateFinsupp_def, ← Finsupp.mapDomain_comp]; rfl,
      convLp_mapDomain_apply]; dsimp only [fSlice']; rw [convLp_mapDomain_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_fst : p.1 = v := by_contra fun hne ↦ by
      have hp' := Finsupp.mem_support_iff.mp hp; rw [sliceFinsupp_apply] at hp'; simp [hne] at hp'
    have hpt : (1 + q * r) • (p - t₀) = (p - t₀) + r • (q • (v - v₀), (0 : H)) := Prod.ext
      (by change (1 + q * r) • (p.1 - v₀) = (p.1 - v₀) + r • (q • (v - v₀))
          rw [hp_fst, add_nsmul, one_nsmul, mul_comm q r, mul_nsmul'])
      (by change (1 + q * r) • (p.2 - 0) = (p.2 - 0) + r • (0 : H)
          rw [add_nsmul, one_nsmul, mul_comm q r, mul_nsmul', hqH])
    rw [show x - (1 + q * r) • (p - t₀) = (x + r • (-(q • (v - v₀), (0 : H)))) - (p - t₀) by
      rw [hpt, show (-(q • (v - v₀), (0 : H)) : G) = -((q • (v - v₀), (0 : H)) : G) from rfl,
        smul_neg]; abel]
  have hslice_v₀ (r : ℕ) :
      convLp (dilateFinsupp (1 + q * r) (fSlice' v₀)) a = convLp (fSlice' v₀) a := by
    ext x; rw [hslice_eq v₀ r x, show -(q • (v₀ - v₀), (0 : H)) = (0 : G) from
      Prod.ext (by simp) neg_zero, smul_zero, add_zero]
  have hf'_v₀ : f' = fSlice' v₀ + ∑ v ∈ sliceSupport f \ {v₀}, fSlice' v := by
    rw [hf'_sum]; by_cases hv₀ : v₀ ∈ sliceSupport f
    · rw [← Finset.add_sum_erase (sliceSupport f) fSlice' hv₀, Finset.erase_eq]
    · simp [fSlice', by_contra fun hne ↦ hv₀ ((mem_sliceSupport_iff f v₀).mpr hne),
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₀]
  have hpoint (r : ℕ) (x : G) : intToRealBoundedFun G (convLp (fSlice' v₀) a) x =
      intToRealBoundedFun G g' x - ∑ v ∈ sliceSupport f \ {v₀},
        intToRealBoundedFun G (convLp (fSlice' v) a) (x + r • (-(q • (v - v₀), (0 : H)))) := by
    have hr := congrArg (fun u : BoundedFun G ℤ ↦ (u x : ℝ)) (hdil r)
    rw [hf'_v₀, dilateFinsupp_add_right, dilateFinsupp_sum, convLp_add_left, convLp_sum_left,
      lp.coeFn_add, Pi.add_apply, boundedFun_finset_sum_apply, hslice_v₀ r, Int.cast_add,
      Int.cast_sum, Finset.sum_congr rfl fun v _ ↦ congrArg (Int.cast : ℤ → ℝ) (hslice_eq v r x)]
      at hr
    simp only [intToRealBoundedFun_apply]; linarith
  have hshift_back := congrArg (shiftLp (-t₀))
    (eq_sub_sum_shiftProj_of_cesaro (sliceSupport f \ {v₀}) (fun v ↦ -(q • (v - v₀), (0 : H)))
      (intToRealBoundedFun G (convLp (fSlice' v₀) a)) (intToRealBoundedFun G g')
      (fun v ↦ intToRealBoundedFun G (convLp (fSlice' v) a)) hpoint)
  have hlhs_back : shiftLp (-t₀) (intToRealBoundedFun G (convLp (fSlice' v₀) a)) =
      intToRealBoundedFun G (convLp (sliceFinsupp f v₀) a) := by
    ext x; simp only [shiftLp_apply, intToRealBoundedFun_apply, fSlice']
    rw [convLp_mapDomain_apply, convLp_apply]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
  rw [hlhs_back, map_sub, show shiftLp (-t₀) (intToRealBoundedFun G g') = intToRealBoundedFun G g
    from by ext x; simp [g'], map_sum] at hshift_back
  let ψ : (Fin d → ℤ) → BoundedFun G ℝ := fun v ↦ shiftLp (-t₀)
    (shiftProj (-(q • (v - v₀), (0 : H))) (intToRealBoundedFun G (convLp (fSlice' v) a)))
  let φ : (Fin d → ℤ) → BoundedFun G ℝ := fun w ↦
    ∑ v ∈ (sliceSupport f \ {v₀}).filter (fun v ↦ canonicalPrimitiveVec (v - v₀) = w), ψ v
  refine ⟨φ, fun w _ ↦ ?_, ?_⟩
  · refine (EventuallyDivisible.forall_finset _ fun v hv ↦ ?_).mono fun m _ hm ↦
      isDirPeriodic_iff.mpr fun x ↦ by
        simp only [φ, boundedFun_finset_sum_apply]
        exact Finset.sum_congr rfl fun v hv ↦ (isDirPeriodic_iff.mp (hm v hv)) x
    have hv_mem := Finset.mem_filter.mp hv
    obtain ⟨_, hc_ne, hvc⟩ := isPrimitiveVec_canonicalPrimitiveVec
      (sub_ne_zero.mpr (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv_mem.1).2))
    rw [hv_mem.2] at hvc; let c := (coeffVec (v - v₀)).natAbs
    have hψ_per : IsDirPeriodic ((q • (v - v₀), (0 : H)) : G) (ψ v : G → ℝ) :=
      isDirPeriodic_iff.mpr fun x ↦ by
        have hbv := (isDirPeriodic_shiftProj (-(q • (v - v₀), (0 : H)))
          (intToRealBoundedFun G (convLp (fSlice' v) a))).neg
        rw [neg_neg, isDirPeriodic_iff] at hbv
        rw [shiftLp_apply, shiftLp_apply, add_right_comm x _ (-t₀)]; exact hbv (x + (-t₀))
    have hqw_per : IsDirPeriodic (((q * c) • w, (0 : H)) : G) (ψ v : G → ℝ) := by
      have hsc : ((q * c : ℕ) : ℤ) = (coeffVec (v - v₀)).sign * (q : ℤ) * coeffVec (v - v₀) := by
        push_cast
        rcases Int.natAbs_eq (coeffVec (v - v₀)) with h | h
        · rw [← h, Int.sign_eq_one_of_pos (by omega)]; ring
        · rw [show (c : ℤ) = -coeffVec (v - v₀) by omega,
            Int.sign_eq_neg_one_of_neg (by omega)]; ring
      have heq : (q * c) • w = (coeffVec (v - v₀)).sign • (q • (v - v₀)) := by
        rw [← Nat.cast_smul_eq_nsmul ℤ, hsc, mul_smul, mul_smul, ← hvc, Nat.cast_smul_eq_nsmul ℤ]
      exact (Prod.ext heq (by simp) : (((q * c) • w, (0 : H)) : G) =
        (coeffVec (v - v₀)).sign • ((q • (v - v₀), (0 : H)) : G)) ▸ hψ_per.zsmul _
    exact eventuallyDivisible_iff.mpr ⟨q * c, Nat.mul_pos hq_pos (Int.natAbs_pos.mpr hc_ne),
      fun m _ ⟨k, hk⟩ ↦ (Prod.ext (by simp [hk]; ring) (by simp) :
        ((m • w, (0 : H)) : G) = k • ((q * c) • w, (0 : H))) ▸ hqw_per.nsmul k⟩
  · rw [hshift_back]; congr 1; rw [structureDirections_def]; symm
    exact Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem _ hv) ψ

/-! ### 4. Proposition 1.7: Periodicity of Integer Tilings in Rank-One Groups -/

private noncomputable def compAddEquivBoundedFun {G G' R : Type*} [AddCommGroup G]
    [AddCommGroup G'] [NormedAddCommGroup R] (e : G ≃+ G') (a : BoundedFun G' R) :
    BoundedFun G R :=
  mkBoundedFun (fun x ↦ a (e x)) ‖a‖ (fun x ↦ norm_boundedFun_apply_le a (e x))

private lemma compAddEquivBoundedFun_apply {G G' R : Type*} [AddCommGroup G] [AddCommGroup G']
    [NormedAddCommGroup R] (e : G ≃+ G') (a : BoundedFun G' R) (x : G) :
    compAddEquivBoundedFun e a x = a (e x) := mkBoundedFun_apply _ _ _ x

private lemma compAddEquivBoundedFun_comp_symm {G G' R : Type*} [AddCommGroup G] [AddCommGroup G']
    [NormedAddCommGroup R] (e : G ≃+ G') (a : BoundedFun G R) :
    compAddEquivBoundedFun e (compAddEquivBoundedFun e.symm a) = a := by
  ext p; simp [compAddEquivBoundedFun_apply]

private lemma compAddEquivBoundedFun_mem_periodicSubgroup {G G' R : Type*} [AddCommGroup G]
    [AddCommGroup G'] [NormedAddCommGroup R] (e : G ≃+ G') {a : BoundedFun G' R}
    (ha : a ∈ periodicSubgroup G' R) : compAddEquivBoundedFun e a ∈ periodicSubgroup G R := by
  rw [mem_periodicSubgroup_iff, show (compAddEquivBoundedFun e a : G → R) = (a : G' → R) ∘ e from
    funext fun x ↦ compAddEquivBoundedFun_apply e a x]
  exact (mem_periodicSubgroup_iff.mp ha).comp_addEquiv e

private lemma convLp_mapDomain_addEquiv {G G' R : Type*} [AddCommGroup G] [AddCommGroup G']
    [NormedCommRing R] (e : G ≃+ G') (f : G →₀ R) (a : BoundedFun G' R) :
    convLp (f.mapDomain e) a =
      compAddEquivBoundedFun e.symm (convLp f (compAddEquivBoundedFun e a)) := by
  ext x; rw [convLp_mapDomain_apply, compAddEquivBoundedFun_apply, convLp_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [compAddEquivBoundedFun_apply, map_sub, e.apply_symm_apply]

private def intProdAddEquiv (H : Type*) [AddCommGroup H] : (ℤ × H) ≃+ ((Fin 1 → ℤ) × H) where
  toFun p := (fun _ ↦ p.1, p.2)
  invFun q := (q.1 0, q.2)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]) rfl
  map_add' _ _ := Prod.ext (funext fun _ ↦ rfl) rfl

private lemma isPrimitiveVec_fin1 {w : Fin 1 → ℤ} (hw : IsPrimitiveVec w) :
    w = (fun _ ↦ (1 : ℤ)) ∨ w = (fun _ ↦ (-1 : ℤ)) := by
  obtain ⟨hne, hno⟩ := isPrimitiveVec_iff.mp hw
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0)
  by_cases h1 : (w 0).natAbs = 1
  · rcases Int.natAbs_eq (w 0) with hpos | _ <;>
      [exact Or.inl (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, hpos, h1]; rfl);
       exact Or.inr (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; omega)]
  · exfalso; refine hno ⟨(w 0).natAbs, by omega, fun _ ↦ if 0 ≤ w 0 then (1 : ℤ) else -1,
      funext fun i ↦ ?_⟩; rw [Fin.fin_one_eq_zero i]
    change w 0 = ((w 0).natAbs : ℤ) * (if 0 ≤ w 0 then (1 : ℤ) else -1); split_ifs <;> omega

/-- Proposition 1.7 (`\label{ptc-1d}`, `ptc_variants.tex:286-287, 458-463`): for any finite
abelian group $H$, $f \in \ell^\infty(\mathbb{Z} \times H, \mathbb{Z})_{\mathrm{c}}$, and
$g \in \ell^\infty(\mathbb{Z} \times H, \mathbb{Z})_{\mathrm{p}}$, if $f * a = g$ admits a
solution $a \in \ell^\infty(\mathbb{Z} \times H, \mathbb{Z})$, then it also admits a
lattice-periodic solution $a_{\mathrm{p}} \in \ell^\infty(\mathbb{Z} \times H,
\mathbb{Z})_{\mathrm{p}}$. -/
theorem rankOne_integer_periodic_tiling {H : Type*} [AddCommGroup H] [Finite H]
    (f : (ℤ × H) →₀ ℤ) {g : BoundedFun (ℤ × H) ℤ} (hg : g ∈ periodicSubgroup (ℤ × H) ℤ)
    (a : BoundedFun (ℤ × H) ℤ) (ha : convLp f a = g) :
    ∃ ap : BoundedFun (ℤ × H) ℤ, ap ∈ periodicSubgroup (ℤ × H) ℤ ∧ convLp f ap = g := by
  classical
  let e := intProdAddEquiv H; let G₁ := (Fin 1 → ℤ) × H; let f₁ : G₁ →₀ ℤ := f.mapDomain e
  let g₁ := compAddEquivBoundedFun e.symm g; let a₁ := compAddEquivBoundedFun e.symm a
  have hfa₁ : convLp f₁ a₁ = g₁ := by
    rw [convLp_mapDomain_addEquiv e f a₁, compAddEquivBoundedFun_comp_symm, ha]
  have hg₁ : g₁ ∈ periodicSubgroup G₁ ℤ := compAddEquivBoundedFun_mem_periodicSubgroup e.symm hg
  let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hslice_ed : ∀ v₀ ∈ sliceSupport f₁, EventuallyDivisible fun q ↦
      IsDirPeriodic ((q • e₁, (0 : H)) : G₁) (convLp (sliceFinsupp f₁ v₀) a₁ : G₁ → ℤ) := by
    intro v₀ _; obtain ⟨φ, hφ_per, hdecomp⟩ := structure_theorem f₁ hg₁ a₁ hfa₁ v₀
    have hW_ed : EventuallyDivisible fun q ↦ ∀ w ∈ structureDirections f₁ v₀,
        IsDirPeriodic ((q • e₁, (0 : H)) : G₁) (φ w : G₁ → ℝ) :=
      EventuallyDivisible.forall_finset _ fun w hw ↦ (hφ_per w hw).mono fun q _ hqw ↦ by
        rcases isPrimitiveVec_fin1
          ((isIndepPrimitiveSet_iff.mp (isIndepPrimitiveSet_structureDirections f₁ v₀)).1 w hw)
          with rfl | rfl
        · exact hqw
        · exact (Prod.ext (funext fun _ ↦ by simp [e₁]) neg_zero.symm :
            ((q • e₁, (0 : H)) : G₁) = -((q • (fun _ : Fin 1 ↦ (-1 : ℤ)), (0 : H)) : G₁)) ▸
            hqw.neg
    refine ((isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
        (mem_periodicSubgroup_iff.mp hg₁)).and hW_ed).mono
      fun q _ ⟨hqg, hqW⟩ ↦ isDirPeriodic_iff.mpr fun x ↦ ?_
    have hr := congrArg (fun u : BoundedFun G₁ ℝ ↦ u (x + (q • e₁, (0 : H))) - u x) hdecomp
    have hgx : g₁ (x + (q • e₁, (0 : H))) = g₁ x := by
      rw [show (q • e₁, (0 : H)) = q • ((e₁, (0 : H)) : G₁) from Prod.ext rfl (smul_zero q).symm,
        hqg x (e₁, 0)]
    have hsumx : (∑ w ∈ structureDirections f₁ v₀, φ w) (x + (q • e₁, (0 : H))) =
        (∑ w ∈ structureDirections f₁ v₀, φ w) x := by
      rw [boundedFun_finset_sum_apply, boundedFun_finset_sum_apply]
      exact Finset.sum_congr rfl fun w hw ↦ (isDirPeriodic_iff.mp (hqW w hw)) x
    simp only [lp.coeFn_sub, Pi.sub_apply, hsumx, intToRealBoundedFun_apply, hgx] at hr
    exact Int.cast_injective (sub_eq_zero.mp (hr.trans (sub_self _)))
  obtain ⟨q, hq, hq_all⟩ :=
    eventuallyDivisible_iff.mp (EventuallyDivisible.forall_finset (sliceSupport f₁) hslice_ed)
  have hq_per := hq_all q hq dvd_rfl; have : Fintype H := Fintype.ofFinite H
  have hslice_eval (b : BoundedFun (ℤ × H) ℤ) (v₀ : Fin 1 → ℤ) (j : ℤ) (h : H) :
      convLp (sliceFinsupp f₁ v₀) (compAddEquivBoundedFun e.symm b) ((fun _ : Fin 1 ↦ j), h) =
        ∑ h' : H, f (v₀ 0, h') * b (j - v₀ 0, h - h') := by
    rw [convLp_apply, Finset.sum_subset (s₂ := ({v₀} : Finset (Fin 1 → ℤ)) ×ˢ Finset.univ)
        (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (by_contra fun hne ↦ by
          have hp' := Finsupp.mem_support_iff.mp hp
          rw [sliceFinsupp_apply] at hp'; simp [hne] at hp'), Finset.mem_univ _⟩)
        fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, zero_mul],
      Finset.sum_product, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    have hev : e (v₀ 0, h') = (v₀, h') :=
      Prod.ext (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl) rfl
    have hfval : sliceFinsupp f₁ v₀ (v₀, h') = f (v₀ 0, h') := by
      rw [sliceFinsupp_apply]; split_ifs with hne
      · rw [← hev]; exact Finsupp.mapDomain_apply_of_injective e.injective f (v₀ 0, h')
      · exact absurd rfl hne
    rw [hfval, compAddEquivBoundedFun_apply]; congr 2
  let V := sliceSupport f₁; let ã : ℤ → (H → ℤ) := fun j h ↦ a (j, h)
  let F : (H → ℤ) → (V → H → ℤ) := fun u v₀ h ↦ ∑ h' : H, f (v₀.1 0, h') * u (h - h')
  have hF_per : IsRelPeriodic (AddSubgroup.zmultiples (q : ℤ)) (F ∘ ã) := by
    rw [isRelPeriodic_iff]; intro j γ hγ; obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hγ
    funext v₀ h; dsimp only [Function.comp_apply, F, ã]
    have h1 := hslice_eval a v₀.1 (j + m • (q : ℤ) + v₀.1 0) h
    have h2 := hslice_eval a v₀.1 (j + v₀.1 0) h; rw [add_sub_cancel_right] at h1 h2
    have hperv := isDirPeriodic_iff.mp ((hq_per v₀.1 v₀.2).zsmul m)
    have hshift : ((fun _ : Fin 1 ↦ j + v₀.1 0, h) : G₁) + m • ((q • e₁, (0 : H)) : G₁) =
        ((fun _ : Fin 1 ↦ j + m • (q : ℤ) + v₀.1 0), h) :=
      Prod.ext (funext fun _ ↦ by simp [e₁]; ring) (by simp)
    dsimp only [a₁] at hperv; rw [← h1, ← h2, ← hshift]
    exact hperv ((fun _ : Fin 1 ↦ j + v₀.1 0), h)
  obtain ⟨ãp, hãp_per, hãp_eq⟩ :=
    exists_periodic_comp_eq (AddSubgroup.zmultiples (q : ℤ)) hF_per F rfl
  let hΩ := isFundamentalDomain_stdBox hq
  let D : Finset (ℤ × H) := stdBox q ×ˢ (Finset.univ : Finset H)
  have hmemD (j : ℤ) (h : H) : (fundDomProj hΩ j, h) ∈ D :=
    Finset.mem_product.mpr ⟨Finset.mem_coe.mp (fundDomProj_mem hΩ j), Finset.mem_univ _⟩
  let ap : BoundedFun (ℤ × H) ℤ :=
    mkBoundedFun (fun p : ℤ × H ↦ ãp p.1 p.2) (∑ p ∈ D, ‖ãp p.1 p.2‖) fun p ↦ by
      have hval : ãp p.1 = ãp (fundDomProj hΩ p.1) := by
        simpa [add_sub_cancel] using (isRelPeriodic_iff.mp hãp_per) (fundDomProj hΩ p.1)
          (p.1 - fundDomProj hΩ p.1) (sub_fundDomProj_mem hΩ p.1)
      rw [hval]; exact Finset.single_le_sum (f := fun r : ℤ × H ↦ ‖ãp r.1 r.2‖)
        (a := (fundDomProj hΩ p.1, p.2)) (fun _ _ ↦ norm_nonneg _) (hmemD p.1 p.2)
  refine ⟨ap, ?_, ?_⟩
  · rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff]
    let Γ : AddSubgroup (ℤ × H) := (AddSubgroup.zmultiples (q : ℤ)).prod (⊥ : AddSubgroup H)
    have : Finite ((ℤ × H) ⧸ Γ) :=
      Finite.of_surjective (fun p : D ↦ (p.1 : (ℤ × H) ⧸ Γ)) fun z ↦ by
        obtain ⟨⟨j, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
        exact ⟨⟨(fundDomProj hΩ j, h), hmemD j h⟩, QuotientAddGroup.eq.mpr
          ⟨by simpa [neg_add_eq_sub] using sub_fundDomProj_mem hΩ j, by simp⟩⟩
    refine ⟨Γ, AddSubgroup.finiteIndex_of_finite_quotient, fun x γ hγ ↦ ?_⟩
    simp only [ap, mkBoundedFun_apply, Prod.fst_add, Prod.snd_add, AddSubgroup.mem_bot.mp hγ.2,
      add_zero]
    exact congrFun ((isRelPeriodic_iff.mp hãp_per) x.1 γ.1 hγ.1) x.2
  · ext ⟨j, h⟩
    have hconv_eq (b : BoundedFun (ℤ × H) ℤ) : convLp f b (j, h) = ∑ v₀ ∈ sliceSupport f₁,
        convLp (sliceFinsupp f₁ v₀) (compAddEquivBoundedFun e.symm b)
          ((fun _ : Fin 1 ↦ j), h) := by
      have h1 := congrArg (fun u : BoundedFun G₁ ℤ ↦ u (e (j, h)))
        (convLp_mapDomain_addEquiv e f (compAddEquivBoundedFun e.symm b))
      rw [compAddEquivBoundedFun_comp_symm, compAddEquivBoundedFun_apply,
        e.symm_apply_apply] at h1
      change convLp f₁ (compAddEquivBoundedFun e.symm b) ((fun _ : Fin 1 ↦ j), h) = _ at h1
      conv_lhs => rw [← h1, ← sum_sliceFinsupp f₁, convLp_sum_left]
      exact boundedFun_finset_sum_apply (sliceSupport f₁) _ ((fun _ : Fin 1 ↦ j), h)
    rw [hconv_eq ap, ← ha, hconv_eq a]; refine Finset.sum_congr rfl fun v₀ hv₀ ↦ ?_
    rw [hslice_eval ap v₀ j h, hslice_eval a v₀ j h]; simp only [ap, mkBoundedFun_apply]
    exact congrFun (congrFun (congrFun hãp_eq (j - v₀ 0)) ⟨v₀, hv₀⟩) h

/-- Proposition 1.7 (`\label{ptc-1d}`, `ptc_variants.tex:286-287`): the bounded integer periodic
tiling conjecture holds unconditionally for $\mathbb{Z} \times H$ whenever $H$ is finite
abelian. -/
theorem integerPeriodicTilingConjectureFor_int_prod (H : Type*) [AddCommGroup H] [Finite H] :
    AddCommGroup.IntegerPeriodicTilingConjectureFor (ℤ × H) := by
  rw [integerPeriodicTilingConjectureFor_iff_convLp]
  exact fun f g hg ⟨a, ha⟩ ↦ rankOne_integer_periodic_tiling f hg a ha

/-! ### 5. Definition 3.3 and Theorem 3.4: Planar Structure Theorem and Slicing Lemma -/

/-- A structured solution $(a, \tilde g, W, (\varphi_w)_{w \in W})$ to the planar convolution
equation $f * a = g$ on $\mathbb{Z}^2$ (`ptc_variants.tex:467-474`). -/
structure StructuredSolution (f : (ℤ × ℤ) →₀ ℤ) (g : BoundedFun (ℤ × ℤ) ℤ)
    (a : BoundedFun (ℤ × ℤ) ℤ) where
  /-- Lattice-periodic bounded real component
  $\tilde g \in \ell^\infty(\mathbb{Z}^2, \mathbb{R})_{\mathrm{p}}$. -/
  gTilde : BoundedFun (ℤ × ℤ) ℝ
  gTilde_periodic : gTilde ∈ periodicSubgroup (ℤ × ℤ) ℝ
  /-- Finite set of pairwise linearly independent primitive directions in $\mathbb{Z}^2$. -/
  W : Finset (ℤ × ℤ)
  W_indep : IsPlanarIndepPrimitiveSet W
  /-- Family of bounded real functions $\varphi_w$ periodic along $\mathbb{Z} w$ for $w \in W$. -/
  φ : (ℤ × ℤ) → BoundedFun (ℤ × ℤ) ℝ
  φ_periodic : ∀ w ∈ W, EventuallyDivisible fun q ↦ IsDirPeriodic (q • w) (φ w : ℤ × ℤ → ℝ)
  conv_eq : convLp f a = g
  decomp : intToRealBoundedFun (ℤ × ℤ) a = gTilde - ∑ w ∈ W, φ w

/-- An indicator function structured solution $(\mathbf{1}_A, \tilde g, W, (\varphi_w)_{w \in W})$
to $f * \mathbf{1}_A = g$ (`ptc_variants.tex:475-482`). -/
abbrev IndicatorStructuredSolution (f : (ℤ × ℤ) →₀ ℤ) (g : BoundedFun (ℤ × ℤ) ℤ)
    (A : Set (ℤ × ℤ)) : Type :=
  StructuredSolution f g (indicatorLp (ℤ × ℤ) ℤ A)

lemma IndicatorStructuredSolution.indicator_decomp {f : (ℤ × ℤ) →₀ ℤ}
    {g : BoundedFun (ℤ × ℤ) ℤ} {A : Set (ℤ × ℤ)}
    (S : IndicatorStructuredSolution f g A) :
    indicatorLp (ℤ × ℤ) ℝ A = S.gTilde - ∑ w ∈ S.W, S.φ w := by
  rw [← intToRealBoundedFun_indicatorLp (ℤ × ℤ) A]; exact S.decomp

private def planarAddEquiv : (ℤ × ℤ) ≃+ ((Fin 2 → ℤ) × Unit) where
  toFun p := (![p.1, p.2], ())
  invFun q := (q.1 0, q.1 1)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  map_add' _ _ := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

private lemma smul_mem_periodicSubgroup {G K : Type*} [AddCommGroup G] [NormedField K]
    (c : K) {g : BoundedFun G K} (hg : g ∈ periodicSubgroup G K) :
    c • g ∈ periodicSubgroup G K := by
  rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff] at hg ⊢
  obtain ⟨Γ, hΓ, hper⟩ := hg; exact ⟨Γ, hΓ, fun x γ hγ ↦ by simp [hper x γ hγ]⟩

private lemma isDirPeriodic_smul_lp {G K : Type*} [AddCommGroup G] [NormedField K]
    (c : K) {h : G} {u : BoundedFun G K} (hu : IsDirPeriodic h (u : G → K)) :
    IsDirPeriodic h ((c • u : BoundedFun G K) : G → K) :=
  isDirPeriodic_iff.mpr fun x ↦ by simp [isDirPeriodic_iff.mp hu x]

private lemma isDirPeriodic_shiftLp_lp {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (t h : G) {u : BoundedFun G R} (hu : IsDirPeriodic h (u : G → R)) :
    IsDirPeriodic h (shiftLp t u : G → R) := isDirPeriodic_iff.mpr fun x ↦ by
  rw [shiftLp_apply, shiftLp_apply, add_right_comm x h t, isDirPeriodic_iff.mp hu _]

/-- Theorem 3.4(i) (`\label{structure-thm-2}`, `ptc_variants.tex:487, 492-496`): if
$f \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{c}} \setminus \{0\}$,
$g \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$, and $f * a = g$, then there exists a
structured solution $(a, \tilde g, W, (\varphi_w)_{w \in W})$ with $\tilde g$ taking rational
values ($\tilde g \in \ell^\infty(\mathbb{Z}^2, \mathbb{Q})_{\mathrm{p}}$). -/
theorem exists_structuredSolution_rat (f : (ℤ × ℤ) →₀ ℤ) (hf : f ≠ 0)
    {g : BoundedFun (ℤ × ℤ) ℤ} (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ)
    (a : BoundedFun (ℤ × ℤ) ℤ) (ha : convLp f a = g) :
    ∃ (S : StructuredSolution f g a) (gQ : BoundedFun (ℤ × ℤ) ℚ),
      gQ ∈ periodicSubgroup (ℤ × ℤ) ℚ ∧ S.gTilde = ratToRealBoundedFun (ℤ × ℤ) gQ := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hf
  have hfv₀ : f v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
  let e := planarAddEquiv; let G₂ := (Fin 2 → ℤ) × Unit
  let f₂ : G₂ →₀ ℤ := f.mapDomain e; let g₂ := compAddEquivBoundedFun e.symm g
  let a₂ := compAddEquivBoundedFun e.symm a
  have hfa₂ : convLp f₂ a₂ = g₂ := by
    rw [convLp_mapDomain_addEquiv e f a₂, compAddEquivBoundedFun_comp_symm, ha]
  let v₂ : Fin 2 → ℤ := ![v₀.1, v₀.2]
  obtain ⟨φ₂, hφ₂_per, hdecomp⟩ :=
    structure_theorem f₂ (compAddEquivBoundedFun_mem_periodicSubgroup e.symm hg) a₂ hfa₂ v₂
  have hslice_eq : sliceFinsupp f₂ v₂ = Finsupp.single (e v₀) (f v₀) := by
    ext p; rw [sliceFinsupp_apply]; split_ifs with hp
    · obtain rfl : p = e v₀ := Prod.ext hp (Subsingleton.elim _ _)
      rw [Finsupp.single_eq_same]; exact Finsupp.mapDomain_apply_of_injective e.injective f v₀
    · rw [Finsupp.single_eq_of_ne fun h ↦ hp (congrArg Prod.fst h)]
  let W : Finset (ℤ × ℤ) := (structureDirections f₂ v₂).image fun u ↦ (u 0, u 1)
  have heta (u : Fin 2 → ℤ) : ![u 0, u 1] = u := funext fun i ↦ by fin_cases i <;> rfl
  have heta_inj {u₁ u₂ : Fin 2 → ℤ} (h : (u₁ 0, u₁ 1) = (u₂ 0, u₂ 1)) : u₁ = u₂ :=
    (heta u₁).symm.trans ((congrArg (fun p : ℤ × ℤ ↦ ![p.1, p.2]) h).trans (heta u₂))
  have hW_indep : IsPlanarIndepPrimitiveSet W := by
    have hind := isIndepPrimitiveSet_iff.mp (isIndepPrimitiveSet_structureDirections f₂ v₂)
    rw [isPlanarIndepPrimitiveSet_iff]; refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne hwed ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      obtain ⟨hune, huno⟩ := isPrimitiveVec_iff.mp (hind.1 u hu)
      exact isPrimitivePlanar_iff.mpr ⟨fun h0 ↦ hune (heta_inj h0),
        fun ⟨m, hm, w', hw'⟩ ↦ huno ⟨m, hm, ![w'.1, w'.2], heta_inj hw'⟩⟩
    · rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
      exact (isPrimitiveVec_iff.mp (hind.1 u₁ hu₁)).1 <| funext fun k ↦ by
        have hc : (∑ i : Fin 2, ![u₂ k, -u₁ k] i • ![u₁, u₂] i) = 0 := funext fun j ↦ by
          rw [Fin.sum_univ_two]; rw [wedge_apply] at hwed
          fin_cases k <;> fin_cases j <;> simp <;> linarith
        simpa using Fintype.linearIndependent_iff.mp
          (hind.2 u₁ hu₁ u₂ hu₂ fun h ↦ hne (by rw [h])) ![u₂ k, -u₁ k] hc 1
  let c : ℝ := (f v₀ : ℝ); have hc_ne : c ≠ 0 := Int.cast_ne_zero.mpr hfv₀
  let φ : (ℤ × ℤ) → BoundedFun (ℤ × ℤ) ℝ :=
    fun w ↦ c⁻¹ • shiftLp v₀ (compAddEquivBoundedFun e (φ₂ ![w.1, w.2]))
  let gQ : BoundedFun (ℤ × ℤ) ℚ := (f v₀ : ℚ)⁻¹ • shiftLp v₀ (intToRatBoundedFun (ℤ × ℤ) g)
  have hgQ_per : gQ ∈ periodicSubgroup (ℤ × ℤ) ℚ := smul_mem_periodicSubgroup _ <|
    shiftLp_mem_periodicSubgroup _ <| mem_periodicSubgroup_iff.mpr <|
      (show (intToRatBoundedFun (ℤ × ℤ) g : ℤ × ℤ → ℚ) = Int.cast ∘ g from
        funext (intToRatBoundedFun_apply _ g)) ▸
        (mem_periodicSubgroup_iff.mp hg).comp (Int.cast : ℤ → ℚ)
  let gTilde := ratToRealBoundedFun (ℤ × ℤ) gQ
  have hgTilde_per : gTilde ∈ periodicSubgroup (ℤ × ℤ) ℝ := mem_periodicSubgroup_iff.mpr <|
    (show (gTilde : ℤ × ℤ → ℝ) = Rat.cast ∘ gQ from funext (ratToRealBoundedFun_apply _ gQ)) ▸
      (mem_periodicSubgroup_iff.mp hgQ_per).comp (Rat.cast : ℚ → ℝ)
  have hscaled : intToRealBoundedFun (ℤ × ℤ) a = gTilde - ∑ w ∈ W, φ w := by
    ext x; have hpt := congrArg (fun u : BoundedFun G₂ ℝ ↦ u (e (x + v₀))) hdecomp
    have hlhs : intToRealBoundedFun G₂ (convLp (sliceFinsupp f₂ v₂) a₂) (e (x + v₀)) =
        c * (a x : ℝ) := by
      rw [intToRealBoundedFun_apply, hslice_eq, convLp_apply, Finsupp.support_single _ hfv₀,
        Finset.sum_singleton, Finsupp.single_eq_same, show e (x + v₀) - e v₀ = e x by
          rw [map_add, add_sub_cancel_right], compAddEquivBoundedFun_apply,
        e.symm_apply_apply, Int.cast_mul]
    have hsum : (∑ u ∈ structureDirections f₂ v₂, φ₂ u) (e (x + v₀)) = ∑ w ∈ W, c * φ w x := by
      rw [boundedFun_finset_sum_apply, Finset.sum_image fun _ _ _ _ h ↦ heta_inj h]
      exact Finset.sum_congr rfl fun u _ ↦ by simp only [φ, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, shiftLp_apply, compAddEquivBoundedFun_apply, heta u,
        mul_inv_cancel_left₀ hc_ne, map_add]
    rw [hlhs, lp.coeFn_sub, Pi.sub_apply, intToRealBoundedFun_apply,
      compAddEquivBoundedFun_apply, e.symm_apply_apply, hsum] at hpt
    rw [intToRealBoundedFun_apply, lp.coeFn_sub, Pi.sub_apply, boundedFun_finset_sum_apply,
      show gTilde x = c⁻¹ * (g (x + v₀) : ℝ) by simp [gTilde, gQ, c]]
    calc (a x : ℝ) = c⁻¹ * (c * (a x : ℝ)) := (inv_mul_cancel_left₀ hc_ne _).symm
      _ = c⁻¹ * (g (x + v₀) : ℝ) - ∑ w ∈ W, φ w x := by
          rw [hpt, mul_sub, ← Finset.mul_sum, inv_mul_cancel_left₀ hc_ne]
  refine ⟨⟨gTilde, hgTilde_per, W, hW_indep, φ, fun w hw ↦ ?_, ha, hscaled⟩, gQ, hgQ_per, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  refine (hφ₂_per u hu).mono fun q _ hqu ↦ isDirPeriodic_smul_lp c⁻¹
    (isDirPeriodic_shiftLp_lp v₀ _ (isDirPeriodic_iff.mpr fun x ↦ ?_))
  rw [compAddEquivBoundedFun_apply, compAddEquivBoundedFun_apply, heta u, map_add,
    show e (q • (u 0, u 1)) = (q • u, (0 : Unit)) from
      Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl]
  exact (isDirPeriodic_iff.mp hqu) (e x)

private lemma convLp_sum_right {G R ι : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (s : Finset ι) (F : ι → BoundedFun G R) :
    convLp f (∑ i ∈ s, F i) = ∑ i ∈ s, convLp f (F i) :=
  map_sum (⟨⟨convLp f, convLp_zero_right f⟩, convLp_add_right f⟩ :
    BoundedFun G R →+ BoundedFun G R) F s

private lemma slicing_lemma_zero {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ}
    {a : BoundedFun (ℤ × ℤ) ℤ} (S : StructuredSolution f g a)
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) {w₀ : ℤ × ℤ} (hw₀ : w₀ ∈ S.W) :
    convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w₀ 0) (S.φ w₀) ∈
      periodicSubgroup (ℤ × ℤ) ℝ := by
  classical
  let castR : ((ℤ × ℤ) →₀ ℤ) → ((ℤ × ℤ) →₀ ℝ) := (·.mapRange Int.cast Int.cast_zero)
  let f₀ := cosetSlice f w₀ 0; let f₁ := f - f₀
  rw [show cosetSlice (castR f) w₀ 0 = castR f₀ from cosetSlice_mapRange _ _ f w₀ 0]
  obtain ⟨q, hq, hq_all⟩ := eventuallyDivisible_iff.mp <| (dilation_lemma f hg a S.conv_eq).and
    ((S.φ_periodic w₀ hw₀).and (EventuallyDivisible.forall_finset (S.W.erase w₀) fun w hw ↦
      S.φ_periodic w (Finset.mem_of_mem_erase hw)))
  obtain ⟨hdil_q, hw₀_q, hother_q⟩ := hq_all q hq dvd_rfl
  let wPeriod := fun w ↦ shiftProj (q • w₀) (S.φ w)
  have hwPeriod_per (w : ℤ × ℤ) (hw : w ∈ S.W.erase w₀) :
      wPeriod w ∈ periodicSubgroup (ℤ × ℤ) ℝ :=
    mem_periodicSubgroup_iff.mpr <| isLatticePeriodicFun_of_isDirPeriodic_planar hq hq
      ((isPlanarIndepPrimitiveSet_iff.mp S.W_indep).2 w₀ hw₀ w
        (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm)
      (isDirPeriodic_shiftProj _ _) ((hother_q w hw).shiftProj _)
  obtain ⟨M, hM, hM_all⟩ := eventuallyDivisible_iff.mp <|
    (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
      (mem_periodicSubgroup_iff.mp S.gTilde_periodic)).and <|
    EventuallyDivisible.forall_finset (S.W.erase w₀) fun w hw ↦
      isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
        (mem_periodicSubgroup_iff.mp (hwPeriod_per w hw))
  obtain ⟨hMgTilde, hMother⟩ := hM_all M hM dvd_rfl
  have hdil_M_per {u : BoundedFun (ℤ × ℤ) ℝ} {k : ℕ} (h : (ℤ × ℤ) →₀ ℝ)
      (hu : ∀ x d : ℤ × ℤ, u (x + M • d) = u x) :
      convLp (dilateFinsupp (1 + q * M * k) h) u = convLp h u := by
    ext z; rw [convLp_dilateFinsupp_apply, convLp_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show z - y = (z - (1 + q * M * k) • y) + M • ((q * k) • y) by
      rw [add_nsmul, one_nsmul, show q * M * k = (q * k) * M by ring, mul_nsmul]; abel, hu]
  have hdil_f₀ (k : ℕ) : convLp (dilateFinsupp (1 + q * M * k) (castR f₀)) (S.φ w₀) =
      convLp (castR f₀) (S.φ w₀) := by
    ext z; rw [convLp_dilateFinsupp_apply, convLp_apply]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy0 : f₀ y ≠ 0 := by simpa [castR] using Finsupp.mem_support_iff.mp hy
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, y = m • w₀ := by_contra fun hno ↦ hy0 <| by
      rw [cosetSlice_apply]; split_ifs with hk'
      · exact absurd ⟨hk'.choose, by simpa using hk'.choose_spec⟩ hno
      · rfl
    rw [← (isDirPeriodic_iff.mp (hw₀_q.zsmul ((M * k : ℤ) * m))) (z - (1 + q * M * k) • (m • w₀)),
      show z - (1 + q * M * k) • (m • w₀) + ((M * k : ℤ) * m) • (q • w₀) = z - m • w₀ by
        rw [add_nsmul, one_nsmul, ← Nat.cast_smul_eq_nsmul ℤ (q * M * k) (m • w₀),
          ← Nat.cast_smul_eq_nsmul ℤ q w₀, smul_smul, smul_smul,
          show ((q * M * k : ℕ) : ℤ) * m = (M * k : ℤ) * m * (q : ℤ) by push_cast; ring]; abel]
  let g' : BoundedFun (ℤ × ℤ) ℝ := shiftProj (q • w₀) (convLp (castR f) S.gTilde) -
    shiftProj (q • w₀) (intToRealBoundedFun (ℤ × ℤ) g) -
    ∑ w ∈ S.W.erase w₀, convLp (castR f) (wPeriod w)
  have hg'_per : g' ∈ periodicSubgroup (ℤ × ℤ) ℝ := sub_mem (sub_mem
    (shiftProj_mem_periodicSubgroup _ (convLp_mem_periodicSubgroup _ S.gTilde_periodic))
    (shiftProj_mem_periodicSubgroup _ ((intToRealBoundedFun_mem_periodicSubgroup_iff g).mpr hg)))
    (sum_mem fun w hw ↦ convLp_mem_periodicSubgroup _ (hwPeriod_per w hw))
  have hf_split : castR f = castR f₀ + castR f₁ := by ext y; simp [castR, f₁]
  have hpoint (k : ℕ) (z : ℤ × ℤ) : convLp (castR f₀) (S.φ w₀) z = g' z - ∑ y ∈ f₁.support,
      ((f₁ y : ℝ) • shiftLp (-y) (S.φ w₀)) (z + k • (-((q * M) • y))) := by
    let r := 1 + q * M * k
    have hfa_R := congrArg (intToRealBoundedFun (ℤ × ℤ)) <| hdil_q r (by omega)
      ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨M * k, by simp [r, mul_assoc]⟩).symm
    rw [intToRealBoundedFun_convLp, show (dilateFinsupp r f).mapRange (Int.cast : ℤ → ℝ)
        Int.cast_zero = dilateFinsupp r (castR f) from
      dilateFinsupp_mapRange (Int.castRingHom ℝ).toAddMonoidHom r f, S.decomp, convLp_sub_right]
      at hfa_R
    have hproj := congrArg (shiftProj (q • w₀)) hfa_R
    have hsum_er : (∑ w ∈ S.W.erase w₀, shiftProj (q • w₀)
          (convLp (dilateFinsupp r (castR f)) (S.φ w))) =
        ∑ w ∈ S.W.erase w₀, convLp (castR f) (wPeriod w) := Finset.sum_congr rfl fun w hw ↦ by
      rw [shiftProj_convLp]; exact hdil_M_per (castR f) (hMother w hw)
    have hfix_w₀ : shiftProj (q • w₀) (convLp (dilateFinsupp r (castR f)) (S.φ w₀)) =
        convLp (castR f₀) (S.φ w₀) + convLp (dilateFinsupp r (castR f₁)) (S.φ w₀) := by
      rw [hf_split, dilateFinsupp_add_right, convLp_add_left, hdil_f₀ k, map_add,
        shiftProj_convLp, shiftProj_convLp, shiftProj_eq_self_of_isDirPeriodic hw₀_q]
    rw [map_sub, hdil_M_per (castR f) hMgTilde, convLp_sum_right,
      ← Finset.add_sum_erase S.W _ hw₀, map_add, hfix_w₀, map_sum, hsum_er] at hproj
    have h1 := congrArg (fun b : BoundedFun (ℤ × ℤ) ℝ ↦ b z) hproj
    have hf₁_eq : convLp (dilateFinsupp r (castR f₁)) (S.φ w₀) z = ∑ y ∈ f₁.support,
        ((f₁ y : ℝ) • shiftLp (-y) (S.φ w₀)) (z + k • (-((q * M) • y))) := by
      rw [convLp_dilateFinsupp_apply,
        show (castR f₁).support = f₁.support from by ext y; simp [castR]]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [castR, Finsupp.mapRange_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        shiftLp_apply]
      congr 2; dsimp [r]; rw [add_nsmul, one_nsmul, mul_nsmul, smul_neg, mul_comm q M]; abel_nf
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
      boundedFun_finset_sum_apply, g'] at h1 ⊢; linarith
  rw [eq_sub_sum_shiftProj_of_cesaro f₁.support (fun y ↦ -((q * M) • y))
    (convLp (castR f₀) (S.φ w₀)) g' (fun y ↦ (f₁ y : ℝ) • shiftLp (-y) (S.φ w₀)) hpoint]
  refine sub_mem hg'_per (sum_mem fun y hy ↦ ?_)
  have hnot : ¬ ∃ m : ℤ, y = m • w₀ := fun ⟨m, hm⟩ ↦ Finsupp.mem_support_iff.mp hy <| by
    subst hm; rw [Finsupp.sub_apply, cosetSlice_apply]
    split_ifs with h <;> [exact sub_self _; exact absurd ⟨m, sub_zero _⟩ h]
  have hwedge : wedge y w₀ ≠ 0 := fun h0 ↦ by
    have hcr := planar_cramer ((isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 w₀ hw₀) y
    rw [wedge_swap, h0, neg_zero, zero_smul, zero_sub, ← neg_smul] at hcr
    exact hnot ⟨-wedge (dualVec w₀) y, hcr⟩
  exact mem_periodicSubgroup_iff.mpr <| isLatticePeriodicFun_of_isDirPeriodic_planar
    (Nat.mul_pos hq hM) hq hwedge (by simpa only [neg_neg] using
      (isDirPeriodic_shiftProj (-((q * M) • y)) ((f₁ y : ℝ) • shiftLp (-y) (S.φ w₀))).neg)
    ((isDirPeriodic_smul_lp (f₁ y : ℝ)
      (isDirPeriodic_shiftLp_lp (-y) (q • w₀) hw₀_q)).shiftProj _)

/-- Theorem 3.4(ii) (Slicing Lemma, `ptc_variants.tex:488-489,
498-520`): for any structured solution $(a, \tilde g, W, (\varphi_w)_{w \in W})$ to $f * a = g$,
any $w_0 \in W$, and any coset $x + \langle w_0 \rangle$, the sliced convolution
$(\mathbf{1}_{x + \langle w_0 \rangle} f) * \varphi_{w_0}$ is lattice-periodic. -/
theorem StructuredSolution.slicing_lemma {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ}
    {a : BoundedFun (ℤ × ℤ) ℤ} (S : StructuredSolution f g a)
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) {w₀ : ℤ × ℤ} (hw₀ : w₀ ∈ S.W) (x : ℤ × ℤ) :
    convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w₀ x) (S.φ w₀) ∈
      periodicSubgroup (ℤ × ℤ) ℝ := by
  let f' : (ℤ × ℤ) →₀ ℤ := f.mapDomain (fun y ↦ y - x)
  have hconv' : convLp f' a = shiftLp x g := by
    ext z; rw [convLp_mapDomain_apply, shiftLp_apply, ← S.conv_eq, convLp_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [sub_sub_eq_add_sub, add_comm z x]
  let S' : StructuredSolution f' (shiftLp x g) a :=
    ⟨S.gTilde, S.gTilde_periodic, S.W, S.W_indep, S.φ, S.φ_periodic, hconv', S.decomp⟩
  have hmap : cosetSlice (f'.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w₀ 0 =
      ((cosetSlice f w₀ x).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero).mapDomain (· - x) := by
    ext y; have hinj : Function.Injective (fun z : ℤ × ℤ ↦ z - x) := sub_left_injective
    rw [(add_sub_cancel_right y x).symm, cosetSlice_apply, Finsupp.mapRange_apply,
      Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj,
      Finsupp.mapRange_apply, cosetSlice_apply, sub_zero (y + x - x)]; split_ifs <;> simp
  rw [show convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w₀ x) (S.φ w₀) =
      shiftLp (-x) (convLp (cosetSlice (f'.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w₀ 0)
        (S'.φ w₀)) from by
    rw [hmap, cosetSlice_mapRange Int.cast Int.cast_zero f w₀ x]
    ext z; rw [shiftLp_apply, convLp_mapDomain_apply, convLp_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]]
  exact shiftLp_mem_periodicSubgroup (-x)
    (slicing_lemma_zero S' (shiftLp_mem_periodicSubgroup x hg) hw₀)

/-! ### 6. Indicator Counterexample to Joint Linear Independence -/

private noncomputable def dFinsupp (w : ℤ × ℤ) : (ℤ × ℤ) →₀ ℤ :=
  Finsupp.single (-w) 1 - Finsupp.single 0 1

/-- Explicit compactly supported planar tile
$(\delta_{(0,-1)} - \delta_0) * (\delta_{(-1,0)} - \delta_0) * (\delta_{(-1,1)} - \delta_0)$
annihilating `indicatorLp (ℤ × ℤ) ℤ counterexampleSet`. -/
noncomputable def counterexampleTile : (ℤ × ℤ) →₀ ℤ :=
  mulFinsupp (dFinsupp (0, 1)) (mulFinsupp (dFinsupp (1, 0)) (dFinsupp (1, -1)))

theorem counterexampleTile_ne_zero : counterexampleTile ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun f : (ℤ × ℤ) →₀ ℤ ↦
    convLp f (indicatorLp (ℤ × ℤ) ℤ ({(0, 0)} : Set (ℤ × ℤ))) (0, 0)) h0
  simp only [counterexampleTile, dFinsupp, convLp_mulFinsupp, ← diffOpLp_eq_convLp,
    convLp_zero_left, lp.coeFn_zero, Pi.zero_apply, diffOpLp_apply] at hval
  simp at hval

/-- Non-periodic subset $A \subseteq \mathbb{Z}^2$ with $\mathbf{1}_A$ given by fractional parts
along the three pairwise linearly independent directions $(0, 1)$, $(1, 0)$, and $(1, -1)$. -/
def counterexampleSet : Set (ℤ × ℤ) :=
  {p | Int.fract (Real.sqrt 2 * (p.1 : ℝ) + 1 / 5) +
    Int.fract (Real.sqrt 2 * (p.2 : ℝ) + 1 / 5) < 1}

private noncomputable def ceFract (a b c : ℤ) : BoundedFun (ℤ × ℤ) ℝ :=
  mkBoundedFun (fun p ↦ Int.fract (Real.sqrt 2 * ((a * p.1 + b * p.2 : ℤ) : ℝ) + (c : ℝ) / 5))
    1 fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le

private lemma ceFract_apply (a b c : ℤ) (p : ℤ × ℤ) :
    ceFract a b c p = Int.fract (Real.sqrt 2 * ((a * p.1 + b * p.2 : ℤ) : ℝ) + (c : ℝ) / 5) :=
  mkBoundedFun_apply _ _ _ p

private lemma isDirPeriodic_ceFract {a b c : ℤ} {w : ℤ × ℤ} (hw : a * w.1 + b * w.2 = 0) :
    IsDirPeriodic w (ceFract a b c : ℤ × ℤ → ℝ) := isDirPeriodic_iff.mpr fun p ↦ by
  simp only [ceFract_apply, Prod.fst_add, Prod.snd_add]
  rw [show a * (p.1 + w.1) + b * (p.2 + w.2) = a * p.1 + b * p.2 by linear_combination hw]

private lemma diffOpLp_ceFract (w : ℤ × ℤ) {a b c : ℤ} (h : a * w.1 + b * w.2 = 0) :
    diffOpLp w (ceFract a b c) = 0 := diffOpLp_eq_zero_iff.mpr (isDirPeriodic_ceFract h)

private lemma sqrt2_mul_add_div5_not_int (m c : ℤ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    ∀ k : ℤ, Real.sqrt 2 * (m : ℝ) + (c : ℝ) / 5 ≠ (k : ℝ) := fun k h ↦ by
  by_cases hm : m = 0
  · subst hm
    have hk : c = 5 * k := by exact_mod_cast (show (c : ℝ) = (5 * k : ℤ) by push_cast; linarith)
    omega
  · exact irrational_sqrt_two.ne_rational (5 * k - c) (5 * m) <| by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm; push_cast; field_simp; linarith

private lemma indicatorLp_counterexampleSet_eq :
    indicatorLp (ℤ × ℤ) ℝ counterexampleSet =
      constLp (ℤ × ℤ) 2 - ceFract 1 0 1 - ceFract 0 1 1 - ceFract (-1) (-1) (-2) := by
  classical
  ext p; simp only [indicatorLp_apply, lp.coeFn_sub, Pi.sub_apply, constLp_apply, ceFract_apply]
  set u := Real.sqrt 2 * (p.1 : ℝ) + 1 / 5; set v := Real.sqrt 2 * (p.2 : ℝ) + 1 / 5
  rw [show Real.sqrt 2 * ((1 * p.1 + 0 * p.2 : ℤ) : ℝ) + (1 : ℤ) / 5 = u by
      simp only [u]; push_cast; ring,
    show Real.sqrt 2 * ((0 * p.1 + 1 * p.2 : ℤ) : ℝ) + (1 : ℤ) / 5 = v by
      simp only [v]; push_cast; ring,
    show Real.sqrt 2 * ((-1 * p.1 + -1 * p.2 : ℤ) : ℝ) + (-2 : ℤ) / 5 = -(u + v) by
      simp only [u, v]; push_cast; ring]
  set n : ℤ := -(⌊u⌋ + ⌊v⌋ + ⌊-(u + v)⌋)
  have hsum : Int.fract u + Int.fract v + Int.fract (-(u + v)) = (n : ℝ) := by
    simp only [n]; push_cast
    linarith [Int.fract_add_floor u, Int.fract_add_floor v, Int.fract_add_floor (-(u + v))]
  have hpos_neg : 0 < Int.fract (-(u + v)) := lt_of_le_of_ne (Int.fract_nonneg _) <| fun h0 ↦
    sqrt2_mul_add_div5_not_int (p.1 + p.2) 2 (by norm_num) (by norm_num) (-⌊-(u + v)⌋) <| by
      have hfl := Int.fract_add_floor (-(u + v)); rw [← h0, zero_add] at hfl
      have huv' : u + v = Real.sqrt 2 * ((p.1 : ℝ) + p.2) + 2 / 5 := by simp only [u, v]; ring
      push_cast; linarith
  by_cases hp : p ∈ counterexampleSet
  · have : 0 < n ∧ n < 2 := ⟨Int.cast_lt (R := ℝ).mp (by
        rw [Int.cast_zero, ← hsum]; linarith [Int.fract_nonneg u, Int.fract_nonneg v]),
      Int.cast_lt (R := ℝ).mp (by
        rw [Int.cast_ofNat, ← hsum]; linarith [Int.fract_lt_one (-(u + v)), show Int.fract u +
          Int.fract v < 1 from hp])⟩
    rw [show n = 1 by omega, Int.cast_one] at hsum; rw [Set.indicator_of_mem hp]; linarith
  · have : 1 < n ∧ n < 3 := ⟨Int.cast_lt (R := ℝ).mp (by
        rw [Int.cast_one, ← hsum]
        linarith [not_lt.mp (show ¬ Int.fract u + Int.fract v < 1 from hp)]),
      Int.cast_lt (R := ℝ).mp (by
        rw [Int.cast_ofNat, ← hsum]
        linarith [Int.fract_lt_one u, Int.fract_lt_one v, Int.fract_lt_one (-(u + v))])⟩
    rw [show n = 2 by omega, Int.cast_ofNat] at hsum; rw [Set.indicator_of_notMem hp]; linarith

/-- `counterexampleSet` solves the homogeneous tiling equation
`counterexampleTile * 1_A = 0`. -/
theorem convLp_counterexampleTile_indicator :
    convLp counterexampleTile (indicatorLp (ℤ × ℤ) ℤ counterexampleSet) = 0 := by
  refine intToRealBoundedFun_injective (ℤ × ℤ) ?_
  rw [intToRealBoundedFun_convLp, intToRealBoundedFun_indicatorLp,
    indicatorLp_counterexampleSet_eq, map_zero]
  have hm (f₁ f₂ : (ℤ × ℤ) →₀ ℤ) : (mulFinsupp f₁ f₂).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero =
      mulFinsupp (f₁.mapRange Int.cast Int.cast_zero) (f₂.mapRange Int.cast Int.cast_zero) := by
    rw [mulFinsupp_eq_coeff_addMonoidAlgebra, mulFinsupp_eq_coeff_addMonoidAlgebra]
    exact congrArg AddMonoidAlgebra.coeff
      (map_mul (AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (Int.castRingHom ℝ)) _ _)
  have hd (w : ℤ × ℤ) : (dFinsupp w).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero =
      Finsupp.single (-w) (1 : ℝ) - Finsupp.single 0 1 := by
    ext x; simp only [dFinsupp, Finsupp.mapRange_apply, Finsupp.sub_apply, Int.cast_sub,
      Finsupp.single_apply]; split_ifs <;> norm_num
  have h1 : diffOpLp (1, -1) (constLp (ℤ × ℤ) (2 : ℝ)) = 0 :=
    diffOpLp_eq_zero_iff.mpr (isDirPeriodic_iff.mpr fun _ ↦ by simp)
  have h2 := diffOpLp_ceFract (1, -1) (a := -1) (b := -1) (c := -2) rfl
  have h3 := diffOpLp_ceFract (0, 1) (a := 1) (b := 0) (c := 1) rfl
  have h4 := diffOpLp_ceFract (1, 0) (a := 0) (b := 1) (c := 1) rfl
  simp only [counterexampleTile, hm, hd, convLp_mulFinsupp, ← diffOpLp_eq_convLp, map_sub, h1, h2,
    map_zero, sub_zero, diffOpLp_comm (1, 0) (1, -1) (ceFract 0 1 1), h4]
  rw [diffOpLp_comm (1, 0) (1, -1), diffOpLp_comm (0, 1) (1, -1), diffOpLp_comm (0, 1) (1, 0),
    h3, map_zero, map_zero, sub_self]

private lemma not_periodic_secondDiff_fract {α β : ℝ} (hα : Irrational α) {P : ℕ} (hP : 0 < P) :
    ¬ ∀ t : ℤ,
      (Int.fract (α * ((t + 2 : ℤ) : ℝ) + β) - 2 * Int.fract (α * ((t + 1 : ℤ) : ℝ) + β) +
        Int.fract (α * (t : ℝ) + β)) =
      (Int.fract (α * ((t + (P : ℤ) + 2 : ℤ) : ℝ) + β) -
        2 * Int.fract (α * ((t + (P : ℤ) + 1 : ℤ) : ℝ) + β) +
        Int.fract (α * ((t + (P : ℤ) : ℤ) : ℝ) + β)) := fun hper ↦ by
  let fl : ℤ → ℤ := fun t ↦ ⌊α * (t : ℝ) + β⌋; let d : ℤ → ℤ := fun t ↦ fl (t + 1) - fl t
  have hd_diff (t : ℤ) : Int.fract (α * ((t + 1 : ℤ) : ℝ) + β) - Int.fract (α * (t : ℝ) + β) =
      α - (d t : ℝ) := by
    simp only [d, fl]; push_cast
    linarith [Int.fract_add_floor (α * ((t : ℝ) + 1) + β), Int.fract_add_floor (α * (t : ℝ) + β)]
  have hd_eq (t : ℤ) : d (t + 1 + (P : ℤ)) - d (t + 1) = d (t + (P : ℤ)) - d t := by
    have h1 := hd_diff (t + 1); have h2 := hd_diff t
    have h3 := hd_diff (t + (P : ℤ) + 1); have h4 := hd_diff (t + (P : ℤ)); have := hper t
    rw [show t + 1 + 1 = t + 2 by ring] at h1
    rw [show t + (P : ℤ) + 1 + 1 = t + (P : ℤ) + 2 by ring] at h3
    rw [show t + 1 + (P : ℤ) = t + (P : ℤ) + 1 by ring]
    exact Int.cast_injective (α := ℝ) <| by push_cast; linarith
  have htel (g : ℤ → ℤ) (C : ℤ) (hg : ∀ n : ℕ, g ((n : ℤ) + P) - g n = C) (N : ℕ) :
      g ((N * P : ℕ) : ℤ) - g 0 = N * C := by
    induction N with | zero => simp | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_add, Nat.cast_add (k : ℕ) 1, Nat.cast_one]
      linarith [hg (k * P), ih]
  have hd_const (n : ℕ) : d ((n : ℤ) + P) - d n = d P - d 0 := by
    induction n with | zero => simp | succ k ih => rw [Nat.cast_succ, hd_eq k, ih]
  have hC0 : d P - d 0 = 0 := by
    have ht := hd_diff (3 * P : ℕ); have h0 := hd_diff 0
    have hfr (s : ℤ) : 0 ≤ Int.fract (α * (s : ℝ) + β) ∧ Int.fract (α * (s : ℝ) + β) < 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have h3 : |((d ((3 * P : ℕ) : ℤ) - d 0 : ℤ) : ℝ)| < 2 := by
      rw [abs_lt, Int.cast_sub]
      constructor <;> linarith [hfr ((3 * P : ℕ) + 1), hfr (3 * P : ℕ), hfr ((0 : ℤ) + 1), hfr 0]
    rw [htel d _ hd_const 3] at h3
    rcases abs_lt.mp (by exact_mod_cast h3 : |3 * (d P - d 0)| < 2) with ⟨_, _⟩; omega
  have hfl_const (n : ℕ) : fl ((n : ℤ) + P) - fl n = fl P - fl 0 := by
    induction n with | zero => simp | succ k ih =>
      have hdk := sub_eq_zero.mp ((hd_const k).trans hC0); dsimp only [d] at hdk
      rw [Nat.cast_succ, show (k : ℤ) + 1 + P = (k : ℤ) + P + 1 by ring]; linarith
  set S : ℤ := fl P - fl 0
  have hne_rat : α * (P : ℝ) ≠ (S : ℝ) := fun heq ↦
    hα.ne_rational S P (eq_div_of_mul_eq (by exact_mod_cast hP.ne') heq)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|β - (fl 0 : ℝ)| + 2) / |α * (P : ℝ) - (S : ℝ)|)
  have hN1 : |β - (fl 0 : ℝ)| + 2 < (N : ℝ) * |α * (P : ℝ) - (S : ℝ)| :=
    (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne_rat))).mp hN
  have hN2 : (N : ℝ) * |α * (P : ℝ) - (S : ℝ)| ≤ 1 + |β - (fl 0 : ℝ)| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), ← abs_mul]
    have hflN : (fl ((N * P : ℕ) : ℤ) : ℝ) = (fl 0 : ℝ) + (N : ℝ) * (S : ℝ) := by
      exact_mod_cast (by linarith [htel fl S hfl_const N] : fl ((N * P : ℕ) : ℤ) = fl 0 + N * S)
    have hfl_err : |α * ((N * P : ℕ) : ℝ) + β - (fl ((N * P : ℕ) : ℤ) : ℝ)| ≤ 1 := by
      dsimp only [fl]; rw [Int.cast_natCast, abs_le]
      exact ⟨by linarith [Int.floor_le (α * ((N * P : ℕ) : ℝ) + β)],
        by linarith [Int.lt_floor_add_one (α * ((N * P : ℕ) : ℝ) + β)]⟩
    rw [show (N : ℝ) * (α * (P : ℝ) - (S : ℝ)) =
        (α * ((N * P : ℕ) : ℝ) + β - (fl ((N * P : ℕ) : ℤ) : ℝ)) + ((fl 0 : ℝ) - β) by
      rw [show ((N * P : ℕ) : ℝ) = (N : ℝ) * (P : ℝ) by push_cast; ring, hflN]; ring]
    exact (abs_add_le _ _).trans (add_le_add hfl_err (le_of_eq (abs_sub_comm _ _)))
  linarith

private lemma not_avoid_ceFract {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ}
    (S : IndicatorStructuredSolution f g counterexampleSet) {w₀ w₁ w₂ x₀ d : ℤ × ℤ}
    (havoid : ∀ w ∈ S.W, wedge w₀ w ≠ 0) {a b c : ℤ} {α β s : ℝ} (hα : Irrational α)
    (hψ_eq : diffOpLp w₁ (diffOpLp w₂ (indicatorLp (ℤ × ℤ) ℝ counterexampleSet)) =
      -diffOpLp w₁ (diffOpLp w₂ (ceFract a b c)))
    (hper : a * w₀.1 + b * w₀.2 = 0)
    (heval : ∀ t : ℤ, (-diffOpLp w₁ (diffOpLp w₂ (ceFract a b c))) (x₀ + t • d) =
      s * (Int.fract (α * ((t + 2 : ℤ) : ℝ) + β) - 2 * Int.fract (α * ((t + 1 : ℤ) : ℝ) + β) +
        Int.fract (α * (t : ℝ) + β))) (hs : s ≠ 0) : False := by
  obtain ⟨q, hq, hq_all⟩ := eventuallyDivisible_iff.mp
    (EventuallyDivisible.forall_finset S.W fun w hw ↦ S.φ_periodic w hw)
  have hψ_lat : (-diffOpLp w₁ (diffOpLp w₂ (ceFract a b c))) ∈ periodicSubgroup (ℤ × ℤ) ℝ := by
    have hfix : shiftProj (q • w₀) (-diffOpLp w₁ (diffOpLp w₂ (ceFract a b c))) =
        -diffOpLp w₁ (diffOpLp w₂ (ceFract a b c)) := by
      rw [map_neg, shiftProj_diffOpLp, shiftProj_diffOpLp,
        shiftProj_eq_self_of_isDirPeriodic ((isDirPeriodic_ceFract hper).nsmul q)]
    rw [← hfix, ← hψ_eq, shiftProj_diffOpLp, shiftProj_diffOpLp]
    refine diffOpLp_mem_periodicSubgroup _ (diffOpLp_mem_periodicSubgroup _ ?_)
    rw [S.indicator_decomp, map_sub, map_sum]
    exact sub_mem (shiftProj_mem_periodicSubgroup _ S.gTilde_periodic) <| sum_mem fun w hw ↦
      mem_periodicSubgroup_iff.mpr <| isLatticePeriodicFun_of_isDirPeriodic_planar hq hq
        (havoid w hw) (isDirPeriodic_shiftProj _ _) ((hq_all q hq dvd_rfl w hw).shiftProj _)
  obtain ⟨P, hP, hPall⟩ := eventuallyDivisible_iff.mp
    (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp (mem_periodicSubgroup_iff.mp hψ_lat))
  refine not_periodic_secondDiff_fract (β := β) hα hP fun t ↦ ?_
  have ht := hPall P hP dvd_rfl (x₀ + t • d) d
  rw [add_assoc, ← Nat.cast_smul_eq_nsmul ℤ P d, ← add_smul, heval (t + (P : ℤ)), heval t] at ht
  exact mul_left_cancel₀ hs ht.symm

/-- Genuine indicator-function counterexample showing that in Theorem 3.2, Definition 3.3, and
Theorem 3.4, the primitive direction set $W$ is only pairwise linearly independent
(`IsPlanarIndepPrimitiveSet`) and need not be jointly $\mathbb{Z}$-linearly independent
($|W| \le 2$ can fail). -/
theorem counterexample_joint_linearIndependent_structuredSolution :
    Nonempty (IndicatorStructuredSolution counterexampleTile 0 counterexampleSet) ∧
      ∀ S : IndicatorStructuredSolution counterexampleTile 0 counterexampleSet,
        ¬ LinearIndependent ℤ (fun w : S.W ↦ (w.1 : ℤ × ℤ)) := by
  have hne : ((1, 0) : ℤ × ℤ) ≠ (0, 1) ∧ ((1, -1) : ℤ × ℤ) ≠ (0, 1) ∧
      ((1, -1) : ℤ × ℤ) ≠ (1, 0) := by decide
  refine ⟨⟨⟨constLp (ℤ × ℤ) 2, constLp_mem_periodicSubgroup _ 2, {(0, 1), (1, 0), (1, -1)}, ?_,
    fun w ↦ if w = (0, 1) then ceFract 1 0 1 else if w = (1, 0) then ceFract 0 1 1
      else if w = (1, -1) then ceFract (-1) (-1) (-2) else 0,
    fun w hw ↦ ?_, convLp_counterexampleTile_indicator, ?_⟩⟩, fun S hli ↦ ?_⟩
  · rw [isPlanarIndepPrimitiveSet_iff]; refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne' ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> rw [isPrimitivePlanar_iff_gcd_eq_one] <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne' | (rw [wedge_apply]; decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] <;>
      exact eventuallyDivisible_iff.mpr
        ⟨1, Nat.one_pos, fun q _ _ ↦ (isDirPeriodic_ceFract rfl).nsmul q⟩
  · rw [intToRealBoundedFun_indicatorLp, indicatorLp_counterexampleSet_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]; ext p
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply]; ring
  · have hC (w : ℤ × ℤ) : diffOpLp w (constLp (ℤ × ℤ) (2 : ℝ)) = 0 :=
      diffOpLp_eq_zero_iff.mpr (isDirPeriodic_iff.mpr fun _ ↦ by simp)
    have hU := diffOpLp_ceFract (0, 1) (a := 1) (b := 0) (c := 1) rfl
    have hV := diffOpLp_ceFract (1, 0) (a := 0) (b := 1) (c := 1) rfl
    have hT := diffOpLp_ceFract (1, -1) (a := -1) (b := -1) (c := -2) rfl
    have hceU (p : ℤ × ℤ) : ceFract 1 0 1 p = Int.fract (Real.sqrt 2 * (p.1 : ℝ) + 1 / 5) := by
      rw [ceFract_apply]; congr 1; simp
    have hceV (p : ℤ × ℤ) : ceFract 0 1 1 p = Int.fract (Real.sqrt 2 * (p.2 : ℝ) + 1 / 5) := by
      rw [ceFract_apply]; congr 1; simp
    have hceT (p : ℤ × ℤ) : ceFract (-1) (-1) (-2) p =
        Int.fract ((-Real.sqrt 2) * ((p.1 + p.2 : ℤ) : ℝ) + (-2 / 5)) := by
      rw [ceFract_apply]; congr 1; push_cast; ring
    by_cases h1 : ∀ w ∈ S.W, wedge (0, 1) w ≠ 0
    · exact not_avoid_ceFract S h1 (w₁ := (1, 0)) (w₂ := (1, -1)) (x₀ := (0, 0)) (d := (1, 0))
        (a := 1) (b := 0) (c := 1) (β := 1 / 5) (s := -1) irrational_sqrt_two (by
          rw [indicatorLp_counterexampleSet_eq]; simp only [map_sub, hC, hT, map_zero, sub_zero]
          rw [diffOpLp_comm (1, 0) (1, -1) (ceFract 0 1 1), hV, map_zero, sub_zero, zero_sub])
        rfl (fun t ↦ by
          simp only [lp.coeFn_neg, Pi.neg_apply, diffOpLp_apply, hceU, Prod.fst_add,
            Prod.smul_fst, smul_eq_mul, mul_one, zero_add]
          rw [show t + 1 + 1 = t + 2 by ring]; ring) (by norm_num)
    · by_cases h2 : ∀ w ∈ S.W, wedge (1, 0) w ≠ 0
      · exact not_avoid_ceFract S h2 (w₁ := (0, 1)) (w₂ := (1, -1)) (x₀ := (0, 1)) (d := (0, 1))
          (a := 0) (b := 1) (c := 1) (β := 1 / 5) (s := 1) irrational_sqrt_two (by
            rw [indicatorLp_counterexampleSet_eq]; simp only [map_sub, hC, hT, map_zero, sub_zero]
            rw [diffOpLp_comm (0, 1) (1, -1) (ceFract 1 0 1), hU, map_zero, sub_zero, zero_sub])
          rfl (fun t ↦ by
            simp only [lp.coeFn_neg, Pi.neg_apply, diffOpLp_apply, hceV, Prod.snd_add,
              Prod.smul_snd, smul_eq_mul, mul_one]
            rw [show 1 + t + 1 + -1 = t + 1 by ring, show 1 + t + 1 = t + 2 by ring,
              show 1 + t + -1 = t by ring, show 1 + t = t + 1 by ring]; ring) (by norm_num)
      · by_cases h3 : ∀ w ∈ S.W, wedge (1, -1) w ≠ 0
        · exact not_avoid_ceFract S h3 (w₁ := (0, 1)) (w₂ := (1, 0)) (x₀ := (0, 0)) (d := (1, 0))
            (a := -1) (b := -1) (c := -2) (β := -2 / 5) (s := -1) irrational_sqrt_two.neg (by
              rw [indicatorLp_counterexampleSet_eq]
              simp only [map_sub, hC, hV, map_zero, sub_zero]
              rw [diffOpLp_comm (0, 1) (1, 0) (ceFract 1 0 1), hU, map_zero, sub_self, zero_sub])
            rfl (fun t ↦ by
              simp only [lp.coeFn_neg, Pi.neg_apply, diffOpLp_apply, hceT, Prod.fst_add,
                Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
                zero_add, add_zero]; rw [show t + 1 + 1 = t + 2 by ring]; ring) (by norm_num)
        · push Not at h1 h2 h3
          obtain ⟨u₁, hu₁, hwu₁⟩ := h1; obtain ⟨u₂, hu₂, hwu₂⟩ := h2; obtain ⟨u₃, hu₃, hwu₃⟩ := h3
          have hne_w {a b u : ℤ × ℤ} (hu : u ∈ S.W) (ha : wedge a u = 0) (hb : wedge b u = 0)
              (hab : wedge a b ≠ 0) : False := by
            rw [wedge_def] at ha hb hab
            exact (isPrimitivePlanar_iff.mp
              ((isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 u hu)).1 <| Prod.ext
              ((mul_eq_zero.mp (by linear_combination b.1 * ha - a.1 * hb)).resolve_left hab)
              ((mul_eq_zero.mp (by linear_combination b.2 * ha - a.2 * hb)).resolve_left hab)
          have h12 : u₁ ≠ u₂ := fun h ↦ hne_w hu₁ hwu₁ (h ▸ hwu₂) (by rw [wedge_apply]; decide)
          have h13 : u₁ ≠ u₃ := fun h ↦ hne_w hu₁ hwu₁ (h ▸ hwu₃) (by rw [wedge_apply]; decide)
          have h23 : u₂ ≠ u₃ := fun h ↦ hne_w hu₂ hwu₂ (h ▸ hwu₃) (by rw [wedge_apply]; decide)
          let ws : Fin 3 → S.W := ![⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩]
          have hinj : Function.Injective ws := fun i j hij ↦ by
            have hij' := congrArg Subtype.val hij
            fin_cases i <;> fin_cases j <;> simp [ws, h12, h13, h23, h12.symm, h13.symm,
              h23.symm] at hij' ⊢
          have hc : (∑ i : Fin 3, ![wedge u₂ u₃, wedge u₃ u₁, wedge u₁ u₂] i •
              (ws i : ℤ × ℤ)) = 0 := by
            rw [Fin.sum_univ_three]; ext <;> simp [ws, wedge_def] <;> ring
          exact (isPlanarIndepPrimitiveSet_iff.mp S.W_indep).2 u₁ hu₁ u₂ hu₂ h12
            (Fintype.linearIndependent_iff.mp (hli.comp ws hinj) _ hc 2)

end Papers.arxiv_2505_06757
