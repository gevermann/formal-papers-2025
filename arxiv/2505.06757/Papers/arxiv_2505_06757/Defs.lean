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

public import PaperLib.Combinatorics.IntegerTiling.PeriodicTiling
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Ring.Int

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Function Spaces, Convolutions, Fourier Coefficients, and Conjecture Bridges (`arXiv:2505.06757v1`)

This module formalizes the bounded, compactly supported, and lattice-periodic function spaces,
the 17 commuting inclusions of Figure 1, discrete convolutions and convolution powers, unitary
character Fourier coefficients, and the $\ell^\infty$ formulations of Conjecture 1.1 and Open
Question 1.12 from Section 1 of Rachel Greenfeld and Terence Tao, *Some variants of the periodic
tiling conjecture* (`arXiv:2505.06757v1`). All declarations in this module hold under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.BoundedFun`, `compactlySupportedSubgroup`, `periodicSubgroup`,
  `finsuppToBoundedFun`, `periodicToBoundedFun`, `constLp`, `indicatorLp`, `indicatorFinsupp`,
  `mapBoundedFun`, `figure1_inclusions_injective_and_commute`: the spaces $\ell^\infty(G, R)$,
  $\ell^\infty(G, R)_{\mathrm{c}}$, and $\ell^\infty(G, R)_{\mathrm{p}}$ for
  $R \in \{\mathbb{Z}, \mathbb{Q}, \mathbb{R}, \mathbb{C}\}$ and the 17 commuting inclusions of
  Figure 1.
* `Papers.arxiv_2505_06757.convFinsupp`, `convLp`, `mulFinsupp`, `powFinsupp`, `charToLp`,
  `fourierCoeffChar`: discrete convolutions $f * a$, finitely supported convolution products and
  powers $f^{*n}$, and Fourier coefficients $\widehat{f}(\chi)$ at unitary characters
  $\chi : G \to S^1$.
* `Papers.arxiv_2505_06757.periodicTilingConjectureFor_iff_convLp`,
  `periodicTilingConjecture_iff_convLp`, `integerPeriodicTilingConjectureFor_iff_convLp`,
  `integerPeriodicTilingConjectureFor_fin_int_iff_convLp`: $\ell^\infty$ equivalences for
  Conjecture 1.1 and Open Question 1.12.

## Source correspondence

* `ptc_variants.tex:174-208`: `BoundedFun`,
  `compactlySupportedSubgroup`, `periodicSubgroup`, `mapBoundedFun`,
  `figure1_inclusions_injective_and_commute`, `convFinsupp`, `convLp`.
* `ptc_variants.tex:214-215`: `periodicTilingConjectureFor_iff_convLp`,
  `periodicTilingConjecture_iff_convLp`.
* `ptc_variants.tex:243`: `charToLp`, `fourierCoeffChar`, `convLp_charToLp_apply`,
  `convLp_charToLp_eq_zero_iff`.
* `ptc_variants.tex:318-319`: `integerPeriodicTilingConjectureFor_fin_int_iff_convLp`.

## Formalization notes

None.
-/

public section

open scoped ENNReal Pointwise

namespace Papers.arxiv_2505_06757

/-! ### 1. Bounded, Compactly Supported, and Periodic Function Spaces (Figure 1) -/

/-- The space $\ell^\infty(G, R)$ of norm-bounded functions $G \to R$, realized as Mathlib's
canonical `lp (fun _ : G ↦ R) ∞`. -/
abbrev BoundedFun (G R : Type*) [NormedAddCommGroup R] : Type _ :=
  lp (fun _ : G ↦ R) ∞

/-- Construct an element of $\ell^\infty(G, R)$ from a function $g : G \to R$ and an explicit
pointwise norm bound $M$. -/
noncomputable def mkBoundedFun {G R : Type*} [NormedAddCommGroup R] (g : G → R) (M : ℝ)
    (hM : ∀ x : G, ‖g x‖ ≤ M) : BoundedFun G R :=
  ⟨g, memℓp_infty ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩⟩

lemma mkBoundedFun_def {G R : Type*} [NormedAddCommGroup R] (g : G → R) (M : ℝ)
    (hM : ∀ x : G, ‖g x‖ ≤ M) :
    (mkBoundedFun g M hM : G → R) = g := by
  rfl

@[simp, grind =]
lemma mkBoundedFun_apply {G R : Type*} [NormedAddCommGroup R] (g : G → R) (M : ℝ)
    (hM : ∀ x : G, ‖g x‖ ≤ M) (x : G) :
    mkBoundedFun g M hM x = g x := by
  rfl

/-- Norm bound for `mkBoundedFun` when $0 \le M$. -/
theorem norm_mkBoundedFun_le {G R : Type*} [NormedAddCommGroup R] (g : G → R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x : G, ‖g x‖ ≤ M) :
    ‖mkBoundedFun g M hM‖ ≤ M :=
  lp.norm_le_of_forall_le hM0 hM

/-- Pointwise norm bound $\|a(x)\| \le \|a\|_{\ell^\infty}$ for $a \in \ell^\infty(G, R)$. -/
theorem norm_boundedFun_apply_le {G R : Type*} [NormedAddCommGroup R]
    (a : BoundedFun G R) (x : G) :
    ‖a x‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a x

/-- Argument translation $(S_h a)(x) = a(x + h)$ as an additive endomorphism of
$\ell^\infty(G, R)$. -/
noncomputable def shiftLp {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R] (h : G) :
    BoundedFun G R →+ BoundedFun G R where
  toFun a := mkBoundedFun (fun x ↦ a (x + h)) ‖a‖ (fun x ↦ norm_boundedFun_apply_le a (x + h))
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

lemma shiftLp_def {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R] (h : G)
    (a : BoundedFun G R) :
    (shiftLp h a : G → R) = fun x ↦ a (x + h) := by
  rfl

@[simp, grind =]
lemma shiftLp_apply {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) (a : BoundedFun G R) (x : G) :
    shiftLp h a x = a (x + h) := by
  rfl

@[simp]
lemma shiftLp_zero {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (a : BoundedFun G R) : shiftLp 0 a = a := by
  ext x
  simp

lemma shiftLp_add {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h₁ h₂ : G) (a : BoundedFun G R) :
    shiftLp (h₁ + h₂) a = shiftLp h₁ (shiftLp h₂ a) := by
  ext x
  simp [add_assoc, add_comm h₁ h₂]

/-- Translation is norm-nonincreasing on $\ell^\infty(G, R)$. -/
theorem norm_shiftLp_le {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) (a : BoundedFun G R) :
    ‖shiftLp h a‖ ≤ ‖a‖ :=
  lp.norm_le_of_forall_le (norm_nonneg a) (fun x ↦ norm_boundedFun_apply_le a (x + h))

/-- The additive subgroup $\ell^\infty(G, R)_{\mathrm{c}} \le \ell^\infty(G, R)$ of functions with
finite support. -/
def compactlySupportedSubgroup (G R : Type*) [NormedAddCommGroup R] :
    AddSubgroup (BoundedFun G R) where
  carrier := {f : BoundedFun G R | (Function.support (f : G → R)).Finite}
  zero_mem' := by
    change (Function.support ((0 : BoundedFun G R) : G → R)).Finite
    rw [lp.coeFn_zero, Function.support_zero]
    exact Set.finite_empty
  add_mem' {f g} hf hg := by
    change (Function.support (((f + g : BoundedFun G R) : G → R))).Finite
    rw [lp.coeFn_add]
    exact (hf.union hg).subset (Function.support_add _ _)
  neg_mem' {f} hf := by
    change (Function.support ((-f : BoundedFun G R) : G → R)).Finite
    rw [lp.coeFn_neg, Function.support_neg]
    exact hf

lemma compactlySupportedSubgroup_def (G R : Type*) [NormedAddCommGroup R] :
    (compactlySupportedSubgroup G R : Set (BoundedFun G R)) =
      {f : BoundedFun G R | (Function.support (f : G → R)).Finite} := by
  rfl

@[simp, grind =]
lemma mem_compactlySupportedSubgroup_iff {G R : Type*} [NormedAddCommGroup R]
    {f : BoundedFun G R} :
    f ∈ compactlySupportedSubgroup G R ↔ (Function.support (f : G → R)).Finite := by
  rfl

private lemma finite_support_finsupp {G R : Type*} [Zero R] (f : G →₀ R) :
    (Function.support (f : G → R)).Finite := by
  refine f.support.finite_toSet.subset ?_
  intro x hx
  exact Finsupp.mem_support_iff.mpr hx

/-- Canonical embedding $(G \to_0 R) \to_+ \ell^\infty(G, R)$ identifying finitely supported
functions with $\ell^\infty(G, R)_{\mathrm{c}}$. -/
noncomputable def finsuppToBoundedFun (G R : Type*) [NormedAddCommGroup R] :
    (G →₀ R) →+ BoundedFun G R where
  toFun f := mkBoundedFun (f : G → R) (∑ y ∈ f.support, ‖f y‖) fun x ↦ by
    classical
    by_cases hx : x ∈ f.support
    · exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) hx
    · rw [Finsupp.notMem_support_iff.mp hx, norm_zero]
      exact Finset.sum_nonneg fun y _ ↦ norm_nonneg (f y)
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp

lemma finsuppToBoundedFun_def (G R : Type*) [NormedAddCommGroup R] (f : G →₀ R) :
    (finsuppToBoundedFun G R f : G → R) = f := by
  rfl

@[simp, grind =]
lemma finsuppToBoundedFun_apply (G R : Type*) [NormedAddCommGroup R] (f : G →₀ R) (x : G) :
    finsuppToBoundedFun G R f x = f x := by
  rfl

/-- `finsuppToBoundedFun` is injective. -/
theorem finsuppToBoundedFun_injective (G R : Type*) [NormedAddCommGroup R] :
    Function.Injective (finsuppToBoundedFun G R) := by
  intro f g h
  ext x
  simpa using congrArg (fun u : BoundedFun G R ↦ u x) h

/-- Every image of `finsuppToBoundedFun` lies in $\ell^\infty(G, R)_{\mathrm{c}}$. -/
theorem finsuppToBoundedFun_mem_compactlySupportedSubgroup {G R : Type*}
    [NormedAddCommGroup R] (f : G →₀ R) :
    finsuppToBoundedFun G R f ∈ compactlySupportedSubgroup G R :=
  finite_support_finsupp f

/-- The range of `finsuppToBoundedFun` equals $\ell^\infty(G, R)_{\mathrm{c}}$. -/
theorem range_finsuppToBoundedFun (G R : Type*) [NormedAddCommGroup R] :
    (finsuppToBoundedFun G R).range = compactlySupportedSubgroup G R := by
  ext f
  simp only [AddMonoidHom.mem_range, mem_compactlySupportedSubgroup_iff]
  constructor
  · rintro ⟨f₀, rfl⟩
    exact finite_support_finsupp f₀
  · intro hf
    classical
    refine ⟨Finsupp.onFinset hf.toFinset (f : G → R) (fun x hx ↦ hf.mem_toFinset.mpr hx), ?_⟩
    ext x
    simp

/-- The additive subgroup $\ell^\infty(G, R)_{\mathrm{p}} \le \ell^\infty(G, R)$ of
lattice-periodic bounded functions. -/
def periodicSubgroup (G R : Type*) [AddCommGroup G] [NormedAddCommGroup R] :
    AddSubgroup (BoundedFun G R) where
  carrier := {g : BoundedFun G R | AddCommGroup.IsLatticePeriodicFun G (g : G → R)}
  zero_mem' := by
    change AddCommGroup.IsLatticePeriodicFun G ((0 : BoundedFun G R) : G → R)
    rw [lp.coeFn_zero]
    exact AddCommGroup.isLatticePeriodicFun_const G 0
  add_mem' {g₁ g₂} h₁ h₂ := by
    change AddCommGroup.IsLatticePeriodicFun G (((g₁ + g₂ : BoundedFun G R) : G → R))
    rw [lp.coeFn_add]
    exact h₁.add h₂
  neg_mem' {g} hg := by
    change AddCommGroup.IsLatticePeriodicFun G ((-g : BoundedFun G R) : G → R)
    rw [lp.coeFn_neg]
    exact hg.neg

lemma periodicSubgroup_def (G R : Type*) [AddCommGroup G] [NormedAddCommGroup R] :
    (periodicSubgroup G R : Set (BoundedFun G R)) =
      {g : BoundedFun G R | AddCommGroup.IsLatticePeriodicFun G (g : G → R)} := by
  rfl

@[simp, grind =]
lemma mem_periodicSubgroup_iff {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    {g : BoundedFun G R} :
    g ∈ periodicSubgroup G R ↔ AddCommGroup.IsLatticePeriodicFun G (g : G → R) := by
  rfl

/-- Every lattice-periodic function $g : G \to R$ has finite range, hence defines an element of
$\ell^\infty(G, R)$. -/
noncomputable def periodicToBoundedFun {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (g : G → R) (hg : AddCommGroup.IsLatticePeriodicFun G g) : BoundedFun G R :=
  ⟨g, memℓp_infty (hg.comp norm).finite_range.bddAbove⟩

lemma periodicToBoundedFun_def {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (g : G → R) (hg : AddCommGroup.IsLatticePeriodicFun G g) :
    (periodicToBoundedFun g hg : G → R) = g := by
  rfl

@[simp, grind =]
lemma periodicToBoundedFun_apply {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (g : G → R) (hg : AddCommGroup.IsLatticePeriodicFun G g) (x : G) :
    periodicToBoundedFun g hg x = g x := by
  rfl

/-- `periodicToBoundedFun g hg` belongs to $\ell^\infty(G, R)_{\mathrm{p}}$. -/
theorem periodicToBoundedFun_mem_periodicSubgroup {G R : Type*}
    [AddCommGroup G] [NormedAddCommGroup R] (g : G → R)
    (hg : AddCommGroup.IsLatticePeriodicFun G g) :
    periodicToBoundedFun g hg ∈ periodicSubgroup G R :=
  hg

/-- Constant function $x \mapsto c$ as an element of $\ell^\infty(G, R)$. -/
noncomputable def constLp (G : Type*) {R : Type*} [NormedAddCommGroup R] (c : R) :
    BoundedFun G R :=
  mkBoundedFun (fun _ ↦ c) ‖c‖ (fun _ ↦ le_rfl)

lemma constLp_def (G : Type*) {R : Type*} [NormedAddCommGroup R] (c : R) :
    (constLp G c : G → R) = fun _ ↦ c := by
  rfl

@[simp, grind =]
lemma constLp_apply (G : Type*) {R : Type*} [NormedAddCommGroup R] (c : R) (x : G) :
    constLp G c x = c := by
  rfl

@[simp]
lemma constLp_zero (G R : Type*) [NormedAddCommGroup R] :
    constLp G (0 : R) = 0 := by
  ext x
  simp

lemma constLp_add (G : Type*) {R : Type*} [NormedAddCommGroup R] (c₁ c₂ : R) :
    constLp G (c₁ + c₂) = constLp G c₁ + constLp G c₂ := by
  ext x
  simp

lemma constLp_neg (G : Type*) {R : Type*} [NormedAddCommGroup R] (c : R) :
    constLp G (-c) = -constLp G c := by
  ext x
  simp

/-- Every constant function belongs to $\ell^\infty(G, R)_{\mathrm{p}}$. -/
theorem constLp_mem_periodicSubgroup (G : Type*) {R : Type*}
    [AddCommGroup G] [NormedAddCommGroup R] (c : R) :
    constLp G c ∈ periodicSubgroup G R :=
  AddCommGroup.isLatticePeriodicFun_const G c

/-- Indicator function $\mathbf{1}_A \in \ell^\infty(G, R)$ of a subset $A \subseteq G$. -/
noncomputable def indicatorLp (G R : Type*) [NormedCommRing R] (A : Set G) : BoundedFun G R :=
  mkBoundedFun (A.indicator fun _ ↦ (1 : R)) ‖(1 : R)‖ fun x ↦ by
    classical
    by_cases hx : x ∈ A <;> simp [hx]

lemma indicatorLp_def (G R : Type*) [NormedCommRing R] (A : Set G) :
    (indicatorLp G R A : G → R) = A.indicator fun _ ↦ (1 : R) := by
  rfl

@[simp, grind =]
lemma indicatorLp_apply (G R : Type*) [NormedCommRing R] (A : Set G) (x : G) :
    indicatorLp G R A x = A.indicator (fun _ ↦ (1 : R)) x := by
  rfl

@[simp]
lemma indicatorLp_empty (G R : Type*) [NormedCommRing R] :
    indicatorLp G R ∅ = 0 := by
  ext x
  simp

@[simp]
lemma indicatorLp_univ (G R : Type*) [NormedCommRing R] :
    indicatorLp G R Set.univ = constLp G (1 : R) := by
  ext x
  simp

/-- Over a nontrivial normed commutative ring $R$,
$\mathbf{1}_A \in \ell^\infty(G, R)_{\mathrm{c}}$ if and only if $A$ is finite. -/
theorem indicatorLp_mem_compactlySupportedSubgroup_iff {G R : Type*}
    [NormedCommRing R] [Nontrivial R] {A : Set G} :
    indicatorLp G R A ∈ compactlySupportedSubgroup G R ↔ A.Finite := by
  rw [mem_compactlySupportedSubgroup_iff]
  have hsupp : Function.support (indicatorLp G R A : G → R) = A := by
    ext x
    classical
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsupp]

/-- Over a nontrivial normed commutative ring $R$,
$\mathbf{1}_A \in \ell^\infty(G, R)_{\mathrm{p}}$ if and only if $A$ is a lattice-periodic subset
of $G$. -/
theorem indicatorLp_mem_periodicSubgroup_iff {G R : Type*}
    [AddCommGroup G] [NormedCommRing R] [Nontrivial R] {A : Set G} :
    indicatorLp G R A ∈ periodicSubgroup G R ↔ AddCommGroup.IsLatticePeriodicSet G A := by
  rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff,
    AddCommGroup.isLatticePeriodicSet_iff]
  classical
  constructor
  · rintro ⟨Γ, hΓ, hper⟩
    refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
    have hval := hper x γ hγ
    simp only [indicatorLp_apply] at hval
    by_cases hx : x ∈ A <;> by_cases hxγ : x + γ ∈ A <;> simp_all
  · rintro ⟨Γ, hΓ, hper⟩
    refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
    simp only [indicatorLp_apply]
    by_cases hx : x ∈ A
    · simp [hx, (hper x γ hγ).mpr hx]
    · simp [hx, mt (hper x γ hγ).mp hx]

/-- Finitely supported indicator function $\mathbf{1}_F \in (G \to_0 R)$ of a finite subset
$F \subseteq G$. -/
noncomputable def indicatorFinsupp {G : Type*} (F : Finset G) (R : Type*) [Semiring R] :
    G →₀ R := by
  classical
  exact F.sum fun y ↦ Finsupp.single y (1 : R)

@[simp, grind =]
lemma indicatorFinsupp_apply {G : Type*} (F : Finset G) (R : Type*) [Semiring R] (x : G) :
    indicatorFinsupp F R x = (F : Set G).indicator (fun _ ↦ (1 : R)) x := by
  classical
  change (F.sum fun y ↦ Finsupp.single y (1 : R)) x = (F : Set G).indicator (fun _ ↦ (1 : R)) x
  induction F using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
      rw [Finset.sum_insert hy, Finsupp.add_apply, ih]
      by_cases hxy : x = y
      · subst hxy; simp [hy]
      · by_cases hxs : x ∈ s <;> simp [hxy, hxs]

/-- Support of $\mathbf{1}_F$ over a nontrivial semiring equals $F$. -/
theorem support_indicatorFinsupp {G : Type*} (F : Finset G) (R : Type*)
    [Semiring R] [Nontrivial R] :
    (indicatorFinsupp F R).support = F := by
  ext x
  classical
  by_cases hx : x ∈ F <;> simp [hx]

/-- Embedding $\mathbf{1}_F$ into $\ell^\infty(G, R)$ yields `indicatorLp G R F`. -/
@[simp]
theorem finsuppToBoundedFun_indicatorFinsupp {G R : Type*} [NormedCommRing R] (F : Finset G) :
    finsuppToBoundedFun G R (indicatorFinsupp F R) = indicatorLp G R (F : Set G) := by
  ext x
  simp

/-- Pushforward of bounded functions along a norm-bounded ring homomorphism
$\varphi : R \to+* S$. -/
noncomputable def mapBoundedFun (G : Type*) {R S : Type*} [NormedRing R] [NormedRing S]
    (φ : R →+* S) (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖) :
    BoundedFun G R →+ BoundedFun G S where
  toFun a :=
    mkBoundedFun (fun x ↦ φ (a x)) (max (Classical.choose hbound) 0 * ‖a‖) fun x ↦ by
      have hC := Classical.choose_spec hbound
      calc
        ‖φ (a x)‖ ≤ Classical.choose hbound * ‖a x‖ := hC (a x)
        _ ≤ max (Classical.choose hbound) 0 * ‖a x‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg (a x))
        _ ≤ max (Classical.choose hbound) 0 * ‖a‖ :=
          mul_le_mul_of_nonneg_left (norm_boundedFun_apply_le a x) (le_max_right _ 0)
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

lemma mapBoundedFun_def (G : Type*) {R S : Type*} [NormedRing R] [NormedRing S]
    (φ : R →+* S) (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖)
    (a : BoundedFun G R) :
    (mapBoundedFun G φ hbound a : G → S) = fun x ↦ φ (a x) := by
  rfl

@[simp, grind =]
lemma mapBoundedFun_apply (G : Type*) {R S : Type*} [NormedRing R] [NormedRing S]
    (φ : R →+* S) (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖)
    (a : BoundedFun G R) (x : G) :
    mapBoundedFun G φ hbound a x = φ (a x) := by
  rfl

/-- `mapBoundedFun` is injective whenever the underlying ring homomorphism $\varphi$ is
injective. -/
theorem mapBoundedFun_injective (G : Type*) {R S : Type*} [NormedRing R] [NormedRing S]
    {φ : R →+* S} (hφ : Function.Injective φ)
    (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖) :
    Function.Injective (mapBoundedFun G φ hbound) := by
  intro a b hab
  ext x
  exact hφ (congrArg (fun u : BoundedFun G S ↦ u x) hab)

/-- `mapBoundedFun` preserves and reflects $\ell^\infty(G, -)_{\mathrm{c}}$ for injective
$\varphi$. -/
theorem mapBoundedFun_mem_compactlySupportedSubgroup_iff {G R S : Type*}
    [NormedRing R] [NormedRing S]
    {φ : R →+* S} (hφ : Function.Injective φ)
    (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖) (a : BoundedFun G R) :
    mapBoundedFun G φ hbound a ∈ compactlySupportedSubgroup G S ↔
      a ∈ compactlySupportedSubgroup G R := by
  simp only [mem_compactlySupportedSubgroup_iff]
  have hsupp : Function.support (mapBoundedFun G φ hbound a : G → S) =
      Function.support (a : G → R) := by
    ext x
    simp [map_eq_zero_iff φ hφ]
  rw [hsupp]

/-- `mapBoundedFun` preserves and reflects $\ell^\infty(G, -)_{\mathrm{p}}$ for injective
$\varphi$. -/
theorem mapBoundedFun_mem_periodicSubgroup_iff {G R S : Type*}
    [AddCommGroup G] [NormedRing R] [NormedRing S]
    {φ : R →+* S} (hφ : Function.Injective φ)
    (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖) (a : BoundedFun G R) :
    mapBoundedFun G φ hbound a ∈ periodicSubgroup G S ↔
      a ∈ periodicSubgroup G R := by
  simp only [mem_periodicSubgroup_iff]
  constructor
  · intro ha
    rw [AddCommGroup.isLatticePeriodicFun_iff] at ha ⊢
    rcases ha with ⟨Γ, hΓ, hper⟩
    exact ⟨Γ, hΓ, fun x γ hγ ↦ hφ (hper x γ hγ)⟩
  · exact fun ha ↦ ha.comp φ

/-- Canonical inclusion $\ell^\infty(G, \mathbb{Z}) \hookrightarrow \ell^\infty(G, \mathbb{Q})$
from Figure 1. -/
noncomputable def intToRatBoundedFun (G : Type*) : BoundedFun G ℤ →+ BoundedFun G ℚ :=
  mapBoundedFun G (Int.castRingHom ℚ) ⟨1, fun r ↦ by simp⟩

/-- Canonical inclusion $\ell^\infty(G, \mathbb{Q}) \hookrightarrow \ell^\infty(G, \mathbb{R})$
from Figure 1. -/
noncomputable def ratToRealBoundedFun (G : Type*) : BoundedFun G ℚ →+ BoundedFun G ℝ :=
  mapBoundedFun G (Rat.castHom ℝ) ⟨1, fun r ↦ by
    rw [one_mul]
    change ‖(r : ℝ)‖ ≤ ‖r‖
    rw [Rat.norm_cast_real]⟩

/-- Canonical inclusion $\ell^\infty(G, \mathbb{R}) \hookrightarrow \ell^\infty(G, \mathbb{C})$
from Figure 1. -/
noncomputable def realToComplexBoundedFun (G : Type*) : BoundedFun G ℝ →+ BoundedFun G ℂ :=
  mapBoundedFun G Complex.ofRealHom ⟨1, fun r ↦ by simp⟩

@[simp, grind =]
lemma intToRatBoundedFun_apply (G : Type*) (a : BoundedFun G ℤ) (x : G) :
    intToRatBoundedFun G a x = (a x : ℚ) := by
  rfl

@[simp, grind =]
lemma ratToRealBoundedFun_apply (G : Type*) (a : BoundedFun G ℚ) (x : G) :
    ratToRealBoundedFun G a x = (a x : ℝ) := by
  rfl

@[simp, grind =]
lemma realToComplexBoundedFun_apply (G : Type*) (a : BoundedFun G ℝ) (x : G) :
    realToComplexBoundedFun G a x = (a x : ℂ) := by
  rfl

theorem intToRatBoundedFun_injective (G : Type*) :
    Function.Injective (intToRatBoundedFun G) :=
  mapBoundedFun_injective G Int.cast_injective _

theorem ratToRealBoundedFun_injective (G : Type*) :
    Function.Injective (ratToRealBoundedFun G) :=
  mapBoundedFun_injective G Rat.cast_injective _

theorem realToComplexBoundedFun_injective (G : Type*) :
    Function.Injective (realToComplexBoundedFun G) :=
  mapBoundedFun_injective G Complex.ofReal_injective _

/-- Induced top-row inclusion
$\ell^\infty(G, \mathbb{Z})_{\mathrm{c}} \hookrightarrow \ell^\infty(G, \mathbb{Q})_{\mathrm{c}}$
of Figure 1. -/
noncomputable def intToRatCompact (G : Type*) :
    compactlySupportedSubgroup G ℤ →+ compactlySupportedSubgroup G ℚ where
  toFun f := ⟨intToRatBoundedFun G f.1,
    (mapBoundedFun_mem_compactlySupportedSubgroup_iff Int.cast_injective _ f.1).mpr f.2⟩
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Induced top-row inclusion
$\ell^\infty(G, \mathbb{Q})_{\mathrm{c}} \hookrightarrow \ell^\infty(G, \mathbb{R})_{\mathrm{c}}$
of Figure 1. -/
noncomputable def ratToRealCompact (G : Type*) :
    compactlySupportedSubgroup G ℚ →+ compactlySupportedSubgroup G ℝ where
  toFun f := ⟨ratToRealBoundedFun G f.1,
    (mapBoundedFun_mem_compactlySupportedSubgroup_iff Rat.cast_injective _ f.1).mpr f.2⟩
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Induced top-row inclusion
$\ell^\infty(G, \mathbb{R})_{\mathrm{c}} \hookrightarrow \ell^\infty(G, \mathbb{C})_{\mathrm{c}}$
of Figure 1. -/
noncomputable def realToComplexCompact (G : Type*) :
    compactlySupportedSubgroup G ℝ →+ compactlySupportedSubgroup G ℂ where
  toFun f := ⟨realToComplexBoundedFun G f.1,
    (mapBoundedFun_mem_compactlySupportedSubgroup_iff Complex.ofReal_injective _ f.1).mpr f.2⟩
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Induced bottom-row inclusion
$\ell^\infty(G, \mathbb{Z})_{\mathrm{p}} \hookrightarrow \ell^\infty(G, \mathbb{Q})_{\mathrm{p}}$
of Figure 1. -/
noncomputable def intToRatPeriodic (G : Type*) [AddCommGroup G] :
    periodicSubgroup G ℤ →+ periodicSubgroup G ℚ where
  toFun g := ⟨intToRatBoundedFun G g.1,
    (mapBoundedFun_mem_periodicSubgroup_iff Int.cast_injective _ g.1).mpr g.2⟩
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Induced bottom-row inclusion
$\ell^\infty(G, \mathbb{Q})_{\mathrm{p}} \hookrightarrow \ell^\infty(G, \mathbb{R})_{\mathrm{p}}$
of Figure 1. -/
noncomputable def ratToRealPeriodic (G : Type*) [AddCommGroup G] :
    periodicSubgroup G ℚ →+ periodicSubgroup G ℝ where
  toFun g := ⟨ratToRealBoundedFun G g.1,
    (mapBoundedFun_mem_periodicSubgroup_iff Rat.cast_injective _ g.1).mpr g.2⟩
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Induced bottom-row inclusion
$\ell^\infty(G, \mathbb{R})_{\mathrm{p}} \hookrightarrow \ell^\infty(G, \mathbb{C})_{\mathrm{p}}$
of Figure 1. -/
noncomputable def realToComplexPeriodic (G : Type*) [AddCommGroup G] :
    periodicSubgroup G ℝ →+ periodicSubgroup G ℂ where
  toFun g := ⟨realToComplexBoundedFun G g.1,
    (mapBoundedFun_mem_periodicSubgroup_iff Complex.ofReal_injective _ g.1).mpr g.2⟩
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- Injectivity and square-commutativity of all 17 inclusions in Figure 1. -/
theorem figure1_inclusions_injective_and_commute (G : Type*) [AddCommGroup G] :
    Function.Injective (intToRatCompact G) ∧
      Function.Injective (ratToRealCompact G) ∧
      Function.Injective (realToComplexCompact G) ∧
      Function.Injective (intToRatBoundedFun G) ∧
      Function.Injective (ratToRealBoundedFun G) ∧
      Function.Injective (realToComplexBoundedFun G) ∧
      Function.Injective (intToRatPeriodic G) ∧
      Function.Injective (ratToRealPeriodic G) ∧
      Function.Injective (realToComplexPeriodic G) ∧
      Function.Injective (compactlySupportedSubgroup G ℤ).subtype ∧
      Function.Injective (compactlySupportedSubgroup G ℚ).subtype ∧
      Function.Injective (compactlySupportedSubgroup G ℝ).subtype ∧
      Function.Injective (compactlySupportedSubgroup G ℂ).subtype ∧
      Function.Injective (periodicSubgroup G ℤ).subtype ∧
      Function.Injective (periodicSubgroup G ℚ).subtype ∧
      Function.Injective (periodicSubgroup G ℝ).subtype ∧
      Function.Injective (periodicSubgroup G ℂ).subtype ∧
      (compactlySupportedSubgroup G ℚ).subtype.comp (intToRatCompact G) =
        (intToRatBoundedFun G).comp (compactlySupportedSubgroup G ℤ).subtype ∧
      (compactlySupportedSubgroup G ℝ).subtype.comp (ratToRealCompact G) =
        (ratToRealBoundedFun G).comp (compactlySupportedSubgroup G ℚ).subtype ∧
      (compactlySupportedSubgroup G ℂ).subtype.comp (realToComplexCompact G) =
        (realToComplexBoundedFun G).comp (compactlySupportedSubgroup G ℝ).subtype ∧
      (periodicSubgroup G ℚ).subtype.comp (intToRatPeriodic G) =
        (intToRatBoundedFun G).comp (periodicSubgroup G ℤ).subtype ∧
      (periodicSubgroup G ℝ).subtype.comp (ratToRealPeriodic G) =
        (ratToRealBoundedFun G).comp (periodicSubgroup G ℚ).subtype ∧
      (periodicSubgroup G ℂ).subtype.comp (realToComplexPeriodic G) =
        (realToComplexBoundedFun G).comp (periodicSubgroup G ℝ).subtype := by
  refine ⟨?_, ?_, ?_, intToRatBoundedFun_injective G, ratToRealBoundedFun_injective G,
    realToComplexBoundedFun_injective G, ?_, ?_, ?_, Subtype.val_injective,
    Subtype.val_injective, Subtype.val_injective, Subtype.val_injective,
    Subtype.val_injective, Subtype.val_injective, Subtype.val_injective,
    Subtype.val_injective, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a b h; exact Subtype.ext (intToRatBoundedFun_injective G (congrArg Subtype.val h))
  · intro a b h; exact Subtype.ext (ratToRealBoundedFun_injective G (congrArg Subtype.val h))
  · intro a b h; exact Subtype.ext (realToComplexBoundedFun_injective G (congrArg Subtype.val h))
  · intro a b h; exact Subtype.ext (intToRatBoundedFun_injective G (congrArg Subtype.val h))
  · intro a b h; exact Subtype.ext (ratToRealBoundedFun_injective G (congrArg Subtype.val h))
  · intro a b h; exact Subtype.ext (realToComplexBoundedFun_injective G (congrArg Subtype.val h))

/-! ### 2. Discrete Convolutions, Convolution Powers, and Fourier Coefficients -/

/-- Discrete convolution $(f * a)(x) = \sum_{y \in \mathrm{supp}(f)} f(y) \cdot a(x - y)$ of a
finitely supported scalar weight $f : G \to_0 R$ with an arbitrary $M$-valued function
$a : G \to M$. -/
def convFinsupp {G R M : Type*} [AddCommGroup G] [Semiring R] [AddCommMonoid M] [Module R M]
    (f : G →₀ R) (a : G → M) : G → M :=
  fun x ↦ ∑ y ∈ f.support, f y • a (x - y)

lemma convFinsupp_def {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f : G →₀ R) (a : G → M) :
    convFinsupp f a = fun x ↦ ∑ y ∈ f.support, f y • a (x - y) := by
  rfl

@[simp, grind =]
lemma convFinsupp_apply {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f : G →₀ R) (a : G → M) (x : G) :
    convFinsupp f a x = ∑ y ∈ f.support, f y • a (x - y) := by
  rfl

@[simp]
lemma convFinsupp_zero_left {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (a : G → M) :
    convFinsupp (0 : G →₀ R) a = 0 := by
  ext x; simp

@[simp]
lemma convFinsupp_zero_right {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f : G →₀ R) :
    convFinsupp f (0 : G → M) = 0 := by
  ext x; simp

lemma convFinsupp_add_left {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f₁ f₂ : G →₀ R) (a : G → M) :
    convFinsupp (f₁ + f₂) a = convFinsupp f₁ a + convFinsupp f₂ a := by
  classical
  ext x
  have h₁ : convFinsupp f₁ a x = ∑ y ∈ f₁.support ∪ f₂.support, f₁ y • a (x - y) := by
    rw [convFinsupp_apply]
    refine Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hy, zero_smul]
  have h₂ : convFinsupp f₂ a x = ∑ y ∈ f₁.support ∪ f₂.support, f₂ y • a (x - y) := by
    rw [convFinsupp_apply]
    refine Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hy, zero_smul]
  have h₁₂ : convFinsupp (f₁ + f₂) a x =
      ∑ y ∈ f₁.support ∪ f₂.support, (f₁ y + f₂ y) • a (x - y) := by
    rw [convFinsupp_apply]
    refine Finset.sum_subset Finsupp.support_add fun y _ hy ↦ ?_
    have h0 : (f₁ + f₂) y = 0 := Finsupp.notMem_support_iff.mp hy
    change (f₁ + f₂) y • a (x - y) = 0
    rw [h0, zero_smul]
  rw [Pi.add_apply, h₁, h₂, h₁₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ add_smul (f₁ y) (f₂ y) (a (x - y))

lemma convFinsupp_add_right {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f : G →₀ R) (a₁ a₂ : G → M) :
    convFinsupp f (a₁ + a₂) = convFinsupp f a₁ + convFinsupp f a₂ := by
  ext x; simp [smul_add, Finset.sum_add_distrib]

lemma convFinsupp_neg_left {G R M : Type*} [AddCommGroup G] [Ring R]
    [AddCommGroup M] [Module R M] (f : G →₀ R) (a : G → M) :
    convFinsupp (-f) a = -convFinsupp f a := by
  ext x; simp

lemma convFinsupp_neg_right {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommGroup M] [Module R M] (f : G →₀ R) (a : G → M) :
    convFinsupp f (-a) = -convFinsupp f a := by
  ext x; simp

lemma convFinsupp_sub_left {G R M : Type*} [AddCommGroup G] [Ring R]
    [AddCommGroup M] [Module R M] (f₁ f₂ : G →₀ R) (a : G → M) :
    convFinsupp (f₁ - f₂) a = convFinsupp f₁ a - convFinsupp f₂ a := by
  rw [sub_eq_add_neg, convFinsupp_add_left, convFinsupp_neg_left, sub_eq_add_neg]

lemma convFinsupp_sub_right {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommGroup M] [Module R M] (f : G →₀ R) (a₁ a₂ : G → M) :
    convFinsupp f (a₁ - a₂) = convFinsupp f a₁ - convFinsupp f a₂ := by
  rw [sub_eq_add_neg, convFinsupp_add_right, convFinsupp_neg_right, sub_eq_add_neg]

lemma convFinsupp_single {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (y₀ : G) (c : R) (a : G → M) (x : G) :
    convFinsupp (Finsupp.single y₀ c) a x = c • a (x - y₀) := by
  classical
  rw [convFinsupp_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy
      simp [hy.symm]
    · intro hy₀
      exact absurd (Finsupp.mem_support_iff.mpr (by simpa using hc)) hy₀

/-- Discrete convolution product $f_1 * f_2 \in (G \to_0 R)$ of two finitely supported functions. -/
noncomputable def mulFinsupp {G R : Type*} [AddCommGroup G] [Semiring R]
    (f₁ f₂ : G →₀ R) : G →₀ R :=
  f₁.sum fun u c₁ ↦ f₂.sum fun v c₂ ↦ Finsupp.single (u + v) (c₁ * c₂)

/-- Associativity $(f_1 * f_2) * a = f_1 * (f_2 * a)$ for `convFinsupp`. -/
theorem convFinsupp_mulFinsupp {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f₁ f₂ : G →₀ R) (a : G → M) :
    convFinsupp (mulFinsupp f₁ f₂) a = convFinsupp f₁ (convFinsupp f₂ a) := by
  classical
  have hlin : ∀ (s : Finset G) (g : G → G →₀ R),
      convFinsupp (∑ u ∈ s, g u) a = ∑ u ∈ s, convFinsupp (g u) a := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih => rw [Finset.sum_insert hu, convFinsupp_add_left, ih, Finset.sum_insert hu]
  rw [mulFinsupp, Finsupp.sum, hlin]
  ext x
  simp only [Finset.sum_apply]
  rw [convFinsupp_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finsupp.sum, hlin, Finset.sum_apply, convFinsupp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [convFinsupp_single, mul_smul, sub_add_eq_sub_sub]

/-- Iterated convolution power $f^{*n} \in (G \to_0 R)$. -/
noncomputable def powFinsupp {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : G →₀ R) : ℕ → (G →₀ R)
  | 0 => Finsupp.single 0 1
  | n + 1 => mulFinsupp f (powFinsupp f n)

@[simp]
lemma powFinsupp_zero {G R : Type*} [AddCommGroup G] [Semiring R] (f : G →₀ R) :
    powFinsupp f 0 = Finsupp.single 0 1 := by
  rfl

@[simp]
lemma powFinsupp_succ {G R : Type*} [AddCommGroup G] [Semiring R] (f : G →₀ R) (n : ℕ) :
    powFinsupp f (n + 1) = mulFinsupp f (powFinsupp f n) := by
  rfl

/-- Bounded discrete convolution $f * a \in \ell^\infty(G, R)$ of $f : G \to_0 R$ with
$a \in \ell^\infty(G, R)$. -/
noncomputable def convLp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a : BoundedFun G R) : BoundedFun G R :=
  mkBoundedFun (convFinsupp f (a : G → R)) ((∑ y ∈ f.support, ‖f y‖) * ‖a‖) fun x ↦ by
    calc
      ‖convFinsupp f (a : G → R) x‖
        = ‖∑ y ∈ f.support, f y * a (x - y)‖ := rfl
      _ ≤ ∑ y ∈ f.support, ‖f y * a (x - y)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ f.support, ‖f y‖ * ‖a‖ := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact (norm_mul_le (f y) (a (x - y))).trans
            (mul_le_mul_of_nonneg_left (norm_boundedFun_apply_le a (x - y)) (norm_nonneg (f y)))
      _ = (∑ y ∈ f.support, ‖f y‖) * ‖a‖ := (Finset.sum_mul _ _ _).symm

lemma convLp_def {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a : BoundedFun G R) :
    (convLp f a : G → R) = convFinsupp f (a : G → R) := by
  rfl

@[simp, grind =]
lemma convLp_apply {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a : BoundedFun G R) (x : G) :
    convLp f a x = ∑ y ∈ f.support, f y * a (x - y) := by
  rfl

@[simp]
lemma convLp_zero_left {G R : Type*} [AddCommGroup G] [NormedCommRing R] (a : BoundedFun G R) :
    convLp (0 : G →₀ R) a = 0 := by
  ext x; simp

@[simp]
lemma convLp_zero_right {G R : Type*} [AddCommGroup G] [NormedCommRing R] (f : G →₀ R) :
    convLp f (0 : BoundedFun G R) = 0 := by
  ext x; simp

lemma convLp_add_left {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f₁ f₂ : G →₀ R) (a : BoundedFun G R) :
    convLp (f₁ + f₂) a = convLp f₁ a + convLp f₂ a := by
  ext x; exact congrFun (convFinsupp_add_left f₁ f₂ (a : G → R)) x

lemma convLp_add_right {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a₁ a₂ : BoundedFun G R) :
    convLp f (a₁ + a₂) = convLp f a₁ + convLp f a₂ := by
  ext x; exact congrFun (convFinsupp_add_right f (a₁ : G → R) (a₂ : G → R)) x

lemma convLp_neg_left {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a : BoundedFun G R) :
    convLp (-f) a = -convLp f a := by
  ext x; exact congrFun (convFinsupp_neg_left f (a : G → R)) x

lemma convLp_neg_right {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a : BoundedFun G R) :
    convLp f (-a) = -convLp f a := by
  ext x; exact congrFun (convFinsupp_neg_right f (a : G → R)) x

lemma convLp_sub_left {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f₁ f₂ : G →₀ R) (a : BoundedFun G R) :
    convLp (f₁ - f₂) a = convLp f₁ a - convLp f₂ a := by
  rw [sub_eq_add_neg, convLp_add_left, convLp_neg_left, sub_eq_add_neg]

lemma convLp_sub_right {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (a₁ a₂ : BoundedFun G R) :
    convLp f (a₁ - a₂) = convLp f a₁ - convLp f a₂ := by
  rw [sub_eq_add_neg, convLp_add_right, convLp_neg_right, sub_eq_add_neg]

lemma convLp_smul_right {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (c : R) (a : BoundedFun G R) :
    convLp f (c • a) = c • convLp f a := by
  ext x
  simp only [convLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

@[simp]
lemma convLp_single {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (y₀ : G) (c : R) (a : BoundedFun G R) :
    convLp (Finsupp.single y₀ c) a = c • shiftLp (-y₀) a := by
  ext x
  have h := convFinsupp_single y₀ c (a : G → R) x
  simpa [sub_eq_add_neg] using h

/-- Associativity $(f_1 * f_2) * a = f_1 * (f_2 * a)$ for `convLp`. -/
theorem convLp_mulFinsupp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f₁ f₂ : G →₀ R) (a : BoundedFun G R) :
    convLp (mulFinsupp f₁ f₂) a = convLp f₁ (convLp f₂ a) := by
  ext x
  exact congrFun (convFinsupp_mulFinsupp f₁ f₂ (a : G → R)) x

@[simp]
lemma convLp_constLp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (c : R) :
    convLp f (constLp G c) = constLp G ((∑ y ∈ f.support, f y) * c) := by
  ext x
  simp [Finset.sum_mul]

/-- Convolution commutes with argument shifts. -/
theorem convLp_shiftLp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) (h : G) (a : BoundedFun G R) :
    convLp f (shiftLp h a) = shiftLp h (convLp f a) := by
  ext x
  simp only [convLp_apply, shiftLp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsub : x - y + h = x + h - y := by abel
  rw [hsub]

/-- $\ell^\infty(G, R)_{\mathrm{p}}$ is closed under convolution with any $f : G \to_0 R$. -/
theorem convLp_mem_periodicSubgroup {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (f : G →₀ R) {a : BoundedFun G R} (ha : a ∈ periodicSubgroup G R) :
    convLp f a ∈ periodicSubgroup G R := by
  rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff] at ha ⊢
  rcases ha with ⟨Γ, hΓ, hper⟩
  refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
  simp only [convLp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsub : x + γ - y = x - y + γ := by abel
  rw [hsub, hper (x - y) γ hγ]

/-- Convolution commutes with norm-bounded ring homomorphisms (in particular the casts
$\mathbb{Z} \to \mathbb{Q} \to \mathbb{R} \to \mathbb{C}$). -/
theorem mapBoundedFun_convLp {G R S : Type*} [AddCommGroup G] [NormedCommRing R] [NormedCommRing S]
    (φ : R →+* S) (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖)
    (f : G →₀ R) (a : BoundedFun G R) :
    mapBoundedFun G φ hbound (convLp f a) =
      convLp (f.mapRange φ φ.map_zero) (mapBoundedFun G φ hbound a) := by
  classical
  ext x
  change φ (∑ y ∈ f.support, f y * a (x - y)) =
    ∑ y ∈ (f.mapRange φ φ.map_zero).support, φ (f y) * φ (a (x - y))
  rw [map_sum]
  symm
  refine Finset.sum_subset (s₁ := (f.mapRange φ φ.map_zero).support) (s₂ := f.support)
    Finsupp.support_mapRange ?_ |> Eq.trans <|
    Finset.sum_congr rfl fun y _ ↦ (map_mul φ _ _).symm
  intro y _ hy
  have hfy : φ (f y) = 0 := by
    have h0 := Finsupp.notMem_support_iff.mp hy
    simpa using h0
  rw [hfy, zero_mul]

/-- A unitary character $\chi : G \to S^1$ viewed as an element of $\ell^\infty(G, \mathbb{C})$. -/
noncomputable def charToLp {G : Type*} [AddCommGroup G] (χ : AddChar G Circle) :
    BoundedFun G ℂ :=
  mkBoundedFun (fun x ↦ (χ x : ℂ)) 1 (fun x ↦ by simp)

lemma charToLp_def {G : Type*} [AddCommGroup G] (χ : AddChar G Circle) :
    (charToLp χ : G → ℂ) = fun x ↦ (χ x : ℂ) := by
  rfl

@[simp, grind =]
lemma charToLp_apply {G : Type*} [AddCommGroup G] (χ : AddChar G Circle) (x : G) :
    charToLp χ x = (χ x : ℂ) := by
  rfl

/-- No unitary character vanishes in $\ell^\infty(G, \mathbb{C})$. -/
theorem charToLp_ne_zero {G : Type*} [AddCommGroup G] (χ : AddChar G Circle) :
    charToLp χ ≠ 0 := by
  intro h
  have h0 : charToLp χ 0 = 0 := congrArg (fun u : BoundedFun G ℂ ↦ u 0) h
  simp at h0

/-- The Fourier coefficient $\widehat{f}(\chi) = \sum_{x \in G} f(x) \overline{\chi(x)}$ of a
finitely supported complex function $f : G \to_0 \mathbb{C}$ at a unitary character
$\chi : G \to S^1$. -/
def fourierCoeffChar {G : Type*} [AddCommGroup G] (f : G →₀ ℂ) (χ : AddChar G Circle) : ℂ :=
  ∑ x ∈ f.support, f x * star (χ x : ℂ)

lemma fourierCoeffChar_def {G : Type*} [AddCommGroup G] (f : G →₀ ℂ) (χ : AddChar G Circle) :
    fourierCoeffChar f χ = ∑ x ∈ f.support, f x * star (χ x : ℂ) := by
  rfl

/-- Convolving $f$ with a unitary character $\chi$ multiplies $\chi$ by $\widehat{f}(\chi)$. -/
theorem convLp_charToLp_apply {G : Type*} [AddCommGroup G]
    (f : G →₀ ℂ) (χ : AddChar G Circle) (x : G) :
    convLp f (charToLp χ) x = (χ x : ℂ) * fourierCoeffChar f χ := by
  rw [convLp_apply, fourierCoeffChar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hchar : (χ (x - y) : ℂ) = (χ x : ℂ) * star (χ y : ℂ) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
      Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
  rw [charToLp_apply, hchar]
  ring

/-- $f * \chi = 0$ in $\ell^\infty(G, \mathbb{C})$ if and only if $\widehat{f}(\chi) = 0$. -/
theorem convLp_charToLp_eq_zero_iff {G : Type*} [AddCommGroup G]
    (f : G →₀ ℂ) (χ : AddChar G Circle) :
    convLp f (charToLp χ) = 0 ↔ fourierCoeffChar f χ = 0 := by
  constructor
  · intro h
    have h0 : convLp f (charToLp χ) 0 = 0 := congrArg (fun u : BoundedFun G ℂ ↦ u 0) h
    rw [convLp_charToLp_apply] at h0
    simpa using h0
  · intro h
    ext x
    rw [convLp_charToLp_apply, h, mul_zero]
    rfl

/-! ### 3. Conjecture 1.1 and Open Question 1.12 -/

/-- Level-$k$ translational multi-tiling is equivalent to the $\ell^\infty(G, \mathbb{Z})$
convolution equation $\mathbf{1}_F * \mathbf{1}_A = k$. -/
theorem isTranslationalMultiTiling_iff_convLp {G : Type*} [AddCommGroup G]
    (k : ℕ) (F : Finset G) (A : Set G) :
    AddCommGroup.IsTranslationalMultiTiling G k F A ↔
      convLp (indicatorFinsupp F ℤ) (indicatorLp G ℤ A) = constLp G (k : ℤ) := by
  rw [AddCommGroup.isTranslationalMultiTiling_iff_sum_indicator, lp.ext_iff, funext_iff]
  refine forall_congr' fun x ↦ ?_
  classical
  have hsupp : (indicatorFinsupp F ℤ).support = F := support_indicatorFinsupp F ℤ
  rw [convLp_apply, hsupp, constLp_apply]
  have hlhs :
      (∑ y ∈ F, indicatorFinsupp F ℤ y * indicatorLp G ℤ A (x - y)) =
        ∑ y ∈ F, A.indicator (1 : G → ℤ) (x - y) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [hy]
    rfl
  rw [hlhs]

/-- Translational monotiling is equivalent to $\mathbf{1}_F * \mathbf{1}_A = 1$ in
$\ell^\infty(G, \mathbb{Z})$. -/
theorem isTranslationalTiling_iff_convLp {G : Type*} [AddCommGroup G]
    (F : Finset G) (A : Set G) :
    AddCommGroup.IsTranslationalTiling G F A ↔
      convLp (indicatorFinsupp F ℤ) (indicatorLp G ℤ A) = constLp G 1 := by
  simpa using isTranslationalMultiTiling_iff_convLp (G := G) 1 F A

/-- Equivalence between `AddCommGroup.PeriodicTilingConjectureFor G` and the
$\ell^\infty(G, \mathbb{Z})$ indicator convolution formulation of Conjecture 1.1. -/
theorem periodicTilingConjectureFor_iff_convLp (G : Type*) [AddCommGroup G] :
    AddCommGroup.PeriodicTilingConjectureFor G ↔
      ∀ F : Finset G,
        (∃ A : Set G, convLp (indicatorFinsupp F ℤ) (indicatorLp G ℤ A) = constLp G 1) →
          ∃ Ap : Set G, indicatorLp G ℤ Ap ∈ periodicSubgroup G ℤ ∧
            convLp (indicatorFinsupp F ℤ) (indicatorLp G ℤ Ap) = constLp G 1 := by
  rw [AddCommGroup.periodicTilingConjectureFor_iff]
  refine forall_congr' fun F ↦ imp_congr ?_ ?_
  · exact exists_congr fun A ↦ isTranslationalTiling_iff_convLp F A
  · exact exists_congr fun Ap ↦ and_congr
      indicatorLp_mem_periodicSubgroup_iff.symm (isTranslationalTiling_iff_convLp F Ap)

/-- Equivalence between `AddCommGroup.PeriodicTilingConjecture` and Conjecture 1.1
across all finitely generated abelian groups. -/
theorem periodicTilingConjecture_iff_convLp :
    AddCommGroup.PeriodicTilingConjecture ↔
      ∀ (G : Type) [AddCommGroup G] [AddGroup.FG G] (F : Finset G),
        (∃ A : Set G, convLp (indicatorFinsupp F ℤ) (indicatorLp G ℤ A) = constLp G 1) →
          ∃ Ap : Set G, indicatorLp G ℤ Ap ∈ periodicSubgroup G ℤ ∧
            convLp (indicatorFinsupp F ℤ) (indicatorLp G ℤ Ap) = constLp G 1 := by
  rw [AddCommGroup.periodicTilingConjecture_iff]
  refine forall_congr' fun G ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact periodicTilingConjectureFor_iff_convLp G

private lemma real_norm_int_eq_natAbs (z : ℤ) : ‖z‖ = (z.natAbs : ℝ) := by
  rw [Int.norm_eq_abs]
  rcases le_or_gt 0 z with h | h
  · have hR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hR]
    have hz : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := congrArg Int.cast (Int.natAbs_of_nonneg h)
    simpa using hz.symm
  · have hR : (z : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg hR]
    have hz : ((z.natAbs : ℤ) : ℝ) = ((-z : ℤ) : ℝ) :=
      congrArg Int.cast (Int.ofNat_natAbs_of_nonpos h.le)
    simpa using hz.symm

/-- Equivalence between `AddCommGroup.IntegerPeriodicTilingConjectureFor G` and solvability of
$f * a = g$ in $\ell^\infty(G, \mathbb{Z})_{\mathrm{p}}$ whenever solvable in
$\ell^\infty(G, \mathbb{Z})$. -/
theorem integerPeriodicTilingConjectureFor_iff_convLp (G : Type*) [AddCommGroup G] :
    AddCommGroup.IntegerPeriodicTilingConjectureFor G ↔
      ∀ (f : G →₀ ℤ) (g : BoundedFun G ℤ), g ∈ periodicSubgroup G ℤ →
        (∃ a : BoundedFun G ℤ, convLp f a = g) →
          ∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ convLp f ap = g := by
  rw [AddCommGroup.integerPeriodicTilingConjectureFor_iff]
  constructor
  · intro h f g hg ⟨a, ha⟩
    obtain ⟨M, hM⟩ := exists_nat_ge ‖a‖
    have haM : ∀ x : G, (a x).natAbs ≤ M := fun x ↦ by
      have hx : ((a x).natAbs : ℝ) ≤ (M : ℝ) :=
        ((real_norm_int_eq_natAbs (a x)).symm.trans_le (norm_boundedFun_apply_le a x)).trans hM
      exact_mod_cast hx
    obtain ⟨ap, hap_per, hap_conv⟩ := h f g hg ⟨a, M, haM, fun x ↦ by
      simpa [convLp_apply] using congrArg (fun u : BoundedFun G ℤ ↦ u x) ha⟩
    refine ⟨periodicToBoundedFun ap hap_per, hap_per, ?_⟩
    ext x
    simpa [convLp_apply] using hap_conv x
  · intro h f g hg ⟨a, M, haM, ha⟩
    let aLp : BoundedFun G ℤ := mkBoundedFun a M fun x ↦ by
      have hx : ((a x).natAbs : ℝ) ≤ M := by exact_mod_cast haM x
      exact (real_norm_int_eq_natAbs (a x)).trans_le hx
    have haLp : convLp f aLp = periodicToBoundedFun g hg := by
      ext x
      simpa [convLp_apply, aLp] using ha x
    obtain ⟨ap, hap_per, hap_conv⟩ := h f (periodicToBoundedFun g hg) hg ⟨aLp, haLp⟩
    exact ⟨ap, hap_per, fun x ↦ by
      simpa [convLp_apply] using congrArg (fun u : BoundedFun G ℤ ↦ u x) hap_conv⟩

/-- $\ell^\infty(\mathbb{Z}^d, \mathbb{Z})$ formulation of Open Question 1.12
(`ptc_variants.tex:318-319`). -/
theorem integerPeriodicTilingConjectureFor_fin_int_iff_convLp (d : ℕ) :
    AddCommGroup.IntegerPeriodicTilingConjectureFor (Fin d → ℤ) ↔
      ∀ (f : (Fin d → ℤ) →₀ ℤ) (g : BoundedFun (Fin d → ℤ) ℤ),
        g ∈ periodicSubgroup (Fin d → ℤ) ℤ →
        (∃ a : BoundedFun (Fin d → ℤ) ℤ, convLp f a = g) →
          ∃ ap : BoundedFun (Fin d → ℤ) ℤ,
            ap ∈ periodicSubgroup (Fin d → ℤ) ℤ ∧ convLp f ap = g :=
  integerPeriodicTilingConjectureFor_iff_convLp (Fin d → ℤ)

end Papers.arxiv_2505_06757
