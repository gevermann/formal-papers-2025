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

public import Papers.arxiv_2505_06757.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference Operators, Planar Primitive Vectors, and Divisibility Order (`arXiv:2505.06757v1`)

This module formalizes the difference operators $\partial_h$, directional periodicity, the planar
wedge product $\wedge$, primitive vectors and Bézout dual vectors $w^*$, Cramér's rule, pairwise
linearly independent primitive direction sets in $\mathbb{Z}^2$ and
$\mathbb{Z}^d$, periodic box tables on $\mathbb{Z}^2$, and the divisibility-ordered modulus
predicate ("for $q$ sufficiently divisible") from Section 2 of Rachel Greenfeld and Terence Tao,
*Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`). All declarations in this
module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.diffOp`, `diffOpLp`, `iterDiffOp`, `IsDirPeriodic`: forward difference
  operators $\partial_h$ and directional $h$-periodicity.
* `Papers.arxiv_2505_06757.wedge`, `IsPrimitivePlanar`, `dualVec`, `planar_cramer`,
  `canonicalPrimitivePlanar`, `IsPrimitiveVec`, `canonicalPrimitiveVec`,
  `IsPlanarIndepPrimitiveSet`, `IsIndepPrimitiveSet`,
  `isLatticePeriodicFun_of_isDirPeriodic_planar`: planar wedge product, primitive vectors,
  complementary vector $w^*$, Cramér's rule, and pairwise independent primitive
  sets.
* `Papers.arxiv_2505_06757.boxLatticeSubgroup`, `periodicOfBox`,
  `isLatticePeriodicFun_iff_exists_periodicOfBox`: the sublattice $q\mathbb{Z}^2$ and finite
  $[0, q)^2$ table representation of lattice-periodic functions on $\mathbb{Z}^2$.
* `Papers.arxiv_2505_06757.EventuallyDivisible`,
  `isLatticePeriodicFun_iff_eventuallyDivisible_nsmul`: divisibility-ordered modulus filter ("for
  $q$ sufficiently divisible").

## Source correspondence

* `ptc_variants.tex:353-358`: `diffOp`, `diffOpLp`, `iterDiffOp`, `IsDirPeriodic`.
* `ptc_variants.tex:359-366`: `wedge`, `IsPrimitivePlanar`, `dualVec`,
  `planar_cramer`, `canonicalPrimitivePlanar`, `IsPrimitiveVec`, `canonicalPrimitiveVec`,
  `IsPlanarIndepPrimitiveSet`, `IsIndepPrimitiveSet`.
* `ptc_variants.tex:367-368`: `EventuallyDivisible`,
  `isLatticePeriodicFun_iff_eventuallyDivisible_nsmul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

/-! ### 1. Forward Difference Operators and Directional Periodicity -/

/-- Forward difference operator $(\partial_h f)(x) = f(x + h) - f(x)$ on $G \to M$. -/
def diffOp {G M : Type*} [AddCommGroup G] [AddCommGroup M] (h : G) (f : G → M) : G → M :=
  fun x ↦ f (x + h) - f x

lemma diffOp_def {G M : Type*} [AddCommGroup G] [AddCommGroup M] (h : G) (f : G → M) :
    diffOp h f = fun x ↦ f (x + h) - f x := by
  rfl

@[simp, grind =]
lemma diffOp_apply {G M : Type*} [AddCommGroup G] [AddCommGroup M] (h : G) (f : G → M) (x : G) :
    diffOp h f x = f (x + h) - f x := by
  rfl

@[simp]
lemma diffOp_zero {G M : Type*} [AddCommGroup G] [AddCommGroup M] (f : G → M) :
    diffOp 0 f = 0 := by
  ext x; simp

lemma diffOp_add_right {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (h : G) (f₁ f₂ : G → M) :
    diffOp h (f₁ + f₂) = diffOp h f₁ + diffOp h f₂ := by
  ext x; simp only [diffOp_apply, Pi.add_apply]; abel

lemma diffOp_neg_right {G M : Type*} [AddCommGroup G] [AddCommGroup M] (h : G) (f : G → M) :
    diffOp h (-f) = -diffOp h f := by
  ext x; simp only [diffOp_apply, Pi.neg_apply]; abel

lemma diffOp_sub_right {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (h : G) (f₁ f₂ : G → M) :
    diffOp h (f₁ - f₂) = diffOp h f₁ - diffOp h f₂ := by
  ext x; simp only [diffOp_apply, Pi.sub_apply]; abel

/-- Difference operators commute:
$\partial_{h_1} \partial_{h_2} f = \partial_{h_2} \partial_{h_1} f$. -/
theorem diffOp_comm {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (h₁ h₂ : G) (f : G → M) :
    diffOp h₁ (diffOp h₂ f) = diffOp h₂ (diffOp h₁ f) := by
  ext x
  simp only [diffOp_apply]
  have hcomm : x + h₁ + h₂ = x + h₂ + h₁ := by abel
  rw [hcomm]
  abel

/-- Difference operators commute with `convFinsupp`. -/
theorem diffOp_convFinsupp {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommGroup M] [Module R M] (h : G) (f : G →₀ R) (a : G → M) :
    diffOp h (convFinsupp f a) = convFinsupp f (diffOp h a) := by
  ext x
  simp only [diffOp_apply, convFinsupp_apply, ← Finset.sum_sub_distrib, smul_sub]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsub : x + h - y = x - y + h := by abel
  rw [hsub]

/-- Forward difference operator $\partial_h : \ell^\infty(G, R) \to_+ \ell^\infty(G, R)$. -/
noncomputable def diffOpLp {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R] (h : G) :
    BoundedFun G R →+ BoundedFun G R :=
  shiftLp h - AddMonoidHom.id (BoundedFun G R)

lemma diffOpLp_def {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) (a : BoundedFun G R) :
    diffOpLp h a = shiftLp h a - a := by
  rfl

@[simp, grind =]
lemma diffOpLp_apply {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) (a : BoundedFun G R) (x : G) :
    diffOpLp h a x = a (x + h) - a x := by
  change (shiftLp h a - a) x = a (x + h) - a x
  rw [lp.coeFn_sub, Pi.sub_apply, shiftLp_apply]

lemma coe_diffOpLp {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) (a : BoundedFun G R) :
    (diffOpLp h a : G → R) = diffOp h (a : G → R) := by
  ext x
  simp

/-- Norm bound $\|\partial_h a\| \le 2 \|a\|$ uniformly in $h \in G$. -/
theorem norm_diffOpLp_le {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h : G) (a : BoundedFun G R) :
    ‖diffOpLp h a‖ ≤ 2 * ‖a‖ := by
  rw [diffOpLp_def]
  calc
    ‖shiftLp h a - a‖ ≤ ‖shiftLp h a‖ + ‖a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ + ‖a‖ := add_le_add_left (norm_shiftLp_le h a) ‖a‖
    _ = 2 * ‖a‖ := (two_mul ‖a‖).symm

/-- $\partial_h a$ equals convolution with $\mathbf{1}_{\{-h\}} - \mathbf{1}_{\{0\}}$. -/
theorem diffOpLp_eq_convLp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (h : G) (a : BoundedFun G R) :
    diffOpLp h a = convLp (Finsupp.single (-h) 1 - Finsupp.single 0 1) a := by
  ext x
  rw [diffOpLp_apply, convLp_sub_left, lp.coeFn_sub, Pi.sub_apply, convLp_single, convLp_single]
  simp

/-- Bounded difference operators commute with one another. -/
theorem diffOpLp_comm {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (h₁ h₂ : G) (a : BoundedFun G R) :
    diffOpLp h₁ (diffOpLp h₂ a) = diffOpLp h₂ (diffOpLp h₁ a) := by
  ext x
  simp only [diffOpLp_apply]
  exact congrFun (diffOp_comm h₁ h₂ (a : G → R)) x

/-- Bounded difference operators commute with `convLp`. -/
theorem diffOpLp_convLp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (h : G) (f : G →₀ R) (a : BoundedFun G R) :
    diffOpLp h (convLp f a) = convLp f (diffOpLp h a) := by
  ext x
  have h0 := congrFun (diffOp_convFinsupp h f (a : G → R)) x
  simp only [diffOp_apply, convFinsupp_apply, smul_eq_mul] at h0
  simpa only [diffOpLp_apply, convLp_apply] using h0

/-- $\partial_h$ preserves $\ell^\infty(G, R)_{\mathrm{c}}$. -/
theorem diffOpLp_mem_compactlySupportedSubgroup {G R : Type*}
    [AddCommGroup G] [NormedAddCommGroup R] (h : G) {a : BoundedFun G R}
    (ha : a ∈ compactlySupportedSubgroup G R) :
    diffOpLp h a ∈ compactlySupportedSubgroup G R := by
  have hshift : shiftLp h a ∈ compactlySupportedSubgroup G R := by
    rw [mem_compactlySupportedSubgroup_iff] at ha ⊢
    refine (ha.image fun y ↦ y - h).subset ?_
    intro x hx
    have hx' : a (x + h) ≠ 0 := by simpa using hx
    exact ⟨x + h, hx', add_sub_cancel_right x h⟩
  exact (compactlySupportedSubgroup G R).sub_mem hshift ha

/-- $\partial_h$ preserves $\ell^\infty(G, R)_{\mathrm{p}}$. -/
theorem diffOpLp_mem_periodicSubgroup {G R : Type*}
    [AddCommGroup G] [NormedAddCommGroup R] (h : G) {a : BoundedFun G R}
    (ha : a ∈ periodicSubgroup G R) :
    diffOpLp h a ∈ periodicSubgroup G R := by
  have ha' : AddCommGroup.IsLatticePeriodicFun G (a : G → R) :=
    mem_periodicSubgroup_iff.mp ha
  have hsh : shiftLp h a ∈ periodicSubgroup G R := by
    rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff]
    rw [AddCommGroup.isLatticePeriodicFun_iff] at ha'
    rcases ha' with ⟨Γ, hΓ, hper⟩
    refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
    rw [shiftLp_apply, shiftLp_apply]
    have hcomm : x + γ + h = (x + h) + γ := by abel
    rw [hcomm, hper (x + h) γ hγ]
  exact (periodicSubgroup G R).sub_mem hsh ha

/-- $\partial_h$ commutes with `mapBoundedFun` (preserving all inclusions in Figure 1). -/
theorem mapBoundedFun_diffOpLp {G R S : Type*} [AddCommGroup G] [NormedRing R] [NormedRing S]
    (φ : R →+* S) (hbound : ∃ C : ℝ, ∀ r : R, ‖φ r‖ ≤ C * ‖r‖)
    (h : G) (a : BoundedFun G R) :
    mapBoundedFun G φ hbound (diffOpLp h a) =
      diffOpLp h (mapBoundedFun G φ hbound a) := by
  ext x; simp

/-- Iterated forward difference operator $\partial_{h_1} \cdots \partial_{h_k} f$ along a list of
shifts `hs : List G`. -/
def iterDiffOp {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (f : G → M) : G → M :=
  hs.foldr diffOp f

lemma iterDiffOp_def {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (f : G → M) :
    iterDiffOp hs f = hs.foldr diffOp f := by
  rfl

@[simp, grind =]
lemma iterDiffOp_nil {G M : Type*} [AddCommGroup G] [AddCommGroup M] (f : G → M) :
    iterDiffOp [] f = f := by
  rfl

@[simp, grind =]
lemma iterDiffOp_cons {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (h : G) (hs : List G) (f : G → M) :
    iterDiffOp (h :: hs) f = diffOp h (iterDiffOp hs f) := by
  rfl

lemma iterDiffOp_append {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs₁ hs₂ : List G) (f : G → M) :
    iterDiffOp (hs₁ ++ hs₂) f = iterDiffOp hs₁ (iterDiffOp hs₂ f) :=
  List.foldr_append

/-- `iterDiffOp` is invariant under permutation of the shift list. -/
theorem iterDiffOp_perm {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {hs₁ hs₂ : List G} (hp : hs₁.Perm hs₂) (f : G → M) :
    iterDiffOp hs₁ f = iterDiffOp hs₂ f := by
  induction hp with
  | nil => rfl
  | cons h _ ih => simp [ih]
  | swap h₁ h₂ l => exact diffOp_comm h₂ h₁ (iterDiffOp l f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `iterDiffOp` commutes with `convFinsupp`. -/
theorem iterDiffOp_convFinsupp {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommGroup M] [Module R M] (hs : List G) (f : G →₀ R) (a : G → M) :
    iterDiffOp hs (convFinsupp f a) = convFinsupp f (iterDiffOp hs a) := by
  induction hs with
  | nil => rfl
  | cons h tl ih => rw [iterDiffOp_cons, ih, diffOp_convFinsupp, iterDiffOp_cons]

/-- Directional periodicity ("$h$-periodic", i.e. $\langle h \rangle$-periodic):
$f(x + h) = f(x)$ for all $x \in G$. -/
def IsDirPeriodic {G α : Type*} [AddCommGroup G] (h : G) (f : G → α) : Prop :=
  ∀ x : G, f (x + h) = f x

lemma isDirPeriodic_def {G α : Type*} [AddCommGroup G] (h : G) (f : G → α) :
    IsDirPeriodic h f = ∀ x : G, f (x + h) = f x := by
  rfl

@[simp, grind =]
lemma isDirPeriodic_iff {G α : Type*} [AddCommGroup G] {h : G} {f : G → α} :
    IsDirPeriodic h f ↔ ∀ x : G, f (x + h) = f x := by
  rfl

/-- A function is $h$-periodic if and only if it is annihilated by $\partial_h$. -/
theorem diffOp_eq_zero_iff {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {h : G} {f : G → M} :
    diffOp h f = 0 ↔ IsDirPeriodic h f := by
  simp [funext_iff, sub_eq_zero]

/-- A bounded function $a \in \ell^\infty(G, R)$ is $h$-periodic if and only if
$\partial_h a = 0$. -/
theorem diffOpLp_eq_zero_iff {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    {h : G} {a : BoundedFun G R} :
    diffOpLp h a = 0 ↔ IsDirPeriodic h (a : G → R) := by
  rw [lp.ext_iff, coe_diffOpLp, lp.coeFn_zero, diffOp_eq_zero_iff]

theorem isDirPeriodic_zero {G α : Type*} [AddCommGroup G] (f : G → α) :
    IsDirPeriodic 0 f := fun x ↦ by simp

theorem IsDirPeriodic.neg {G α : Type*} [AddCommGroup G] {h : G} {f : G → α}
    (hf : IsDirPeriodic h f) : IsDirPeriodic (-h) f := fun x ↦ by
  have hx := hf (x - h)
  have hsub : x - h + h = x := sub_add_cancel x h
  rw [hsub] at hx
  simpa [sub_eq_add_neg] using hx.symm

theorem isDirPeriodic_neg_iff {G α : Type*} [AddCommGroup G] {h : G} {f : G → α} :
    IsDirPeriodic (-h) f ↔ IsDirPeriodic h f :=
  ⟨fun hf ↦ by simpa using hf.neg, IsDirPeriodic.neg⟩

theorem IsDirPeriodic.add {G α : Type*} [AddCommGroup G] {h₁ h₂ : G} {f : G → α}
    (h₁f : IsDirPeriodic h₁ f) (h₂f : IsDirPeriodic h₂ f) :
    IsDirPeriodic (h₁ + h₂) f := fun x ↦ by
  rw [← add_assoc, h₂f (x + h₁), h₁f x]

theorem IsDirPeriodic.nsmul {G α : Type*} [AddCommGroup G] {h : G} {f : G → α}
    (hf : IsDirPeriodic h f) (n : ℕ) : IsDirPeriodic (n • h) f := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact ih.add hf

theorem IsDirPeriodic.zsmul {G α : Type*} [AddCommGroup G] {h : G} {f : G → α}
    (hf : IsDirPeriodic h f) (n : ℤ) : IsDirPeriodic (n • h) f := by
  cases n with
  | ofNat k => simpa using hf.nsmul k
  | negSucc k => rw [negSucc_zsmul]; exact (hf.nsmul (k + 1)).neg

/-! ### 2. Planar Lattice $\mathbb{Z}^2$, Primitive Vectors, Dual $w^*$, and Cramér's Rule -/

/-- Planar wedge product $(a, b) \wedge (c, d) = ad - bc$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def wedge (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

lemma wedge_def (u v : ℤ × ℤ) : wedge u v = u.1 * v.2 - u.2 * v.1 := by
  rfl

@[simp, grind =]
lemma wedge_apply (a b c d : ℤ) : wedge (a, b) (c, d) = a * d - b * c := by
  rfl

@[simp]
lemma wedge_self (u : ℤ × ℤ) : wedge u u = 0 := by
  simp [wedge_def]; ring

lemma wedge_swap (u v : ℤ × ℤ) : wedge v u = -wedge u v := by
  simp [wedge_def]; ring

lemma wedge_add_left (u₁ u₂ v : ℤ × ℤ) :
    wedge (u₁ + u₂) v = wedge u₁ v + wedge u₂ v := by
  simp [wedge_def]; ring

lemma wedge_add_right (u v₁ v₂ : ℤ × ℤ) :
    wedge u (v₁ + v₂) = wedge u v₁ + wedge u v₂ := by
  simp [wedge_def]; ring

lemma wedge_zsmul_left (n : ℤ) (u v : ℤ × ℤ) :
    wedge (n • u) v = n * wedge u v := by
  simp [wedge_def]; ring

lemma wedge_zsmul_right (n : ℤ) (u v : ℤ × ℤ) :
    wedge u (n • v) = n * wedge u v := by
  simp [wedge_def]; ring

/-- A vector $w \in \mathbb{Z}^2$ is *primitive* if $w \neq 0$ and $w$ is not of the form $m w'$
for any integer $m \ge 2$ and $w' \in \mathbb{Z}^2$. -/
def IsPrimitivePlanar (w : ℤ × ℤ) : Prop :=
  w ≠ 0 ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ ∃ w' : ℤ × ℤ, w = (m : ℤ) • w'

lemma isPrimitivePlanar_def (w : ℤ × ℤ) :
    IsPrimitivePlanar w =
      (w ≠ 0 ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ ∃ w' : ℤ × ℤ, w = (m : ℤ) • w') := by
  rfl

@[simp, grind =]
lemma isPrimitivePlanar_iff {w : ℤ × ℤ} :
    IsPrimitivePlanar w ↔
      w ≠ 0 ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ ∃ w' : ℤ × ℤ, w = (m : ℤ) • w' := by
  rfl

/-- $w \in \mathbb{Z}^2$ is primitive if and only if $\gcd(w_1, w_2) = 1$. -/
theorem isPrimitivePlanar_iff_gcd_eq_one {w : ℤ × ℤ} :
    IsPrimitivePlanar w ↔ Int.gcd w.1 w.2 = 1 := by
  constructor
  · rintro ⟨hw0, hnot⟩
    by_contra hne1
    set g := Int.gcd w.1 w.2
    have hg0 : g ≠ 0 := fun hg ↦ hw0 (Prod.ext (Int.gcd_eq_zero_iff.mp hg).1
      (Int.gcd_eq_zero_iff.mp hg).2)
    have hg2 : 2 ≤ g := by omega
    apply hnot
    rcases Int.gcd_dvd_left w.1 w.2 with ⟨a, ha⟩
    rcases Int.gcd_dvd_right w.1 w.2 with ⟨b, hb⟩
    refine ⟨g, hg2, (a, b), Prod.ext ?_ ?_⟩
    · exact ha
    · exact hb
  · intro hgcd
    refine ⟨?_, ?_⟩
    · intro hw0; rw [hw0] at hgcd; simp at hgcd
    · rintro ⟨m, hm2, ⟨a, b⟩, rfl⟩
      have hgcd' : Int.gcd ((m : ℤ) * a) ((m : ℤ) * b) = 1 := hgcd
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at hgcd'
      have hdvd : m ∣ 1 := ⟨Int.gcd a b, hgcd'.symm⟩
      have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      omega

theorem IsPrimitivePlanar.neg {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) :
    IsPrimitivePlanar (-w) := by
  rw [isPrimitivePlanar_iff_gcd_eq_one] at hw ⊢
  simpa using hw

/-- Canonical Bézout complementary vector
$w^* = (-\mathrm{gcdB}(w_1, w_2), \mathrm{gcdA}(w_1, w_2))$ for $w \in \mathbb{Z}^2$. -/
def dualVec (w : ℤ × ℤ) : ℤ × ℤ :=
  (-Int.gcdB w.1 w.2, Int.gcdA w.1 w.2)

lemma dualVec_def (w : ℤ × ℤ) : dualVec w = (-Int.gcdB w.1 w.2, Int.gcdA w.1 w.2) := by
  rfl

@[simp, grind =]
lemma dualVec_fst (w : ℤ × ℤ) : (dualVec w).1 = -Int.gcdB w.1 w.2 := by
  rfl

@[simp, grind =]
lemma dualVec_snd (w : ℤ × ℤ) : (dualVec w).2 = Int.gcdA w.1 w.2 := by
  rfl

/-- Bézout identity $w \wedge w^* = 1$ for any primitive $w \in \mathbb{Z}^2$. -/
theorem wedge_dualVec {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) :
    wedge w (dualVec w) = 1 := by
  have hgcd : (Int.gcd w.1 w.2 : ℤ) = 1 := by
    exact_mod_cast isPrimitivePlanar_iff_gcd_eq_one.mp hw
  have hab := Int.gcd_eq_gcd_ab w.1 w.2
  rw [hgcd] at hab
  calc
    wedge w (dualVec w) = w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2 := by
      simp [wedge_def, dualVec_def]
    _ = 1 := hab.symm

/-- For primitive $w \in \mathbb{Z}^2$, the complementary vector $w^*$ is also primitive. -/
theorem isPrimitivePlanar_dualVec {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) :
    IsPrimitivePlanar (dualVec w) := by
  rw [isPrimitivePlanar_iff_gcd_eq_one]
  have hw1 := wedge_dualVec hw
  have hdvd : (Int.gcd (dualVec w).1 (dualVec w).2 : ℤ) ∣ wedge w (dualVec w) := by
    rw [wedge_def]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
  rw [hw1] at hdvd
  have hdvd_nat : Int.gcd (dualVec w).1 (dualVec w).2 ∣ 1 := by exact_mod_cast hdvd
  exact Nat.eq_one_of_dvd_one hdvd_nat

/-- Planar Cramér rule: for primitive $w \in \mathbb{Z}^2$ and any
$y \in \mathbb{Z}^2$, $y = (w \wedge y) w^* - (w^* \wedge y) w$. -/
theorem planar_cramer {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) (y : ℤ × ℤ) :
    y = wedge w y • dualVec w - wedge (dualVec w) y • w := by
  have hw1 := wedge_dualVec hw
  rw [wedge_def] at hw1
  ext
  · change y.1 = wedge w y * (dualVec w).1 - wedge (dualVec w) y * w.1
    rw [wedge_def, wedge_def]
    linear_combination -y.1 * hw1
  · change y.2 = wedge w y * (dualVec w).2 - wedge (dualVec w) y * w.2
    rw [wedge_def, wedge_def]
    linear_combination -y.2 * hw1

/-- Canonical sign-normalized primitive direction of $v \in \mathbb{Z}^2$ (mapping $0 \mapsto 0$,
and choosing the first nonzero entry strictly positive for $v \neq 0$). -/
def canonicalPrimitivePlanar (v : ℤ × ℤ) : ℤ × ℤ :=
  if v = 0 then 0
  else
    let g : ℤ := Int.gcd v.1 v.2
    let u : ℤ × ℤ := (v.1 / g, v.2 / g)
    if 0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2) then u else -u

/-- Signed integer scalar factor such that $v = \mathrm{coeffPlanar}(v) \cdot
\mathrm{canonicalPrimitivePlanar}(v)$. -/
def coeffPlanar (v : ℤ × ℤ) : ℤ :=
  if v = 0 then 0
  else
    let g : ℤ := Int.gcd v.1 v.2
    let u : ℤ × ℤ := (v.1 / g, v.2 / g)
    if 0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2) then g else -g

/-- Every $v \neq 0$ in $\mathbb{Z}^2$ decomposes as a nonzero integer multiple of the primitive
vector `canonicalPrimitivePlanar v`. -/
theorem isPrimitivePlanar_canonicalPrimitivePlanar {v : ℤ × ℤ} (hv : v ≠ 0) :
    IsPrimitivePlanar (canonicalPrimitivePlanar v) ∧
      coeffPlanar v ≠ 0 ∧
      v = coeffPlanar v • canonicalPrimitivePlanar v := by
  have hg_pos : 0 < Int.gcd v.1 v.2 :=
    Nat.pos_of_ne_zero fun h0 ↦ hv (Prod.ext (Int.gcd_eq_zero_iff.mp h0).1
      (Int.gcd_eq_zero_iff.mp h0).2)
  set g : ℤ := (Int.gcd v.1 v.2 : ℤ)
  have hg_int_pos : (0 : ℤ) < g := Int.natCast_pos.mpr hg_pos
  have hv1 : g * (v.1 / g) = v.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left v.1 v.2)
  have hv2 : g * (v.2 / g) = v.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right v.1 v.2)
  have hu_prim : IsPrimitivePlanar (v.1 / g, v.2 / g) := by
    rw [isPrimitivePlanar_iff_gcd_eq_one]
    have hmul : Int.gcd (g * (v.1 / g)) (g * (v.2 / g)) =
        g.natAbs * Int.gcd (v.1 / g) (v.2 / g) := Int.gcd_mul_left g (v.1 / g) (v.2 / g)
    have hg_abs : g.natAbs = Int.gcd v.1 v.2 := Int.natAbs_natCast _
    rw [hv1, hv2, hg_abs] at hmul
    nlinarith
  simp only [canonicalPrimitivePlanar, coeffPlanar, hv, ↓reduceIte]
  split_ifs
  · refine ⟨hu_prim, ne_of_gt hg_int_pos, Prod.ext ?_ ?_⟩
    · exact hv1.symm
    · exact hv2.symm
  · refine ⟨hu_prim.neg, neg_ne_zero.mpr (ne_of_gt hg_int_pos), Prod.ext ?_ ?_⟩
    · change v.1 = -g * -(v.1 / g); linarith
    · change v.2 = -g * -(v.2 / g); linarith

/-- Distinct canonical primitive vectors in $\mathbb{Z}^2$ have nonzero wedge product. -/
theorem wedge_canonicalPrimitivePlanar_ne_zero_of_ne {v₁ v₂ : ℤ × ℤ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hne : canonicalPrimitivePlanar v₁ ≠ canonicalPrimitivePlanar v₂) :
    wedge (canonicalPrimitivePlanar v₁) (canonicalPrimitivePlanar v₂) ≠ 0 := by
  set w₁ := canonicalPrimitivePlanar v₁
  set w₂ := canonicalPrimitivePlanar v₂
  have hw₁ : IsPrimitivePlanar w₁ := (isPrimitivePlanar_canonicalPrimitivePlanar hv₁).1
  have hw₂ : IsPrimitivePlanar w₂ := (isPrimitivePlanar_canonicalPrimitivePlanar hv₂).1
  have hpos : ∀ v : ℤ × ℤ, v ≠ 0 →
      0 < (canonicalPrimitivePlanar v).1 ∨
        ((canonicalPrimitivePlanar v).1 = 0 ∧ 0 < (canonicalPrimitivePlanar v).2) := by
    intro v hv
    have hu0 : canonicalPrimitivePlanar v ≠ 0 :=
      (isPrimitivePlanar_canonicalPrimitivePlanar hv).1.1
    simp only [canonicalPrimitivePlanar, hv, ↓reduceIte] at hu0 ⊢
    let u : ℤ × ℤ := (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))
    change (if 0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2 then u else -u) ≠ 0 at hu0
    change 0 < (if 0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2 then u else -u).1 ∨
      (if 0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2 then u else -u).1 = 0 ∧
        0 < (if 0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2 then u else -u).2
    split_ifs with hs
    · exact hs
    · have hu_ne : u ≠ 0 := by
        intro hu0'
        apply hu0
        rw [hu0']
        split_ifs <;> simp
      rcases lt_trichotomy u.1 0 with hu1_lt | hu1_eq | hu1_gt
      · exact Or.inl (neg_pos.mpr hu1_lt)
      · refine Or.inr ⟨by rw [Prod.fst_neg, hu1_eq, neg_zero], ?_⟩
        rcases lt_trichotomy u.2 0 with hu2_lt | hu2_eq | hu2_gt
        · exact neg_pos.mpr hu2_lt
        · exact absurd (Prod.ext hu1_eq hu2_eq) hu_ne
        · exact absurd (Or.inr ⟨hu1_eq, hu2_gt⟩) hs
      · exact absurd (Or.inl hu1_gt) hs
  intro hw0
  have hcramer := planar_cramer hw₁ w₂
  rw [hw0, zero_smul, zero_sub] at hcramer
  set c := -wedge (dualVec w₁) w₂
  have hw₂_eq : w₂ = c • w₁ := by simpa [c, neg_smul] using hcramer
  have hgcd2 : Int.gcd w₂.1 w₂.2 = 1 := isPrimitivePlanar_iff_gcd_eq_one.mp hw₂
  have hgcd1 : Int.gcd w₁.1 w₁.2 = 1 := isPrimitivePlanar_iff_gcd_eq_one.mp hw₁
  rw [hw₂_eq] at hgcd2
  change Int.gcd (c * w₁.1) (c * w₁.2) = 1 at hgcd2
  rw [Int.gcd_mul_left, hgcd1, mul_one] at hgcd2
  rcases Int.natAbs_eq_iff.mp hgcd2 with hc_eq | hc_eq
  · exact hne (by simpa [hc_eq] using hw₂_eq.symm)
  · have hp1 := hpos v₁ hv₁
    have hp2 := hpos v₂ hv₂
    change 0 < w₁.1 ∨ (w₁.1 = 0 ∧ 0 < w₁.2) at hp1
    change 0 < w₂.1 ∨ (w₂.1 = 0 ∧ 0 < w₂.2) at hp2
    rw [hw₂_eq, hc_eq] at hp2
    have hw2' : (-((1 : ℕ) : ℤ) • w₁) = (-w₁) := by simp
    rw [hw2'] at hp2
    simp only [Prod.fst_neg, Prod.snd_neg] at hp2
    omega

/-- Greatest common divisor of the coordinates of $v \in \mathbb{Z}^d$. -/
def vecGcd {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  Finset.univ.gcd fun i ↦ (v i).natAbs

/-- A vector $w \in \mathbb{Z}^d$ is *primitive* if $w \neq 0$ and $w$ is not of the form $m w'$
for any integer $m \ge 2$ and $w' \in \mathbb{Z}^d$. -/
def IsPrimitiveVec {d : ℕ} (w : Fin d → ℤ) : Prop :=
  w ≠ 0 ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ ∃ w' : Fin d → ℤ, w = (m : ℤ) • w'

lemma isPrimitiveVec_def {d : ℕ} (w : Fin d → ℤ) :
    IsPrimitiveVec w = (w ≠ 0 ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ ∃ w' : Fin d → ℤ, w = (m : ℤ) • w') := by
  rfl

@[simp, grind =]
lemma isPrimitiveVec_iff {d : ℕ} {w : Fin d → ℤ} :
    IsPrimitiveVec w ↔ w ≠ 0 ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ ∃ w' : Fin d → ℤ, w = (m : ℤ) • w' := by
  rfl

/-- $w \in \mathbb{Z}^d$ is primitive if and only if the gcd of its coordinates equals $1$. -/
theorem isPrimitiveVec_iff_vecGcd_eq_one {d : ℕ} {w : Fin d → ℤ} :
    IsPrimitiveVec w ↔ vecGcd w = 1 := by
  constructor
  · rintro ⟨hw0, hnot⟩
    by_contra hne1
    set g := vecGcd w
    have hg0 : g ≠ 0 := by
      intro hg; apply hw0; ext i
      have hdvd : g ∣ (w i).natAbs :=
        Finset.gcd_dvd (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i)
      rwa [hg, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    apply hnot
    refine ⟨g, by omega, fun i ↦ w i / (g : ℤ), ?_⟩
    ext i
    change w i = (g : ℤ) * (w i / (g : ℤ))
    exact (Int.mul_ediv_cancel'
      (Int.ofNat_dvd_left.mpr
        (Finset.gcd_dvd (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i)))).symm
  · intro hgcd
    refine ⟨?_, ?_⟩
    · intro hw0
      subst hw0
      have h0 : 0 ∣ vecGcd (0 : Fin d → ℤ) :=
        Finset.dvd_gcd fun _ _ ↦ dvd_zero 0
      rw [zero_dvd_iff.mp h0] at hgcd
      exact Nat.zero_ne_one hgcd
    · rintro ⟨m, hm2, w', rfl⟩
      have hdvd : m ∣ vecGcd ((m : ℤ) • w') := by
        refine Finset.dvd_gcd fun i _ ↦ ?_
        change m ∣ ((m : ℤ) * w' i).natAbs
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right m _
      rw [hgcd] at hdvd
      have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      omega

private noncomputable def firstNonzeroIdx {d : ℕ} (v : Fin d → ℤ)
    (h : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty) : Fin d :=
  (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).min' h

/-- Canonical sign-normalized primitive vector associated to $v \in \mathbb{Z}^d$, choosing the
first nonzero coordinate strictly positive. -/
noncomputable def canonicalPrimitiveVec {d : ℕ} (v : Fin d → ℤ) : Fin d → ℤ := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty then
    let i₀ := firstNonzeroIdx v h
    let g : ℤ := vecGcd v
    let s : ℤ := if 0 < v i₀ then 1 else -1
    fun i ↦ s * (v i / g)
  else 0

/-- Signed integer scalar factor such that $v = \mathrm{coeffVec}(v) \cdot
\mathrm{canonicalPrimitiveVec}(v)$. -/
noncomputable def coeffVec {d : ℕ} (v : Fin d → ℤ) : ℤ := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty then
    let i₀ := firstNonzeroIdx v h
    let g : ℤ := vecGcd v
    if 0 < v i₀ then g else -g
  else 0

/-- Every nonzero $v \in \mathbb{Z}^d$ is a nonzero integer multiple of the primitive vector
`canonicalPrimitiveVec v`. -/
theorem isPrimitiveVec_canonicalPrimitiveVec {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    IsPrimitiveVec (canonicalPrimitiveVec v) ∧
      coeffVec v ≠ 0 ∧
      v = coeffVec v • canonicalPrimitiveVec v := by
  classical
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
  have hex : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty :=
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
  have hg0 : vecGcd v ≠ 0 := by
    intro h0
    have hd := Finset.gcd_dvd (s := Finset.univ) (f := fun i ↦ (v i).natAbs) (Finset.mem_univ i₁)
    change vecGcd v ∣ (v i₁).natAbs at hd
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    exact hi₁ hd
  have hg_pos : (0 : ℤ) < (vecGcd v : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg0
  have hdvd_i : ∀ i : Fin d, (vecGcd v : ℤ) ∣ v i := fun i ↦
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (f := fun j ↦ (v j).natAbs) (Finset.mem_univ i))
  let i₀ := firstNonzeroIdx v hex
  let s : ℤ := if 0 < v i₀ then 1 else -1
  have hs_abs : s.natAbs = 1 := by dsimp [s]; split_ifs <;> rfl
  have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hprim : IsPrimitiveVec (fun i ↦ s * (v i / (vecGcd v : ℤ))) := by
    rw [isPrimitiveVec_iff_vecGcd_eq_one]
    set q := vecGcd fun i ↦ s * (v i / (vecGcd v : ℤ))
    have hle : vecGcd v * q ∣ vecGcd v := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      have hq_dvd : q ∣ (s * (v i / (vecGcd v : ℤ))).natAbs :=
        Finset.gcd_dvd (f := fun j ↦ (s * (v j / (vecGcd v : ℤ))).natAbs) (Finset.mem_univ i)
      rw [Int.natAbs_mul, hs_abs, one_mul] at hq_dvd
      have hvi : (vecGcd v : ℤ) * (v i / (vecGcd v : ℤ)) = v i := Int.mul_ediv_cancel' (hdvd_i i)
      have hvi_abs : (v i).natAbs = vecGcd v * (v i / (vecGcd v : ℤ)).natAbs := by
        have hmul := congrArg Int.natAbs hvi.symm
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at hmul
      rw [hvi_abs]
      exact Nat.mul_dvd_mul_left (vecGcd v) hq_dvd
    have heq : vecGcd v * q = vecGcd v := Nat.dvd_antisymm hle (dvd_mul_right _ _)
    nlinarith [Nat.pos_of_ne_zero hg0]
  have hcanon : canonicalPrimitiveVec v = fun i ↦ s * (v i / (vecGcd v : ℤ)) := by
    simp [canonicalPrimitiveVec, hex, i₀, s]
  have hcoeff : coeffVec v = s * (vecGcd v : ℤ) := by
    simp only [coeffVec, hex, ↓reduceDIte]
    change (if 0 < v i₀ then (vecGcd v : ℤ) else -(vecGcd v : ℤ)) = s * (vecGcd v : ℤ)
    dsimp [s]
    split_ifs <;> ring
  rw [hcanon, hcoeff]
  have hs_ne0 : s ≠ 0 := by
    dsimp [s]
    split_ifs <;> decide
  refine ⟨hprim, mul_ne_zero hs_ne0 (ne_of_gt hg_pos), ?_⟩
  ext i
  change v i = (s * (vecGcd v : ℤ)) * (s * (v i / (vecGcd v : ℤ)))
  calc
    v i = (vecGcd v : ℤ) * (v i / (vecGcd v : ℤ)) := (Int.mul_ediv_cancel' (hdvd_i i)).symm
    _ = (s * s) * ((vecGcd v : ℤ) * (v i / (vecGcd v : ℤ))) := by rw [hs_sq, one_mul]
    _ = (s * (vecGcd v : ℤ)) * (s * (v i / (vecGcd v : ℤ))) := by ring

/-- Distinct canonical primitive vectors in $\mathbb{Z}^d$ are pairwise $\mathbb{Z}$-linearly
independent. -/
theorem linearIndependent_canonicalPrimitiveVec_of_ne {d : ℕ} {v₁ v₂ : Fin d → ℤ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hne : canonicalPrimitiveVec v₁ ≠ canonicalPrimitiveVec v₂) :
    LinearIndependent ℤ ![canonicalPrimitiveVec v₁, canonicalPrimitiveVec v₂] := by
  classical
  set w₁ := canonicalPrimitiveVec v₁
  set w₂ := canonicalPrimitiveVec v₂
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrel : c 0 • w₁ + c 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  by_cases hc0 : c 0 = 0
  · have hc1 : c 1 = 0 := by
      have hw₂0 : w₂ ≠ 0 := (isPrimitiveVec_canonicalPrimitiveVec hv₂).1.1
      rw [hc0, zero_smul, zero_add] at hrel
      exact (smul_eq_zero.mp hrel).resolve_right hw₂0
    intro j; fin_cases j <;> assumption
  · exfalso
    have hc1 : c 1 ≠ 0 := by
      intro h10
      rw [h10, zero_smul, add_zero] at hrel
      exact hc0 ((smul_eq_zero.mp hrel).resolve_right
        (isPrimitiveVec_canonicalPrimitiveVec hv₁).1.1)
    have heq_smul : c 0 • w₁ = (-c 1) • w₂ :=
      (eq_neg_of_add_eq_zero_left hrel).trans (neg_smul _ _).symm
    have hgcd1 : vecGcd w₁ = 1 :=
      isPrimitiveVec_iff_vecGcd_eq_one.mp (isPrimitiveVec_canonicalPrimitiveVec hv₁).1
    have hgcd2 : vecGcd w₂ = 1 :=
      isPrimitiveVec_iff_vecGcd_eq_one.mp (isPrimitiveVec_canonicalPrimitiveVec hv₂).1
    have hgcd_smul : ∀ (a : ℤ) (w : Fin d → ℤ), vecGcd (a • w) = a.natAbs * vecGcd w := by
      intro a w
      unfold vecGcd
      have hfn : (fun i ↦ ((a • w) i).natAbs) = fun i ↦ a.natAbs * (w i).natAbs := by
        ext i; change (a * w i).natAbs = _; exact Int.natAbs_mul a (w i)
      rw [hfn, Finset.gcd_mul_left]; simp
    have habs : (c 0).natAbs = (-c 1).natAbs := by
      have h := congrArg vecGcd heq_smul
      rw [hgcd_smul, hgcd_smul, hgcd1, hgcd2, mul_one, mul_one] at h
      exact h
    have hfirst_pos : ∀ v : Fin d → ℤ, v ≠ 0 →
        ∃ i₀ : Fin d, 0 < canonicalPrimitiveVec v i₀ ∧
          ∀ j < i₀, canonicalPrimitiveVec v j = 0 := by
      intro v hv
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
      have hex : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty :=
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
      let k := firstNonzeroIdx v hex
      have hk_mem : k ∈ Finset.univ.filter fun i : Fin d ↦ v i ≠ 0 := Finset.min'_mem _ hex
      have hvk : v k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
      have hg0 : vecGcd v ≠ 0 := by
        intro h0
        have hd := Finset.gcd_dvd (s := Finset.univ) (f := fun i ↦ (v i).natAbs)
          (Finset.mem_univ k)
        change vecGcd v ∣ (v k).natAbs at hd
        rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
        exact hvk hd
      have hg_pos : (0 : ℤ) < (vecGcd v : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg0
      have hdvd : (vecGcd v : ℤ) ∣ v k :=
        Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (f := fun j ↦ (v j).natAbs) (Finset.mem_univ k))
      refine ⟨k, ?_, ?_⟩
      · simp only [canonicalPrimitiveVec, hex]
        change 0 < (if 0 < v k then (1 : ℤ) else -1) * (v k / (vecGcd v : ℤ))
        split_ifs with hpos_k
        · rw [one_mul]
          exact Int.ediv_pos_of_pos_of_dvd hpos_k (le_of_lt hg_pos) hdvd
        · have hneg_k : v k < 0 := lt_of_le_of_ne (not_lt.mp hpos_k) hvk
          have hq_lt : v k / (vecGcd v : ℤ) < 0 := by
            by_contra hge
            have hmul_nn : 0 ≤ (vecGcd v : ℤ) * (v k / (vecGcd v : ℤ)) :=
              mul_nonneg (le_of_lt hg_pos) (not_lt.mp hge)
            rw [Int.mul_ediv_cancel' hdvd] at hmul_nn
            linarith
          linarith
      · intro j hj
        have hj_not : j ∉ Finset.univ.filter fun i : Fin d ↦ v i ≠ 0 := fun hmem ↦
          not_le_of_gt hj (Finset.min'_le _ j hmem)
        have hvj : v j = 0 := by
          by_contra hne0
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩)
        simp [canonicalPrimitiveVec, hex, hvj]
    rcases Int.natAbs_eq_natAbs_iff.mp habs with hceq | hceq
    · rw [← hceq] at heq_smul
      apply hne
      ext i
      have hi : c 0 * w₁ i = c 0 * w₂ i := congrFun heq_smul i
      exact mul_left_cancel₀ hc0 hi
    · rw [hceq] at heq_smul
      have hw_neg : w₁ = -w₂ := by
        ext i
        have hi : - -c 1 * w₁ i = -c 1 * w₂ i := congrFun heq_smul i
        have hi' : c 1 * w₁ i = c 1 * (-w₂ i) := by linarith
        exact mul_left_cancel₀ hc1 hi'
      obtain ⟨i₁, hi₁_pos, hi₁_zero⟩ := hfirst_pos v₁ hv₁
      obtain ⟨i₂, hi₂_pos, hi₂_zero⟩ := hfirst_pos v₂ hv₂
      change 0 < w₁ i₁ at hi₁_pos
      change 0 < w₂ i₂ at hi₂_pos
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have h0 : w₂ i₁ = 0 := hi₂_zero i₁ hlt
        rw [hw_neg, Pi.neg_apply, h0, neg_zero] at hi₁_pos
        exact lt_irrefl 0 hi₁_pos
      · rw [hw_neg, Pi.neg_apply] at hi₁_pos; linarith
      · have h0 : w₁ i₂ = 0 := hi₁_zero i₂ hgt
        rw [hw_neg, Pi.neg_apply] at h0; linarith

/-- A finite subset $W \subseteq \mathbb{Z}^2$ of pairwise linearly independent primitive planar
vectors. -/
def IsPlanarIndepPrimitiveSet (W : Finset (ℤ × ℤ)) : Prop :=
  (∀ w ∈ W, IsPrimitivePlanar w) ∧ ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → wedge w₁ w₂ ≠ 0

lemma isPlanarIndepPrimitiveSet_def (W : Finset (ℤ × ℤ)) :
    IsPlanarIndepPrimitiveSet W =
      ((∀ w ∈ W, IsPrimitivePlanar w) ∧ ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → wedge w₁ w₂ ≠ 0) := by
  rfl

@[simp, grind =]
lemma isPlanarIndepPrimitiveSet_iff {W : Finset (ℤ × ℤ)} :
    IsPlanarIndepPrimitiveSet W ↔
      (∀ w ∈ W, IsPrimitivePlanar w) ∧ ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → wedge w₁ w₂ ≠ 0 := by
  rfl

/-- A finite subset $W \subseteq \mathbb{Z}^d$ of pairwise $\mathbb{Z}$-linearly independent
primitive vectors. -/
def IsIndepPrimitiveSet {d : ℕ} (W : Finset (Fin d → ℤ)) : Prop :=
  (∀ w ∈ W, IsPrimitiveVec w) ∧
    ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → LinearIndependent ℤ ![w₁, w₂]

lemma isIndepPrimitiveSet_def {d : ℕ} (W : Finset (Fin d → ℤ)) :
    IsIndepPrimitiveSet W =
      ((∀ w ∈ W, IsPrimitiveVec w) ∧
        ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → LinearIndependent ℤ ![w₁, w₂]) := by
  rfl

@[simp, grind =]
lemma isIndepPrimitiveSet_iff {d : ℕ} {W : Finset (Fin d → ℤ)} :
    IsIndepPrimitiveSet W ↔
      (∀ w ∈ W, IsPrimitiveVec w) ∧
        ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → LinearIndependent ℤ ![w₁, w₂] := by
  rfl

/-! ### 3. Box Sublattices $q\mathbb{Z}^2$ and Periodic Box Tables -/

/-- The finite-index box sublattice $q\mathbb{Z} \times q\mathbb{Z} \le \mathbb{Z} \times
\mathbb{Z}$. -/
def boxLatticeSubgroup (q : ℕ+) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (q : ℤ) ∣ z.1 ∧ (q : ℤ) ∣ z.2}
  zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  neg_mem' ha := ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩

@[simp, grind =]
lemma mem_boxLatticeSubgroup_iff {q : ℕ+} {z : ℤ × ℤ} :
    z ∈ boxLatticeSubgroup q ↔ (q : ℤ) ∣ z.1 ∧ (q : ℤ) ∣ z.2 := by
  rfl

/-- `boxLatticeSubgroup q` has finite index in $\mathbb{Z} \times \mathbb{Z}$. -/
instance instFiniteIndexBoxLatticeSubgroup (q : ℕ+) :
    (boxLatticeSubgroup q).FiniteIndex := by
  have hne : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  let Γ := boxLatticeSubgroup q
  let π₀ : (ℤ × ℤ) →+ ZMod q × ZMod q :=
    { toFun := fun z ↦ ((z.1 : ZMod q), (z.2 : ZMod q))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  let φ : (ℤ × ℤ) ⧸ Γ →+ ZMod q × ZMod q :=
    QuotientAddGroup.lift Γ π₀ fun z hz ↦ by
      ext <;> simp [π₀, ZMod.intCast_zmod_eq_zero_iff_dvd, hz.1, hz.2]
  have hφ : Function.Injective φ := by
    intro u v huv
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective v
    rw [QuotientAddGroup.eq]
    have hpair : ((a.1 : ZMod q), (a.2 : ZMod q)) = ((b.1 : ZMod q), (b.2 : ZMod q)) := huv
    have h1 : (a.1 : ZMod q) = (b.1 : ZMod q) := congrArg Prod.fst hpair
    have h2 : (a.2 : ZMod q) = (b.2 : ZMod q) := congrArg Prod.snd hpair
    have hfst : ((-a.1 + b.1 : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_add, Int.cast_neg, h1, neg_add_cancel]
    have hsnd : ((-a.2 + b.2 : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_add, Int.cast_neg, h2, neg_add_cancel]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hfst,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsnd⟩
  have hfin : Finite ((ℤ × ℤ) ⧸ Γ) := Finite.of_injective φ hφ
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- In $\mathbb{Z}^2$, directional periodicity along positive multiples of two vectors with
$w_1 \wedge w_2 \neq 0$ implies full lattice periodicity. -/
theorem isLatticePeriodicFun_of_isDirPeriodic_planar {α : Type*}
    {w₁ w₂ : ℤ × ℤ} {q₁ q₂ : ℕ} {f : ℤ × ℤ → α}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hw : wedge w₁ w₂ ≠ 0)
    (h₁ : IsDirPeriodic (q₁ • w₁) f) (h₂ : IsDirPeriodic (q₂ • w₂) f) :
    AddCommGroup.IsLatticePeriodicFun (ℤ × ℤ) f := by
  rw [AddCommGroup.isLatticePeriodicFun_iff]
  have hΔ : 0 < (wedge w₁ w₂).natAbs := Int.natAbs_pos.mpr hw
  let m : ℕ+ := ⟨q₁ * q₂ * (wedge w₁ w₂).natAbs, Nat.mul_pos (Nat.mul_pos hq₁ hq₂) hΔ⟩
  refine ⟨boxLatticeSubgroup m, inferInstance, ?_⟩
  have hspan : ∀ u : ℤ × ℤ, IsDirPeriodic ((m : ℤ) • u) f := by
    intro u
    set s : ℤ := if 0 ≤ wedge w₁ w₂ then 1 else -1
    have hs : ((wedge w₁ w₂).natAbs : ℤ) = s * wedge w₁ w₂ := by
      dsimp [s]
      split_ifs with hnn
      · simpa using Int.natAbs_of_nonneg hnn
      · have := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hnn))
        linarith
    have hm_eq : (m : ℤ) • u =
        (s * (q₂ : ℤ) * wedge u w₂) • (q₁ • w₁) +
          (s * (q₁ : ℤ) * wedge w₁ u) • (q₂ • w₂) := by
      have hm_cast : (m : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) * (s * wedge w₁ w₂) := by
        change ((q₁ * q₂ * (wedge w₁ w₂).natAbs : ℕ) : ℤ) = _
        rw [Nat.cast_mul, Nat.cast_mul, hs]
      rw [hm_cast]
      refine Prod.ext ?_ ?_
      · change ((q₁ : ℤ) * (q₂ : ℤ) * (s * wedge w₁ w₂)) * u.1 =
          (s * (q₂ : ℤ) * wedge u w₂) * ((q₁ : ℤ) * w₁.1) +
            (s * (q₁ : ℤ) * wedge w₁ u) * ((q₂ : ℤ) * w₂.1)
        simp only [wedge_def]; ring
      · change ((q₁ : ℤ) * (q₂ : ℤ) * (s * wedge w₁ w₂)) * u.2 =
          (s * (q₂ : ℤ) * wedge u w₂) * ((q₁ : ℤ) * w₁.2) +
            (s * (q₁ : ℤ) * wedge w₁ u) * ((q₂ : ℤ) * w₂.2)
        simp only [wedge_def]; ring
    rw [hm_eq]
    exact (h₁.zsmul _).add (h₂.zsmul _)
  intro x γ ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hγ : γ = k₁ • ((m : ℤ) • (1, 0)) + k₂ • ((m : ℤ) • (0, 1)) := by
    refine Prod.ext ?_ ?_
    · change γ.1 = k₁ * ((m : ℤ) * 1) + k₂ * ((m : ℤ) * 0); linarith
    · change γ.2 = k₁ * ((m : ℤ) * 0) + k₂ * ((m : ℤ) * 1); linarith
  rw [hγ]
  exact (((hspan (1, 0)).zsmul k₁).add ((hspan (0, 1)).zsmul k₂)) x

/-- Periodic extension on $\mathbb{Z} \times \mathbb{Z}$ of a table
$g_0 : \mathrm{Fin}\,q \times \mathrm{Fin}\,q \to \alpha$ modulo $q \ge 1$. -/
def periodicOfBox {α : Type*} (q : ℕ+) (g₀ : Fin q × Fin q → α) (x : ℤ × ℤ) : α :=
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast q.pos
  g₀ (⟨(x.1 % (q : ℤ)).toNat, by
        have := Int.emod_lt_of_pos x.1 hq
        have := Int.emod_nonneg x.1 hq.ne'
        omega⟩,
      ⟨(x.2 % (q : ℤ)).toNat, by
        have := Int.emod_lt_of_pos x.2 hq
        have := Int.emod_nonneg x.2 hq.ne'
        omega⟩)

lemma periodicOfBox_def {α : Type*} (q : ℕ+) (g₀ : Fin q × Fin q → α) (x : ℤ × ℤ) :
    periodicOfBox q g₀ x =
      g₀ (⟨(x.1 % (q : ℤ)).toNat, by
            have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast q.pos
            have := Int.emod_lt_of_pos x.1 hq
            have := Int.emod_nonneg x.1 hq.ne'
            omega⟩,
          ⟨(x.2 % (q : ℤ)).toNat, by
            have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast q.pos
            have := Int.emod_lt_of_pos x.2 hq
            have := Int.emod_nonneg x.2 hq.ne'
            omega⟩) := by
  rfl

/-- Every `periodicOfBox q g₀` is lattice-periodic on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem periodicOfBox_isLatticePeriodicFun {α : Type*} (q : ℕ+) (g₀ : Fin q × Fin q → α) :
    AddCommGroup.IsLatticePeriodicFun (ℤ × ℤ) (periodicOfBox q g₀) := by
  rw [AddCommGroup.isLatticePeriodicFun_iff]
  refine ⟨boxLatticeSubgroup q, inferInstance, fun x γ hγ ↦ ?_⟩
  rcases hγ with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  simp only [periodicOfBox_def, Prod.fst_add, Prod.snd_add, hk₁, hk₂,
    Int.add_mul_emod_self_left]

/-- Every lattice-periodic function on $\mathbb{Z} \times \mathbb{Z}$ arises as `periodicOfBox q g₀`
for some $q \in \mathbb{N}_+$ and $g_0 : \mathrm{Fin}\,q \times \mathrm{Fin}\,q \to \alpha$. -/
theorem isLatticePeriodicFun_iff_exists_periodicOfBox {α : Type*} {g : ℤ × ℤ → α} :
    AddCommGroup.IsLatticePeriodicFun (ℤ × ℤ) g ↔
      ∃ (q : ℕ+) (g₀ : Fin q × Fin q → α), g = periodicOfBox q g₀ := by
  constructor
  · intro hg
    rw [AddCommGroup.isLatticePeriodicFun_iff] at hg
    rcases hg with ⟨Γ, hΓ, hper⟩
    let q : ℕ+ := ⟨Γ.index, Nat.pos_of_ne_zero hΓ.index_ne_zero⟩
    have hq_mem : ∀ z : ℤ × ℤ, (q : ℤ) • z ∈ Γ := fun z ↦ by
      simpa [q, natCast_zsmul] using Γ.nsmul_index_mem z
    refine ⟨q, fun ij ↦ g ((ij.1 : ℕ), (ij.2 : ℕ)), ?_⟩
    ext x
    have hq_int : (0 : ℤ) < (q : ℤ) := by exact_mod_cast q.pos
    have hnn1 := Int.emod_nonneg x.1 hq_int.ne'
    have hnn2 := Int.emod_nonneg x.2 hq_int.ne'
    have hmem : x - (x.1 % (q : ℤ), x.2 % (q : ℤ)) ∈ Γ := by
      have heq : x - (x.1 % (q : ℤ), x.2 % (q : ℤ)) =
          (q : ℤ) • (x.1 / (q : ℤ), x.2 / (q : ℤ)) := by
        refine Prod.ext ?_ ?_
        · change x.1 - x.1 % (q : ℤ) = (q : ℤ) * (x.1 / (q : ℤ))
          linarith [Int.emod_add_mul_ediv x.1 (q : ℤ)]
        · change x.2 - x.2 % (q : ℤ) = (q : ℤ) * (x.2 / (q : ℤ))
          linarith [Int.emod_add_mul_ediv x.2 (q : ℤ)]
      rw [heq]
      exact hq_mem _
    have hx_eq :
        (x.1 % (q : ℤ), x.2 % (q : ℤ)) + (x - (x.1 % (q : ℤ), x.2 % (q : ℤ))) = x := by abel
    calc
      g x = g ((x.1 % (q : ℤ), x.2 % (q : ℤ)) + (x - (x.1 % (q : ℤ), x.2 % (q : ℤ)))) := by
        rw [hx_eq]
      _ = g (x.1 % (q : ℤ), x.2 % (q : ℤ)) := hper _ _ hmem
      _ = periodicOfBox q (fun ij ↦ g ((ij.1 : ℕ), (ij.2 : ℕ))) x := by
        simp [periodicOfBox_def, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2]
  · rintro ⟨q, g₀, rfl⟩
    exact periodicOfBox_isLatticePeriodicFun q g₀

/-! ### 4. Divisibility Filter Predicate ("for $q$ sufficiently divisible") -/

/-- A predicate $P : \mathbb{N} \to \mathrm{Prop}$ holds *for $q$ sufficiently divisible* if there
exists $q_0 \ge 1$ such that $P(q)$ holds for every positive multiple $q$ of $q_0$. -/
def EventuallyDivisible (P : ℕ → Prop) : Prop :=
  ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q : ℕ, 0 < q → q₀ ∣ q → P q

lemma eventuallyDivisible_def (P : ℕ → Prop) :
    EventuallyDivisible P = (∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q : ℕ, 0 < q → q₀ ∣ q → P q) := by
  rfl

@[simp, grind =]
lemma eventuallyDivisible_iff {P : ℕ → Prop} :
    EventuallyDivisible P ↔ ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q : ℕ, 0 < q → q₀ ∣ q → P q := by
  rfl

theorem EventuallyDivisible.mono {P Q : ℕ → Prop} (hP : EventuallyDivisible P)
    (himp : ∀ q : ℕ, 0 < q → P q → Q q) : EventuallyDivisible Q := by
  rcases hP with ⟨q₀, hq₀, h⟩
  exact ⟨q₀, hq₀, fun q hq hdvd ↦ himp q hq (h q hq hdvd)⟩

theorem eventuallyDivisible_const {p : Prop} (hp : p) :
    EventuallyDivisible (fun _ ↦ p) :=
  ⟨1, Nat.one_pos, fun _ _ _ ↦ hp⟩

theorem EventuallyDivisible.and {P Q : ℕ → Prop}
    (hP : EventuallyDivisible P) (hQ : EventuallyDivisible Q) :
    EventuallyDivisible (fun q ↦ P q ∧ Q q) := by
  rcases hP with ⟨q₁, hq₁, h₁⟩
  rcases hQ with ⟨q₂, hq₂, h₂⟩
  refine ⟨q₁ * q₂, Nat.mul_pos hq₁ hq₂, fun q hq hdvd ↦ ?_⟩
  exact ⟨h₁ q hq ((dvd_mul_right q₁ q₂).trans hdvd),
    h₂ q hq ((dvd_mul_left q₂ q₁).trans hdvd)⟩

theorem EventuallyDivisible.forall_finset {ι : Type*} (s : Finset ι) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, EventuallyDivisible (P i)) :
    EventuallyDivisible (fun q ↦ ∀ i ∈ s, P i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun _ _ _ i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
  | insert a s _ ih =>
      have ha := h a (Finset.mem_insert_self a s)
      have hs := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      exact (ha.and hs).mono fun q _ ⟨hqa, hqs⟩ i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hqa
        · exact hqs i his

/-- On a finitely generated additive commutative group $G$, a function $g : G \to \alpha$ is
lattice-periodic if and only if $g$ is $qG$-periodic for $q$ sufficiently divisible. -/
theorem isLatticePeriodicFun_iff_eventuallyDivisible_nsmul {G α : Type*}
    [AddCommGroup G] [AddGroup.FG G] {g : G → α} :
    AddCommGroup.IsLatticePeriodicFun G g ↔
      EventuallyDivisible fun q ↦ ∀ x h : G, g (x + q • h) = g x := by
  rw [AddCommGroup.isLatticePeriodicFun_iff]
  constructor
  · rintro ⟨Γ, hΓ, hper⟩
    refine ⟨Γ.index, Nat.pos_of_ne_zero hΓ.index_ne_zero, fun q _ hdvd x h ↦ ?_⟩
    rcases hdvd with ⟨k, rfl⟩
    have hmem : (Γ.index * k) • h ∈ Γ := by
      rw [mul_comm, mul_nsmul']
      exact Γ.nsmul_mem (Γ.nsmul_index_mem h) k
    exact hper x _ hmem
  · rintro ⟨q₀, hq₀, hper⟩
    have hq₀' := hper q₀ hq₀ dvd_rfl
    let Γ : AddSubgroup G := (q₀ • AddMonoidHom.id G).range
    refine ⟨Γ, ?_, fun x γ hγ ↦ ?_⟩
    · classical
      obtain ⟨S₀, hS₀, hfinS₀⟩ := AddGroup.fg_iff.mp ‹AddGroup.FG G›
      let S : Finset G := hfinS₀.toFinset
      have hS : AddSubgroup.closure (S : Set G) = ⊤ := by
        simpa [S, Set.Finite.coe_toFinset] using hS₀
      let Q := G ⧸ Γ
      have htor : ∀ z : Q, q₀ • z = 0 := by
        intro z
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨y, rfl⟩
      let evalMap : (S → Fin q₀) → Q :=
        fun c ↦ ∑ s ∈ S.attach, (c s : ℕ) • (s.1 : Q)
      have hsurj : Function.Surjective evalMap := by
        have hsub : ∀ y : G, y ∈ AddSubgroup.closure (S : Set G) →
            ∃ c : S → Fin q₀, evalMap c = (y : Q) := by
          intro y hy
          refine AddSubgroup.closure_induction
            (p := fun (y : G) _ ↦ ∃ c : S → Fin q₀, evalMap c = (y : Q))
            (fun s hs ↦ ?_) ?_ ?_ ?_ hy
          · by_cases hq1 : q₀ = 1
            · refine ⟨fun _ ↦ ⟨0, hq₀⟩, ?_⟩
              have hz : (s : Q) = 0 := by
                have h1 := htor (s : Q)
                rwa [hq1, one_nsmul] at h1
              simp [evalMap, hz]
            · have h1lt : 1 < q₀ := by omega
              refine ⟨fun t ↦ if t.1 = s then ⟨1, h1lt⟩ else ⟨0, hq₀⟩, ?_⟩
              dsimp [evalMap]
              rw [Finset.sum_eq_single ⟨s, hs⟩]
              · simp
              · rintro ⟨t, ht⟩ _ hne
                have hts : t ≠ s := fun h ↦ hne (Subtype.ext h)
                simp [hts]
              · intro hnot
                exact absurd (Finset.mem_attach S ⟨s, hs⟩) hnot
          · exact ⟨fun _ ↦ ⟨0, hq₀⟩, by simp [evalMap]⟩
          · rintro a b _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            refine ⟨fun t ↦ ⟨((c₁ t : ℕ) + (c₂ t : ℕ)) % q₀, Nat.mod_lt _ hq₀⟩, ?_⟩
            rw [QuotientAddGroup.mk_add, ← hc₁, ← hc₂]
            dsimp [evalMap]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hmod := Nat.div_add_mod ((c₁ t : ℕ) + (c₂ t : ℕ)) q₀
            calc
              (((c₁ t : ℕ) + (c₂ t : ℕ)) % q₀) • (t.1 : Q)
                = (((c₁ t : ℕ) + (c₂ t : ℕ)) % q₀) • (t.1 : Q) +
                    (((c₁ t : ℕ) + (c₂ t : ℕ)) / q₀) • (q₀ • (t.1 : Q)) := by
                  rw [htor, smul_zero, add_zero]
              _ = (q₀ * (((c₁ t : ℕ) + (c₂ t : ℕ)) / q₀) +
                    ((c₁ t : ℕ) + (c₂ t : ℕ)) % q₀) • (t.1 : Q) := by
                  rw [add_comm, ← mul_nsmul', mul_comm, add_nsmul]
              _ = ((c₁ t : ℕ) + (c₂ t : ℕ)) • (t.1 : Q) := by rw [hmod]
              _ = (c₁ t : ℕ) • (t.1 : Q) + (c₂ t : ℕ) • (t.1 : Q) := add_nsmul _ _ _
          · rintro a _ ⟨c, hc⟩
            refine ⟨fun t ↦ ⟨(q₀ - (c t : ℕ)) % q₀, Nat.mod_lt _ hq₀⟩, ?_⟩
            rw [QuotientAddGroup.mk_neg, eq_neg_iff_add_eq_zero, ← hc]
            dsimp [evalMap]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [← add_nsmul]
            by_cases hct : (c t : ℕ) = 0
            · simp [hct]
            · have hle : (c t : ℕ) ≤ q₀ := le_of_lt (c t).2
              have hlt : q₀ - (c t : ℕ) < q₀ := Nat.sub_lt hq₀ (Nat.pos_of_ne_zero hct)
              rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hle, htor]
        intro z
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
        exact hsub y (hS.symm ▸ AddSubgroup.mem_top y)
      have hfinQ : Finite Q := Finite.of_surjective evalMap hsurj
      exact AddSubgroup.finiteIndex_of_finite_quotient
    · rcases hγ with ⟨h, rfl⟩
      exact hq₀' x h

end Papers.arxiv_2505_06757
