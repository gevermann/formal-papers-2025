module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig, "Almost-invariant elements of
   group actions on Lip$_0$ spaces", arXiv:2506.06770, https://arxiv.org/abs/2506.06770v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig,
"Almost-invariant elements of group actions on Lip_0 spaces", arXiv:2506.06770 (v1),
https://arxiv.org/abs/2506.06770v1. Original paper copyright (c) 2025 Tomáš Raunig, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2506_06770/README.md.
-/

public import Papers.arxiv_2506_06770.MetricAndWord
public import Papers.arxiv_2506_06770.AlmostInvariant
public import Papers.arxiv_2506_06770.Quasimorphisms

/-!
# Counterexamples and Sharp Repairs for Compiled Discrepancies in `arXiv:2506.06770v1`

This module formalizes genuine-carrier counterexamples and their sharp repairs for two compiled
statements in `clanek.tex` (`arXiv:2506.06770v1`), scoped inside
`namespace Papers.arxiv_2506_06770`:

1. **Semigroup (`n ∈ ℕ`) vs. cyclic subgroup (`n ∈ ℤ`) orbits in `\label{thm:badGroup}`
   (`clanek.tex:817` vs. `clanek.tex:839`)**:
   - Hypothesis (i) of `\label{thm:badGroup}` (`clanek.tex:817`) states that
     `{g ^ n • x : n ∈ ℕ}` is not bi-Lipschitz equivalent to `(ℤ, |·|)` for every `g ∈ G, x ∈ M`,
     and the proof (`clanek.tex:839`) deduces that no cyclic subgroup of `G` equipped with the
     orbit pseudometric `d'(h₁, h₂) = dist (h₁ • y) (h₂ • y)` is bi-Lipschitz equivalent to
     `(ℤ, |·|)`.
   - For `G = Multiplicative ℤ` acting by translations on `M = ℤ` (`o = 0`), every forward
     semigroup orbit `Set.range (fun n : ℕ ↦ (g ^ n) • x)` is either a singleton (`g = 1`) or
     bi-Lipschitz equivalent to `ℕ` (`g ≠ 1`), hence never bi-Lipschitz equivalent to `ℤ`, and
     hypothesis (ii) holds with `D = {0}` and `α = 1`. Yet the cyclic subgroup
     `⊤ : Subgroup (Multiplicative ℤ)` equipped with `d'(h₁, h₂) = dist (h₁ • 0) (h₂ • 0)` is
     isometric (hence bi-Lipschitz equivalent) to `(ℤ, |·|)`.
   - Replacing `n ∈ ℕ` by the full cyclic subgroup orbit `Set.range (fun n : ℤ ↦ (g ^ n) • y)`
     restores the deduction at `clanek.tex:839`.

2. **Non-vanishing at the identity in Section 4 (`clanek.tex:927–938`)**:
   - Section 4 (`\label{sect:quasimorphisms}`, `clanek.tex:927–938`) states that every Lipschitz
     function `f : G → ℝ` on a group equipped with a uniformly discrete invariant metric is a
     partial quasimorphism, assuming `A ≤ dist g 1` for all `g : G` (which fails at `g = 1` since
     `dist 1 1 = 0`).
   - On `G = Group.WithWordDist Group.intSymmetricGenSet` (isometric to `(ℤ, |·|)` with
     separation `A = 1`), the constant function `f ≡ 1` is `0`-Lipschitz (`IsLipschitz f`), yet
     `¬ IsPartialQuasimorphism f` because `|f (1 * 1) - f 1 - f 1| = 1 > 0` while
     `D * min (dist 1 1) (dist 1 1) = 0` for every `D : ℝ`.
   - Adding `f 1 = 0` (or restricting the `2 * lipschitzSeminorm f + |f 1| / A` bound to
     `g ≠ 1, h ≠ 1`, as proved in `Papers/arxiv_2506_06770/Quasimorphisms.lean`) gives the exact
     valid theorem.

## Main declarations

* `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_mulInt_natOrbit_int`,
  `Papers.arxiv_2506_06770.mulInt_fundamentalDomain_cond`,
  `Papers.arxiv_2506_06770.mulInt_top_orbit_isometryEquiv_int`,
  `Papers.arxiv_2506_06770.mulInt_top_orbit_areBiLipschitzEquiv_int`,
  `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_zpowers_orbit_of_not_range_int`.
* `Papers.arxiv_2506_06770.constOneWordDistInt`,
  `Papers.arxiv_2506_06770.isLipschitz_constOneWordDistInt`,
  `Papers.arxiv_2506_06770.not_isPartialQuasimorphism_constOneWordDistInt`.

## Source correspondence

Corresponds to `clanek.tex` (`arXiv:2506.06770v1`):
* `\label{thm:badGroup}` (`clanek.tex:817` and `clanek.tex:839`) —
  `not_areBiLipschitzEquiv_mulInt_natOrbit_int`, `mulInt_fundamentalDomain_cond`,
  `mulInt_top_orbit_isometryEquiv_int`, `mulInt_top_orbit_areBiLipschitzEquiv_int`,
  `not_areBiLipschitzEquiv_zpowers_orbit_of_not_range_int`.
* Section 4 main theorem (`\label{sect:quasimorphisms}`, `clanek.tex:927–938`) —
  `constOneWordDistInt`, `isLipschitz_constOneWordDistInt`,
  `not_isPartialQuasimorphism_constOneWordDistInt`.

## Formalization Notes

* `clanek.tex:817` vs. `clanek.tex:839`: formalized in Section 1 below.
* `clanek.tex:927–938` (Section 4): formalized in Section 2 below
  and repaired in `Papers/arxiv_2506_06770/Quasimorphisms.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_06770

open Function Set Group Metric
open scoped NNReal

/-! ### 1. Counterexample and Repair for `\label{thm:badGroup}` (`clanek.tex:817` vs. `839`) -/

section BadGroupErratum

/-- Orbit pseudometric `d'(h₁, h₂) = dist (h₁.1 • y) (h₂.1 • y)` induced on a subgroup `H ≤ G`
by an action of `G` on a pseudometric space `M` at a basepoint `y : M`. -/
@[instance_reducible]
noncomputable def subgroupOrbitPseudoMetric {G M : Type*} [Group G]
    [PseudoMetricSpace M] [MulAction G M] (H : Subgroup G) (y : M) :
    PseudoMetricSpace H :=
  PseudoMetricSpace.induced (fun h : H ↦ h.1 • y) inferInstance

local instance instIsIsometricSMulMulInt : IsIsometricSMul (Multiplicative ℤ) ℤ where
  isometry_smul g := Isometry.of_dist_eq fun x y ↦ by
    change dist (Multiplicative.toAdd g + x) (Multiplicative.toAdd g + y) = dist x y
    simp only [Int.dist_eq, Int.cast_add, add_sub_add_left_eq_sub]

/-- For the translation action of `G = Multiplicative ℤ` on `M = ℤ`, no forward semigroup orbit
`Set.range (fun n : ℕ ↦ (g ^ n) • x)` is bi-Lipschitz equivalent to `ℤ`: when `g = 1` the range is
a singleton, and when `g ≠ 1` it is bi-Lipschitz equivalent to `ℕ`. -/
theorem not_areBiLipschitzEquiv_mulInt_natOrbit_int (g : Multiplicative ℤ) (x : ℤ) :
    ¬ AreBiLipschitzEquiv (Set.range fun n : ℕ ↦ (g ^ n) • x) ℤ := by
  by_cases hg : g = 1
  · subst hg
    have hrange : (Set.range fun n : ℕ ↦ ((1 : Multiplicative ℤ) ^ n) • x) = {x} := by
      ext y; simp
    intro hbi
    have hfin : Finite (Set.range fun n : ℕ ↦ ((1 : Multiplicative ℤ) ^ n) • x) := by
      rw [hrange]; exact Set.finite_singleton x
    exact not_infinite_iff_finite.mpr hfin (hbi.infinite_iff.mpr inferInstance)
  · set d : ℤ := Multiplicative.toAdd g
    have hd : d ≠ 0 := fun hd0 ↦ hg (Multiplicative.toAdd.injective hd0)
    have hsmul_pow : ∀ n : ℕ, (g ^ n) • x = (n : ℤ) * d + x := fun n ↦ by
      change Multiplicative.toAdd (g ^ n) + x = (n : ℤ) * d + x
      rw [toAdd_pow, nsmul_eq_mul]
    let φ : ℕ → Set.range (fun n : ℕ ↦ (g ^ n) • x) := fun n ↦ ⟨(g ^ n) • x, ⟨n, rfl⟩⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun m n hmn ↦ ?_, fun ⟨y, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
      have heq : (g ^ m) • x = (g ^ n) • x := congrArg Subtype.val hmn
      rw [hsmul_pow m, hsmul_pow n] at heq
      have hcast : (m : ℤ) = (n : ℤ) := mul_right_cancel₀ hd (add_right_cancel heq)
      exact Nat.cast_injective hcast
    let e : ℕ ≃ Set.range (fun n : ℕ ↦ (g ^ n) • x) := Equiv.ofBijective φ hbij
    have hd_abs : (d.natAbs : ℝ) = |(d : ℝ)| := by
      rcases le_total 0 d with h0 | h0
      · have hcast : ((d.natAbs : ℤ) : ℝ) = (d : ℝ) := by rw [Int.ofNat_natAbs_of_nonneg h0]
        have hnn : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h0
        rw [← Int.cast_natCast, hcast, abs_of_nonneg hnn]
      · have hcast : ((d.natAbs : ℤ) : ℝ) = -(d : ℝ) := by
          rw [Int.ofNat_natAbs_of_nonpos h0, Int.cast_neg]
        have hnp : (d : ℝ) ≤ 0 := by exact_mod_cast h0
        rw [← Int.cast_natCast, hcast, abs_of_nonpos hnp]
    have hd_ge_one : (1 : ℝ) ≤ (d.natAbs : ℝ) := by
      have hpos : 1 ≤ d.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hd)
      exact_mod_cast hpos
    have hbi_nat : BiLipschitzWith 1 (d.natAbs : ℝ≥0) e := by
      refine biLipschitzWith_iff_dist.mpr fun m n ↦ ?_
      have hdist_e : dist (e m) (e n) = (d.natAbs : ℝ) * dist m n := by
        change dist ((g ^ m) • x) ((g ^ n) • x) = (d.natAbs : ℝ) * dist m n
        rw [hsmul_pow m, hsmul_pow n, Int.dist_eq, Nat.dist_eq, hd_abs]
        push_cast
        rw [show (m : ℝ) * (d : ℝ) + (x : ℝ) - ((n : ℝ) * (d : ℝ) + (x : ℝ)) =
          (d : ℝ) * ((m : ℝ) - (n : ℝ)) by ring, abs_mul]
      rw [hdist_e, NNReal.coe_one, one_mul, NNReal.coe_natCast]
      exact ⟨le_mul_of_one_le_left dist_nonneg hd_ge_one, le_rfl⟩
    have hnat : AreBiLipschitzEquiv ℕ (Set.range fun n : ℕ ↦ (g ^ n) • x) :=
      ⟨1, (d.natAbs : ℝ≥0), e, hbi_nat⟩
    exact fun hbi ↦ not_areBiLipschitzEquiv_nat_int (hnat.trans hbi)

/-- For the translation action of `G = Multiplicative ℤ` on `M = ℤ`, the singleton
`D = {(0 : ℤ)}` satisfies condition (ii) of `\label{thm:badGroup}` with distortion `α = 1`. -/
theorem mulInt_fundamentalDomain_cond :
    let D : Set ℤ := {(0 : ℤ)}
    (0 : ℤ) ∈ D ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y →
        closure (MulAction.orbit (Multiplicative ℤ) x) ≠
          closure (MulAction.orbit (Multiplicative ℤ) y)) ∧
      ((Set.univ : Set ℤ) = ⋃ x ∈ D, closure (MulAction.orbit (Multiplicative ℤ) x)) ∧
      (∀ x ∈ D, ∀ y ∈ D,
        dist x y ≤
          (1 : ℝ) * Metric.infDist x (closure (MulAction.orbit (Multiplicative ℤ) y))) := by
  dsimp only
  refine ⟨Set.mem_singleton 0, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hxy
    exact (hxy rfl).elim
  · have horbit : MulAction.orbit (Multiplicative ℤ) (0 : ℤ) = Set.univ := by
      ext z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨Multiplicative.ofAdd z, ?_⟩⟩
      change Multiplicative.toAdd (Multiplicative.ofAdd z) + (0 : ℤ) = z
      simp
    simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, horbit, closure_univ]
  · intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self, one_mul]
    exact Metric.infDist_nonneg

/-- Equivalence `(⊤ : Subgroup (Multiplicative ℤ)) ≃ ℤ` sending `h` to
`Multiplicative.toAdd h.1`. -/
def mulIntTopEquivInt : (⊤ : Subgroup (Multiplicative ℤ)) ≃ ℤ where
  toFun h := Multiplicative.toAdd h.1
  invFun z := ⟨Multiplicative.ofAdd z, trivial⟩
  left_inv h := Subtype.ext (ofAdd_toAdd h.1)
  right_inv z := toAdd_ofAdd z

/-- The cyclic subgroup `⊤ : Subgroup (Multiplicative ℤ)` equipped with the orbit pseudometric
at `0 : ℤ` is bi-Lipschitz equivalent (in fact `(1, 1)`-bi-Lipschitz) to `(ℤ, |· - ·|)`,
directly falsifying the deduction at `clanek.tex:839` from the `n ∈ ℕ` formulation at
`clanek.tex:817`. -/
theorem mulInt_top_orbit_areBiLipschitzEquiv_int :
    @AreBiLipschitzEquiv (⊤ : Subgroup (Multiplicative ℤ)) ℤ
      (subgroupOrbitPseudoMetric (⊤ : Subgroup (Multiplicative ℤ)) (0 : ℤ))
      inferInstance := by
  refine ⟨1, 1, mulIntTopEquivInt, ?_⟩
  refine @biLipschitzWith_iff_dist (⊤ : Subgroup (Multiplicative ℤ)) ℤ
    (subgroupOrbitPseudoMetric (⊤ : Subgroup (Multiplicative ℤ)) (0 : ℤ)) inferInstance
    1 1 mulIntTopEquivInt |>.mpr fun h₁ h₂ ↦ ?_
  have hsmul : ∀ g : Multiplicative ℤ, g • (0 : ℤ) = Multiplicative.toAdd g := fun g ↦ by
    change Multiplicative.toAdd g + (0 : ℤ) = Multiplicative.toAdd g
    ring
  have hdist : @dist (⊤ : Subgroup (Multiplicative ℤ))
      (subgroupOrbitPseudoMetric (⊤ : Subgroup (Multiplicative ℤ)) (0 : ℤ)).toDist h₁ h₂ =
      dist (mulIntTopEquivInt h₁) (mulIntTopEquivInt h₂) := by
    change dist (h₁.1 • (0 : ℤ)) (h₂.1 • (0 : ℤ)) =
      dist (Multiplicative.toAdd h₁.1) (Multiplicative.toAdd h₂.1)
    rw [hsmul h₁.1, hsmul h₂.1]
  rw [hdist, NNReal.coe_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- **Sharp repair of `clanek.tex:817` & `839`**: for any group `G` acting by isometries on a
pseudometric space `M`, if the full cyclic subgroup orbit `Set.range (fun n : ℤ ↦ (g ^ n) • y)`
is not bi-Lipschitz equivalent to `ℤ`, then the cyclic subgroup `Subgroup.zpowers g` equipped with
the orbit pseudometric `d'(h₁, h₂) = dist (h₁.1 • y) (h₂.1 • y)` is not bi-Lipschitz equivalent to
`ℤ`. -/
theorem not_areBiLipschitzEquiv_zpowers_orbit_of_not_range_int
    {G M : Type*} [Group G] [PseudoMetricSpace M] [MulAction G M]
    (g : G) (y : M) (horb : ¬ AreBiLipschitzEquiv (Set.range fun n : ℤ ↦ (g ^ n) • y) ℤ) :
    ¬ @AreBiLipschitzEquiv (Subgroup.zpowers g) ℤ
      (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y) inferInstance := by
  intro hbi
  have hinj : Function.Injective (fun h : Subgroup.zpowers g ↦ h.1 • y) := by
    intro h₁ h₂ heq
    dsimp only at heq
    apply @AreBiLipschitzEquiv.eq_of_dist_eq_zero (Subgroup.zpowers g) ℤ
      (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y) inferInstance hbi h₁ h₂
    change dist (h₁.1 • y) (h₂.1 • y) = 0
    rw [heq, dist_self]
  have hrange_eq : Set.range (fun h : Subgroup.zpowers g ↦ h.1 • y) =
      Set.range (fun n : ℤ ↦ (g ^ n) • y) := by
    ext z
    constructor
    · rintro ⟨⟨a, n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨g ^ n, ⟨n, rfl⟩⟩, rfl⟩
  let φ : Subgroup.zpowers g → Set.range (fun n : ℤ ↦ (g ^ n) • y) :=
    fun h ↦ ⟨h.1 • y, hrange_eq ▸ ⟨h, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun h₁ h₂ h12 ↦ hinj (congrArg Subtype.val h12), fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨h, hh⟩ := hrange_eq ▸ hz
    exact ⟨h, Subtype.ext hh⟩
  let e : Subgroup.zpowers g ≃ Set.range (fun n : ℤ ↦ (g ^ n) • y) := Equiv.ofBijective φ hφ_bij
  have hbi_e : @BiLipschitzWith (Subgroup.zpowers g) (Set.range fun n : ℤ ↦ (g ^ n) • y)
      (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y).toPseudoEMetricSpace
      inferInstance 1 1 e := by
    refine @biLipschitzWith_iff_dist (Subgroup.zpowers g) (Set.range fun n : ℤ ↦ (g ^ n) • y)
      (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y) inferInstance 1 1 e |>.mpr fun h₁ h₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hsub : @AreBiLipschitzEquiv (Set.range fun n : ℤ ↦ (g ^ n) • y) (Subgroup.zpowers g)
      inferInstance (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y) :=
    (@AreBiLipschitzEquiv.symm (Subgroup.zpowers g) (Set.range fun n : ℤ ↦ (g ^ n) • y)
      (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y) inferInstance ⟨1, 1, e, hbi_e⟩)
  exact horb (@AreBiLipschitzEquiv.trans (Set.range fun n : ℤ ↦ (g ^ n) • y)
    (Subgroup.zpowers g) ℤ inferInstance
    (subgroupOrbitPseudoMetric (Subgroup.zpowers g) y) inferInstance hsub hbi)

end BadGroupErratum

/-! ### 2. Counterexample for Non-Vanishing at `1` in Section 4 (`clanek.tex:927–938`) -/

section SectionFourErratum

/-- Constant `1` function on `Group.WithWordDist Group.intSymmetricGenSet` (a uniformly
`1`-separated bi-invariant metric group isometric to `(ℤ, |· - ·|)`). -/
def constOneWordDistInt : WithWordDist intSymmetricGenSet → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `constOneWordDistInt`. -/
theorem constOneWordDistInt_def :
    constOneWordDistInt = fun _ : WithWordDist intSymmetricGenSet ↦ (1 : ℝ) := rfl

/-- Pointwise evaluation of `constOneWordDistInt`. -/
@[simp, grind =]
theorem constOneWordDistInt_apply (x : WithWordDist intSymmetricGenSet) :
    constOneWordDistInt x = 1 := rfl

/-- `constOneWordDistInt` is globally Lipschitz (`0`-Lipschitz). -/
theorem isLipschitz_constOneWordDistInt : IsLipschitz constOneWordDistInt :=
  isLipschitz_const 1

/-- Although `Group.WithWordDist Group.intSymmetricGenSet` has a uniformly discrete bi-invariant
metric (`1 ≤ dist g 1` for all `g ≠ 1`) and `constOneWordDistInt` is globally Lipschitz,
`constOneWordDistInt` is not a partial quasimorphism because `constOneWordDistInt 1 = 1 ≠ 0`. -/
theorem not_isPartialQuasimorphism_constOneWordDistInt :
    ¬ IsPartialQuasimorphism constOneWordDistInt := by
  intro hpqm
  have h1 := hpqm.map_one
  rw [constOneWordDistInt_apply] at h1
  exact one_ne_zero h1

end SectionFourErratum

end Papers.arxiv_2506_06770
