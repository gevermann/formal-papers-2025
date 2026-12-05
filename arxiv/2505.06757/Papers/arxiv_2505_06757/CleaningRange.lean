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

public import Papers.arxiv_2505_06757.DilationStructure
public import PaperLib.Dynamics.Amenable.VariationalDensity
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real

import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.Amenable.Prod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Range Localization, Coset Classification, and Cleaning (`arXiv:2505.06757v1`)

This module formalizes Section 8.2 (`ptc_variants.tex:795-922`) of Rachel Greenfeld and Terence
Tao, *Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`): range localization
to the unit interval $[0, 1]$ (Proposition 8.1), coset classification into
combinatorial and equidistributed polynomial cases (Proposition 8.2), the
ergodic-theoretic technical refinement (Proposition 8.3), and the bound
of at most one non-periodic combinatorial direction per coset (Lemma 8.4).
All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.exists_indicatorStructuredSolution_unit`: Proposition 8.1.
* `Papers.arxiv_2505_06757.planarCoset`, `IsUnitCosetCombinatorial`,
  `IsUnitCosetEquidistributed`, `exists_coset_classification_of_unit`: Proposition 8.2.
* `Papers.arxiv_2505_06757.IsRefinedUnitCosetCombinatorial`,
  `IsRefinedUnitCosetEquidistributed`, `exists_refined_indicatorStructuredSolution`:
  Proposition 8.3.
* `Papers.arxiv_2505_06757.IsPeriodicOnCoset`, `at_most_one_nonperiodic_comb`: Lemma 8.4.

## Source correspondence

* `ptc_variants.tex:798-810`: `exists_indicatorStructuredSolution_unit`.
* `ptc_variants.tex:815-842`: `planarCoset`, `IsUnitCosetCombinatorial`,
  `IsUnitCosetEquidistributed`, `exists_coset_classification_of_unit`.
* `ptc_variants.tex:846-913`: `IsRefinedUnitCosetCombinatorial`,
  `IsRefinedUnitCosetEquidistributed`, `exists_refined_indicatorStructuredSolution`.
* `ptc_variants.tex:917-921`: `IsPeriodicOnCoset`,
  `at_most_one_nonperiodic_comb`.

## Formalization notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2505_06757
private lemma exists_int_of_addCircle_eq {a b : ℝ}
    (h : ((a : ℝ) : UnitAddCircle) = ((b : ℝ) : UnitAddCircle)) : ∃ z : ℤ, a - b = (z : ℝ) := by
  have hsub : ((a - b : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub with ⟨z, hz⟩
  exact ⟨z, by simpa [zsmul_eq_mul] using hz.symm⟩
private lemma addCircle_eq_of_sub_int {a b : ℝ} {z : ℤ} (h : a - b = (z : ℝ)) :
    ((a : ℝ) : UnitAddCircle) = ((b : ℝ) : UnitAddCircle) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, h]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z, by simp⟩

/-! ### 1. Restricting the Range to the Unit Interval (Proposition 8.1) -/

/-- Proposition 8.1 (`\label{unit-loc}`, `ptc_variants.tex:798-810`): every planar indicator
tiling equation $f * \mathbf{1}_A = g$ with $f \neq 0$ and $g$ lattice-periodic admits an
indicator structured solution $(\mathbf{1}_A, \tilde g, W, (\varphi_w)_{w \in W})$ in which every
$\varphi_w$ takes values in $[0, 1]$. -/
theorem exists_indicatorStructuredSolution_unit
    (f : (ℤ × ℤ) →₀ ℤ) (hf : f ≠ 0)
    {g : BoundedFun (ℤ × ℤ) ℤ} (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ)
    (A : Set (ℤ × ℤ)) (ha : convLp f (indicatorLp (ℤ × ℤ) ℤ A) = g) :
    ∃ S : IndicatorStructuredSolution f g A,
      ∀ w ∈ S.W, ∀ x : ℤ × ℤ, S.φ w x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨S₀, -, -, -⟩ := exists_structuredSolution_rat f hf hg (indicatorLp (ℤ × ℤ) ℤ A) ha
  obtain ⟨q, hq, hq_all⟩ := eventuallyDivisible_iff.mp <|
    EventuallyDivisible.forall_finset S₀.W fun w hw ↦ S₀.φ_periodic w hw
  have hq_per := hq_all q hq dvd_rfl
  let indA : BoundedFun (ℤ × ℤ) ℝ := indicatorLp (ℤ × ℤ) ℝ A
  let φ' : (ℤ × ℤ) → BoundedFun (ℤ × ℤ) ℝ := fun w ↦ constLp (ℤ × ℤ) 1 - shiftProj (q • w) indA
  have hunit (w x : ℤ × ℤ) : φ' w x ∈ Set.Icc (0 : ℝ) 1 := by
    have hind (y : ℤ × ℤ) : 0 ≤ indA y ∧ indA y ≤ 1 := by by_cases hy : y ∈ A <;> simp [indA, hy]
    simp only [φ', lp.coeFn_sub, Pi.sub_apply, constLp_apply, Set.mem_Icc]
    exact ⟨by linarith [shiftProj_apply_le_of_forall_le (q • w) (fun y ↦ (hind y).2) x],
      by linarith [le_shiftProj_apply_of_forall_le (q • w) (fun y ↦ (hind y).1) x]⟩
  have hper' : ∀ w ∈ S₀.W, EventuallyDivisible fun m ↦
      IsDirPeriodic (m • w) (φ' w : ℤ × ℤ → ℝ) := fun w _ ↦ eventuallyDivisible_iff.mpr
    ⟨q, hq, fun m _ ⟨k, hm⟩ ↦ (show m • w = k • (q • w) by rw [hm]; ext <;> simp <;> ring) ▸
      (isDirPeriodic_iff.mpr fun x ↦ by
        simp only [φ', lp.coeFn_sub, Pi.sub_apply, constLp_apply,
          isDirPeriodic_iff.mp (isDirPeriodic_shiftProj (q • w) indA) x]).nsmul k⟩
  have hdiff_per : ∀ w₀ ∈ S₀.W, S₀.φ w₀ - φ' w₀ ∈ periodicSubgroup (ℤ × ℤ) ℝ := fun w₀ hw₀ ↦ by
    have hd := congrArg (shiftProj (q • w₀)) (IndicatorStructuredSolution.indicator_decomp S₀)
    rw [← Finset.add_sum_erase S₀.W S₀.φ hw₀, map_sub, map_add, map_sum,
      shiftProj_eq_self_of_isDirPeriodic (hq_per w₀ hw₀)] at hd
    rw [show S₀.φ w₀ - φ' w₀ = (shiftProj (q • w₀) S₀.gTilde - constLp (ℤ × ℤ) 1) -
        ∑ w ∈ S₀.W.erase w₀, shiftProj (q • w₀) (S₀.φ w) by
      ext x; have hx := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u x) hd
      simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, constLp_apply,
        φ'] at hx ⊢
      have hx' : shiftProj (q • w₀) indA x = _ := hx; linarith]
    refine sub_mem (sub_mem (shiftProj_mem_periodicSubgroup _ S₀.gTilde_periodic)
      (constLp_mem_periodicSubgroup _ 1)) (sum_mem fun w hw ↦
      mem_periodicSubgroup_iff.mpr <| isLatticePeriodicFun_of_isDirPeriodic_planar hq hq
        ((isPlanarIndepPrimitiveSet_iff.mp S₀.W_indep).2 w₀ hw₀ w (Finset.mem_of_mem_erase hw)
          (Finset.mem_erase.mp hw).1.symm)
        (isDirPeriodic_shiftProj _ _) ((hq_per w (Finset.mem_of_mem_erase hw)).shiftProj _))
  let gTilde' : BoundedFun (ℤ × ℤ) ℝ := S₀.gTilde - ∑ w ∈ S₀.W, (S₀.φ w - φ' w)
  exact ⟨⟨gTilde', sub_mem S₀.gTilde_periodic (sum_mem hdiff_per), S₀.W, S₀.W_indep, φ',
    hper', S₀.conv_eq, by
      rw [intToRealBoundedFun_indicatorLp, IndicatorStructuredSolution.indicator_decomp S₀]; ext x
      simp only [gTilde', lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
        Finset.sum_sub_distrib]; ring⟩, fun w _ x ↦ hunit w x⟩

/-! ### 2. Coset Classification into Combinatorial and Equidistributed Cases (Proposition 8.2) -/

/-- Planar coset $x_0 + q\mathbb{Z}^2 \subseteq \mathbb{Z}^2$. -/
def planarCoset (q : ℕ) (x₀ : ℤ × ℤ) : Set (ℤ × ℤ) := {y | ∃ k : ℤ × ℤ, y = x₀ + (q : ℤ) • k}

lemma planarCoset_def (q : ℕ) (x₀ : ℤ × ℤ) :
    planarCoset q x₀ = {y | ∃ k : ℤ × ℤ, y = x₀ + (q : ℤ) • k} := by rfl

@[simp, grind =] lemma mem_planarCoset_iff {q : ℕ} {x₀ y : ℤ × ℤ} :
    y ∈ planarCoset q x₀ ↔ ∃ k : ℤ × ℤ, y = x₀ + (q : ℤ) • k := Iff.rfl

lemma mem_planarCoset_self (q : ℕ) (x₀ : ℤ × ℤ) : x₀ ∈ planarCoset q x₀ := ⟨0, by simp⟩

lemma mem_planarCoset_iff_boxLattice {q : ℕ+} {x₀ y : ℤ × ℤ} :
    y ∈ planarCoset q x₀ ↔ y - x₀ ∈ boxLatticeSubgroup q := by
  rw [mem_planarCoset_iff, mem_boxLatticeSubgroup_iff]; constructor
  · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, by simp [mul_comm]⟩, ⟨k.2, by simp [mul_comm]⟩⟩
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    exact ⟨(k₁, k₂), Prod.ext (by simp; linarith [show y.1 - x₀.1 = (q : ℤ) * k₁ from hk₁])
      (by simp; linarith [show y.2 - x₀.2 = (q : ℤ) * k₂ from hk₂])⟩

lemma mem_planarCoset_iff_basis {q : ℕ} {w x₀ y : ℤ × ℤ} (hw : IsPrimitivePlanar w) :
    y ∈ planarCoset q x₀ ↔
      ∃ n m : ℤ, y = x₀ + n • ((q : ℤ) • w) + m • ((q : ℤ) • dualVec w) := by
  rw [mem_planarCoset_iff]; constructor
  · rintro ⟨k, rfl⟩; refine ⟨-wedge (dualVec w) k, wedge w k, ?_⟩
    nth_rw 1 [planar_cramer hw k]; ext <;> simp <;> ring
  · rintro ⟨n, m, rfl⟩; exact ⟨n • w + m • dualVec w, by ext <;> simp <;> ring⟩

lemma planarCoset_subset_of_dvd {q₀ q : ℕ} (hdvd : q₀ ∣ q) {x₀ x₁ : ℤ × ℤ}
    (hx : x₁ ∈ planarCoset q₀ x₀) : planarCoset q x₁ ⊆ planarCoset q₀ x₀ := by
  rcases hdvd with ⟨k, rfl⟩; rcases mem_planarCoset_iff.mp hx with ⟨k₀, rfl⟩
  intro y hy; rcases mem_planarCoset_iff.mp hy with ⟨k₁, rfl⟩
  exact mem_planarCoset_iff.mpr ⟨k₀ + (k : ℤ) • k₁, by ext <;> simp <;> ring⟩
private lemma exists_boxFundDom_mem_planarCoset {q₀ : ℕ} (hq₀ : 0 < q₀) (x₁ : ℤ × ℤ) :
    ∃ x₀ ∈ boxFundDom q₀, x₁ ∈ planarCoset q₀ x₀ :=
  ⟨fundDomProj (isFundamentalDomain_boxFundDom ⟨q₀, hq₀⟩) x₁,
    Finset.mem_coe.mp (fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q₀, hq₀⟩) x₁),
    (mem_planarCoset_iff_boxLattice (q := ⟨q₀, hq₀⟩)).mpr
      (sub_fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q₀, hq₀⟩) x₁)⟩

/-- Combinatorial coset property (`\label{furt-struct}`(a), `ptc_variants.tex:817`):
on $x_0 + q\mathbb{Z}^2$, $\varphi_w$ is either constant or $\{0, 1\}$-valued. -/
def IsUnitCosetCombinatorial (q : ℕ) (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) : Prop :=
  (∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) ∨ (∀ y ∈ planarCoset q x₀, φw y = 0 ∨ φw y = 1)

lemma isUnitCosetCombinatorial_def (q : ℕ) (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) :
    IsUnitCosetCombinatorial q φw x₀ = ((∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) ∨
      (∀ y ∈ planarCoset q x₀, φw y = 0 ∨ φw y = 1)) := by rfl

@[simp, grind =] lemma isUnitCosetCombinatorial_iff {q : ℕ} {φw : BoundedFun (ℤ × ℤ) ℝ}
    {x₀ : ℤ × ℤ} : IsUnitCosetCombinatorial q φw x₀ ↔
      (∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) ∨
        (∀ y ∈ planarCoset q x₀, φw y = 0 ∨ φw y = 1) := Iff.rfl

theorem IsUnitCosetCombinatorial.mono_dvd {q₀ q : ℕ} {φw : BoundedFun (ℤ × ℤ) ℝ}
    {x₀ x₁ : ℤ × ℤ} (h : IsUnitCosetCombinatorial q₀ φw x₀) (hdvd : q₀ ∣ q)
    (hx : x₁ ∈ planarCoset q₀ x₀) : IsUnitCosetCombinatorial q φw x₁ :=
  h.elim (fun ⟨c, hc⟩ ↦ Or.inl ⟨c, fun y hy ↦ hc y (planarCoset_subset_of_dvd hdvd hx hy)⟩)
    (fun h01 ↦ Or.inr fun y hy ↦ h01 y (planarCoset_subset_of_dvd hdvd hx hy))

/-- Equidistributed coset property (`\label{furt-struct}`(b), `ptc_variants.tex:818-822`):
there exists a non-constant real polynomial $P$ with irrational leading coefficient such that
$\varphi_w(x_0 + n q w_0 + m q w_0^*) \equiv P(m) \pmod{1}$ for all $n, m \in \mathbb{Z}$. -/
def IsUnitCosetEquidistributed (q : ℕ) (w₀ : ℤ × ℤ) (φw : BoundedFun (ℤ × ℤ) ℝ)
    (x₀ : ℤ × ℤ) : Prop :=
  ∃ P : ℝ[X], 1 ≤ P.natDegree ∧ Irrational P.leadingCoeff ∧
    ∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
      UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle)

lemma isUnitCosetEquidistributed_def (q : ℕ) (w₀ : ℤ × ℤ) (φw : BoundedFun (ℤ × ℤ) ℝ)
    (x₀ : ℤ × ℤ) : IsUnitCosetEquidistributed q w₀ φw x₀ =
      (∃ P : ℝ[X], 1 ≤ P.natDegree ∧ Irrational P.leadingCoeff ∧
        ∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
          UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle)) := by rfl

@[simp, grind =] lemma isUnitCosetEquidistributed_iff {q : ℕ} {w₀ : ℤ × ℤ}
    {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ} : IsUnitCosetEquidistributed q w₀ φw x₀ ↔
      ∃ P : ℝ[X], 1 ≤ P.natDegree ∧ Irrational P.leadingCoeff ∧
        ∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
          UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle) := Iff.rfl
private noncomputable def linearPoly (k : ℕ) (m₀ : ℤ) : ℝ[X] :=
  Polynomial.C (k : ℝ) * Polynomial.X + Polynomial.C (m₀ : ℝ)
private lemma comp_linearPoly_props (P : ℝ[X]) {k : ℕ} (hk : 0 < k) (m₀ : ℤ) :
    (linearPoly k m₀).natDegree = 1 ∧ (P.comp (linearPoly k m₀)).natDegree = P.natDegree ∧
      (P.comp (linearPoly k m₀)).leadingCoeff = P.leadingCoeff * ((k ^ P.natDegree : ℕ) : ℝ) ∧
      ∀ m : ℤ, (linearPoly k m₀).eval (m : ℝ) = ((m₀ + (k : ℤ) * m : ℤ) : ℝ) := by
  have hdeg : (linearPoly k m₀).natDegree = 1 := by
    rw [linearPoly, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by positivity)]
  have hlc : (linearPoly k m₀).leadingCoeff = (k : ℝ) := by
    rw [Polynomial.leadingCoeff, hdeg, linearPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_of_ne_zero (by decide), add_zero]
  refine ⟨hdeg, by rw [Polynomial.natDegree_comp, hdeg, mul_one],
    by rw [Polynomial.leadingCoeff_comp (by rw [hdeg]; decide), hlc, ← Nat.cast_pow],
    fun m ↦ by simp [linearPoly]; ring⟩

theorem IsUnitCosetEquidistributed.mono_dvd {q₀ q : ℕ} (hq : 0 < q)
    (hdvd : q₀ ∣ q) {w₀ x₀ x₁ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀)
    {φw : BoundedFun (ℤ × ℤ) ℝ} (h : IsUnitCosetEquidistributed q₀ w₀ φw x₀)
    (hx : x₁ ∈ planarCoset q₀ x₀) : IsUnitCosetEquidistributed q w₀ φw x₁ := by
  rcases hdvd with ⟨k, rfl⟩; have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hq
  rcases h with ⟨P, hdeg, hirr, heval⟩
  obtain ⟨n₀, m₀, hx₁⟩ := (mem_planarCoset_iff_basis hw₀).mp hx
  obtain ⟨-, hcomp_deg, hcomp_lc, hLeval⟩ := comp_linearPoly_props P hk_pos m₀
  refine ⟨P.comp (linearPoly k m₀), hcomp_deg ▸ hdeg,
    hcomp_lc ▸ hirr.mul_natCast (pow_ne_zero _ hk_pos.ne'), fun n m ↦ ?_⟩
  rw [show x₁ + n • (((q₀ * k : ℕ) : ℤ) • w₀) + m • (((q₀ * k : ℕ) : ℤ) • dualVec w₀) =
      x₀ + (n₀ + (k : ℤ) * n) • ((q₀ : ℤ) • w₀) +
        (m₀ + (k : ℤ) * m) • ((q₀ : ℤ) • dualVec w₀) by rw [hx₁]; ext <;> simp <;> ring,
    heval (n₀ + (k : ℤ) * n) (m₀ + (k : ℤ) * m), Polynomial.eval_comp, hLeval m]
private lemma isDirPeriodic_iterDiffOp {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) {p : G} {F : G → M} (hp : IsDirPeriodic p F) :
    IsDirPeriodic p (iterDiffOp hs F) := by
  induction hs with
  | nil => simpa [iterDiffOp_nil] using hp
  | cons h _ ih =>
    refine isDirPeriodic_iff.mpr fun x ↦ ?_
    simp only [iterDiffOp_cons, diffOp_apply, add_right_comm x p h,
      isDirPeriodic_iff.mp ih (x + h), isDirPeriodic_iff.mp ih x]
private lemma iterDiffOp_zero_right {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) : iterDiffOp hs (0 : G → M) = 0 := by
  induction hs with
  | nil => simp [iterDiffOp_nil]
  | cons _ _ ih => rw [iterDiffOp_cons, ih]; ext; simp
private lemma iterDiffOp_eq_zero_of_mem {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) {h : G} (hh : h ∈ hs) {F : G → M} (hF : diffOp h F = 0) :
    iterDiffOp hs F = 0 := by
  obtain ⟨hs₁, hs₂, rfl⟩ := List.mem_iff_append.mp hh
  rw [iterDiffOp_perm (List.append_assoc _ _ _ ▸
      List.Perm.append_left hs₁ (List.perm_append_singleton h hs₂).symm),
    iterDiffOp_append, iterDiffOp_cons, iterDiffOp_nil, hF, iterDiffOp_zero_right]
private lemma iterDiffOp_sum_right {G M ι : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (s : Finset ι) (F : ι → G → M) :
    iterDiffOp hs (∑ i ∈ s, F i) = ∑ i ∈ s, iterDiffOp hs (F i) := by
  classical
  have hadd (A B : G → M) : iterDiffOp hs (A + B) = iterDiffOp hs A + iterDiffOp hs B := by
    induction hs with
    | nil => simp [iterDiffOp_nil]
    | cons _ _ ih => simp only [iterDiffOp_cons, ih, diffOp_add_right]
  induction s using Finset.induction_on with
  | empty => simp [iterDiffOp_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, hadd, ih, Finset.sum_insert hi]
private lemma poly_X_add_one_pow_sub (d : ℕ) :
    (Polynomial.X + 1 : ℝ[X]) ^ d - Polynomial.X ^ d =
      ∑ i ∈ Finset.range d, Polynomial.C ((d.choose i : ℕ) : ℝ) * Polynomial.X ^ i := by
  rw [add_pow Polynomial.X 1 d, Finset.sum_range_succ, one_pow, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_comm, Polynomial.C_eq_natCast]
private lemma exists_poly_comp_add_one_sub (Q : ℝ[X]) :
    ∃ R : ℝ[X], R.comp (Polynomial.X + 1) - R = Q := by
  let Δ : ℝ[X] →ₗ[ℝ] ℝ[X] :=
    ⟨⟨fun R ↦ R.comp (Polynomial.X + 1) - R, fun _ _ ↦ by simp only [Polynomial.add_comp]; abel⟩,
      fun _ _ ↦ by simp only [RingHom.id_apply, smul_sub, Polynomial.smul_comp]⟩
  suffices h : Q ∈ LinearMap.range Δ from h
  have hpow (d : ℕ) : Polynomial.X ^ d ∈ LinearMap.range Δ := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨Polynomial.X, by simp [Δ]⟩
      · have hE : Δ (Polynomial.X ^ (d + 1)) -
            Polynomial.C ((d + 1 : ℕ) : ℝ) * Polynomial.X ^ d ∈ LinearMap.range Δ := by
          rw [show Δ (Polynomial.X ^ (d + 1)) -
                Polynomial.C ((d + 1 : ℕ) : ℝ) * Polynomial.X ^ d =
              ∑ i ∈ Finset.range d, (((d + 1).choose i : ℕ) : ℝ) • Polynomial.X ^ i by
            simp only [Δ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.pow_comp,
              Polynomial.X_comp, Polynomial.smul_eq_C_mul]
            rw [poly_X_add_one_pow_sub (d + 1), Finset.sum_range_succ,
              Nat.choose_succ_self_right, add_sub_cancel_right]]
          exact Submodule.sum_mem _ fun i hi ↦
            Submodule.smul_mem _ _ (ih i (Finset.mem_range.mp hi))
        have htop := Submodule.sub_mem (LinearMap.range Δ) ⟨Polynomial.X ^ (d + 1), rfl⟩ hE
        rw [sub_sub_cancel] at htop
        have hsm := Submodule.smul_mem (LinearMap.range Δ) (((d + 1 : ℕ) : ℝ)⁻¹) htop
        rwa [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ (by positivity : ((d + 1 : ℕ) : ℝ) ≠ 0), map_one, one_mul] at hsm
  rw [Q.as_sum_range_C_mul_X_pow]
  exact Submodule.sum_mem _ fun i _ ↦ by
    simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (Q.coeff i) (hpow i)
private lemma exists_poly_of_iterate_diffOp_unitAddCircle (l : ℕ)
    {f : ℤ → UnitAddCircle} (hf : (diffOp (1 : ℤ))^[l] f = 0) :
    ∃ P : ℝ[X], ∀ m : ℤ, f m = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle) := by
  induction l generalizing f with
  | zero => exact ⟨0, fun m ↦ by simp [show f = 0 from hf]⟩
  | succ _ ih =>
    rw [Function.iterate_succ_apply] at hf
    obtain ⟨Q, hQ⟩ := ih hf; obtain ⟨R, hR⟩ := exists_poly_comp_add_one_sub Q
    let g : ℤ → UnitAddCircle := fun m ↦ f m - ((R.eval (m : ℝ) : ℝ) : UnitAddCircle)
    have hg_step (m : ℤ) : g (m + 1) = g m := by
      have hR' : R.eval ((m + 1 : ℤ) : ℝ) - R.eval (m : ℝ) = Q.eval (m : ℝ) := by
        simpa [Int.cast_add, Int.cast_one] using congrArg (fun p : ℝ[X] ↦ p.eval (m : ℝ)) hR
      rw [← sub_eq_zero, show g (m + 1) - g m = diffOp (1 : ℤ) f m -
          (((R.eval ((m + 1 : ℤ) : ℝ) - R.eval (m : ℝ) : ℝ)) : UnitAddCircle) by
            simp only [g, diffOp_apply, AddCircle.coe_sub]; abel, hR', sub_eq_zero.mpr (hQ m)]
    have hg_const (m : ℤ) : g m = g 0 := by
      induction m using Int.induction_on with
      | zero => rfl
      | succ _ hi => rw [hg_step, hi]
      | pred i hi => rw [← hg_step (-i - 1), show (-i - 1 : ℤ) + 1 = -i by ring, hi]
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (g 0)
    exact ⟨R + Polynomial.C c, fun m ↦ by
      rw [show f m = g m + ((R.eval (m : ℝ) : ℝ) : UnitAddCircle) by simp [g], hg_const m, ← hc,
        Polynomial.eval_add, Polynomial.eval_C, AddCircle.coe_add, add_comm]⟩
private lemma unitCoset_const_mod_one_imp_comb {q : ℕ} {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ}
    (hunit : ∀ y : ℤ × ℤ, φw y ∈ Set.Icc (0 : ℝ) 1)
    (hconst : ∀ y ∈ planarCoset q x₀,
      ((φw y : ℝ) : UnitAddCircle) = ((φw x₀ : ℝ) : UnitAddCircle)) :
    IsUnitCosetCombinatorial q φw x₀ := by
  by_cases h01 : φw x₀ = 0 ∨ φw x₀ = 1
  · refine Or.inr fun y hy ↦ ?_
    obtain ⟨n, hn⟩ := exists_int_of_addCircle_eq (by
      rw [hconst y hy]; rcases h01 with h | h <;> simp [h, AddCircle.coe_period] :
      ((φw y : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle))
    rw [sub_zero] at hn
    have h01_n : (0 : ℤ) ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast (hn ▸ (hunit y).1 : (0 : ℝ) ≤ n),
      by exact_mod_cast (hn ▸ (hunit y).2 : (n : ℝ) ≤ 1)⟩
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [hn]
  · push Not at h01; refine Or.inl ⟨φw x₀, fun y hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_int_of_addCircle_eq (hconst y hy)
    have hbd : (-1 : ℤ) < n ∧ n < 1 :=
      ⟨by exact_mod_cast (by linarith [lt_of_le_of_ne (hunit x₀).2 h01.2, (hunit y).1] :
          (-1 : ℝ) < n),
       by exact_mod_cast (by linarith [lt_of_le_of_ne (hunit x₀).1 h01.1.symm, (hunit y).2] :
          (n : ℝ) < 1)⟩
    rw [show n = 0 by omega, Int.cast_zero] at hn; linarith
private lemma int_dvd_add_mul_pow_sub (a b D : ℤ) (j : ℕ) : D ∣ (a + D * b) ^ j - a ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show (a + D * b) ^ k * (a + D * b) - a ^ k * a =
      ((a + D * b) ^ k - a ^ k) * (a + D * b) + D * (b * a ^ k) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_right D _)
private def wedgeProdOf (W : Finset (ℤ × ℤ)) : ℕ := ∏ p ∈ W.offDiag, (wedge p.1 p.2).natAbs
private lemma wedgeProdOf_pos {W : Finset (ℤ × ℤ)} (hW : IsPlanarIndepPrimitiveSet W) :
    0 < wedgeProdOf W := Finset.prod_pos fun p hp ↦ Int.natAbs_pos.mpr <|
  (isPlanarIndepPrimitiveSet_iff.mp hW).2 p.1 (Finset.mem_offDiag.mp hp).1
    p.2 (Finset.mem_offDiag.mp hp).2.1 (Finset.mem_offDiag.mp hp).2.2
private lemma wedge_dvd_wedgeProdOf {W : Finset (ℤ × ℤ)} {w₀ w : ℤ × ℤ}
    (hw₀ : w₀ ∈ W) (hw : w ∈ W) (hne : w₀ ≠ w) : wedge w₀ w ∣ (wedgeProdOf W : ℤ) :=
  Int.natAbs_dvd.mp <| Int.ofNat_dvd.mpr <| Finset.dvd_prod_of_mem
    (fun r : (ℤ × ℤ) × (ℤ × ℤ) ↦ (wedge r.1 r.2).natAbs)
    (Finset.mem_offDiag.mpr ⟨hw₀, hw, hne⟩ : (w₀, w) ∈ W.offDiag)
private lemma exists_poly_mod_one_on_cosets
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A : Set (ℤ × ℤ)}
    (S : IndicatorStructuredSolution f g A) :
    ∃ q₀ : ℕ+, ∀ w₀ ∈ S.W, ∀ x₀ : ℤ × ℤ, ∃ P : ℝ[X],
      ∀ n m : ℤ, ((S.φ w₀ (x₀ + n • ((q₀ : ℤ) • w₀) +
          m • ((q₀ : ℤ) • dualVec w₀)) : ℝ) : UnitAddCircle) =
        ((P.eval (m : ℝ) : ℝ) : UnitAddCircle) := by
  classical
  obtain ⟨Q, hQ_pos, hQ_all⟩ := eventuallyDivisible_iff.mp <|
    (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
      (mem_periodicSubgroup_iff.mp S.gTilde_periodic)).and
    (EventuallyDivisible.forall_finset S.W fun w hw ↦ S.φ_periodic w hw)
  obtain ⟨hQg, hQφ⟩ := hQ_all Q hQ_pos dvd_rfl
  let q₀ : ℕ+ := ⟨Q * wedgeProdOf S.W, Nat.mul_pos hQ_pos (wedgeProdOf_pos S.W_indep)⟩
  refine ⟨q₀, fun w₀ hw₀ x₀ ↦ ?_⟩
  have hw₀_prim := (isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 w₀ hw₀
  let F : ℤ × ℤ → UnitAddCircle := fun x ↦ ((S.φ w₀ x : ℝ) : UnitAddCircle)
  let Fg : ℤ × ℤ → UnitAddCircle := fun x ↦ ((S.gTilde x : ℝ) : UnitAddCircle)
  let Fw : (ℤ × ℤ) → (ℤ × ℤ → UnitAddCircle) := fun w x ↦ ((S.φ w x : ℝ) : UnitAddCircle)
  have hF_eq : F = Fg - ∑ w ∈ S.W.erase w₀, Fw w := by
    ext x; have hd := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u x)
      (IndicatorStructuredSolution.indicator_decomp S)
    rw [← Finset.add_sum_erase S.W S.φ hw₀] at hd
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, lp.coeFn_sum,
      Finset.sum_apply] at hd
    let coe1 : ℝ →+ UnitAddCircle :=
      ⟨⟨fun r : ℝ ↦ (r : UnitAddCircle), AddCircle.coe_zero 1⟩, AddCircle.coe_add 1⟩
    have hAx : coe1 (indicatorLp (ℤ × ℤ) ℝ A x) = 0 := by
      by_cases hx : x ∈ A <;> simp [coe1, hx, AddCircle.coe_period]
    simp only [Pi.sub_apply, Finset.sum_apply]
    change coe1 (S.φ w₀ x) = coe1 (S.gTilde x) - ∑ w ∈ S.W.erase w₀, coe1 (S.φ w x)
    rw [show S.φ w₀ x = S.gTilde x - (∑ w ∈ S.W.erase w₀, S.φ w x) -
      indicatorLp (ℤ × ℤ) ℝ A x by linarith, map_sub, map_sub, map_sum, hAx, sub_zero]
  let hs : List (ℤ × ℤ) := (Q • dualVec w₀) :: ((S.W.erase w₀).toList.map fun w ↦ Q • w)
  have hsub (ls : List (ℤ × ℤ)) (A B : ℤ × ℤ → UnitAddCircle) :
      iterDiffOp ls (A - B) = iterDiffOp ls A - iterDiffOp ls B := by
    induction ls with
    | nil => simp [iterDiffOp_nil]
    | cons _ _ ih => simp only [iterDiffOp_cons, ih, diffOp_sub_right]
  have hkill_F : iterDiffOp hs F = 0 := by
    rw [hF_eq, hsub, iterDiffOp_sum_right,
      iterDiffOp_eq_zero_of_mem hs (F := Fg) List.mem_cons_self (diffOp_eq_zero_iff.mpr <|
        isDirPeriodic_iff.mpr fun x ↦ by simp only [Fg, hQg x (dualVec w₀)]),
      Finset.sum_eq_zero fun w hw ↦ iterDiffOp_eq_zero_of_mem hs (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩)) (diffOp_eq_zero_iff.mpr <|
        isDirPeriodic_iff.mpr fun x ↦ by
          simp only [Fw, isDirPeriodic_iff.mp (hQφ w (Finset.mem_of_mem_erase hw)) x]), sub_zero]
  have hF_per : IsDirPeriodic (Q • w₀) F :=
    isDirPeriodic_iff.mpr fun x ↦ by simp only [F, isDirPeriodic_iff.mp (hQφ w₀ hw₀) x]
  have hstep : ∀ (p₁ p₂ : List (ℤ × ℤ)),
      p₁.Forall (fun v ↦ ∃ u : ℤ × ℤ, v = Q • u ∧ wedge w₀ u ∣ (wedgeProdOf S.W : ℤ)) →
      iterDiffOp (p₁ ++ p₂) F = 0 →
      iterDiffOp (List.replicate p₁.length ((q₀ : ℤ) • dualVec w₀) ++ p₂) F = 0 := by
    intro p₁; induction p₁ with
    | nil => exact fun _ _ h ↦ h
    | cons _ tl ih =>
      rintro p₂ hv_all h0; rw [List.forall_cons] at hv_all
      rcases hv_all with ⟨⟨u, rfl, r, hr⟩, htl⟩; rw [List.cons_append] at h0
      have hsw : iterDiffOp ((Q • u) :: (tl ++ p₂)) F =
          iterDiffOp ((wedge w₀ (Q • u) • dualVec w₀) :: (tl ++ p₂)) F := by
        rw [iterDiffOp_cons, iterDiffOp_cons]; ext x; simp only [diffOp_apply]
        have heq : x + Q • u =
            x + wedge w₀ (Q • u) • dualVec w₀ + (-wedge (dualVec w₀) u) • (Q • w₀) := by
          have h1 : x + Q • u = x + (Q : ℤ) • (wedge w₀ u • dualVec w₀ -
              wedge (dualVec w₀) u • w₀) := by
            rw [← Nat.cast_smul_eq_nsmul ℤ]; nth_rw 1 [planar_cramer hw₀_prim u]
          rw [h1, ← Nat.cast_smul_eq_nsmul ℤ, wedge_zsmul_right]; ext <;> simp <;> ring
        rw [heq, isDirPeriodic_iff.mp ((isDirPeriodic_iterDiffOp (tl ++ p₂) hF_per).zsmul _) _]
      rw [hsw, iterDiffOp_cons, diffOp_eq_zero_iff] at h0
      rw [List.length_cons, List.replicate_succ, List.cons_append,
        ← iterDiffOp_perm List.perm_middle]
      refine ih (((q₀ : ℤ) • dualVec w₀) :: p₂) htl ?_
      rw [iterDiffOp_perm List.perm_middle, iterDiffOp_cons, diffOp_eq_zero_iff,
        show (q₀ : ℤ) • dualVec w₀ = r • (wedge w₀ (Q • u) • dualVec w₀) by
          rw [← Nat.cast_smul_eq_nsmul ℤ, wedge_zsmul_right, smul_smul,
            show (q₀ : ℤ) = (Q : ℤ) * (wedgeProdOf S.W : ℤ) by simp [q₀], hr]; ring_nf]
      exact h0.zsmul r
  have hF_q₀ : (diffOp ((q₀ : ℤ) • dualVec w₀))^[hs.length] F = 0 := by
    have hrep (n : ℕ) (v : ℤ × ℤ) (G : ℤ × ℤ → UnitAddCircle) :
        iterDiffOp (List.replicate n v) G = (diffOp v)^[n] G := by
      induction n with
      | zero => simp [iterDiffOp_nil]
      | succ _ ih => rw [List.replicate_succ, iterDiffOp_cons, ih, Function.iterate_succ_apply']
    rw [← hrep]; simpa using hstep hs [] (List.forall_iff_forall_mem.mpr fun v hv ↦ by
      simp only [hs, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_erase] at hv
      rcases hv with rfl | ⟨w, hw, rfl⟩
      · exact ⟨dualVec w₀, rfl, by rw [wedge_dualVec hw₀_prim]; exact one_dvd _⟩
      · exact ⟨w, rfl, wedge_dvd_wedgeProdOf hw₀ hw.2 hw.1.symm⟩) (by simpa using hkill_F)
  have hline (k : ℕ) (G : ℤ × ℤ → UnitAddCircle) (m : ℤ) :
      (diffOp (1 : ℤ))^[k] (fun t : ℤ ↦ G (x₀ + t • ((q₀ : ℤ) • dualVec w₀))) m =
        ((diffOp ((q₀ : ℤ) • dualVec w₀))^[k] G) (x₀ + m • ((q₀ : ℤ) • dualVec w₀)) := by
    induction k generalizing G with
    | zero => rfl
    | succ _ ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show diffOp (1 : ℤ) (fun t : ℤ ↦ G (x₀ + t • ((q₀ : ℤ) • dualVec w₀))) =
            fun t ↦ (diffOp ((q₀ : ℤ) • dualVec w₀) G) (x₀ + t • ((q₀ : ℤ) • dualVec w₀)) by
          ext t; simp only [diffOp_apply, add_zsmul, one_zsmul, add_assoc]]
      exact ih _
  obtain ⟨P, hP⟩ := exists_poly_of_iterate_diffOp_unitAddCircle hs.length
    (by ext m; rw [hline, hF_q₀]; rfl)
  have hq₀_per : IsDirPeriodic ((q₀ : ℤ) • w₀) F :=
    (show ((q₀ : ℤ) • w₀) = wedgeProdOf S.W • (Q • w₀) by ext <;> simp [q₀] <;> ring) ▸
      hF_per.nsmul (wedgeProdOf S.W)
  refine ⟨P, fun n m ↦ ?_⟩
  rw [show x₀ + n • ((q₀ : ℤ) • w₀) + m • ((q₀ : ℤ) • dualVec w₀) =
      (x₀ + m • ((q₀ : ℤ) • dualVec w₀)) + n • ((q₀ : ℤ) • w₀) by abel]
  simpa [F] using ((isDirPeriodic_iff.mp (hq₀_per.zsmul n)) _).trans (hP m)
private lemma exists_denom_for_rat_coeffs (P : ℝ[X]) (s : Finset ℕ)
    (hrat : ∀ j ∈ s, ¬ Irrational (P.coeff j)) :
    ∃ D : ℕ, 0 < D ∧ ∀ j ∈ s, ∃ z : ℤ, (z : ℝ) = (D : ℝ) * P.coeff j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert j s _ ih =>
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational (hrat j (Finset.mem_insert_self j s))
    obtain ⟨D, hD, hDs⟩ := ih fun i hi ↦ hrat i (Finset.mem_insert_of_mem hi)
    refine ⟨r.den * D, Nat.mul_pos r.pos hD, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ⟨r.num * (D : ℤ), by
        rw [hr, Rat.cast_def]; push_cast
        field_simp [(by exact_mod_cast r.den_nz : (r.den : ℝ) ≠ 0)]⟩
    · obtain ⟨z, hz⟩ := hDs i his; exact ⟨(r.den : ℤ) * z, by push_cast; rw [hz]; ring⟩
private lemma poly_eval_tail_diff_eq_int (P : ℝ[X]) {D : ℕ} (s : Finset ℕ)
    (hD : ∀ j ∈ s, ∃ z : ℤ, (z : ℝ) = (D : ℝ) * P.coeff j) (m₀ m' : ℤ) :
    ∃ z : ℤ, (z : ℝ) = ∑ j ∈ s,
      (P.coeff j * ((m₀ + (D : ℤ) * m' : ℤ) : ℝ) ^ j - P.coeff j * (m₀ : ℝ) ^ j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨zj, hzj⟩ := hD j (Finset.mem_insert_self j s)
    obtain ⟨q, hq⟩ := int_dvd_add_mul_pow_sub m₀ m' D j
    obtain ⟨zs, hzs⟩ := ih fun i hi ↦ hD i (Finset.mem_insert_of_mem hi)
    have hq' : ((m₀ + (D : ℤ) * m' : ℤ) : ℝ) ^ j - (m₀ : ℝ) ^ j = (D : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    refine ⟨zj * q + zs, ?_⟩; rw [Finset.sum_insert hj, Int.cast_add, Int.cast_mul, hzs]
    linear_combination (q : ℝ) * hzj - P.coeff j * hq'
private lemma poly_eval_split_Ioc (P : ℝ[X]) {d : ℕ} (hd : d ≤ P.natDegree) (x : ℝ) :
    P.eval x - (∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j).eval x =
      ∑ j ∈ Finset.Ioc d P.natDegree, P.coeff j * x ^ j := by
  have hev (s : Finset ℕ) : (∑ j ∈ s, Polynomial.C (P.coeff j) * Polynomial.X ^ j).eval x =
      ∑ j ∈ s, P.coeff j * x ^ j := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hP : P.eval x = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]; exact hev (Finset.range (P.natDegree + 1))
  rw [hP, hev, ← show Finset.range (d + 1) ∪ Finset.Ioc d P.natDegree =
      Finset.range (P.natDegree + 1) from by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega), add_sub_cancel_left]

/-- Proposition 8.2 (`\label{furt-struct}`, `ptc_variants.tex:815-842`): for any unit-valued
indicator structured solution $(\mathbf{1}_A, \tilde g, W, (\varphi_w)_{w \in W})$, for all
sufficiently divisible $q$ one can partition $W \times [q]^2 = \Gamma_{q,\mathrm{c}} \cup
\Gamma_{q,\mathrm{e}}$ into combinatorial cosets and equidistributed polynomial cosets. -/
theorem exists_coset_classification_of_unit
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A : Set (ℤ × ℤ)}
    (S : IndicatorStructuredSolution f g A)
    (hunit : ∀ w ∈ S.W, ∀ x : ℤ × ℤ, S.φ w x ∈ Set.Icc (0 : ℝ) 1) :
    EventuallyDivisible fun q ↦
      ∃ Γc Γe : Finset ((ℤ × ℤ) × (ℤ × ℤ)),
        Disjoint Γc Γe ∧ Γc ∪ Γe = S.W ×ˢ boxFundDom q ∧
        (∀ p ∈ Γc, IsUnitCosetCombinatorial q (S.φ p.1) p.2) ∧
        (∀ p ∈ Γe, IsUnitCosetEquidistributed q p.1 (S.φ p.1) p.2) := by
  classical
  obtain ⟨q₀, hP₀⟩ := exists_poly_mod_one_on_cosets S
  choose P₀ hP₀_spec using fun p : {p : (ℤ × ℤ) × (ℤ × ℤ) // p ∈ S.W ×ˢ boxFundDom q₀} ↦
    hP₀ p.1.1 (Finset.mem_product.mp p.2).1 p.1.2
  have hD_pair : ∀ p ∈ S.W ×ˢ boxFundDom q₀, ∃ D : ℕ, 0 < D ∧
      ∀ x₁ : ℤ × ℤ, x₁ ∈ planarCoset q₀ p.2 →
        IsUnitCosetCombinatorial (D * q₀) (S.φ p.1) x₁ ∨
          IsUnitCosetEquidistributed (D * q₀) p.1 (S.φ p.1) x₁ := by
    intro p hp; let P := P₀ ⟨p, hp⟩; have hP := hP₀_spec ⟨p, hp⟩
    have hw₀ := (isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 p.1 (Finset.mem_product.mp hp).1
    let Sirr := (Finset.Icc 1 P.natDegree).filter fun j ↦ Irrational (P.coeff j)
    by_cases hSirr : Sirr.Nonempty
    · let d : ℕ := Sirr.max' hSirr
      have hd_mem := Finset.mem_filter.mp (Finset.max'_mem Sirr hSirr)
      have hd_icc := Finset.mem_Icc.mp hd_mem.1; have hd_irr : Irrational (P.coeff d) := hd_mem.2
      obtain ⟨D, hD_pos, hD_rat⟩ := exists_denom_for_rat_coeffs P (Finset.Ioc d P.natDegree)
        fun j hj hi ↦ absurd (Finset.le_max' Sirr j (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_trans hd_icc.1 (Finset.mem_Ioc.mp hj).1.le,
            (Finset.mem_Ioc.mp hj).2⟩, hi⟩)) (not_le_of_gt (Finset.mem_Ioc.mp hj).1)
      refine ⟨D, hD_pos, fun x₁ hx₁ ↦ Or.inr ?_⟩
      obtain ⟨n₀, m₀, hx₁_eq⟩ := (mem_planarCoset_iff_basis hw₀).mp hx₁
      let Ptrunc : ℝ[X] := ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j
      have hPtr_coeff (k : ℕ) : Ptrunc.coeff k = if k ≤ d then P.coeff k else 0 := by
        dsimp only [Ptrunc]; rw [← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hk <;> simp [hk]
      have hPtr_deg : Ptrunc.natDegree = d := le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          simp [hPtr_coeff k, not_le_of_gt hk])
        (Polynomial.le_natDegree_of_ne_zero (by simpa [hPtr_coeff d] using hd_irr.ne_zero))
      obtain ⟨-, hcomp_deg, hcomp_lc, hLeval⟩ := comp_linearPoly_props Ptrunc hD_pos m₀
      let Psub : ℝ[X] := Ptrunc.comp (linearPoly D m₀) +
        Polynomial.C (∑ j ∈ Finset.Ioc d P.natDegree, P.coeff j * (m₀ : ℝ) ^ j)
      have hPsub_deg : Psub.natDegree = d := by
        dsimp only [Psub]; rw [Polynomial.natDegree_add_C, hcomp_deg, hPtr_deg]
      refine ⟨Psub, hPsub_deg ▸ hd_icc.1, ?_, fun n m ↦ ?_⟩
      · rw [Polynomial.leadingCoeff, hPsub_deg]; dsimp only [Psub]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega), add_zero,
          ← hPtr_deg, ← hcomp_deg, ← Polynomial.leadingCoeff, hcomp_lc,
          Polynomial.leadingCoeff, hPtr_deg, hPtr_coeff d]
        simpa only [le_rfl, ↓reduceIte] using hd_irr.mul_natCast (pow_ne_zero _ hD_pos.ne')
      · rw [show x₁ + n • (((D * q₀ : ℕ) : ℤ) • p.1) + m • (((D * q₀ : ℕ) : ℤ) • dualVec p.1) =
            p.2 + (n₀ + (D : ℤ) * n) • ((q₀ : ℤ) • p.1) +
              (m₀ + (D : ℤ) * m) • ((q₀ : ℤ) • dualVec p.1) by
            rw [hx₁_eq]; ext <;> simp <;> ring, hP (n₀ + (D : ℤ) * n) (m₀ + (D : ℤ) * m)]
        obtain ⟨z, hz⟩ := poly_eval_tail_diff_eq_int P (Finset.Ioc d P.natDegree) hD_rat m₀ m
        have hsplit := poly_eval_split_Ioc P hd_icc.2 ((m₀ + (D : ℤ) * m : ℤ) : ℝ)
        refine addCircle_eq_of_sub_int (z := z) (by
          simp only [Psub, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C]
          rw [hLeval m, Finset.sum_sub_distrib] at *; linarith)
    · obtain ⟨D, hD_pos, hD_rat⟩ := exists_denom_for_rat_coeffs P (Finset.Icc 1 P.natDegree)
        fun j hj hi ↦ hSirr ⟨j, Finset.mem_filter.mpr ⟨hj, hi⟩⟩
      refine ⟨D, hD_pos, fun x₁ hx₁ ↦ Or.inl <| unitCoset_const_mod_one_imp_comb
        (fun y ↦ hunit p.1 (Finset.mem_product.mp hp).1 y) fun y hy ↦ ?_⟩
      obtain ⟨n₀, m₀, hx₁_eq⟩ := (mem_planarCoset_iff_basis hw₀).mp hx₁
      obtain ⟨n₁, m₁, hy_eq⟩ := (mem_planarCoset_iff_basis hw₀).mp hy
      rw [show y = p.2 + (n₀ + (D : ℤ) * n₁) • ((q₀ : ℤ) • p.1) +
          (m₀ + (D : ℤ) * m₁) • ((q₀ : ℤ) • dualVec p.1) by
          rw [hy_eq, hx₁_eq]; ext <;> simp <;> ring,
        hP (n₀ + (D : ℤ) * n₁) (m₀ + (D : ℤ) * m₁), hx₁_eq, hP n₀ m₀]
      obtain ⟨z, hz⟩ := poly_eval_tail_diff_eq_int P (Finset.Ioc 0 P.natDegree)
        (fun j hj ↦ hD_rat j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hj).1,
          (Finset.mem_Ioc.mp hj).2⟩)) m₀ m₁
      have hsp1 := poly_eval_split_Ioc P (Nat.zero_le P.natDegree) ((m₀ + (D : ℤ) * m₁ : ℤ) : ℝ)
      have hsp2 := poly_eval_split_Ioc P (Nat.zero_le P.natDegree) (m₀ : ℝ)
      refine addCircle_eq_of_sub_int (z := z) (by
        rw [Finset.sum_sub_distrib] at hz
        simp only [zero_add, Finset.sum_range_one, Polynomial.eval_C, pow_zero,
          mul_one] at hsp1 hsp2; linarith)
  choose Dp hDp_pos hDp_spec using hD_pair
  refine eventuallyDivisible_iff.mpr ⟨(∏ p ∈ (S.W ×ˢ boxFundDom q₀).attach, Dp p.1 p.2) * q₀,
    Nat.mul_pos (Finset.prod_pos fun p _ ↦ hDp_pos p.1 p.2) q₀.pos, fun q hq hdvd ↦ ?_⟩
  have hcls_q : ∀ p ∈ S.W ×ˢ boxFundDom q, IsUnitCosetCombinatorial q (S.φ p.1) p.2 ∨
      IsUnitCosetEquidistributed q p.1 (S.φ p.1) p.2 := by
    rintro ⟨w₀, x⟩ hp; have hw₀ := (Finset.mem_product.mp hp).1
    obtain ⟨x₀, hx₀, hx_mem⟩ := exists_boxFundDom_mem_planarCoset q₀.pos x
    have hp₀ : (w₀, x₀) ∈ S.W ×ˢ boxFundDom q₀ := Finset.mem_product.mpr ⟨hw₀, hx₀⟩
    have hdvd_p : Dp (w₀, x₀) hp₀ * q₀ ∣ q := dvd_trans (mul_dvd_mul_right
      (Finset.dvd_prod_of_mem (fun r : {r // r ∈ S.W ×ˢ boxFundDom q₀} ↦ Dp r.1 r.2)
        (Finset.mem_attach _ ⟨(w₀, x₀), hp₀⟩)) (q₀ : ℕ)) hdvd
    exact (hDp_spec (w₀, x₀) hp₀ x hx_mem).elim
      (fun hc ↦ Or.inl (hc.mono_dvd hdvd_p (mem_planarCoset_self _ _)))
      (fun he ↦ Or.inr (he.mono_dvd hq hdvd_p
        ((isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 w₀ hw₀) (mem_planarCoset_self _ _)))
  let Γc := (S.W ×ˢ boxFundDom q).filter fun p ↦ IsUnitCosetCombinatorial q (S.φ p.1) p.2
  refine ⟨Γc, (S.W ×ˢ boxFundDom q) \ Γc, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.filter_subset _ _),
    fun p hp ↦ (Finset.mem_filter.mp hp).2,
    fun p hp ↦ (hcls_q p (Finset.mem_sdiff.mp hp).1).resolve_left fun hcomb ↦
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hcomb⟩)⟩

/-! ### 3. Ergodic-Theoretic Technical Refinement (Proposition 8.3) -/

/-- Refined combinatorial coset property (`\label{furt-struct-2}`(a'), `ptc_variants.tex:848`):
on $x_0 + q\mathbb{Z}^2$, either $\varphi'_{w_0}$ is constant or $\mathbf{1}_{A'} = 1 -
\varphi'_{w_0}$. -/
def IsRefinedUnitCosetCombinatorial (q : ℕ) (A' : Set (ℤ × ℤ))
    (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) : Prop :=
  (∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) ∨
    (∀ y ∈ planarCoset q x₀, indicatorLp (ℤ × ℤ) ℝ A' y = 1 - φw y)

lemma isRefinedUnitCosetCombinatorial_def (q : ℕ) (A' : Set (ℤ × ℤ))
    (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) : IsRefinedUnitCosetCombinatorial q A' φw x₀ =
      ((∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) ∨
        (∀ y ∈ planarCoset q x₀, indicatorLp (ℤ × ℤ) ℝ A' y = 1 - φw y)) := by rfl

@[simp, grind =] lemma isRefinedUnitCosetCombinatorial_iff {q : ℕ} {A' : Set (ℤ × ℤ)}
    {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ} : IsRefinedUnitCosetCombinatorial q A' φw x₀ ↔
      (∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) ∨
        (∀ y ∈ planarCoset q x₀, indicatorLp (ℤ × ℤ) ℝ A' y = 1 - φw y) := Iff.rfl

theorem IsRefinedUnitCosetCombinatorial.toUnitCosetCombinatorial
    {q : ℕ} {A' : Set (ℤ × ℤ)} {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ}
    (h : IsRefinedUnitCosetCombinatorial q A' φw x₀) : IsUnitCosetCombinatorial q φw x₀ := by
  classical
  refine h.elim (fun ⟨c, hc⟩ ↦ Or.inl ⟨c, hc⟩) fun hind ↦ Or.inr fun y hy ↦ ?_
  have hy' := hind y hy; by_cases hyA : y ∈ A'
  · left; rw [indicatorLp_apply, Set.indicator_of_mem hyA] at hy'; linarith
  · right; rw [indicatorLp_apply, Set.indicator_of_notMem hyA] at hy'; linarith

theorem IsRefinedUnitCosetCombinatorial.mono_dvd
    {q₀ q : ℕ} {A' : Set (ℤ × ℤ)} {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ x₁ : ℤ × ℤ}
    (h : IsRefinedUnitCosetCombinatorial q₀ A' φw x₀) (hdvd : q₀ ∣ q)
    (hx : x₁ ∈ planarCoset q₀ x₀) : IsRefinedUnitCosetCombinatorial q A' φw x₁ :=
  h.elim (fun ⟨c, hc⟩ ↦ Or.inl ⟨c, fun y hy ↦ hc y (planarCoset_subset_of_dvd hdvd hx hy)⟩)
    (fun hind ↦ Or.inr fun y hy ↦ hind y (planarCoset_subset_of_dvd hdvd hx hy))

/-- Refined equidistributed coset property (`\label{furt-struct-2}`(b'),
`ptc_variants.tex:849-856`): as in `IsUnitCosetEquidistributed`, and whenever the polynomial is
linear $\alpha m + \beta$, the coefficients $\alpha, \beta, 1$ are $\mathbb{Q}$-linearly
independent and $\varphi'_{w_0}(x_0 + n q w_0 + m q w_0^*) = \{\alpha m + \beta\}$. -/
def IsRefinedUnitCosetEquidistributed (q : ℕ) (w₀ : ℤ × ℤ)
    (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) : Prop :=
  ∃ P : ℝ[X], 1 ≤ P.natDegree ∧ Irrational P.leadingCoeff ∧
    (∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
      UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle)) ∧
    (P.natDegree = 1 → LinearIndependent ℚ ![P.coeff 1, P.coeff 0, (1 : ℝ)] ∧
      ∀ n m : ℤ, φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) =
        Int.fract (P.coeff 1 * (m : ℝ) + P.coeff 0))

lemma isRefinedUnitCosetEquidistributed_def (q : ℕ) (w₀ : ℤ × ℤ)
    (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) : IsRefinedUnitCosetEquidistributed q w₀ φw x₀ =
      (∃ P : ℝ[X], 1 ≤ P.natDegree ∧ Irrational P.leadingCoeff ∧
        (∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
          UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle)) ∧
        (P.natDegree = 1 → LinearIndependent ℚ ![P.coeff 1, P.coeff 0, (1 : ℝ)] ∧
          ∀ n m : ℤ, φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) =
            Int.fract (P.coeff 1 * (m : ℝ) + P.coeff 0))) := by rfl

@[simp, grind =] lemma isRefinedUnitCosetEquidistributed_iff {q : ℕ} {w₀ : ℤ × ℤ}
    {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ} : IsRefinedUnitCosetEquidistributed q w₀ φw x₀ ↔
      ∃ P : ℝ[X], 1 ≤ P.natDegree ∧ Irrational P.leadingCoeff ∧
        (∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
          UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle)) ∧
        (P.natDegree = 1 → LinearIndependent ℚ ![P.coeff 1, P.coeff 0, (1 : ℝ)] ∧
          ∀ n m : ℤ, φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) =
            Int.fract (P.coeff 1 * (m : ℝ) + P.coeff 0)) := Iff.rfl

theorem IsRefinedUnitCosetEquidistributed.toUnitCosetEquidistributed
    {q : ℕ} {w₀ : ℤ × ℤ} {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ}
    (h : IsRefinedUnitCosetEquidistributed q w₀ φw x₀) :
    IsUnitCosetEquidistributed q w₀ φw x₀ :=
  let ⟨P, hdeg, hirr, heval, _⟩ := h; ⟨P, hdeg, hirr, heval⟩
private lemma linearIndependent_comp_linear {α β : ℝ} {k : ℕ} (hk : 0 < k) (m₀ : ℤ)
    (hli : LinearIndependent ℚ ![α, β, (1 : ℝ)]) :
    LinearIndependent ℚ ![(k : ℝ) * α, α * (m₀ : ℝ) + β, (1 : ℝ)] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
  have hc' : (c 0 : ℝ) * ((k : ℝ) * α) + (c 1 : ℝ) * (α * (m₀ : ℝ) + β) + (c 2 : ℝ) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using hc
  have hc0 := hli ![c 0 * (k : ℚ) + c 1 * (m₀ : ℚ), c 1, c 2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Rat.smul_def, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]; linarith)
  have hck : c 0 * (k : ℚ) = 0 := by
    have h0 : c 0 * (k : ℚ) + c 1 * (m₀ : ℚ) = 0 := hc0 0
    rw [show c 1 = 0 from hc0 1, zero_mul, add_zero] at h0; exact h0
  intro i; fin_cases i <;>
    [exact (mul_eq_zero.mp hck).resolve_right (Nat.cast_ne_zero.mpr hk.ne');
     exact hc0 1; exact hc0 2]

theorem IsRefinedUnitCosetEquidistributed.mono_dvd {q₀ q : ℕ} (hq : 0 < q)
    (hdvd : q₀ ∣ q) {w₀ x₀ x₁ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀)
    {φw : BoundedFun (ℤ × ℤ) ℝ} (h : IsRefinedUnitCosetEquidistributed q₀ w₀ φw x₀)
    (hx : x₁ ∈ planarCoset q₀ x₀) : IsRefinedUnitCosetEquidistributed q w₀ φw x₁ := by
  rcases hdvd with ⟨k, rfl⟩; have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hq
  rcases h with ⟨P, hdeg, hirr, heval, hlin⟩
  obtain ⟨n₀, m₀, hx₁⟩ := (mem_planarCoset_iff_basis hw₀).mp hx
  obtain ⟨-, hcomp_deg, hcomp_lc, hLeval⟩ := comp_linearPoly_props P hk_pos m₀
  have hpt (n m : ℤ) : x₁ + n • (((q₀ * k : ℕ) : ℤ) • w₀) +
      m • (((q₀ * k : ℕ) : ℤ) • dualVec w₀) =
      x₀ + (n₀ + (k : ℤ) * n) • ((q₀ : ℤ) • w₀) +
        (m₀ + (k : ℤ) * m) • ((q₀ : ℤ) • dualVec w₀) := by rw [hx₁]; ext <;> simp <;> ring
  refine ⟨P.comp (linearPoly k m₀), hcomp_deg ▸ hdeg,
    hcomp_lc ▸ hirr.mul_natCast (pow_ne_zero _ hk_pos.ne'), fun n m ↦ by
      rw [hpt n m, heval (n₀ + (k : ℤ) * n) (m₀ + (k : ℤ) * m), Polynomial.eval_comp, hLeval m],
    fun hdeg1 ↦ ?_⟩
  rw [hcomp_deg] at hdeg1; obtain ⟨hli, hfr⟩ := hlin hdeg1
  have hcomp_eq : P.comp (linearPoly k m₀) = Polynomial.C ((k : ℝ) * P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 1 * (m₀ : ℝ) + P.coeff 0) := by
    nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le]
    simp only [linearPoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, mul_add, ← mul_assoc, ← Polynomial.C_mul]
    rw [add_assoc, ← Polynomial.C_add, mul_comm (k : ℝ)]
  have hc1 : (P.comp (linearPoly k m₀)).coeff 1 = (k : ℝ) * P.coeff 1 := by
    rw [hcomp_eq]; simp [Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0)]
  have hc0 : (P.comp (linearPoly k m₀)).coeff 0 = P.coeff 1 * (m₀ : ℝ) + P.coeff 0 := by
    rw [hcomp_eq]; simp
  refine ⟨hc1 ▸ hc0 ▸ linearIndependent_comp_linear hk_pos m₀ hli, fun n m ↦ ?_⟩
  rw [hpt n m, hfr (n₀ + (k : ℤ) * n) (m₀ + (k : ℤ) * m), hc1, hc0]; congr 1; push_cast; ring
private lemma eq_fract_of_mem_Icc_of_addCircle_eq {u α β : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hli : LinearIndependent ℚ ![α, β, (1 : ℝ)]) (m : ℤ)
    (heq : ((u : ℝ) : UnitAddCircle) = ((α * (m : ℝ) + β : ℝ) : UnitAddCircle)) :
    u = Int.fract (α * (m : ℝ) + β) := by
  obtain ⟨z, hz'⟩ := exists_int_of_addCircle_eq heq.symm
  have hlt1 : u < 1 := lt_of_le_of_ne hu.2 fun hu1 ↦ by
    have h1 := Fintype.linearIndependent_iff.mp hli ![(m : ℚ), 1, -(z + 1 : ℤ)] (by
      simp [Fin.sum_univ_three, Rat.smul_def]; linarith [hu1, hz']) 1
    norm_num at h1
  exact (Int.fract_eq_iff.mpr ⟨hu.1, hlt1, z, hz'⟩).symm
private lemma not_linearIndependent_three_imp_int {α β : ℝ} (hirr : Irrational α)
    (hnli : ¬ LinearIndependent ℚ ![α, β, (1 : ℝ)]) :
    ∃ a b c : ℤ, b ≠ 0 ∧ (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) = 0 := by
  rw [Fintype.linearIndependent_iff] at hnli; push Not at hnli; obtain ⟨g, hg0, i₀, hi₀⟩ := hnli
  let D : ℝ := ((g 0).den * (g 1).den * (g 2).den : ℕ); have hD_pos : 0 < D := by positivity
  let a : ℤ := ((g 1).den : ℤ) * ((g 2).den : ℤ) * (g 0).num
  let b : ℤ := ((g 0).den : ℤ) * ((g 2).den : ℤ) * (g 1).num
  let c : ℤ := ((g 0).den : ℤ) * ((g 1).den : ℤ) * (g 2).num
  have hmul (q : ℚ) (k₁ k₂ : ℕ) :
      (((k₁ : ℤ) * (k₂ : ℤ) * q.num : ℤ) : ℝ) = (k₁ : ℝ) * (k₂ : ℝ) * (q.den : ℝ) * (q : ℝ) := by
    rw [Rat.cast_def]; push_cast; field_simp [(by exact_mod_cast q.den_nz : (q.den : ℝ) ≠ 0)]
  have ha : (a : ℝ) = D * (g 0 : ℝ) := by dsimp [a, D]; rw [hmul]; push_cast; ring
  have hb : (b : ℝ) = D * (g 1 : ℝ) := by dsimp [b, D]; rw [hmul]; push_cast; ring
  have hc : (c : ℝ) = D * (g 2 : ℝ) := by dsimp [c, D]; rw [hmul]; push_cast; ring
  have hcomb : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) = 0 := by
    have hg0' : (g 0 : ℝ) * α + (g 1 : ℝ) * β + (g 2 : ℝ) = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def] using hg0
    rw [ha, hb, hc]; linear_combination D * hg0'
  by_cases hb0 : b = 0
  · rw [hb0, Int.cast_zero, zero_mul, add_zero] at hcomb; by_cases ha0 : a = 0
    · rw [ha0, Int.cast_zero, zero_mul, zero_add] at hcomb
      have hc0 : c = 0 := by exact_mod_cast hcomb
      have h0 {k : ℤ} (hk : k = 0) {q : ℚ} (hq : (k : ℝ) = D * (q : ℝ)) : q = 0 := by
        exact_mod_cast (mul_eq_zero.mp (by rw [← hq, hk, Int.cast_zero] :
          D * (q : ℝ) = 0)).resolve_left hD_pos.ne'
      exact absurd (match i₀ with
        | ⟨0, _⟩ => h0 ha0 ha | ⟨1, _⟩ => h0 hb0 hb | ⟨2, _⟩ => h0 hc0 hc) hi₀
    · exact absurd (hirr.ne_rational (-c) a
        (eq_div_of_mul_eq (Int.cast_ne_zero.mpr ha0) (by push_cast; linarith))) id
  · exact ⟨a, b, c, hb0, hcomb⟩
private lemma abs_sum_shift_diff_le (ψ : ℤ → ℝ) (hψ : ∀ t : ℤ, |ψ t| ≤ 1) (h : ℤ) (N : ℕ) :
    |∑ n ∈ Finset.range N, (ψ ((n : ℤ) + h) - ψ (n : ℤ))| ≤ 2 * (h.natAbs : ℝ) := by
  have hstep (f : ℤ → ℝ) (k : ℕ) (hf : ∀ t : ℤ, |f t| ≤ 1) :
      |∑ n ∈ Finset.range N, (f ((n : ℤ) + (k : ℤ)) - f (n : ℤ))| ≤ 2 * (k : ℝ) := by
    rw [show ∑ n ∈ Finset.range N, (f ((n : ℤ) + (k : ℤ)) - f (n : ℤ)) =
        ∑ j ∈ Finset.range k, (f ((N : ℤ) + (j : ℤ)) - f (j : ℤ)) by
      simp_rw [show ∀ n : ℕ, f ((n : ℤ) + (k : ℤ)) - f (n : ℤ) =
          ∑ j ∈ Finset.range k, (f ((n : ℤ) + ((j + 1 : ℕ) : ℤ)) - f ((n : ℤ) + (j : ℤ))) by
        intro n; simpa [add_zero] using
          (Finset.sum_range_sub (fun j ↦ f ((n : ℤ) + (j : ℤ))) k).symm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        simpa [add_assoc, add_comm (1 : ℤ) (j : ℤ)] using
          Finset.sum_range_sub (fun n : ℕ ↦ f ((n : ℤ) + (j : ℤ))) N]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun j _ ↦ (abs_sub _ _).trans
        (by linarith [hf ((N : ℤ) + (j : ℤ)), hf (j : ℤ)])).trans (by simp [mul_comm])
  rcases le_or_gt 0 h with hh | hh
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hh; simpa [Int.natAbs_natCast] using hstep ψ k hψ
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr hh))
    rw [show h = -(k : ℤ) by linarith, Int.natAbs_neg, Int.natAbs_natCast,
      show ∑ n ∈ Finset.range N, (ψ ((n : ℤ) + -(k : ℤ)) - ψ (n : ℤ)) =
        -(∑ n ∈ Finset.range N, (ψ (((n : ℤ) - (k : ℤ)) + (k : ℤ)) - ψ ((n : ℤ) - (k : ℤ)))) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by
            rw [show ((n : ℤ) - (k : ℤ)) + (k : ℤ) = (n : ℤ) by ring,
              show (n : ℤ) + -(k : ℤ) = (n : ℤ) - (k : ℤ) by ring]; ring, abs_neg]
    convert hstep (fun t ↦ ψ (t - (k : ℤ))) k (fun _ ↦ hψ _) using 3; ring_nf
private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (F : ι → α → β)
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous (fun a ↦ ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, F j a) = fun a ↦ F i a + ∑ j ∈ s, F j a by
      ext a; exact Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
private lemma integrable_indicator_le_one {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) {F : X → ℝ} (hFm : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1) : MeasureTheory.Integrable (E.indicator F) μ :=
  MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ))
    (hFm.indicator hE).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E <;> simp [hω, abs_of_nonneg (hF0 _), hF1 _])
private lemma ae_indicator_eq_zero_of_cesaro {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {E : Set X} (hE : MeasurableSet E) {T : X → X}
    (hTm : Measurable T) (hTmap : MeasureTheory.Measure.map T μ = μ)
    (hTE : ∀ ω, T ω ∈ E ↔ ω ∈ E) {F : X → ℝ} (hFm : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1)
    (hlim : ∀ ω ∈ E, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, F (T^[n] ω)) Filter.atTop (nhds 0)) :
    E.indicator F =ᵐ[μ] 0 := by
  have hiter_map (n : ℕ) : MeasureTheory.Measure.map (T^[n]) μ = μ := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← MeasureTheory.Measure.map_map hTm (hTm.iterate k), ih, hTmap]
  have hiter_E (n : ℕ) (ω : X) : T^[n] ω ∈ E ↔ ω ∈ E := by
    induction n generalizing ω with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', hTE, ih]
  have hint_iter (n : ℕ) :
      ∫ ω, E.indicator (fun x ↦ F (T^[n] x)) ω ∂μ = ∫ ω, E.indicator F ω ∂μ := by
    rw [show E.indicator (fun x ↦ F (T^[n] x)) = fun x ↦ (E.indicator F) (T^[n] x) by
      ext ω; by_cases hω : ω ∈ E <;>
        [simp [hω, (hiter_E n ω).mpr hω]; simp [hω, mt (hiter_E n ω).mp hω]],
      ← MeasureTheory.integral_map (hTm.iterate n).aemeasurable
        (hFm.indicator hE).aestronglyMeasurable, hiter_map n]
  let avg : ℕ → X → ℝ := fun N ω ↦
    E.indicator (fun x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, F (T^[n] x)) ω
  have havg_int (N : ℕ) (hN : 0 < N) : ∫ ω, avg N ω ∂μ = ∫ ω, E.indicator F ω ∂μ := by
    let g_n : ℕ → X → ℝ := fun n x ↦ E.indicator (fun y ↦ F (T^[n] y)) x
    rw [show avg N = fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g_n n ω by
        ext ω; by_cases hω : ω ∈ E <;> simp [avg, g_n, hω, Finset.mul_sum],
      MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum (Finset.range N) (f := g_n)
        fun n _ ↦ integrable_indicator_le_one hE (hFm.comp (hTm.iterate n))
          (fun _ ↦ hF0 _) (fun _ ↦ hF1 _)]
    simp_rw [show ∀ n, ∫ ω, g_n n ω ∂μ = ∫ ω, E.indicator F ω ∂μ from hint_iter,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)]
  have htend := (MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (F := avg)
    (f := 0) (fun _ ↦ (1 : ℝ))
    (fun N ↦ (((Finset.measurable_sum (Finset.range N) fun n _ ↦
      hFm.comp (hTm.iterate n)).const_mul _).indicator hE).aestronglyMeasurable)
    (MeasureTheory.integrable_const 1)
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [avg, Set.indicator_of_mem hω, Real.norm_eq_abs]
        rcases eq_or_ne N 0 with rfl | hN; · simp
        · rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hF0 _)),
            inv_mul_le_one₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
          exact (Finset.sum_le_sum fun _ _ ↦ hF1 _).trans (by simp)
      · simp [avg, hω])
    (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E <;> [simpa [avg, hω] using hlim ω hω; simp [avg, hω]])).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact havg_int N hN)
  simp only [Pi.zero_apply, MeasureTheory.integral_zero, tendsto_const_nhds_iff] at htend
  exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω, hF0 ω])
    (integrable_indicator_le_one hE hFm hF0 hF1)).mp htend
private lemma cesaro_shift_diff_tendsto_zero (ψ : ℤ → ℝ) (hψ : ∀ t : ℤ, |ψ t| ≤ 1) (h : ℤ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (ψ ((n : ℤ) + h) - ψ (n : ℤ)))
      Filter.atTop (nhds 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr <|
    squeeze_zero (g := fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 * (h.natAbs : ℝ))) (fun _ ↦ abs_nonneg _)
      (fun N ↦ by
        rw [Function.comp_apply, abs_mul, abs_inv, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (abs_sum_shift_diff_le ψ hψ h N) (by positivity))
      (by simpa [Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * (h.natAbs : ℝ)))
private lemma measure_null_of_disjoint_preimages {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {E : Set X} (hE : MeasurableSet E) {T : ℕ → X → X}
    (hTm : ∀ h : ℕ, Measurable (T h)) (hTmap : ∀ h : ℕ, μ (T h ⁻¹' E) = μ E)
    (hdisj : (Set.univ : Set ℕ).Pairwise fun h₁ h₂ ↦ Disjoint (T h₁ ⁻¹' E) (T h₂ ⁻¹' E)) :
    μ E = 0 := by
  have hto0 : (μ E).toReal = 0 := le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ by
    obtain ⟨N, _⟩ := exists_nat_one_div_lt hε; have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hle := MeasureTheory.sum_measure_le_measure_univ (μ := μ) (s := Finset.range (N + 1))
      (t := fun h ↦ T h ⁻¹' E) (fun h _ ↦ (hE.preimage (hTm h)).nullMeasurableSet)
      (fun h₁ _ h₂ _ hne ↦ (hdisj (Set.mem_univ h₁) (Set.mem_univ h₂) hne).aedisjoint)
    simp_rw [hTmap, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      MeasureTheory.IsProbabilityMeasure.measure_univ] at hle
    have h1 : ((N : ℝ) + 1) * (μ E).toReal ≤ 1 := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top]
        using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have h2 : (μ E).toReal ≤ 1 / ((N : ℝ) + 1) := by rwa [le_div_iff₀ hNpos, mul_comm]
    linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hto0).resolve_right (MeasureTheory.measure_ne_top _ _)
private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih => simpa only [Finset.sum_insert hi, add_zero] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma exists_refined_sample_of_periodic
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A : Set (ℤ × ℤ)}
    (S : IndicatorStructuredSolution f g A)
    (hunit : ∀ w ∈ S.W, ∀ x : ℤ × ℤ, S.φ w x ∈ Set.Icc (0 : ℝ) 1)
    (q₀ : ℕ+) (hg_q₀ : ∀ x h : ℤ × ℤ, g (x + (q₀ : ℤ) • h) = g x)
    (hgTilde_q₀ : ∀ x h : ℤ × ℤ, S.gTilde (x + (q₀ : ℤ) • h) = S.gTilde x)
    (hφ_q₀ : ∀ w ∈ S.W, IsDirPeriodic ((q₀ : ℤ) • w) (S.φ w : ℤ × ℤ → ℝ)) :
    ∃ (A' : Set (ℤ × ℤ)) (S' : IndicatorStructuredSolution f g A'),
      S'.W = S.W ∧ S'.gTilde = S.gTilde ∧
      (∀ w ∈ S'.W, ∀ x : ℤ × ℤ, S'.φ w x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w₀ ∈ S'.W, ∀ v₀ v₁ : ℤ × ℤ,
        v₁ - v₀ ∈ boxLatticeSubgroup ⟨q₀ * wedgeProdOf S.W,
          Nat.mul_pos q₀.pos (wedgeProdOf_pos S.W_indep)⟩ →
        S'.φ w₀ v₀ = 0 → S'.φ w₀ v₁ = 1 → v₀ ∈ A' ∧ v₁ ∉ A') ∧
      (∀ (k : ℕ+), ∀ w₀ ∈ S'.W, ∀ x₀ ∈ boxFundDom (k * q₀), ∀ a b c : ℤ, b ≠ 0 →
        let v := ((k : ℤ) * (q₀ : ℤ)) • dualVec w₀
        let α₀ := S'.φ w₀ (x₀ + v) - S'.φ w₀ x₀
        let β₀ := S'.φ w₀ x₀
        ¬ ((∀ m : ℤ, ((S'.φ w₀ (x₀ + m • v) : ℝ) : UnitAddCircle) =
              ((α₀ * (m : ℝ) + β₀ : ℝ) : UnitAddCircle)) ∧
            Irrational α₀ ∧ (a : ℝ) * α₀ + (b : ℝ) * β₀ + (c : ℝ) = 0)) := by
  classical
  let G := Multiplicative ℤ × Multiplicative ℤ
  let fromG : G → ℤ × ℤ := fun u ↦ (Multiplicative.toAdd u.1, Multiplicative.toAdd u.2)
  let toG : ℤ × ℤ → G := fun u ↦ (Multiplicative.ofAdd u.1, Multiplicative.ofAdd u.2)
  let Wsub := {w : ℤ × ℤ // w ∈ S.W}
  let Y := (ℤ × ℤ → Bool) × (Wsub → ℤ × ℤ → Set.Icc (0 : ℝ) 1)
  let X₀ : Set Y := {p |
    (∀ x : ℤ × ℤ, ∑ y ∈ f.support, (f y : ℝ) * (if p.1 (x - y) then 1 else 0) = (g x : ℝ)) ∧
    (∀ x : ℤ × ℤ, (if p.1 x then (1 : ℝ) else 0) = S.gTilde x - ∑ w : Wsub, (p.2 w x : ℝ)) ∧
    (∀ (w : Wsub) (x : ℤ × ℤ), (p.2 w (x + (q₀ : ℤ) • w.1) : ℝ) = (p.2 w x : ℝ))}
  have hcont_b (x : ℤ × ℤ) : Continuous fun p : Y ↦ (if p.1 x then (1 : ℝ) else 0) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((continuous_apply x).comp continuous_fst)
  have hcont_ψ (w : Wsub) (x : ℤ × ℤ) : Continuous fun p : Y ↦ (p.2 w x : ℝ) :=
    continuous_subtype_val.comp
      ((continuous_apply x).comp ((continuous_apply w).comp continuous_snd))
  have hX₀_closed : IsClosed X₀ := by
    simp only [X₀, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x ↦ isClosed_eq (continuous_sum_finset f.support _ fun y _ ↦
        continuous_const.mul (hcont_b (x - y))) continuous_const).inter <|
      (isClosed_iInter fun x ↦ isClosed_eq (hcont_b x) (continuous_const.sub
        (continuous_sum_finset Finset.univ _ fun w _ ↦ hcont_ψ w x))).inter <|
      isClosed_iInter fun w ↦ isClosed_iInter fun x ↦
        isClosed_eq (hcont_ψ w (x + (q₀ : ℤ) • w.1)) (hcont_ψ w x)
  have hX₀_ne : X₀.Nonempty := ⟨(fun x ↦ decide (x ∈ A), fun w x ↦ ⟨S.φ w.1 x, hunit w.1 w.2 x⟩),
    fun x ↦ by
      have hconv := congrArg (fun u : BoundedFun (ℤ × ℤ) ℤ ↦ (u x : ℝ)) S.conv_eq
      simp only [convLp_apply, Int.cast_sum, Int.cast_mul, indicatorLp_apply] at hconv
      exact (Finset.sum_congr rfl fun y _ ↦ by by_cases hy : x - y ∈ A <;> simp [hy]).trans hconv,
    fun x ↦ by
      have hx := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u x)
        (IndicatorStructuredSolution.indicator_decomp S)
      have hsum : ∑ w : Wsub, S.φ w.1 x = ∑ w ∈ S.W, S.φ w x :=
        Finset.sum_coe_sort S.W (fun w ↦ S.φ w x)
      change (if decide (x ∈ A) = true then (1 : ℝ) else 0) = S.gTilde x - ∑ w : Wsub, S.φ w.1 x
      rw [hsum]; simp only [indicatorLp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum,
        Finset.sum_apply] at hx
      by_cases hxA : x ∈ A <;> simp [hxA] at hx ⊢ <;> linarith,
    fun w x ↦ isDirPeriodic_iff.mp (hφ_q₀ w.1 w.2) x⟩
  let actY : G → Y → Y := fun u p ↦
    (fun x ↦ p.1 (x - (q₀ : ℤ) • fromG u), fun w x ↦ p.2 w (x - (q₀ : ℤ) • fromG u))
  have hact_mem (u : G) (p : Y) (hp : p ∈ X₀) : actY u p ∈ X₀ := ⟨fun x ↦ by
      have h := hp.1 (x - (q₀ : ℤ) • fromG u)
      rw [← hg_q₀ (x - (q₀ : ℤ) • fromG u) (fromG u), sub_add_cancel] at h
      simpa only [actY, sub_right_comm x _ _] using h,
    fun x ↦ by
      have h := hp.2.1 (x - (q₀ : ℤ) • fromG u)
      rwa [← hgTilde_q₀ (x - (q₀ : ℤ) • fromG u) (fromG u), sub_add_cancel] at h,
    fun w x ↦ by simpa only [actY, add_sub_right_comm] using hp.2.2 w (x - (q₀ : ℤ) • fromG u)⟩
  let : SMul G ↥X₀ := ⟨fun u ω ↦ ⟨actY u ω.1, hact_mem u ω.1 ω.2⟩⟩
  let hmul_pt (u₁ u₂ : G) (x : ℤ × ℤ) : x - (q₀ : ℤ) • fromG (u₁ * u₂) =
      (x - (q₀ : ℤ) • fromG u₁) - (q₀ : ℤ) • fromG u₂ :=
    show x - (q₀ : ℤ) • (fromG u₁ + fromG u₂) = _ by rw [smul_add, ← sub_sub]
  let : MulAction G ↥X₀ :=
    { one_smul := fun ω ↦ Subtype.ext <| Prod.ext
        (funext fun x ↦ congrArg ω.1.1 (by change x - (q₀ : ℤ) • (0 : ℤ × ℤ) = x; simp))
        (funext fun w ↦ funext fun x ↦ congrArg (ω.1.2 w)
          (by change x - (q₀ : ℤ) • (0 : ℤ × ℤ) = x; simp))
      mul_smul := fun u₁ u₂ ω ↦ Subtype.ext <| Prod.ext
        (funext fun x ↦ congrArg ω.1.1 (hmul_pt u₁ u₂ x))
        (funext fun w ↦ funext fun x ↦ congrArg (ω.1.2 w) (hmul_pt u₁ u₂ x)) }
  have hval : Continuous (Subtype.val : ↥X₀ → Y) := continuous_subtype_val
  have : ContinuousConstSMul G ↥X₀ := ⟨fun u ↦ Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun x ↦ (continuous_apply _).comp (continuous_fst.comp hval))
    (continuous_pi fun w ↦ continuous_pi fun x ↦
      (continuous_apply _).comp ((continuous_apply w).comp (continuous_snd.comp hval)))) _⟩
  let : CompactSpace ↥X₀ := isCompact_iff_compactSpace.mp hX₀_closed.isCompact
  let : Nonempty ↥X₀ := hX₀_ne.to_subtype; have : TauCeti.Amenable G := TauCeti.Amenable.prod
  let : MetricSpace ↥X₀ := TopologicalSpace.metrizableSpaceMetric ↥X₀
  let : MeasurableSpace ↥X₀ := borel ↥X₀; have : BorelSpace ↥X₀ := ⟨rfl⟩
  obtain ⟨μ, hprob, hinv, -⟩ :=
    MulAction.exists_smulInvariant_measure_toReal_eq_upperBanachDensity (G := G) (X := ↥X₀)
      (isClosed_univ (X := ↥X₀))
  have hmap_smul (u : G) : MeasureTheory.Measure.map (u • ·) μ = μ := MeasureTheory.Measure.ext
    fun s hs ↦ by rw [MeasureTheory.Measure.map_apply (continuous_const_smul u).measurable hs,
      MeasureTheory.SMulInvariantMeasure.measure_preimage_smul u hs]
  let q₁₀ : ℕ+ := ⟨q₀ * wedgeProdOf S.W, Nat.mul_pos q₀.pos (wedgeProdOf_pos S.W_indep)⟩
  let BadA : (Σ (w₀ : Wsub) (v₀ : ℤ × ℤ), {v₁ : ℤ × ℤ // v₁ - v₀ ∈ boxLatticeSubgroup q₁₀}) →
      Set ↥X₀ := fun ⟨w₀, v₀, v₁⟩ ↦
    {ω | (ω.1.2 w₀ v₀ : ℝ) = 0 ∧ (ω.1.2 w₀ v₁.1 : ℝ) = 1 ∧ (ω.1.1 v₀ = false ∨ ω.1.1 v₁.1 = true)}
  have hBadA_null : ∀ idx, μ (BadA idx) = 0 := by
    rintro ⟨w₀, v₀, ⟨v₁, hv₁⟩⟩
    let E : Set ↥X₀ := {ω | (ω.1.2 w₀ v₀ : ℝ) = 0 ∧ (ω.1.2 w₀ v₁ : ℝ) = 1}
    have hE_meas : MeasurableSet E := ((isClosed_eq ((hcont_ψ w₀ v₀).comp hval)
      continuous_const).inter (isClosed_eq ((hcont_ψ w₀ v₁).comp hval)
      continuous_const)).measurableSet
    let T : ↥X₀ → ↥X₀ := fun ω ↦ (toG (-w₀.1)) • ω
    have hTm : Measurable T := (continuous_const_smul (toG (-w₀.1))).measurable
    have hT_coord (n : ℕ) (ω : ↥X₀) (z : ℤ × ℤ) :
        (T^[n] ω).1.1 z = ω.1.1 (z + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) := by
      induction n generalizing ω with
      | zero => simp
      | succ _ ih =>
        rw [Function.iterate_succ_apply]; refine (ih (T ω)).trans (congrArg ω.1.1 ?_)
        ext <;> simp [fromG, toG] <;> ring
    have hper_sub (ω : ↥X₀) (w : Wsub) (m : ℤ) (z : ℤ × ℤ) :
        (ω.1.2 w (z + m • ((q₀ : ℤ) • w.1)) : ℝ) = (ω.1.2 w z : ℝ) := by
      have hp : IsDirPeriodic ((q₀ : ℤ) • w.1) (fun y ↦ (ω.1.2 w y : ℝ)) :=
        isDirPeriodic_iff.mpr (ω.2.2.2 w)
      exact isDirPeriodic_iff.mp (hp.zsmul m) z
    have hTE (ω : ↥X₀) : T ω ∈ E ↔ ω ∈ E := by
      have hpt (z : ℤ × ℤ) : ((T ω).1.2 w₀ z : ℝ) = (ω.1.2 w₀ z : ℝ) := by
        rw [← ω.2.2.2 w₀ z]
        exact congrArg (fun p ↦ (ω.1.2 w₀ p : ℝ)) (by ext <;> simp [fromG, toG])
      simp only [E, Set.mem_ofPred_eq, hpt v₀, hpt v₁]
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := mem_boxLatticeSubgroup_iff.mp hv₁
    have hd_basis (w : Wsub) (hne : w ≠ w₀) : ∃ hw rw : ℤ,
        v₁ - v₀ = hw • ((q₀ : ℤ) • w₀.1) + rw • ((q₀ : ℤ) • w.1) := by
      obtain ⟨r, hr⟩ := wedge_dvd_wedgeProdOf w₀.2 w.2 (fun h ↦ hne (Subtype.ext h.symm))
      refine ⟨r * wedge (k₁, k₂) w.1, r * wedge w₀.1 (k₁, k₂), ?_⟩
      rw [show v₁ - v₀ = (q₁₀ : ℤ) • (k₁, k₂) from Prod.ext hk₁ hk₂,
        show (q₁₀ : ℤ) = (q₀ : ℤ) * (wedgeProdOf S.W : ℤ) by simp [q₁₀], hr]
      ext <;> simp [wedge_def] <;> ring
    let F₀ : ↥X₀ → ℝ := fun ω ↦ if ω.1.1 v₀ then 1 else 0
    let F₁ : ↥X₀ → ℝ := fun ω ↦ if ω.1.1 v₁ then 1 else 0
    have hF_bd (z : ℤ × ℤ) (x : ↥X₀) : 0 ≤ (if x.1.1 z then (1 : ℝ) else 0) ∧
        (if x.1.1 z then (1 : ℝ) else 0) ≤ 1 := by by_cases h : x.1.1 z <;> simp [h]
    have hdiff_lim : ∀ ω ∈ E, Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (F₀ (T^[n] ω) - F₁ (T^[n] ω))) Filter.atTop (nhds 1) := by
      rintro ω ⟨hω0, hω1⟩
      have hsub_n (n : ℕ) : F₀ (T^[n] ω) - F₁ (T^[n] ω) = 1 + ∑ w ∈ Finset.univ.erase w₀,
          ((ω.1.2 w (v₁ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) : ℝ) -
            (ω.1.2 w (v₀ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) : ℝ)) := by
        have hstep_x (z : ℤ × ℤ) :
            (if ω.1.1 (z + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) then (1 : ℝ) else 0) =
            S.gTilde (z + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) - (ω.1.2 w₀ z : ℝ) -
              ∑ w ∈ Finset.univ.erase w₀, (ω.1.2 w (z + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) : ℝ) := by
          have hx := ω.2.2.1 (z + (n : ℤ) • ((q₀ : ℤ) • w₀.1))
          rw [← Finset.add_sum_erase Finset.univ (fun w : Wsub ↦ (ω.1.2 w _ : ℝ))
            (Finset.mem_univ w₀), hper_sub] at hx; linarith
        simp only [F₀, F₁, hT_coord n ω v₀, hT_coord n ω v₁]
        rw [hstep_x v₀, hstep_x v₁, hω0, hω1, show S.gTilde (v₁ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) =
            S.gTilde (v₀ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) by
          rw [show v₁ + (n : ℤ) • ((q₀ : ℤ) • w₀.1) = (v₀ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) +
              (q₀ : ℤ) • ((wedgeProdOf S.W : ℤ) • (k₁, k₂)) by
            ext <;> simp [q₁₀] at hk₁ hk₂ ⊢ <;> linarith, hgTilde_q₀],
          Finset.sum_sub_distrib]; ring
      have hw_tend : ∀ w ∈ Finset.univ.erase w₀, Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, ((ω.1.2 w (v₁ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) : ℝ) -
            (ω.1.2 w (v₀ + (n : ℤ) • ((q₀ : ℤ) • w₀.1)) : ℝ))) Filter.atTop (nhds 0) :=
        fun w hw ↦ let ⟨hw_sh, rw_sh, hvr⟩ := hd_basis w (Finset.ne_of_mem_erase hw)
          (cesaro_shift_diff_tendsto_zero (fun t ↦ (ω.1.2 w (v₀ + t • ((q₀ : ℤ) • w₀.1)) : ℝ))
            (fun t ↦ abs_le.mpr ⟨by have h0 := (ω.1.2 w (v₀ + t • ((q₀ : ℤ) • w₀.1))).2.1; linarith,
              (ω.1.2 w _).2.2⟩)
            hw_sh).congr fun N ↦ by
            congr 2; ext n; rw [show v₁ + (n : ℤ) • ((q₀ : ℤ) • w₀.1) =
              (v₀ + ((n : ℤ) + hw_sh) • ((q₀ : ℤ) • w₀.1)) + rw_sh • ((q₀ : ℤ) • w.1) by
              rw [eq_add_of_sub_eq' hvr, add_smul]; abel, hper_sub ω w rw_sh _]
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_finset_sum_zero (Finset.univ.erase w₀) _ hw_tend)
      rw [add_zero] at ht; refine ht.congr' (by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp_rw [hsub_n, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hN0,
          ← Finset.mul_sum, Finset.sum_comm (s := Finset.range N)])
    have ae_zero (F : ↥X₀ → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
        (hle : ∀ x, F x ≤ 1 - (F₀ x - F₁ x)) : E.indicator F =ᵐ[μ] 0 :=
      ae_indicator_eq_zero_of_cesaro hE_meas hTm (hmap_smul (toG (-w₀.1))) hTE hFm hF0 hF1
        fun ω hω ↦ squeeze_zero
          (g := fun N : ℕ ↦ 1 - (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (F₀ (T^[n] ω) - F₁ (T^[n] ω)))
          (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hF0 _))
          (fun N ↦ by
            rcases eq_or_ne N 0 with rfl | hN; · simp
            · have hs := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hle (T^[n] ω)
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one] at hs
              have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg N))
              rw [mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)] at hm; linarith)
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiff_lim ω hω))
    exact MeasureTheory.measure_mono_null (s := BadA ⟨w₀, v₀, ⟨v₁, hv₁⟩⟩)
      (t := {ω | E.indicator (fun x ↦ 1 - F₀ x) ω ≠ 0} ∪ {ω | E.indicator F₁ ω ≠ 0})
      (fun ω ⟨h0, h1, hbad⟩ ↦ hbad.imp (fun hbf ↦ by simp [show ω ∈ E from ⟨h0, h1⟩, F₀, hbf])
        (fun hbt ↦ by simp [show ω ∈ E from ⟨h0, h1⟩, F₁, hbt]))
      (MeasureTheory.measure_union_null
        (MeasureTheory.ae_iff.mp <| ae_zero (fun x ↦ 1 - F₀ x)
          (measurable_const.sub ((hcont_b v₀).comp hval).measurable)
          (fun x ↦ sub_nonneg.mpr (hF_bd v₀ x).2) (fun x ↦ sub_le_self 1 (hF_bd v₀ x).1)
          fun x ↦ by linarith [(hF_bd v₁ x).1])
        (MeasureTheory.ae_iff.mp <| ae_zero F₁ ((hcont_b v₁).comp hval).measurable
          (fun x ↦ (hF_bd v₁ x).1) (fun x ↦ (hF_bd v₁ x).2) fun x ↦ by linarith [(hF_bd v₀ x).2]))
  let vB (k : ℕ+) (w₀ : Wsub) : ℤ × ℤ := ((k : ℤ) * (q₀ : ℤ)) • dualVec w₀.1
  let αB (k : ℕ+) (w₀ : Wsub) (x₀ : ℤ × ℤ) (ω : ↥X₀) : ℝ :=
    (ω.1.2 w₀ (x₀ + vB k w₀) : ℝ) - (ω.1.2 w₀ x₀ : ℝ)
  let BadB : (Σ (k : ℕ+) (w₀ : Wsub) (x₀ : {x₀ : ℤ × ℤ // x₀ ∈ boxFundDom (k * q₀)}),
      ℤ × {b : ℤ // b ≠ 0} × ℤ) → Set ↥X₀ := fun ⟨k, w₀, x₀, a, b, c⟩ ↦
    {ω | (∀ m : ℤ, ((ω.1.2 w₀ (x₀.1 + m • vB k w₀) : ℝ) : UnitAddCircle) =
          ((αB k w₀ x₀.1 ω * (m : ℝ) + (ω.1.2 w₀ x₀.1 : ℝ) : ℝ) : UnitAddCircle)) ∧
        Irrational (αB k w₀ x₀.1 ω) ∧
        (a : ℝ) * αB k w₀ x₀.1 ω + (b.1 : ℝ) * (ω.1.2 w₀ x₀.1 : ℝ) + (c : ℝ) = 0}
  have hBadB_null : ∀ idx, μ (BadB idx) = 0 := by
    rintro ⟨k, w₀, x₀, a, ⟨b, hb⟩, c⟩
    have hα_cont : Continuous (αB k w₀ x₀.1) :=
      ((hcont_ψ w₀ (x₀.1 + vB k w₀)).sub (hcont_ψ w₀ x₀.1)).comp hval
    have hβ_cont : Continuous fun ω : ↥X₀ ↦ (ω.1.2 w₀ x₀.1 : ℝ) := (hcont_ψ w₀ x₀.1).comp hval
    let E_B : Set ↥X₀ := BadB ⟨k, w₀, x₀, a, ⟨b, hb⟩, c⟩
    have hE_meas : MeasurableSet E_B := by
      have hc : Continuous (fun r : ℝ ↦ (r : UnitAddCircle)) := continuous_quotient_mk'
      rw [show E_B = (⋂ m : ℤ, {ω : ↥X₀ | ((ω.1.2 w₀ (x₀.1 + m • vB k w₀) : ℝ) :
            UnitAddCircle) = ((αB k w₀ x₀.1 ω * (m : ℝ) + (ω.1.2 w₀ x₀.1 : ℝ) : ℝ) :
              UnitAddCircle)}) ∩ (⋂ r : ℚ, {ω : ↥X₀ | (r : ℝ) = αB k w₀ x₀.1 ω}ᶜ) ∩
          {ω : ↥X₀ | (a : ℝ) * αB k w₀ x₀.1 ω + (b : ℝ) * (ω.1.2 w₀ x₀.1 : ℝ) + (c : ℝ) = 0} by
        ext ω; simp [E_B, BadB, Irrational, and_assoc]]
      exact ((MeasurableSet.iInter fun m ↦ (isClosed_eq (hc.comp ((hcont_ψ w₀
        (x₀.1 + m • vB k w₀)).comp hval)) (hc.comp ((hα_cont.mul continuous_const).add
        hβ_cont))).measurableSet).inter (MeasurableSet.iInter fun r ↦
        (isClosed_eq continuous_const hα_cont).measurableSet.compl)).inter (isClosed_eq
        (((continuous_const.mul hα_cont).add (continuous_const.mul hβ_cont)).add continuous_const)
        continuous_const).measurableSet
    let gh : ℕ → G := fun h ↦ toG ((h : ℤ) • ((k : ℤ) • dualVec w₀.1))
    have hdisj : (Set.univ : Set ℕ).Pairwise fun h₁ h₂ ↦ Disjoint
        (((fun h ω ↦ (gh h)⁻¹ • ω) h₁) ⁻¹' E_B) (((fun h ω ↦ (gh h)⁻¹ • ω) h₂) ⁻¹' E_B) := by
      intro h₁ _ h₂ _ hne; rw [Set.disjoint_left]; rintro ω ⟨hm₁, hirr₁, hlin₁⟩ ⟨hm₂, -, hlin₂⟩
      have hline (h : ℕ) (hm : ∀ m : ℤ, ((((gh h)⁻¹ • ω).1.2 w₀ (x₀.1 + m • vB k w₀) : ℝ) :
          UnitAddCircle) = ((αB k w₀ x₀.1 ((gh h)⁻¹ • ω) * (m : ℝ) +
            (((gh h)⁻¹ • ω).1.2 w₀ x₀.1 : ℝ) : ℝ) : UnitAddCircle)) (t : ℤ) :
          ((ω.1.2 w₀ (x₀.1 + t • vB k w₀) : ℝ) : UnitAddCircle) =
            ((αB k w₀ x₀.1 ((gh h)⁻¹ • ω) * (t : ℝ) + ((((gh h)⁻¹ • ω).1.2 w₀ x₀.1 : ℝ) -
              (h : ℝ) * αB k w₀ x₀.1 ((gh h)⁻¹ • ω)) : ℝ) : UnitAddCircle) := by
        have ht := hm (t - (h : ℤ))
        rw [show (((gh h)⁻¹ • ω).1.2 w₀ (x₀.1 + (t - (h : ℤ)) • vB k w₀) : ℝ) =
            (ω.1.2 w₀ (x₀.1 + t • vB k w₀) : ℝ) from congrArg (fun z ↦ (ω.1.2 w₀ z : ℝ)) (by
          rw [show fromG (gh h)⁻¹ = -((h : ℤ) • ((k : ℤ) • dualVec w₀.1)) by rfl]
          ext <;> simp [vB] <;> ring)] at ht
        rw [ht]; congr 1; push_cast; ring
      have h1 := (hline h₁ hm₁ 1).symm.trans (hline h₂ hm₂ 1)
      have h0 := (hline h₁ hm₁ 0).symm.trans (hline h₂ hm₂ 0)
      simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, zero_add] at h1 h0
      obtain ⟨z₁, hz₁⟩ := exists_int_of_addCircle_eq (by
        simpa [AddCircle.coe_add] using congrArg₂ (· - ·) h1 h0 :
          ((αB k w₀ x₀.1 ((gh h₁)⁻¹ • ω) : ℝ) : UnitAddCircle) =
            ((αB k w₀ x₀.1 ((gh h₂)⁻¹ • ω) : ℝ) : UnitAddCircle))
      obtain ⟨z₂, hz₂⟩ := exists_int_of_addCircle_eq h0
      exact hirr₁.ne_rational ((a + b * (h₂ : ℤ)) * z₁ + b * z₂) (b * ((h₂ : ℤ) - (h₁ : ℤ)))
        (eq_div_of_mul_eq (Int.cast_ne_zero.mpr (mul_ne_zero hb
          (sub_ne_zero.mpr (by exact_mod_cast hne.symm)))) (by
          simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          linear_combination ((a : ℝ) + (b : ℝ) * (h₂ : ℝ)) * hz₁ +
            (b : ℝ) * hz₂ - hlin₁ + hlin₂))
    exact measure_null_of_disjoint_preimages hE_meas
      (fun h ↦ (continuous_const_smul (gh h)⁻¹).measurable)
      (fun h ↦ MeasureTheory.SMulInvariantMeasure.measure_preimage_smul (gh h)⁻¹ hE_meas) hdisj
  obtain ⟨ω, hω⟩ : (((⋃ idx, BadA idx) ∪ (⋃ idx, BadB idx))ᶜ : Set ↥X₀).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have h1 : μ Set.univ = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ
    rw [← hemp, MeasureTheory.measure_union_null (MeasureTheory.measure_iUnion_null hBadA_null)
      (MeasureTheory.measure_iUnion_null hBadB_null)] at h1; exact zero_ne_one h1
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  let A' : Set (ℤ × ℤ) := {x | ω.1.1 x = true}
  let φ' : (ℤ × ℤ) → BoundedFun (ℤ × ℤ) ℝ := fun w ↦ if hw : w ∈ S.W then
    mkBoundedFun (fun x ↦ (ω.1.2 ⟨w, hw⟩ x : ℝ)) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ω.1.2 ⟨w, hw⟩ x).2.1]
      exact (ω.1.2 ⟨w, hw⟩ x).2.2 else 0
  have hφ'_apply (w : ℤ × ℤ) (hw : w ∈ S.W) (x : ℤ × ℤ) : φ' w x = (ω.1.2 ⟨w, hw⟩ x : ℝ) := by
    simp only [φ', hw, ↓reduceDIte, mkBoundedFun_apply]
  refine ⟨A', ⟨S.gTilde, S.gTilde_periodic, S.W, S.W_indep, φ',
    fun w hw ↦ eventuallyDivisible_iff.mpr ⟨q₀, q₀.pos, fun q _ ⟨m, hm⟩ ↦ by
      have h1 : IsDirPeriodic ((q₀ : ℤ) • w) (φ' w : ℤ × ℤ → ℝ) :=
        isDirPeriodic_iff.mpr fun x ↦ by
          rw [hφ'_apply w hw, hφ'_apply w hw]; exact ω.2.2.2 ⟨w, hw⟩ x
      rw [show q • w = m • ((q₀ : ℤ) • w) by rw [hm]; ext <;> simp <;> ring]; exact h1.nsmul m⟩,
    by ext x; rw [convLp_apply]; refine Int.cast_injective (α := ℝ) ?_; rw [Int.cast_sum]
       exact (Finset.sum_congr rfl fun y _ ↦ by
         by_cases hy : ω.1.1 (x - y) = true <;> simp [A', hy]).trans (ω.2.1 x),
    by rw [intToRealBoundedFun_indicatorLp]; ext x; have hx := ω.2.2.1 x
       have hsum_eq : ∑ w ∈ S.W, φ' w x = ∑ w : Wsub, (ω.1.2 w x : ℝ) :=
         (Finset.sum_coe_sort S.W _).symm.trans
           (Finset.sum_congr rfl fun w _ ↦ hφ'_apply w.1 w.2 x)
       simp only [indicatorLp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
         hsum_eq]; by_cases hxA : ω.1.1 x = true <;> simp [A', hxA] at hx ⊢ <;> linarith⟩,
    rfl, rfl, fun w hw x ↦ by rw [hφ'_apply w hw x]; exact (ω.1.2 ⟨w, hw⟩ x).2,
    fun w₀ hw₀ v₀ v₁ hv_sub hv0 hv1 ↦ ?_, fun k w₀ hw₀ x₀ hx₀ a b c hb ↦ by
      simpa [BadB, vB, αB, hφ'_apply w₀ hw₀] using hω.2 ⟨k, ⟨w₀, hw₀⟩, ⟨x₀, hx₀⟩, a, ⟨b, hb⟩, c⟩⟩
  have hnot := hω.1 ⟨⟨w₀, hw₀⟩, v₀, ⟨v₁, hv_sub⟩⟩
  simp only [BadA, Set.mem_ofPred_eq, ← hφ'_apply w₀ hw₀] at hnot
  by_contra hbad; rw [not_and_or] at hbad; apply hnot
  exact ⟨hv0, hv1, hbad.imp (fun h0 ↦ Bool.eq_false_iff.mpr h0) fun h1 ↦ not_not.mp h1⟩

/-- Proposition 8.3 (`\label{furt-struct-2}`, `ptc_variants.tex:846-913`): any unit-valued
indicator structured solution $(\mathbf{1}_A, \tilde g, W, (\varphi_w)_{w \in W})$ to $f * a = g$
can be replaced by an indicator structured solution $(\mathbf{1}_{A'}, \tilde g, W,
(\varphi'_w)_{w \in W})$ with the same $W$ and $\tilde g$ and $[0, 1]$-valued $\varphi'_w$
satisfying the refined combinatorial and equidistributed dichotomy for all sufficiently divisible
$q$. -/
theorem exists_refined_indicatorStructuredSolution
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A : Set (ℤ × ℤ)}
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) (S : IndicatorStructuredSolution f g A)
    (hunit : ∀ w ∈ S.W, ∀ x : ℤ × ℤ, S.φ w x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (A' : Set (ℤ × ℤ)) (S' : IndicatorStructuredSolution f g A'),
      S'.W = S.W ∧ S'.gTilde = S.gTilde ∧
      (∀ w ∈ S'.W, ∀ x : ℤ × ℤ, S'.φ w x ∈ Set.Icc (0 : ℝ) 1) ∧
      EventuallyDivisible fun q ↦
        ∃ Γc Γe : Finset ((ℤ × ℤ) × (ℤ × ℤ)),
          Disjoint Γc Γe ∧ Γc ∪ Γe = S'.W ×ˢ boxFundDom q ∧
          (∀ p ∈ Γc, IsRefinedUnitCosetCombinatorial q A' (S'.φ p.1) p.2) ∧
          (∀ p ∈ Γe, IsRefinedUnitCosetEquidistributed q p.1 (S'.φ p.1) p.2) := by
  classical
  obtain ⟨q₀, hq₀_pos, hq₀_all⟩ := eventuallyDivisible_iff.mp <|
    ((isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp (mem_periodicSubgroup_iff.mp hg)).and
      (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
        (mem_periodicSubgroup_iff.mp S.gTilde_periodic))).and
    (EventuallyDivisible.forall_finset S.W fun w hw ↦ S.φ_periodic w hw)
  obtain ⟨⟨hg_per, hgT_per⟩, hφ_q₀⟩ := hq₀_all q₀ hq₀_pos dvd_rfl
  let q₀p : ℕ+ := ⟨q₀, hq₀_pos⟩
  obtain ⟨A', S', hW, hgT, hunit', hBadA, hBadB⟩ := exists_refined_sample_of_periodic S hunit q₀p
    (fun x h ↦ by simpa [q₀p, Nat.cast_smul_eq_nsmul] using hg_per x h)
    (fun x h ↦ by simpa [q₀p, Nat.cast_smul_eq_nsmul] using hgT_per x h)
    (fun w hw ↦ by simpa [q₀p, Nat.cast_smul_eq_nsmul] using hφ_q₀ w hw)
  obtain ⟨q₁, hq₁_pos, hq₁_spec⟩ :=
    eventuallyDivisible_iff.mp (exists_coset_classification_of_unit S' hunit')
  let q₁₀ : ℕ+ := ⟨q₀p * wedgeProdOf S.W, Nat.mul_pos q₀p.pos (wedgeProdOf_pos S.W_indep)⟩
  refine ⟨A', S', hW, hgT, hunit', eventuallyDivisible_iff.mpr
    ⟨q₁₀ * q₁, Nat.mul_pos q₁₀.pos hq₁_pos, fun q hq hdvd ↦ ?_⟩⟩
  have hq₁₀_dvd : (q₁₀ : ℕ) ∣ q := dvd_trans (dvd_mul_right _ _) hdvd
  obtain ⟨k, hk_eq⟩ := dvd_trans (dvd_mul_right _ _) hq₁₀_dvd
  let kp : ℕ+ := ⟨k, Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hk_eq; omega⟩
  have hkq₀ : (kp : ℕ) * (q₀p : ℕ) = q := by simpa [kp, mul_comm] using hk_eq.symm
  obtain ⟨Γc, Γe, hdisj, hunion, hΓc, hΓe⟩ := hq₁_spec q hq (dvd_trans (dvd_mul_left _ _) hdvd)
  refine ⟨Γc, Γe, hdisj, hunion, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hw₀ := (Finset.mem_product.mp (hunion ▸ Finset.mem_union_left Γe hp)).1
    rcases hΓc p hp with ⟨c, hc⟩ | h01; · exact Or.inl ⟨c, hc⟩
    by_cases hconst : ∀ y ∈ planarCoset q p.2, S'.φ p.1 y = S'.φ p.1 p.2
    · exact Or.inl ⟨S'.φ p.1 p.2, hconst⟩
    push Not at hconst; obtain ⟨y₁, hy₁, hy₁_ne⟩ := hconst
    have hbox {a b : ℤ × ℤ} (ha : a ∈ planarCoset q p.2) (hb : b ∈ planarCoset q p.2) :
        b - a ∈ boxLatticeSubgroup q₁₀ := by
      obtain ⟨m, rfl⟩ := hq₁₀_dvd; obtain ⟨ka, rfl⟩ := mem_planarCoset_iff.mp ha
      obtain ⟨kb, rfl⟩ := mem_planarCoset_iff.mp hb
      exact (mem_planarCoset_iff_boxLattice (q := q₁₀)).mp <| mem_planarCoset_iff.mpr
        ⟨(m : ℤ) • (kb - ka), by ext <;> simp <;> ring⟩
    obtain ⟨v₀, hv₀, hv₀_eq, v₁, hv₁, hv₁_eq⟩ : ∃ v₀ ∈ planarCoset q p.2, S'.φ p.1 v₀ = 0 ∧
        ∃ v₁ ∈ planarCoset q p.2, S'.φ p.1 v₁ = 1 := by
      rcases h01 p.2 (mem_planarCoset_self q p.2) with h0 | h1
      · exact ⟨p.2, mem_planarCoset_self q p.2, h0, y₁, hy₁,
          (h01 y₁ hy₁).resolve_left (by rw [h0] at hy₁_ne; exact hy₁_ne)⟩
      · exact ⟨y₁, hy₁, (h01 y₁ hy₁).resolve_right (by rw [h1] at hy₁_ne; exact hy₁_ne),
          p.2, mem_planarCoset_self q p.2, h1⟩
    exact Or.inr fun y hy ↦ (h01 y hy).elim
      (fun h ↦ by simp [(hBadA p.1 hw₀ y v₁ (hbox hy hv₁) h hv₁_eq).1, h])
      (fun h ↦ by simp [(hBadA p.1 hw₀ v₀ y (hbox hv₀ hy) hv₀_eq h).2, h])
  · obtain ⟨hw₀, hx₀⟩ := Finset.mem_product.mp (hunion ▸ Finset.mem_union_right Γc hp)
    rcases hΓe p hp with ⟨P, hdeg, hirr, heval⟩; refine ⟨P, hdeg, hirr, heval, fun hdeg1 ↦ ?_⟩
    have hirr_α : Irrational (P.coeff 1) := by rwa [Polynomial.leadingCoeff, hdeg1] at hirr
    have heval_lin (n m : ℤ) : ((S'.φ p.1 (p.2 + n • ((q : ℤ) • p.1) +
        m • ((q : ℤ) • dualVec p.1)) : ℝ) : UnitAddCircle) =
          ((P.coeff 1 * (m : ℝ) + P.coeff 0 : ℝ) : UnitAddCircle) := by
      have h1 := heval n m; nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le] at h1
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using h1
    have hli : LinearIndependent ℚ ![P.coeff 1, P.coeff 0, (1 : ℝ)] := by
      by_contra hnli
      obtain ⟨a, b, c, hb, hcomb⟩ := not_linearIndependent_three_imp_int hirr_α hnli
      let v : ℤ × ℤ := ((kp : ℤ) * (q₀p : ℤ)) • dualVec p.1
      have hv_eq : v = (q : ℤ) • dualVec p.1 := by rw [← hkq₀, Int.natCast_mul]
      have hm0 : ((S'.φ p.1 p.2 : ℝ) : UnitAddCircle) = ((P.coeff 0 : ℝ) : UnitAddCircle) := by
        simpa using heval_lin 0 0
      have hm1 : ((S'.φ p.1 (p.2 + v) : ℝ) : UnitAddCircle) =
          ((P.coeff 1 + P.coeff 0 : ℝ) : UnitAddCircle) := by simpa [hv_eq] using heval_lin 0 1
      obtain ⟨z₀, hz₀⟩ := exists_int_of_addCircle_eq hm0
      obtain ⟨z₁, hz₁⟩ := exists_int_of_addCircle_eq (show
          ((S'.φ p.1 (p.2 + v) - S'.φ p.1 p.2 : ℝ) : UnitAddCircle) =
            ((P.coeff 1 : ℝ) : UnitAddCircle) by
        rw [AddCircle.coe_sub, hm1, hm0, ← AddCircle.coe_sub]; congr 1; ring)
      exact hBadB kp p.1 hw₀ p.2 (hkq₀ ▸ hx₀) a b (c - a * z₁ - b * z₀) hb ⟨fun m ↦ by
          have hm := heval_lin 0 m; simp only [zero_smul, add_zero, ← hv_eq] at hm; rw [hm]
          exact addCircle_eq_of_sub_int (z := -(z₁ * m + z₀)) (by
            simp only [Int.cast_neg, Int.cast_add, Int.cast_mul]
            linear_combination -((m : ℝ) * hz₁ + hz₀)),
        (show S'.φ p.1 (p.2 + v) - S'.φ p.1 p.2 = P.coeff 1 + (z₁ : ℝ) by linarith) ▸
          hirr_α.add_intCast z₁,
        by simp only [Int.cast_sub, Int.cast_mul]
           linear_combination hcomb + (a : ℝ) * hz₁ + (b : ℝ) * hz₀⟩
    exact ⟨hli, fun n m ↦
      eq_fract_of_mem_Icc_of_addCircle_eq (hunit' p.1 hw₀ _) hli m (heval_lin n m)⟩

/-! ### 4. At Most One Non-Periodic Combinatorial Direction per Coset (Lemma 8.4) -/

/-- Periodicity of $\varphi_w$ on a planar coset $x_0 + q\mathbb{Z}^2$: there exists $M > 0$
divisible by $q$ such that $\varphi_w(y + M h) = \varphi_w(y)$ for all $y \in x_0 + q\mathbb{Z}^2$
and $h \in \mathbb{Z}^2$. -/
def IsPeriodicOnCoset (q : ℕ) (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ q ∣ M ∧ ∀ y ∈ planarCoset q x₀, ∀ h : ℤ × ℤ, φw (y + (M : ℤ) • h) = φw y

lemma isPeriodicOnCoset_def (q : ℕ) (φw : BoundedFun (ℤ × ℤ) ℝ) (x₀ : ℤ × ℤ) :
    IsPeriodicOnCoset q φw x₀ = (∃ M : ℕ, 0 < M ∧ q ∣ M ∧
      ∀ y ∈ planarCoset q x₀, ∀ h : ℤ × ℤ, φw (y + (M : ℤ) • h) = φw y) := by rfl

@[simp, grind =] lemma isPeriodicOnCoset_iff {q : ℕ} {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ} :
    IsPeriodicOnCoset q φw x₀ ↔ ∃ M : ℕ, 0 < M ∧ q ∣ M ∧
      ∀ y ∈ planarCoset q x₀, ∀ h : ℤ × ℤ, φw (y + (M : ℤ) • h) = φw y := Iff.rfl

lemma isPeriodicOnCoset_of_const {q : ℕ} (hq : 0 < q) {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ}
    (hc : ∃ c : ℝ, ∀ y ∈ planarCoset q x₀, φw y = c) : IsPeriodicOnCoset q φw x₀ := by
  rcases hc with ⟨_, hc⟩; refine ⟨q, hq, dvd_rfl, fun _ hy h ↦ ?_⟩
  rcases mem_planarCoset_iff.mp hy with ⟨k, rfl⟩
  exact (hc _ (mem_planarCoset_iff.mpr ⟨k + h, by ext <;> simp <;> ring⟩)).trans (hc _ hy).symm

/-- If $\varphi_w$ takes values in $\{0, 1\}$ on $x_0 + q\mathbb{Z}^2$, then $(w, x_0)$ cannot
belong to the equidistributed case (`ptc_variants.tex:826, 920`). -/
theorem not_isUnitCosetEquidistributed_of_zero_one {q : ℕ} {w₀ : ℤ × ℤ}
    {φw : BoundedFun (ℤ × ℤ) ℝ} {x₀ : ℤ × ℤ}
    (h01 : ∀ y ∈ planarCoset q x₀, φw y = 0 ∨ φw y = 1) :
    ¬ IsUnitCosetEquidistributed q w₀ φw x₀ := by
  rintro ⟨P, hdeg, hirr, heval⟩
  have hzero (m : ℤ) : ((P.eval (m : ℝ) : ℝ) : UnitAddCircle) = 0 := (heval 0 m).symm.trans <| by
    rw [← AddCircle.coe_zero 1]
    rcases h01 (x₀ + (0 : ℤ) • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀))
        (mem_planarCoset_iff.mpr ⟨m • dualVec w₀, by ext <;> simp <;> ring⟩) with h | h <;>
      [exact addCircle_eq_of_sub_int (z := 0) (by simpa using h);
       exact addCircle_eq_of_sub_int (z := 1) (by simpa using h)]
  have hpoly : ∀ (d : ℕ) (Q : ℝ[X]), Q.natDegree = d → 1 ≤ d → Irrational Q.leadingCoeff →
      (∀ m : ℤ, ((Q.eval (m : ℝ) : ℝ) : UnitAddCircle) = 0) → False := by
    intro d; induction d with
    | zero => intro _ _ hd0; omega
    | succ d ih =>
      intro Q hQd _ hQirr hQz; rcases eq_or_ne d 0 with rfl | hd_ne
      · have hdiff : Q.coeff 1 = Q.eval 1 - Q.eval 0 := by
          nth_rw 2 3 [Polynomial.eq_X_add_C_of_natDegree_le_one hQd.le]; simp
        obtain ⟨z, hz⟩ := exists_int_of_addCircle_eq (by
          rw [Polynomial.leadingCoeff, hQd, hdiff, AddCircle.coe_sub]
          simpa [Int.cast_zero] using congrArg₂ (· - ·) (hQz 1) (hQz 0) :
          ((Q.leadingCoeff : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle))
        exact hQirr.ne_int z (by linarith)
      · let Q' : ℝ[X] := Q.comp (Polynomial.X + 1) - Q
        let R : ℝ[X] := (∑ k ∈ Finset.range (d + 1), Polynomial.C (Q.coeff k) *
            ((Polynomial.X + 1 : ℝ[X]) ^ k - Polynomial.X ^ k)) + Polynomial.C Q.leadingCoeff *
            ∑ i ∈ Finset.range d, Polynomial.C (((d + 1).choose i : ℕ) : ℝ) * Polynomial.X ^ i
        have hQ'_eq : Q' =
            Polynomial.C (((d + 1 : ℕ) : ℝ) * Q.leadingCoeff) * Polynomial.X ^ d + R := by
          have h1 : Q' = ∑ k ∈ Finset.range (d + 2), Polynomial.C (Q.coeff k) *
              ((Polynomial.X + 1 : ℝ[X]) ^ k - Polynomial.X ^ k) := by
            dsimp only [Q']; nth_rw 1 2 [Q.as_sum_range_C_mul_X_pow]
            simp only [hQd, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp, ← Finset.sum_sub_distrib, mul_sub]
          have htop : (Polynomial.X + 1 : ℝ[X]) ^ (d + 1) - Polynomial.X ^ (d + 1) =
              Polynomial.C ((d + 1 : ℕ) : ℝ) * Polynomial.X ^ d + ∑ i ∈ Finset.range d,
                Polynomial.C (((d + 1).choose i : ℕ) : ℝ) * Polynomial.X ^ i := by
            rw [poly_X_add_one_pow_sub (d + 1), Finset.sum_range_succ,
              Nat.choose_succ_self_right, add_comm]
          rw [h1, Finset.sum_range_succ, ← hQd, ← Polynomial.leadingCoeff, hQd, htop, mul_add,
            ← mul_assoc, ← Polynomial.C_mul, mul_comm Q.leadingCoeff]; dsimp only [R]; abel
        have hsum_deg (m : ℕ) (hm : m ≤ d) (c : ℕ → ℝ) :
            (∑ i ∈ Finset.range m, Polynomial.C (c i) * Polynomial.X ^ i).natDegree ≤ d - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
            (Polynomial.natDegree_C_mul_X_pow_le _ i).trans
              (Nat.le_sub_one_of_lt ((Finset.mem_range.mp hi).trans_le hm))
        have hR_deg : R.natDegree ≤ d - 1 := (Polynomial.natDegree_add_le _ _).trans <| max_le
          (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, zero_add, poly_X_add_one_pow_sub k]
                exact hsum_deg k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _))
          (Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, zero_add]; exact hsum_deg d le_rfl _))
        have hirr' := hQirr.natCast_mul (Nat.succ_ne_zero d)
        have hL_deg : (Polynomial.C (((d + 1 : ℕ) : ℝ) * Q.leadingCoeff) *
            Polynomial.X ^ d).natDegree = d := Polynomial.natDegree_C_mul_X_pow d _ hirr'.ne_zero
        have hQ'_deg : Q'.natDegree = d := by
          rw [hQ'_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hL_deg]; omega),
            hL_deg]
        refine ih Q' hQ'_deg (Nat.pos_of_ne_zero hd_ne) (by
          rw [Polynomial.leadingCoeff, hQ'_deg, hQ'_eq, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < d), add_zero,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simpa using hirr') fun m ↦ by
          rw [show Q'.eval (m : ℝ) = Q.eval ((m + 1 : ℤ) : ℝ) - Q.eval (m : ℝ) by
              simp [Q', Int.cast_add, Int.cast_one],
            AddCircle.coe_sub, hQz (m + 1), hQz m, sub_self]
  exact hpoly P.natDegree P rfl hdeg hirr hzero

/-- Lemma 8.4 (`\label{comb-case}`, `ptc_variants.tex:917-921`): for a refined indicator
structured solution $(\mathbf{1}_{A'}, \tilde g, W, (\varphi'_w)_{w \in W})$ and sufficiently
divisible $q$, on each coset $x_0 + q\mathbb{Z}^2$ there is at most one $w_0 \in W$ for which
$\varphi'_{w_0}$ is $\{0, 1\}$-valued but not periodic on $x_0 + q\mathbb{Z}^2$. -/
theorem at_most_one_nonperiodic_comb
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    (S' : IndicatorStructuredSolution f g A')
    (href : EventuallyDivisible fun q ↦
      ∃ Γc Γe : Finset ((ℤ × ℤ) × (ℤ × ℤ)),
        Disjoint Γc Γe ∧ Γc ∪ Γe = S'.W ×ˢ boxFundDom q ∧
        (∀ p ∈ Γc, IsRefinedUnitCosetCombinatorial q A' (S'.φ p.1) p.2) ∧
        (∀ p ∈ Γe, IsRefinedUnitCosetEquidistributed q p.1 (S'.φ p.1) p.2)) :
    EventuallyDivisible fun q ↦
      ∀ x₀ ∈ boxFundDom q, ∀ w₀ ∈ S'.W, ∀ w₁ ∈ S'.W,
        (∀ y ∈ planarCoset q x₀, S'.φ w₀ y = 0 ∨ S'.φ w₀ y = 1) →
        ¬ IsPeriodicOnCoset q (S'.φ w₀) x₀ →
        (∀ y ∈ planarCoset q x₀, S'.φ w₁ y = 0 ∨ S'.φ w₁ y = 1) →
        ¬ IsPeriodicOnCoset q (S'.φ w₁) x₀ → w₀ = w₁ := by
  classical
  obtain ⟨q₀, hq₀_pos, hq₀_spec⟩ := eventuallyDivisible_iff.mp
    (href.and (EventuallyDivisible.forall_finset S'.W fun w hw ↦ S'.φ_periodic w hw))
  refine eventuallyDivisible_iff.mpr ⟨q₀, hq₀_pos, fun q hq hdvd ↦ ?_⟩
  obtain ⟨⟨Γc, Γe, -, hunion, hΓc, hΓe⟩, hper⟩ := hq₀_spec q hq hdvd
  intro x₀ hx₀ w₀ hw₀ w₁ hw₁ h01₀ hnper₀ h01₁ hnper₁; by_contra hne
  have get_ind (w) (hw : w ∈ S'.W) (h01 : ∀ y ∈ planarCoset q x₀, S'.φ w y = 0 ∨ S'.φ w y = 1)
      (hnper : ¬ IsPeriodicOnCoset q (S'.φ w) x₀) :
      ∀ y ∈ planarCoset q x₀, indicatorLp (ℤ × ℤ) ℝ A' y = 1 - S'.φ w y :=
    (hΓc (w, x₀) ((Finset.mem_union.mp
      (hunion.symm ▸ Finset.mem_product.mpr ⟨hw, hx₀⟩)).resolve_right fun he ↦
        not_isUnitCosetEquidistributed_of_zero_one h01
          (hΓe (w, x₀) he).toUnitCosetEquidistributed)).resolve_left fun hc ↦
      hnper (isPeriodicOnCoset_of_const hq hc)
  have heq (y) (hy : y ∈ planarCoset q x₀) : S'.φ w₀ y = S'.φ w₁ y := by
    linarith [get_ind w₀ hw₀ h01₀ hnper₀ y hy, get_ind w₁ hw₁ h01₁ hnper₁ y hy]
  let K : ℕ := (wedge w₀ w₁).natAbs; obtain ⟨r, hr⟩ := Int.natAbs_dvd.mp (dvd_refl (K : ℤ))
  refine hnper₀ ⟨q * K, Nat.mul_pos hq (Int.natAbs_pos.mpr
    ((isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).2 w₀ hw₀ w₁ hw₁ hne)), dvd_mul_right q K,
    fun _ hy h ↦ ?_⟩
  rcases mem_planarCoset_iff.mp hy with ⟨k, rfl⟩
  let a : ℤ := r * wedge h w₁; let b : ℤ := r * wedge w₀ h
  let y₁ : ℤ × ℤ := (x₀ + (q : ℤ) • k) + a • ((q : ℤ) • w₀)
  have hp (w) (hw : w ∈ S'.W) : IsDirPeriodic ((q : ℤ) • w) (S'.φ w : ℤ × ℤ → ℝ) := by
    simpa [Nat.cast_smul_eq_nsmul] using hper w hw
  rw [heq _ (mem_planarCoset_iff.mpr ⟨k + (K : ℤ) • h, by ext <;> simp <;> ring⟩),
    show (x₀ + (q : ℤ) • k) + ((q * K : ℕ) : ℤ) • h = y₁ + b • ((q : ℤ) • w₁) by
      have : ((q * K : ℕ) : ℤ) • h = a • ((q : ℤ) • w₀) + b • ((q : ℤ) • w₁) := by
        rw [show ((q * K : ℕ) : ℤ) = (q : ℤ) * (K : ℤ) by simp, hr]
        ext <;> simp [a, b, wedge_def] <;> ring
      rw [this]; dsimp only [y₁]; abel,
    (isDirPeriodic_iff.mp ((hp w₁ hw₁).zsmul b)) y₁,
    ← heq y₁ (mem_planarCoset_iff.mpr ⟨k + a • w₀, by ext <;> simp [y₁] <;> ring⟩),
    (isDirPeriodic_iff.mp ((hp w₀ hw₀).zsmul a)) (x₀ + (q : ℤ) • k)]

end Papers.arxiv_2505_06757
