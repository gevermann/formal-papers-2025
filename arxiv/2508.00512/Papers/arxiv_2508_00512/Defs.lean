module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Lucas Michel, Erika
   Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm
   Zénaïdi, "Projective Delineability for Single Cell Construction", arXiv:2508.00512,
   https://arxiv.org/abs/2508.00512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Delineability and Projective Delineability

This module formalizes the polynomial operations, real and projective roots, sections, sectors,
delineability (`def:delineability`), and projective delineability (`def:pdel`) from Sections 2–3
of `arXiv:2508.00512`.

All definitions build directly on canonical `Mathlib` and `TauCeti` carriers:
* `MvPolynomial (Fin (i + 1)) ℝ` with distinguished last variable `x_{i+1} = X (Fin.last i)`
  via `MvPolynomial.finSuccEquiv' ℝ (Fin.last i)`;
* `OnePoint ℝ` for the real projective line `ℙ = ℝ ∪ {∞}`, with analytic charts
  `OnePoint.affineChart` and `OnePoint.invChart`;
* `TauCeti.IsAnalyticSubmanifold`, `TauCeti.AnalyticOnSubmanifold`, `TauCeti.SignInvariant`,
  and `MvPolynomial.orderAt`.

## Main definitions

* `Papers.arxiv_2508_00512.toLastVarPoly`, `fiberPoly`, `degLast`, `HasLevel`, `ldcfLast`,
  `coeffLast`, `discLast`, `resLast`, `IsNullified`, `OrderInvariant`, `SignInvariantPoly`:
  level-`(i + 1)` polynomial operations in the last variable `x_{i+1}`.
* `Papers.arxiv_2508_00512.homogenizeBinary`, `IsProjRoot`, `projRootMultiplicity`,
  `projOrderAt`: binary form homogenization `Hᵈ(f)`, projective roots, multiplicities, and
  ambient projective order.
* `Papers.arxiv_2508_00512.sectionGraph`, `sectorBetween`, `sectorBelow`, `sectorAbove`,
  `cylinderSet`: lifted sections and sectors over `R ⊆ ℝⁱ`.
* `Papers.arxiv_2508_00512.AnalyticProjOnSubmanifold`: intrinsic real-analyticity of a
  `ℙ`-valued function on an analytic submanifold `R ⊆ ℝⁱ`.
* `Papers.arxiv_2508_00512.RealDelineation`, `IsDelineable`, `IsRealRootFn`,
  `IsAnalyticDelineable`: Definition `def:delineability`.
* `Papers.arxiv_2508_00512.ProjDelineation`, `IsProjectivelyDelineable`, `IsProjRootFn`,
  `IsAnalyticProjectivelyDelineable`: Definition `def:pdel`.
-/

public section

open Filter Function MvPolynomial Polynomial Set Topology
open scoped OnePoint

namespace Papers.arxiv_2508_00512

/-! ### Multivariate polynomials in `x₁, ..., x_{i+1}` with last variable `x_{i+1}` -/

/-- View `p ∈ ℝ[x₁, ..., x_{i+1}]` as a univariate polynomial in the last variable `x_{i+1}`
over `ℝ[x₁, ..., xᵢ]`. -/
noncomputable def toLastVarPoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) :
    Polynomial (MvPolynomial (Fin i) ℝ) :=
  MvPolynomial.finSuccEquiv' ℝ (Fin.last i) p

/-- The univariate specialization `p(r, x_{i+1}) ∈ ℝ[x_{i+1}]` at `r ∈ ℝⁱ`. -/
noncomputable def fiberPoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) :
    Polynomial ℝ :=
  (toLastVarPoly p).map (MvPolynomial.eval r)

/-- The degree `deg_{x_{i+1}}(p)` of `p` in its last variable `x_{i+1}`. -/
noncomputable def degLast {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) : ℕ :=
  (toLastVarPoly p).natDegree

/-- `p ∈ ℝ[x₁, ..., x_{i+1}]` has level `i + 1` if `x_{i+1}` occurs in `p` with nonzero
coefficient (Section 2). -/
def HasLevel {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) : Prop :=
  0 < degLast p

/-- The `j`-th coefficient of `p` viewed as a polynomial in `x_{i+1}`. -/
noncomputable def coeffLast {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (j : ℕ) :
    MvPolynomial (Fin i) ℝ :=
  (toLastVarPoly p).coeff j

/-- The leading coefficient `ldcf_{x_{i+1}}(p)` of `p` in `x_{i+1}`. -/
noncomputable def ldcfLast {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) : MvPolynomial (Fin i) ℝ :=
  (toLastVarPoly p).leadingCoeff

/-- The discriminant `disc_{x_{i+1}}(p)` of `p` with respect to `x_{i+1}`. -/
noncomputable def discLast {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) : MvPolynomial (Fin i) ℝ :=
  (toLastVarPoly p).discr

/-- The resultant `res_{x_{i+1}}(p₁, p₂)` with respect to `x_{i+1}`. -/
noncomputable def resLast {i : ℕ} (p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ) :
    MvPolynomial (Fin i) ℝ :=
  (toLastVarPoly p₁).resultant (toLastVarPoly p₂)

/-- `p` is nullified on `r ∈ ℝⁱ` if `p(r, x_{i+1}) = 0` (Section 2). -/
def IsNullified {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) : Prop :=
  fiberPoly p r = 0

/-- `q ∈ ℝ[x₁, ..., xᵢ]` is order-invariant on `R ⊆ ℝⁱ` if its ambient Taylor order
`ord_r(q)` is constant on `R` (Section 2). -/
def OrderInvariant {i : ℕ} (q : MvPolynomial (Fin i) ℝ) (R : Set (Fin i → ℝ)) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, q.orderAt r = q.orderAt r'

/-- `q ∈ ℝ[x₁, ..., xᵢ]` is sign-invariant on `R ⊆ ℝⁱ` if `sgn(q(r))` is constant on `R`
(Section 2). -/
def SignInvariantPoly {i : ℕ} (q : MvPolynomial (Fin i) ℝ) (R : Set (Fin i → ℝ)) : Prop :=
  TauCeti.SignInvariant (fun r ↦ MvPolynomial.eval r q) R

theorem hasLevel_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} :
    HasLevel p ↔ 0 < degLast p :=
  Iff.rfl

theorem isNullified_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {r : Fin i → ℝ} :
    IsNullified p r ↔ fiberPoly p r = 0 :=
  Iff.rfl

theorem orderInvariant_iff {i : ℕ} {q : MvPolynomial (Fin i) ℝ} {R : Set (Fin i → ℝ)} :
    OrderInvariant q R ↔ ∀ r ∈ R, ∀ r' ∈ R, q.orderAt r = q.orderAt r' :=
  Iff.rfl

theorem signInvariantPoly_iff {i : ℕ} {q : MvPolynomial (Fin i) ℝ} {R : Set (Fin i → ℝ)} :
    SignInvariantPoly q R ↔ TauCeti.SignInvariant (fun r ↦ MvPolynomial.eval r q) R :=
  Iff.rfl

theorem SignInvariantPoly.mono {i : ℕ} {q : MvPolynomial (Fin i) ℝ} {S T : Set (Fin i → ℝ)}
    (h : SignInvariantPoly q T) (hST : S ⊆ T) : SignInvariantPoly q S :=
  TauCeti.SignInvariant.mono h hST

theorem SignInvariantPoly.sign_eq {i : ℕ} {q : MvPolynomial (Fin i) ℝ} {R : Set (Fin i → ℝ)}
    (h : SignInvariantPoly q R) {r r' : Fin i → ℝ} (hr : r ∈ R) (hr' : r' ∈ R) :
    SignType.sign (MvPolynomial.eval r q) = SignType.sign (MvPolynomial.eval r' q) :=
  (TauCeti.signInvariant_def.mp h) r hr r' hr'

theorem toLastVarPoly_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) :
    toLastVarPoly p = MvPolynomial.finSuccEquiv' ℝ (Fin.last i) p := by
  rw [toLastVarPoly]

theorem fiberPoly_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) :
    fiberPoly p r = (toLastVarPoly p).map (MvPolynomial.eval r) := by
  rw [fiberPoly]

theorem degLast_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) :
    degLast p = (toLastVarPoly p).natDegree := by
  rw [degLast]

theorem ldcfLast_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) :
    ldcfLast p = (toLastVarPoly p).leadingCoeff := by
  rw [ldcfLast]

theorem discLast_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) :
    discLast p = (toLastVarPoly p).discr := by
  rw [discLast]

theorem resLast_eq {i : ℕ} (p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ) :
    resLast p₁ p₂ = (toLastVarPoly p₁).resultant (toLastVarPoly p₂) := by
  rw [resLast]

theorem coeffLast_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (j : ℕ) :
    coeffLast p j = (toLastVarPoly p).coeff j := by
  rw [coeffLast]

theorem eval_fiberPoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) (t : ℝ) :
    (fiberPoly p r).eval t = MvPolynomial.eval (Fin.snoc r t) p := by
  have heval : MvPolynomial.eval₂Hom (RingHom.id ℝ) r = MvPolynomial.eval r :=
    RingHom.ext fun q ↦ by rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id]
  have h := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℝ) (Fin.last i) r t p
  rw [heval, MvPolynomial.eval₂_id, Fin.insertNth_last] at h
  exact h

theorem natDegree_fiberPoly_le {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) :
    (fiberPoly p r).natDegree ≤ degLast p :=
  Polynomial.natDegree_map_le

theorem coeff_fiberPoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) (j : ℕ) :
    (fiberPoly p r).coeff j = MvPolynomial.eval r (coeffLast p j) :=
  Polynomial.coeff_map _ _

theorem coeff_degLast_fiberPoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) :
    (fiberPoly p r).coeff (degLast p) = MvPolynomial.eval r (ldcfLast p) := by
  rw [coeff_fiberPoly, coeffLast, ldcfLast, degLast, Polynomial.coeff_natDegree]

theorem HasLevel.ne_zero {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} (hp : HasLevel p) :
    p ≠ 0 := by
  intro h
  simp [HasLevel, degLast, toLastVarPoly, h] at hp

theorem natDegree_fiberPoly_eq_degLast_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hp : HasLevel p) (r : Fin i → ℝ) :
    (fiberPoly p r).natDegree = degLast p ↔ MvPolynomial.eval r (ldcfLast p) ≠ 0 := by
  constructor
  · intro hdeg hzero
    have hcoeff : (fiberPoly p r).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hdeg, coeff_degLast_fiberPoly, hzero]
    have hf0 : fiberPoly p r = 0 := Polynomial.leadingCoeff_eq_zero.mp hcoeff
    rw [hf0, Polynomial.natDegree_zero] at hdeg
    exact (Nat.ne_of_gt hp) hdeg.symm
  · intro hne
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_fiberPoly_le p r)
      (by rwa [coeff_degLast_fiberPoly])

theorem eval_ldcfLast_eq_zero_iff_lt_or_zero {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hp : HasLevel p) (r : Fin i → ℝ) :
    MvPolynomial.eval r (ldcfLast p) = 0 ↔
      fiberPoly p r = 0 ∨ (fiberPoly p r).natDegree < degLast p := by
  rw [← not_iff_not]
  push Not
  rw [← natDegree_fiberPoly_eq_degLast_iff hp]
  constructor
  · intro h
    refine ⟨?_, h.ge⟩
    intro hf0
    rw [hf0, Polynomial.natDegree_zero] at h
    exact (Nat.ne_of_gt hp) h.symm
  · rintro ⟨_, hge⟩
    exact le_antisymm (natDegree_fiberPoly_le p r) hge

/-! ### Binary forms and projective roots (Section 3) -/

/-- The degree-`d` homogenization (binary form) `Hᵈ(f)(X, Y) = Yᵈ f(X / Y)` of a univariate
polynomial `f ∈ ℝ[x]` (Section 3). -/
noncomputable def homogenizeBinary (d : ℕ) (f : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.C (f.coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (d - j)

theorem eval_homogenizeBinary (d : ℕ) (f : Polynomial ℝ) (a b : ℝ) :
    MvPolynomial.eval ![a, b] (homogenizeBinary d f) =
      ∑ j ∈ Finset.range (d + 1), f.coeff j * a ^ j * b ^ (d - j) := by
  simp [homogenizeBinary, map_sum]

theorem eval_homogenizeBinary_coe {d : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ d) (t : ℝ) :
    MvPolynomial.eval ![t, 1] (homogenizeBinary d f) = f.eval t := by
  rw [eval_homogenizeBinary]
  simp only [one_pow, mul_one]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

theorem eval_homogenizeBinary_infty (d : ℕ) (f : Polynomial ℝ) :
    MvPolynomial.eval ![1, 0] (homogenizeBinary d f) = f.coeff d := by
  rw [eval_homogenizeBinary]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j hj hne
    have hlt : j < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    have hpos : d - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [zero_pow hpos]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

theorem eval_homogenizeBinary_one_right {d : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ d)
    (w : ℝ) : MvPolynomial.eval ![1, w] (homogenizeBinary d f) = (f.reflect d).eval w := by
  rw [eval_homogenizeBinary]
  simp only [one_pow, mul_one]
  have hdeg_ref : (f.reflect d).natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_ref)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, Polynomial.coeff_reflect, Polynomial.revAt_le hjle, Nat.sub_sub_self hjle]

/-- `z ∈ ℙ = OnePoint ℝ` is a projective root of `f ∈ ℝ[x]` with respect to degree `d`
if its homogeneous representative annihilates the binary form `Hᵈ(f)` (Section 3). -/
def IsProjRoot (d : ℕ) (f : Polynomial ℝ) (z : OnePoint ℝ) : Prop :=
  z.elim (MvPolynomial.eval ![1, 0] (homogenizeBinary d f) = 0)
    fun t ↦ MvPolynomial.eval ![t, 1] (homogenizeBinary d f) = 0

/-- The multiplicity of `z ∈ ℙ` as a projective root of `f ∈ ℝ[x]` with respect to degree `d`
(Section 3, matching Michel et al. Lemmas 2 & 3). -/
noncomputable def projRootMultiplicity (d : ℕ) (f : Polynomial ℝ) (z : OnePoint ℝ) : ℕ :=
  z.elim ((f.reflect d).rootMultiplicity 0) fun t ↦ f.rootMultiplicity t

theorem isProjRoot_coe_iff {d : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ d) (t : ℝ) :
    IsProjRoot d f (t : OnePoint ℝ) ↔ f.IsRoot t := by
  rw [IsProjRoot, OnePoint.elim_some, eval_homogenizeBinary_coe hdeg, Polynomial.IsRoot.def]

theorem isProjRoot_infty_iff (d : ℕ) (f : Polynomial ℝ) :
    IsProjRoot d f ∞ ↔ f.coeff d = 0 := by
  rw [IsProjRoot, OnePoint.elim_infty, eval_homogenizeBinary_infty]

theorem isProjRoot_infty_iff_lt {d : ℕ} {f : Polynomial ℝ} (hf : f ≠ 0)
    (hdeg : f.natDegree ≤ d) :
    IsProjRoot d f ∞ ↔ f.natDegree < d := by
  rw [isProjRoot_infty_iff]
  constructor
  · intro h0
    rcases lt_or_eq_of_le hdeg with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hf h0
  · intro hlt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

@[simp]
theorem isProjRoot_zero (d : ℕ) (z : OnePoint ℝ) : IsProjRoot d 0 z := by
  induction z using OnePoint.rec with
  | infty => simp [isProjRoot_infty_iff]
  | coe t =>
    rw [isProjRoot_coe_iff (by simp : (0 : Polynomial ℝ).natDegree ≤ d)]
    simp

@[simp]
theorem projRootMultiplicity_coe (d : ℕ) (f : Polynomial ℝ) (t : ℝ) :
    projRootMultiplicity d f (t : OnePoint ℝ) = f.rootMultiplicity t := by
  rw [projRootMultiplicity, OnePoint.elim_some]

theorem projRootMultiplicity_infty {d : ℕ} {f : Polynomial ℝ} (hf : f ≠ 0)
    (hdeg : f.natDegree ≤ d) :
    projRootMultiplicity d f ∞ = d - f.natDegree := by
  rw [projRootMultiplicity, OnePoint.elim_infty]
  have href_ne : f.reflect d ≠ 0 := by
    intro h
    have hcoeff : (f.reflect d).coeff (d - f.natDegree) = 0 := by simp [h]
    rw [Polynomial.coeff_reflect] at hcoeff
    have hle : d - f.natDegree ≤ d := Nat.sub_le d f.natDegree
    rw [Polynomial.revAt_le hle, Nat.sub_sub_self hdeg, Polynomial.coeff_natDegree] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hf hcoeff
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  simp only [map_zero, add_zero, Polynomial.comp_X]
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le d f.natDegree),
      Nat.sub_sub_self hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  · apply Polynomial.le_natTrailingDegree href_ne
    intro k hk
    have hkle : k ≤ d := le_trans hk.le (Nat.sub_le d f.natDegree)
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le hkle]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem projRootMultiplicity_pos_iff {d : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ d)
    (z : OnePoint ℝ) :
    0 < projRootMultiplicity d f z ↔ f ≠ 0 ∧ IsProjRoot d f z := by
  induction z using OnePoint.rec with
  | infty =>
    constructor
    · intro hpos
      have hf : f ≠ 0 := by
        intro h0
        simp [projRootMultiplicity, h0] at hpos
      rw [projRootMultiplicity_infty hf hdeg] at hpos
      exact ⟨hf, (isProjRoot_infty_iff_lt hf hdeg).mpr (by omega)⟩
    · rintro ⟨hf, hroot⟩
      rw [projRootMultiplicity_infty hf hdeg]
      have hlt := (isProjRoot_infty_iff_lt hf hdeg).mp hroot
      omega
  | coe t =>
    rw [projRootMultiplicity_coe, Polynomial.rootMultiplicity_pos', isProjRoot_coe_iff hdeg]

/-- Projective ambient order of `p ∈ ℝ[x₁, ..., x_{i+1}]` at `(r, z) ∈ ℝⁱ × ℙ`:
equals `p.orderAt (r, t)` at a finite point `z = ↑t`, and equals the ambient order of the
formal reversal of `p` at `(r, 0)` when `z = ∞`. -/
noncomputable def projOrderAt {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ)
    (r : Fin i → ℝ) (z : OnePoint ℝ) : ℕ∞ :=
  z.elim
    (((MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm
      (toLastVarPoly p).reverse).orderAt (Fin.snoc r 0))
    fun t ↦ p.orderAt (Fin.snoc r t)

@[simp]
theorem projOrderAt_coe {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) (t : ℝ) :
    projOrderAt p r (t : OnePoint ℝ) = p.orderAt (Fin.snoc r t) := by
  rw [projOrderAt, OnePoint.elim_some]

theorem projOrderAt_infty {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (r : Fin i → ℝ) :
    projOrderAt p r ∞ =
      ((MvPolynomial.finSuccEquiv' ℝ (Fin.last i)).symm
        (toLastVarPoly p).reverse).orderAt (Fin.snoc r 0) := by
  rw [projOrderAt, OnePoint.elim_infty]

/-! ### Sections and sectors over `R ⊆ ℝⁱ` (Section 2, `main.tex:420`) -/

/-- The section `R × θ = {(r, θ(r)) | r ∈ R} ⊆ ℝ^{i+1}` of `θ : R → ℝ`. -/
def sectionGraph {i : ℕ} (R : Set (Fin i → ℝ)) (θ : R → ℝ) : Set (Fin (i + 1) → ℝ) :=
  {x | ∃ (r : R), x = Fin.snoc r.1 (θ r)}

/-- The bounded sector `R × (θ_ℓ, θ_u) = {(r, y) | r ∈ R, θ_ℓ(r) < y < θ_u(r)}`. -/
def sectorBetween {i : ℕ} (R : Set (Fin i → ℝ)) (θ_l θ_u : R → ℝ) : Set (Fin (i + 1) → ℝ) :=
  {x | ∃ (r : R) (y : ℝ), θ_l r < y ∧ y < θ_u r ∧ x = Fin.snoc r.1 y}

/-- The lower-unbounded sector `R × (-∞, θ_u) = {(r, y) | r ∈ R, y < θ_u(r)}`. -/
def sectorBelow {i : ℕ} (R : Set (Fin i → ℝ)) (θ_u : R → ℝ) : Set (Fin (i + 1) → ℝ) :=
  {x | ∃ (r : R) (y : ℝ), y < θ_u r ∧ x = Fin.snoc r.1 y}

/-- The upper-unbounded sector `R × (θ_ℓ, +∞) = {(r, y) | r ∈ R, θ_ℓ(r) < y}`. -/
def sectorAbove {i : ℕ} (R : Set (Fin i → ℝ)) (θ_l : R → ℝ) : Set (Fin (i + 1) → ℝ) :=
  {x | ∃ (r : R) (y : ℝ), θ_l r < y ∧ x = Fin.snoc r.1 y}

/-- The full cylinder `R × ℝ = {(r, y) | r ∈ R, y ∈ ℝ}`. -/
def cylinderSet {i : ℕ} (R : Set (Fin i → ℝ)) : Set (Fin (i + 1) → ℝ) :=
  {x | ∃ (r : R) (y : ℝ), x = Fin.snoc r.1 y}

theorem mem_sectionGraph {i : ℕ} {R : Set (Fin i → ℝ)} {θ : R → ℝ} {x : Fin (i + 1) → ℝ} :
    x ∈ sectionGraph R θ ↔ ∃ r : R, x = Fin.snoc r.1 (θ r) :=
  Iff.rfl

theorem mem_sectorBetween {i : ℕ} {R : Set (Fin i → ℝ)} {θ_l θ_u : R → ℝ}
    {x : Fin (i + 1) → ℝ} :
    x ∈ sectorBetween R θ_l θ_u ↔
      ∃ (r : R) (y : ℝ), θ_l r < y ∧ y < θ_u r ∧ x = Fin.snoc r.1 y :=
  Iff.rfl

theorem mem_sectorBelow {i : ℕ} {R : Set (Fin i → ℝ)} {θ_u : R → ℝ} {x : Fin (i + 1) → ℝ} :
    x ∈ sectorBelow R θ_u ↔ ∃ (r : R) (y : ℝ), y < θ_u r ∧ x = Fin.snoc r.1 y :=
  Iff.rfl

theorem mem_sectorAbove {i : ℕ} {R : Set (Fin i → ℝ)} {θ_l : R → ℝ} {x : Fin (i + 1) → ℝ} :
    x ∈ sectorAbove R θ_l ↔ ∃ (r : R) (y : ℝ), θ_l r < y ∧ x = Fin.snoc r.1 y :=
  Iff.rfl

theorem mem_cylinderSet {i : ℕ} {R : Set (Fin i → ℝ)} {x : Fin (i + 1) → ℝ} :
    x ∈ cylinderSet R ↔ ∃ (r : R) (y : ℝ), x = Fin.snoc r.1 y :=
  Iff.rfl

theorem continuous_finSnoc {i : ℕ} :
    Continuous (fun p : (Fin i → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (i + 1) → ℝ)) := by
  refine continuous_pi fun j ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simpa only [Fin.snoc_last] using continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply k).comp continuous_fst

theorem isConnected_sectionGraph {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {θ : R → ℝ} (hθ : Continuous θ) : IsConnected (sectionGraph R θ) := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  have hcont : Continuous (fun r : R ↦ (Fin.snoc r.1 (θ r) : Fin (i + 1) → ℝ)) :=
    continuous_finSnoc.comp (continuous_subtype_val.prodMk hθ)
  have heq : sectionGraph R θ = range (fun r : R ↦ (Fin.snoc r.1 (θ r) : Fin (i + 1) → ℝ)) := by
    ext x; simp [sectionGraph, eq_comm]
  rw [heq]
  exact isConnected_range hcont

theorem isConnected_sectorBetween {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {θ_l θ_u : R → ℝ} (hl : Continuous θ_l) (hu : Continuous θ_u)
    (hlt : ∀ r : R, θ_l r < θ_u r) : IsConnected (sectorBetween R θ_l θ_u) := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  let _ : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))
  let φ : R × Ioo (0 : ℝ) 1 → Fin (i + 1) → ℝ :=
    fun p ↦ Fin.snoc p.1.1 ((1 - p.2.1) * θ_l p.1 + p.2.1 * θ_u p.1)
  have hφ : Continuous φ :=
    continuous_finSnoc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            (hl.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_snd).mul (hu.comp continuous_fst))))
  have heq : sectorBetween R θ_l θ_u = range φ := by
    ext x
    constructor
    · rintro ⟨r, y, hly, hyu, rfl⟩
      have hpos : 0 < θ_u r - θ_l r := sub_pos.mpr (hlt r)
      let t : ℝ := (y - θ_l r) / (θ_u r - θ_l r)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hly) hpos
      have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith)
      refine ⟨(r, ⟨t, ht0, ht1⟩), ?_⟩
      dsimp only [φ, t]
      congr 1
      have hne : θ_u r - θ_l r ≠ 0 := hpos.ne'
      field_simp [hne]
      ring
    · rintro ⟨⟨r, ⟨t, ht0, ht1⟩⟩, rfl⟩
      refine ⟨r, (1 - t) * θ_l r + t * θ_u r, ?_, ?_, rfl⟩
      · nlinarith [hlt r]
      · nlinarith [hlt r]
  rw [heq]
  exact isConnected_range hφ

theorem isConnected_sectorBelow {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {θ_u : R → ℝ} (hu : Continuous θ_u) : IsConnected (sectorBelow R θ_u) := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  let _ : ConnectedSpace (Ioi (0 : ℝ)) :=
    isConnected_iff_connectedSpace.mp isConnected_Ioi
  let φ : R × Ioi (0 : ℝ) → Fin (i + 1) → ℝ :=
    fun p ↦ Fin.snoc p.1.1 (θ_u p.1 - p.2.1)
  have hφ : Continuous φ :=
    continuous_finSnoc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((hu.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)))
  have heq : sectorBelow R θ_u = range φ := by
    ext x
    constructor
    · rintro ⟨r, y, hyu, rfl⟩
      refine ⟨(r, ⟨θ_u r - y, sub_pos.mpr hyu⟩), ?_⟩
      dsimp only [φ]
      congr 1
      ring
    · rintro ⟨⟨r, ⟨t, ht⟩⟩, rfl⟩
      exact ⟨r, θ_u r - t, by linarith [mem_Ioi.mp ht], rfl⟩
  rw [heq]
  exact isConnected_range hφ

theorem isConnected_sectorAbove {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {θ_l : R → ℝ} (hl : Continuous θ_l) : IsConnected (sectorAbove R θ_l) := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  let _ : ConnectedSpace (Ioi (0 : ℝ)) :=
    isConnected_iff_connectedSpace.mp isConnected_Ioi
  let φ : R × Ioi (0 : ℝ) → Fin (i + 1) → ℝ :=
    fun p ↦ Fin.snoc p.1.1 (θ_l p.1 + p.2.1)
  have hφ : Continuous φ :=
    continuous_finSnoc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((hl.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)))
  have heq : sectorAbove R θ_l = range φ := by
    ext x
    constructor
    · rintro ⟨r, y, hly, rfl⟩
      refine ⟨(r, ⟨y - θ_l r, sub_pos.mpr hly⟩), ?_⟩
      dsimp only [φ]
      congr 1
      ring
    · rintro ⟨⟨r, ⟨t, ht⟩⟩, rfl⟩
      exact ⟨r, θ_l r + t, by linarith [mem_Ioi.mp ht], rfl⟩
  rw [heq]
  exact isConnected_range hφ

theorem isConnected_cylinderSet {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsConnected R) :
    IsConnected (cylinderSet R) := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  let φ : R × ℝ → Fin (i + 1) → ℝ := fun p ↦ Fin.snoc p.1.1 p.2
  have hφ : Continuous φ :=
    continuous_finSnoc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have heq : cylinderSet R = range φ := by
    ext x
    constructor
    · rintro ⟨r, y, rfl⟩; exact ⟨(r, y), rfl⟩
    · rintro ⟨⟨r, y⟩, rfl⟩; exact ⟨r, y, rfl⟩
  rw [heq]
  exact isConnected_range hφ

/-! ### Intrinsic analyticity into `OnePoint ℝ` -/

/-- A function `θ : ℝⁱ → ℙ` is intrinsically real-analytic on a `d`-dimensional analytic
submanifold `S ⊆ ℝⁱ` if it is continuous on `S` and its local expression in the standard
charts (`OnePoint.affineChart` off `∞`, `OnePoint.invChart` at `∞`) is real-analytic in some
analytic chart of `S` around every point of `S`. -/
def AnalyticProjOnSubmanifold {n : ℕ} (d : ℕ) (θ : (Fin n → ℝ) → OnePoint ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  ContinuousOn θ S ∧
  ∀ x ∈ S, ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), x ∈ e.source ∧
    TauCeti.IsAnalyticChart d S e ∧
    (θ x ≠ ∞ → AnalyticAt ℝ (fun u ↦ OnePoint.affineChart (θ (e.symm
      (TauCeti.firstCoords ℝ d n u)))) (TauCeti.firstCoords ℝ n d (e x))) ∧
    (θ x = ∞ → AnalyticAt ℝ (fun u ↦ OnePoint.invChart (θ (e.symm
      (TauCeti.firstCoords ℝ d n u)))) (TauCeti.firstCoords ℝ n d (e x)))

theorem AnalyticProjOnSubmanifold.mk {n d : ℕ} {θ : (Fin n → ℝ) → OnePoint ℝ}
    {S : Set (Fin n → ℝ)} (hcont : ContinuousOn θ S)
    (hchart : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), x ∈ e.source ∧
      TauCeti.IsAnalyticChart d S e ∧
      (θ x ≠ ∞ → AnalyticAt ℝ (fun u ↦ OnePoint.affineChart (θ (e.symm
        (TauCeti.firstCoords ℝ d n u)))) (TauCeti.firstCoords ℝ n d (e x))) ∧
      (θ x = ∞ → AnalyticAt ℝ (fun u ↦ OnePoint.invChart (θ (e.symm
        (TauCeti.firstCoords ℝ d n u)))) (TauCeti.firstCoords ℝ n d (e x)))) :
    AnalyticProjOnSubmanifold d θ S :=
  ⟨hcont, hchart⟩

theorem AnalyticProjOnSubmanifold.continuousOn {n d : ℕ} {θ : (Fin n → ℝ) → OnePoint ℝ}
    {S : Set (Fin n → ℝ)} (h : AnalyticProjOnSubmanifold d θ S) : ContinuousOn θ S :=
  h.1

theorem AnalyticProjOnSubmanifold.exists_chart {n d : ℕ} {θ : (Fin n → ℝ) → OnePoint ℝ}
    {S : Set (Fin n → ℝ)} (h : AnalyticProjOnSubmanifold d θ S) {x : Fin n → ℝ} (hx : x ∈ S) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), x ∈ e.source ∧
      TauCeti.IsAnalyticChart d S e ∧
      (θ x ≠ ∞ → AnalyticAt ℝ (fun u ↦ OnePoint.affineChart (θ (e.symm
        (TauCeti.firstCoords ℝ d n u)))) (TauCeti.firstCoords ℝ n d (e x))) ∧
      (θ x = ∞ → AnalyticAt ℝ (fun u ↦ OnePoint.invChart (θ (e.symm
        (TauCeti.firstCoords ℝ d n u)))) (TauCeti.firstCoords ℝ n d (e x))) :=
  h.2 x hx

theorem AnalyticProjOnSubmanifold.congr {n d : ℕ} {θ₁ θ₂ : (Fin n → ℝ) → OnePoint ℝ}
    {S : Set (Fin n → ℝ)} (h : AnalyticProjOnSubmanifold d θ₁ S) (heq : EqOn θ₁ θ₂ S) :
    AnalyticProjOnSubmanifold d θ₂ S := by
  refine ⟨h.1.congr heq.symm, fun x hx ↦ ?_⟩
  obtain ⟨e, hxe, he, hfin, hinf⟩ := h.2 x hx
  refine ⟨e, hxe, he, fun hne ↦ ?_, fun hinf2 ↦ ?_⟩
  · refine (hfin (by rwa [heq hx])).congr ?_
    filter_upwards [he.eventually_symm_firstCoords_mem hxe hx] with u hu
    rw [heq hu.2]
  · refine (hinf (by rwa [heq hx])).congr ?_
    filter_upwards [he.eventually_symm_firstCoords_mem hxe hx] with u hu
    rw [heq hu.2]

/-! ### Delineability (`def:delineability`) and Projective Delineability (`def:pdel`) -/

/-- Witness data for **Definition `def:delineability`** (McCallum 1998, Section 2):
continuous strictly ordered real root functions `θ₁ < ⋯ < θ_k : R → ℝ` exhausting the real
roots of `p(r, x_{i+1})` with constant positive multiplicities `m₁, ..., m_k`. -/
structure RealDelineation {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (R : Set (Fin i → ℝ)) where
  /-- Number of real root functions over `R`. -/
  count : ℕ
  /-- The ordered real root functions `θ₁, ..., θ_k : R → ℝ`. -/
  root : Fin count → R → ℝ
  /-- Each real root function is continuous on `R`. -/
  continuous_root (j : Fin count) : Continuous (root j)
  /-- At every `r ∈ R`, `θ₁(r) < ⋯ < θ_k(r)`. -/
  strictMono_root (r : R) : StrictMono fun j ↦ root j r
  /-- Constant positive multiplicities `m₁, ..., m_k ∈ ℕ_{>0}`. -/
  multiplicity : Fin count → ℕ
  /-- Every multiplicity is positive. -/
  multiplicity_pos (j : Fin count) : 0 < multiplicity j
  /-- For every `r ∈ R`, the real roots of `p(r, x_{i+1})` are `{θ₁(r), ..., θ_k(r)}`. -/
  isRoot_iff (r : R) (t : ℝ) : (fiberPoly p r).IsRoot t ↔ ∃ j, root j r = t
  /-- For every `r ∈ R` and `j`, the root multiplicity of `θ_j(r)` in `p(r, x_{i+1})` is `m_j`. -/
  rootMultiplicity_root (r : R) (j : Fin count) :
    (fiberPoly p r).rootMultiplicity (root j r) = multiplicity j

/-- A polynomial with a `RealDelineation` over `R` is nowhere nullified on `R`. -/
theorem RealDelineation.not_isNullified {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} (D : RealDelineation p R) (r : R) : ¬IsNullified p r := by
  intro hnull
  have hall : ∀ t : ℝ, ∃ j : Fin D.count, D.root j r = t := fun t ↦
    (D.isRoot_iff r t).mp (by simp [IsNullified] at hnull; simp [hnull])
  have hsurj : Surjective (fun j : Fin D.count ↦ D.root j r) := fun t ↦ hall t
  exact (Set.infinite_univ (α := ℝ)) (Set.finite_range _ |> fun hf ↦ by
    rwa [hsurj.range_eq] at hf)

/-- Over a nonempty base `R`, a `RealDelineation` of `p` is unique. -/
theorem RealDelineation.subsingleton_of_nonempty {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} (hR : R.Nonempty) : Subsingleton (RealDelineation p R) := by
  let _ : Nonempty R := hR.to_subtype
  refine ⟨fun D₁ D₂ ↦ ?_⟩
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have hrange (r : R) : range (fun j ↦ D₁.root j r) = range (fun j ↦ D₂.root j r) := by
    ext t; simp [← D₁.isRoot_iff r t, ← D₂.isRoot_iff r t]
  have hcount : D₁.count = D₂.count := by
    have h := congrArg (fun s : Set ℝ ↦ Nat.card s) (hrange r₀)
    simp only [Nat.card_range_of_injective (D₁.strictMono_root r₀).injective,
      Nat.card_range_of_injective (D₂.strictMono_root r₀).injective,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact h
  revert hrange hcount
  cases D₁ with
  | mk c₁ θ₁ _ hs₁ m₁ _ _ hm₁ =>
    cases D₂ with
    | mk c₂ θ₂ _ hs₂ m₂ _ _ hm₂ =>
      rintro hrange (rfl : c₁ = c₂)
      have hθ : θ₁ = θ₂ := funext fun j ↦ funext fun r ↦
        congrFun (((hs₁ r).range_inj_of_wellFoundedLT (hs₂ r)).mp (hrange r)) j
      subst hθ
      have hm : m₁ = m₂ := funext fun j ↦ (hm₁ r₀ j).symm.trans (hm₂ r₀ j)
      subst hm
      rfl

/-- **Definition `def:delineability`** (Delineability, Section 2): `p` is delineable on `R`. -/
def IsDelineable {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (R : Set (Fin i → ℝ)) : Prop :=
  Nonempty (RealDelineation p R)

/-- `θ : R → ℝ` is a real root function of `p` on `R` (Definition `def:delineability`). -/
def IsRealRootFn {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (R : Set (Fin i → ℝ))
    (θ : R → ℝ) : Prop :=
  ∃ D : RealDelineation p R, ∃ j : Fin D.count, D.root j = θ

/-- **Definition `def:delineability`** (Analytic delineability, Section 2):
`R` is a connected `d`-dimensional analytic submanifold of `ℝⁱ` and `p` admits a
`RealDelineation` whose real root functions are intrinsically analytic on `R`. -/
def IsAnalyticDelineable {i : ℕ} (d : ℕ) (p : MvPolynomial (Fin (i + 1)) ℝ)
    (R : Set (Fin i → ℝ)) : Prop :=
  TauCeti.IsAnalyticSubmanifold d R ∧ IsConnected R ∧
  ∃ D : RealDelineation p R, ∀ j : Fin D.count,
    ∃ f : (Fin i → ℝ) → ℝ, TauCeti.AnalyticOnSubmanifold d f R ∧ ∀ r : R, f r = D.root j r

/-- Witness data for **Definition `def:pdel`** (Projective Delineability, Michel et al. 2024
Defn. 11, Section 3): continuous pairwise-distinct projective root functions
`θ₁, ..., θ_k : R → ℙ` exhausting the projective roots of `p(r, x_{i+1})` w.r.t.
`deg_{x_{i+1}}(p)` with constant positive multiplicities. -/
structure ProjDelineation {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ)
    (R : Set (Fin i → ℝ)) where
  /-- Number of projective root functions over `R`. -/
  count : ℕ
  /-- The projective root functions `θ₁, ..., θ_k : R → ℙ`. -/
  root : Fin count → R → OnePoint ℝ
  /-- Each projective root function is continuous on `R`. -/
  continuous_root (j : Fin count) : Continuous (root j)
  /-- At every `r ∈ R`, the values `θ₁(r), ..., θ_k(r)` are pairwise distinct. -/
  injective_root (r : R) : Function.Injective fun j ↦ root j r
  /-- Constant positive multiplicities `m₁, ..., m_k ∈ ℕ_{>0}`. -/
  multiplicity : Fin count → ℕ
  /-- Every multiplicity is positive. -/
  multiplicity_pos (j : Fin count) : 0 < multiplicity j
  /-- For every `r ∈ R`, the projective roots of `p(r, x_{i+1})` w.r.t. `deg_{x_{i+1}}(p)` are
  `{θ₁(r), ..., θ_k(r)}`. -/
  isProjRoot_iff (r : R) (z : OnePoint ℝ) :
    IsProjRoot (degLast p) (fiberPoly p r) z ↔ ∃ j, root j r = z
  /-- For every `r ∈ R` and `j`, the projective root multiplicity of `θ_j(r)` w.r.t.
  `deg_{x_{i+1}}(p)` is `m_j`. -/
  projRootMultiplicity_root (r : R) (j : Fin count) :
    projRootMultiplicity (degLast p) (fiberPoly p r) (root j r) = multiplicity j

/-- A polynomial with a `ProjDelineation` over `R` is nowhere nullified on `R`. -/
theorem ProjDelineation.not_isNullified {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} (D : ProjDelineation p R) (r : R) : ¬IsNullified p r := by
  intro hnull
  have hall : ∀ z : OnePoint ℝ, ∃ j : Fin D.count, D.root j r = z := fun z ↦
    (D.isProjRoot_iff r z).mp (by simp [IsNullified] at hnull; simp [hnull])
  have hsurj : Surjective (fun j : Fin D.count ↦ D.root j r) := fun z ↦ hall z
  have hinf : (Set.univ : Set (OnePoint ℝ)).Infinite :=
    Set.infinite_univ_iff.mpr (Infinite.of_injective ((↑) : ℝ → OnePoint ℝ) OnePoint.coe_injective)
  exact hinf (Set.finite_range _ |> fun hf ↦ by rwa [hsurj.range_eq] at hf)

/-- **Definition `def:pdel`** (Projective Delineability, Section 3):
`p` is projectively delineable on `R`. -/
def IsProjectivelyDelineable {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ)
    (R : Set (Fin i → ℝ)) : Prop :=
  Nonempty (ProjDelineation p R)

/-- `θ : R → ℙ` is a projective root function of `p` on `R` (Definition `def:pdel`). -/
def IsProjRootFn {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℝ) (R : Set (Fin i → ℝ))
    (θ : R → OnePoint ℝ) : Prop :=
  ∃ D : ProjDelineation p R, ∃ j : Fin D.count, D.root j = θ

/-- On a connected base `R`, any two `ProjDelineation`s of `p` have the exact same set of
projective root functions. -/
theorem ProjDelineation.exists_root_eq_of_isConnected {i : ℕ}
    {p : MvPolynomial (Fin (i + 1)) ℝ} {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    (D₁ D₂ : ProjDelineation p R) (j₁ : Fin D₁.count) :
    ∃ j₂ : Fin D₂.count, D₂.root j₂ = D₁.root j₁ := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  obtain ⟨r₀, hr₀⟩ := hR.nonempty
  let r₀' : R := ⟨r₀, hr₀⟩
  obtain ⟨j₂, hj₂⟩ := (D₂.isProjRoot_iff r₀' (D₁.root j₁ r₀')).mp
    ((D₁.isProjRoot_iff r₀' (D₁.root j₁ r₀')).mpr ⟨j₁, rfl⟩)
  refine ⟨j₂, ?_⟩
  set S : Set R := {r | D₂.root j₂ r = D₁.root j₁ r}
  have hS_closed : IsClosed S := isClosed_eq (D₂.continuous_root j₂) (D₁.continuous_root j₁)
  have hcompl_eq : Sᶜ = ⋃ (k : Fin D₂.count) (_ : k ≠ j₂), {r | D₂.root k r = D₁.root j₁ r} := by
    ext r
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, S]
    constructor
    · intro hne
      obtain ⟨k, hk⟩ := (D₂.isProjRoot_iff r (D₁.root j₁ r)).mp
        ((D₁.isProjRoot_iff r (D₁.root j₁ r)).mpr ⟨j₁, rfl⟩)
      exact ⟨k, fun heq ↦ hne (heq ▸ hk), hk⟩
    · rintro ⟨k, hkne, hk⟩ heq
      exact hkne (D₂.injective_root r (hk.trans heq.symm))
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff, hcompl_eq]
    exact isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦
      isClosed_eq (D₂.continuous_root k) (D₁.continuous_root j₁)
  have hS_univ : S = univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hempty | huniv
    · exact absurd (hempty ▸ hj₂ : r₀' ∈ (∅ : Set R)) (notMem_empty r₀')
    · exact huniv
  ext r
  exact Set.eq_univ_iff_forall.mp hS_univ r

/-- **Definition `def:pdel`** (Analytic Projective Delineability, Section 3):
`R` is a connected `d`-dimensional analytic submanifold of `ℝⁱ` and `p` admits a
`ProjDelineation` whose projective root functions are intrinsically analytic on `R`. -/
def IsAnalyticProjectivelyDelineable {i : ℕ} (d : ℕ) (p : MvPolynomial (Fin (i + 1)) ℝ)
    (R : Set (Fin i → ℝ)) : Prop :=
  TauCeti.IsAnalyticSubmanifold d R ∧ IsConnected R ∧
  ∃ D : ProjDelineation p R, ∀ j : Fin D.count,
    ∃ f : (Fin i → ℝ) → OnePoint ℝ, AnalyticProjOnSubmanifold d f R ∧ ∀ r : R, f r = D.root j r

theorem IsAnalyticDelineable.isDelineable {i d : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} (h : IsAnalyticDelineable d p R) : IsDelineable p R :=
  let ⟨_, _, D, _⟩ := h; ⟨D⟩

theorem IsAnalyticProjectivelyDelineable.isProjectivelyDelineable {i d : ℕ}
    {p : MvPolynomial (Fin (i + 1)) ℝ} {R : Set (Fin i → ℝ)}
    (h : IsAnalyticProjectivelyDelineable d p R) : IsProjectivelyDelineable p R :=
  let ⟨_, _, D, _⟩ := h; ⟨D⟩

theorem isDelineable_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {R : Set (Fin i → ℝ)} :
    IsDelineable p R ↔ Nonempty (RealDelineation p R) :=
  Iff.rfl

theorem isRealRootFn_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {R : Set (Fin i → ℝ)}
    {θ : R → ℝ} :
    IsRealRootFn p R θ ↔ ∃ D : RealDelineation p R, ∃ j : Fin D.count, D.root j = θ :=
  Iff.rfl

theorem isAnalyticDelineable_iff {i d : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} :
    IsAnalyticDelineable d p R ↔
      TauCeti.IsAnalyticSubmanifold d R ∧ IsConnected R ∧
      ∃ D : RealDelineation p R, ∀ j : Fin D.count,
        ∃ f : (Fin i → ℝ) → ℝ, TauCeti.AnalyticOnSubmanifold d f R ∧ ∀ r : R, f r = D.root j r :=
  Iff.rfl

theorem isProjectivelyDelineable_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} :
    IsProjectivelyDelineable p R ↔ Nonempty (ProjDelineation p R) :=
  Iff.rfl

theorem isProjRootFn_iff {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ} {R : Set (Fin i → ℝ)}
    {θ : R → OnePoint ℝ} :
    IsProjRootFn p R θ ↔ ∃ D : ProjDelineation p R, ∃ j : Fin D.count, D.root j = θ :=
  Iff.rfl

theorem isAnalyticProjectivelyDelineable_iff {i d : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} :
    IsAnalyticProjectivelyDelineable d p R ↔
      TauCeti.IsAnalyticSubmanifold d R ∧ IsConnected R ∧
      ∃ D : ProjDelineation p R, ∀ j : Fin D.count,
        ∃ f : (Fin i → ℝ) → OnePoint ℝ, AnalyticProjOnSubmanifold d f R ∧
          ∀ r : R, f r = D.root j r :=
  Iff.rfl

theorem IsRealRootFn.continuous {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} {θ : R → ℝ} (hθ : IsRealRootFn p R θ) : Continuous θ := by
  obtain ⟨D, j, rfl⟩ := hθ
  exact D.continuous_root j

theorem IsProjRootFn.continuous {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {R : Set (Fin i → ℝ)} {θ : R → OnePoint ℝ} (hθ : IsProjRootFn p R θ) : Continuous θ := by
  obtain ⟨D, j, rfl⟩ := hθ
  exact D.continuous_root j

end Papers.arxiv_2508_00512
