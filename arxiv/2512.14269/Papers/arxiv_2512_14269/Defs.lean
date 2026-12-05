module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Promies, Jasper Nalbach, Erika
   Ábrahám, Paul Wagner, "More is Less: Adding Polynomials for Faster Explanations in NLSAT",
   arXiv:2512.14269, https://arxiv.org/abs/2512.14269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Geometry.RealAlgebraic.OrderInvariant

/-!
# Preliminaries for Under-Approximating Single Cell Construction in NLSAT

This module formalizes Section 2 (`sec:prelimiaries` and `sec:scc`) of Promies, Nalbach, Ábrahám,
and Wagner, *More is Less: Adding Polynomials for Faster Explanations in NLSAT*
(`arXiv:2512.14269`).

## Main definitions

* `Papers.arxiv_2512_14269.Poly`: rational multivariate polynomials `ℚ[x₁, …, xᵢ]`.
* `Papers.arxiv_2512_14269.toUnivPoly`: univariate view in the top variable `xⱼ`.
* `Papers.arxiv_2512_14269.realRoots`, `IsNullified`, `IndexedRootExpr`, `irExp`: real roots
  over a lower-dimensional sample point, nullification, and indexed root expressions
  `root_{xⱼ}[p, k]`.
* `Papers.arxiv_2512_14269.polyResultant`, `polyDiscriminant`, `polyDiscr`: resultants and
  discriminants in the top variable.
* `Papers.arxiv_2512_14269.Constraint`, `QFNRAFormula`, `ExtendedConstraint`: QF-NRA constraints,
  Boolean combinations, and extended constraints.
* `Papers.arxiv_2512_14269.IsCell`, `SymbolicInterval`, `SymbolicCell`, `IsSCCSolution`:
  cells, locally cylindrical symbolic cells, sign-invariance, and Single Cell Construction
  (Definition 1).
* `Papers.arxiv_2512_14269.IsDelineableOn`: Collins delineability (Definition 2).
* `Papers.arxiv_2512_14269.polyOrder`, `IsOrderInvariantOn`: McCallum order of vanishing and
  order-invariance (Definition 3).

## Main results

* `Papers.arxiv_2512_14269.isNullified_iff_substLower_eq_zero` and
  `Papers.arxiv_2512_14269.isAlgebraic_of_mem_realRoots`: characterization of nullification and
  algebraicity of real roots over algebraic sample points.
* `Papers.arxiv_2512_14269.evalReal_polyResultant_eq_zero_of_common_root` and
  `Papers.arxiv_2512_14269.degreeOf_polyResultant_le`: common-root vanishing and Sylvester
  coordinatewise degree bound `dₙ eₖ + dₖ eₙ` for resultants.
* `Papers.arxiv_2512_14269.le_polyOrder_iff_pderiv`: equivalence between `polyOrder` (backed by
  `MvPolynomial.orderAt`) and the partial-derivative definition of order-invariance.
-/

public section

open MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### Multivariate Polynomials, Levels, and Evaluation -/

/-- Multivariate polynomials `ℚ[x₁, …, xᵢ]` in `i` ordered variables. -/
public abbrev Poly (i : ℕ) : Type := MvPolynomial (Fin i) ℚ

/-- Inclusion `ℚ[x₁, …, xⱼ] →ₐ[ℚ] ℚ[x₁, …, xᵢ]` for `j ≤ i`. -/
noncomputable def embedPoly {j i : ℕ} (h : j ≤ i) : Poly j →ₐ[ℚ] Poly i :=
  MvPolynomial.rename (Fin.castLE h)

/-- Univariate view `ℚ[x₁, …, xⱼ₊₁] ≃ₐ[ℚ] (ℚ[x₁, …, xⱼ])[X]` in the largest variable `xⱼ₊₁`. -/
noncomputable def toUnivPoly (j : ℕ) : Poly (j + 1) ≃ₐ[ℚ] Polynomial (Poly j) :=
  MvPolynomial.finSuccEquiv' ℚ (Fin.last j)

/-- Degree `deg_{xⱼ₊₁}[p]` of `p ∈ ℚ[x₁, …, xⱼ₊₁]` in its largest variable `xⱼ₊₁`. -/
noncomputable def degInLast {j : ℕ} (p : Poly (j + 1)) : ℕ :=
  (toUnivPoly j p).natDegree

/-- Leading coefficient `ldcf_{xⱼ₊₁}[p]` of `p ∈ ℚ[x₁, …, xⱼ₊₁]` with respect to `xⱼ₊₁`. -/
noncomputable def ldcfInLast {j : ℕ} (p : Poly (j + 1)) : Poly j :=
  (toUnivPoly j p).leadingCoeff

/-- The finite set of coefficients `coeff_{xⱼ₊₁}[p] ⊂ ℚ[x₁, …, xⱼ]` of `p` in `xⱼ₊₁`. -/
noncomputable def coeffsInLast {j : ℕ} (p : Poly (j + 1)) : Finset (Poly j) := by
  classical
  exact (Finset.range (degInLast p + 1)).image (toUnivPoly j p).coeff

/-- Map a rational polynomial `p ∈ ℚ[x₁, …, xᵢ]` into `ℝ[x₁, …, xᵢ]`. -/
noncomputable def polyToReal {i : ℕ} (p : Poly i) : MvPolynomial (Fin i) ℝ :=
  MvPolynomial.map (algebraMap ℚ ℝ) p

/-- Evaluate `p ∈ ℚ[x₁, …, xᵢ]` at a real point `r ∈ ℝⁱ`. -/
noncomputable def evalReal {i : ℕ} (p : Poly i) (r : Fin i → ℝ) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) r p

/-- Prefix projection `r_{[j]} = (r₁, …, rⱼ) ∈ ℝʲ` of a point `r ∈ ℝⁱ` for `j ≤ i`. -/
def prefixVec {j i : ℕ} (h : j ≤ i) (r : Fin i → ℝ) : Fin j → ℝ :=
  fun k ↦ r (Fin.castLE h k)

/-- Substitute `r ∈ ℝʲ` for `(x₁, …, xⱼ)` in `p ∈ ℚ[x₁, …, xⱼ₊₁]` to obtain `p(r, xⱼ₊₁) ∈ ℝ[X]`. -/
noncomputable def substLower {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) : ℝ[X] :=
  (toUnivPoly j p).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r)

/-- Predicate asserting that `p ∈ ℚ[x₁, …, xⱼ₊₁]` genuinely depends on `xⱼ₊₁`, i.e., belongs to
`ℚ[x₁, …, xⱼ₊₁] \ ℚ[x₁, …, xⱼ]`. -/
def IsTopLevel {j : ℕ} (p : Poly (j + 1)) : Prop :=
  0 < degInLast p

/-- `toUnivPoly j` maps constants `C q` to `Polynomial.C (MvPolynomial.C q)`. -/
@[simp]
theorem toUnivPoly_C {j : ℕ} (q : ℚ) :
    toUnivPoly j (MvPolynomial.C q) = Polynomial.C (MvPolynomial.C q) :=
  MvPolynomial.finSuccEquiv'_C (Fin.last j) q

/-- `toUnivPoly j` maps the top variable `X (Fin.last j)` to `Polynomial.X`. -/
@[simp]
theorem toUnivPoly_X_last {j : ℕ} :
    toUnivPoly j (MvPolynomial.X (Fin.last j)) = Polynomial.X :=
  MvPolynomial.finSuccEquiv'_X_self (Fin.last j)

/-- `toUnivPoly j` maps lower variables `X k.castSucc` to `Polynomial.C (X k)`. -/
@[simp]
theorem toUnivPoly_X_castSucc {j : ℕ} (k : Fin j) :
    toUnivPoly j (MvPolynomial.X k.castSucc) = Polynomial.C (MvPolynomial.X k) := by
  have hcast : k.castSucc = (Fin.last j).succAbove k := by simp [Fin.succAbove_last]
  rw [hcast, toUnivPoly, MvPolynomial.finSuccEquiv'_X_succAbove]

/-- `polyToReal p` equals `MvPolynomial.map (algebraMap ℚ ℝ) p`. -/
theorem polyToReal_eq_map {i : ℕ} (p : Poly i) :
    polyToReal p = MvPolynomial.map (algebraMap ℚ ℝ) p := (rfl)

/-- `polyToReal` maps `0` to `0`. -/
@[simp]
theorem polyToReal_zero {i : ℕ} : polyToReal (0 : Poly i) = 0 :=
  map_zero _

/-- `polyToReal` maps `MvPolynomial.C q` to `MvPolynomial.C (algebraMap ℚ ℝ q)`. -/
@[simp]
theorem polyToReal_C {i : ℕ} (q : ℚ) :
    polyToReal (MvPolynomial.C q : Poly i) = MvPolynomial.C (algebraMap ℚ ℝ q) :=
  MvPolynomial.map_C _ _

/-- `polyToReal` maps `MvPolynomial.X k` to `MvPolynomial.X k`. -/
@[simp]
theorem polyToReal_X {i : ℕ} (k : Fin i) :
    polyToReal (MvPolynomial.X k : Poly i) = MvPolynomial.X k :=
  MvPolynomial.map_X _ _

/-- `polyToReal` preserves multiplication. -/
@[simp]
theorem polyToReal_mul {i : ℕ} (p q : Poly i) :
    polyToReal (p * q) = polyToReal p * polyToReal q :=
  map_mul _ _ _

/-- `polyToReal` preserves addition. -/
@[simp]
theorem polyToReal_add {i : ℕ} (p q : Poly i) :
    polyToReal (p + q) = polyToReal p + polyToReal q :=
  map_add _ _ _

/-- The `k`-th coefficient of `substLower p r` is `evalReal ((toUnivPoly j p).coeff k) r`. -/
theorem coeff_substLower {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) (k : ℕ) :
    (substLower p r).coeff k = evalReal ((toUnivPoly j p).coeff k) r := by
  simp [substLower, Polynomial.coeff_map, evalReal]

/-- Mapping `toUnivPoly j p` along any ring homomorphism into `ℝ` agreeing with `evalReal · r`
recovers `substLower p r`. -/
theorem map_toUnivPoly_eq_substLower {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ)
    (φ : Poly j →+* ℝ) (hφ : ∀ q, φ q = evalReal q r) :
    (toUnivPoly j p).map φ = substLower p r := by
  ext k
  rw [Polynomial.coeff_map, hφ, coeff_substLower]

/-- Coefficients above `degInLast p` vanish. -/
theorem coeff_toUnivPoly_eq_zero_of_lt {j : ℕ} (p : Poly (j + 1)) {k : ℕ} (hk : degInLast p < k) :
    (toUnivPoly j p).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt hk

/-- Characterization of membership in `coeffsInLast p`. -/
theorem mem_coeffsInLast_iff {j : ℕ} {p : Poly (j + 1)} {c : Poly j} :
    c ∈ coeffsInLast p ↔ ∃ k ≤ degInLast p, (toUnivPoly j p).coeff k = c := by
  classical
  simp [coeffsInLast]

/-- Mapping `toUnivPoly j p` along an injective ring homomorphism preserves `natDegree = degInLast`.
-/
theorem natDegree_map_toUnivPoly_of_injective {j : ℕ} {S : Type*} [Semiring S] {φ : Poly j →+* S}
    (hφ : Function.Injective φ) (p : Poly (j + 1)) :
    ((toUnivPoly j p).map φ).natDegree = degInLast p :=
  Polynomial.natDegree_map_eq_of_injective hφ _

/-- `degInLast p` equals `(toUnivPoly j p).natDegree`. -/
theorem natDegree_toUnivPoly {j : ℕ} (p : Poly (j + 1)) :
    (toUnivPoly j p).natDegree = degInLast p := (rfl)

/-- `ldcfInLast p` equals `(toUnivPoly j p).leadingCoeff`. -/
theorem ldcfInLast_eq_leadingCoeff {j : ℕ} (p : Poly (j + 1)) :
    ldcfInLast p = (toUnivPoly j p).leadingCoeff := (rfl)

/-- `ldcfInLast p` equals `(toUnivPoly j p).coeff (degInLast p)`. -/
theorem ldcfInLast_eq_coeff {j : ℕ} (p : Poly (j + 1)) :
    ldcfInLast p = (toUnivPoly j p).coeff (degInLast p) := (rfl)

/-- `substLower p r` equals `(toUnivPoly j p).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r)`. -/
theorem substLower_eq_map {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) :
    substLower p r = (toUnivPoly j p).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r) := (rfl)

/-- `IsTopLevel p` holds iff `0 < degInLast p`. -/
theorem isTopLevel_iff {j : ℕ} {p : Poly (j + 1)} : IsTopLevel p ↔ 0 < degInLast p := Iff.rfl

/-- Evaluation of `p` at `r` agrees with `MvPolynomial.eval₂ (algebraMap ℚ ℝ) r p`. -/
theorem evalReal_eq_eval₂ {i : ℕ} (p : Poly i) (r : Fin i → ℝ) :
    evalReal p r = MvPolynomial.eval₂ (algebraMap ℚ ℝ) r p := (rfl)

/-- Evaluation of `0` at `r` is `0`. -/
@[simp]
theorem evalReal_zero {i : ℕ} (r : Fin i → ℝ) : evalReal (0 : Poly i) r = 0 := by
  simp [evalReal]

/-- Evaluation of `1` at `r` is `1`. -/
@[simp]
theorem evalReal_one {i : ℕ} (r : Fin i → ℝ) : evalReal (1 : Poly i) r = 1 := by
  simp [evalReal]

/-- Evaluation of `C q` at `r` is `(q : ℝ)`. -/
@[simp]
theorem evalReal_C {i : ℕ} (q : ℚ) (r : Fin i → ℝ) :
    evalReal (MvPolynomial.C q : Poly i) r = (q : ℝ) := by
  simp [evalReal]

/-- Evaluation of `X k` at `r` is `r k`. -/
@[simp]
theorem evalReal_X {i : ℕ} (k : Fin i) (r : Fin i → ℝ) :
    evalReal (MvPolynomial.X k : Poly i) r = r k := by
  simp [evalReal]

/-- Evaluation preserves addition. -/
@[simp]
theorem evalReal_add {i : ℕ} (p q : Poly i) (r : Fin i → ℝ) :
    evalReal (p + q) r = evalReal p r + evalReal q r := by
  simp [evalReal]

/-- Evaluation preserves subtraction. -/
@[simp]
theorem evalReal_sub {i : ℕ} (p q : Poly i) (r : Fin i → ℝ) :
    evalReal (p - q) r = evalReal p r - evalReal q r :=
  map_sub (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r) p q

/-- Evaluation preserves negation. -/
@[simp]
theorem evalReal_neg {i : ℕ} (p : Poly i) (r : Fin i → ℝ) :
    evalReal (-p) r = -evalReal p r :=
  map_neg (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r) p

/-- Evaluation preserves multiplication. -/
@[simp]
theorem evalReal_mul {i : ℕ} (p q : Poly i) (r : Fin i → ℝ) :
    evalReal (p * q) r = evalReal p r * evalReal q r := by
  simp [evalReal]

/-- Evaluation preserves natural powers. -/
@[simp]
theorem evalReal_pow {i : ℕ} (p : Poly i) (n : ℕ) (r : Fin i → ℝ) :
    evalReal (p ^ n) r = evalReal p r ^ n := by
  simp [evalReal]

/-- Evaluation preserves finite sums. -/
theorem evalReal_sum {i : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly i) (r : Fin i → ℝ) :
    evalReal (∑ k ∈ s, f k) r = ∑ k ∈ s, evalReal (f k) r := by
  simp [evalReal]

/-- Evaluation of `p` at `r` agrees with evaluating `polyToReal p` at `r`. -/
theorem evalReal_eq_eval_polyToReal {i : ℕ} (p : Poly i) (r : Fin i → ℝ) :
    evalReal p r = MvPolynomial.eval r (polyToReal p) := by
  simp [evalReal, polyToReal, MvPolynomial.eval_map]

/-- Evaluation of a rational polynomial on `ℝⁱ` is continuous. -/
@[fun_prop]
theorem continuous_evalReal {i : ℕ} (p : Poly i) : Continuous (evalReal p) := by
  simpa only [funext (evalReal_eq_eval_polyToReal p)] using
    MvPolynomial.continuous_eval (polyToReal p)

/-- Evaluating an embedded polynomial `embedPoly h p` at `r` evaluates `p` at the prefix `r_{[j]}`.
-/
theorem evalReal_embedPoly {j i : ℕ} (h : j ≤ i) (p : Poly j) (r : Fin i → ℝ) :
    evalReal (embedPoly h p) r = evalReal p (prefixVec h r) := by
  simp [evalReal, embedPoly, MvPolynomial.eval₂_rename]
  rfl

/-- `prefixVec` at `h : i ≤ i` is the identity. -/
@[simp]
theorem prefixVec_refl {i : ℕ} (r : Fin i → ℝ) : prefixVec le_rfl r = r := by
  ext k
  rfl

/-- `prefixVec (Nat.le_succ j) z` equals `Fin.init z`. -/
theorem prefixVec_succ_eq_init {j : ℕ} (z : Fin (j + 1) → ℝ) :
    prefixVec (Nat.le_succ j) z = Fin.init z := (rfl)

/-- Taking `Fin.init` of `prefixVec (hi : j + 1 ≤ n) r` equals `prefixVec (Nat.le_of_succ_le hi) r`.
-/
theorem init_prefixVec_succ {j n : ℕ} (hi : j + 1 ≤ n) (r : Fin n → ℝ) :
    Fin.init (prefixVec hi r) = prefixVec (Nat.le_of_succ_le hi) r := (rfl)

/-- `embedPoly (le_refl i)` is the identity on `Poly i`. -/
@[simp]
theorem embedPoly_refl {i : ℕ} (p : Poly i) : embedPoly (le_refl i) p = p := by
  simp [embedPoly]

/-- Composition of `embedPoly` along `i ≤ j ≤ k`. -/
theorem embedPoly_comp {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) (p : Poly i) :
    embedPoly h₂ (embedPoly h₁ p) = embedPoly (h₁.trans h₂) p := by
  simp only [embedPoly]
  rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
  rfl

/-- `embedPoly` preserves coordinatewise degree on lower variables and has degree `0` on higher
variables. -/
theorem degreeOf_embedPoly {j i : ℕ} (h : j ≤ i) (p : Poly j) (k : Fin i) :
    (embedPoly h p).degreeOf k =
      if hk : k.val < j then p.degreeOf ⟨k.val, hk⟩ else 0 := by
  classical
  split_ifs with hk
  · let k' : Fin j := ⟨k.val, hk⟩
    change (embedPoly h p).degreeOf (Fin.castLE h k') = p.degreeOf k'
    refine le_antisymm ?_ ?_
    · rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      have hd' := MvPolynomial.mem_support_iff.mp hd
      obtain ⟨e, rfl, he⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd'
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective h)]
      exact MvPolynomial.le_degreeOf_of_mem_support _ (MvPolynomial.mem_support_iff.mpr he)
    · rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      have hmem : Finsupp.mapDomain (Fin.castLE h) e ∈ (embedPoly h p).support := by
        rw [MvPolynomial.mem_support_iff, embedPoly,
          MvPolynomial.coeff_rename_mapDomain _ (Fin.castLE_injective h)]
        exact MvPolynomial.mem_support_iff.mp he
      have hle := MvPolynomial.le_degreeOf_of_mem_support (Fin.castLE h k') hmem
      rwa [Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective h)] at hle
  · apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    have hd' := MvPolynomial.mem_support_iff.mp hd
    obtain ⟨e, rfl, _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd'
    have hnot : k ∉ Set.range (Fin.castLE h) := by
      rintro ⟨m, rfl⟩
      exact hk m.isLt
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]

/-- `prefixVec` of a `Fin.snoc` vector to the lower dimension recovers the base vector. -/
@[simp]
theorem prefixVec_snoc {j : ℕ} (r : Fin j → ℝ) (t : ℝ) :
    prefixVec (Nat.le_succ j) (Fin.snoc r t) = r := by
  ext k
  change Fin.snoc (α := fun _ ↦ ℝ) r t k.castSucc = r k
  exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) t r k

/-- `embedPoly (Nat.le_succ j)` embeds `Poly j` as constant polynomials under `toUnivPoly j`. -/
theorem toUnivPoly_embedPoly_succ {j : ℕ} (p : Poly j) :
    toUnivPoly j (embedPoly (Nat.le_succ j) p) = Polynomial.C p := by
  have hcast : (Fin.castLE (Nat.le_succ j) : Fin j → Fin (j + 1)) = (Fin.last j).succAbove := by
    ext k
    simp [Fin.succAbove_last]
  simp only [toUnivPoly, embedPoly, hcast]
  exact MvPolynomial.finSuccEquiv'_rename_succAbove (Fin.last j) p

/-- `embedPoly h` is injective. -/
theorem embedPoly_injective {j i : ℕ} (h : j ≤ i) : Function.Injective (embedPoly h) :=
  MvPolynomial.rename_injective _ (Fin.castLE_injective h)

/-- Evaluating `substLower p r` at `t` equals evaluating `p` at `(r, t)`. -/
theorem eval_substLower {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) (t : ℝ) :
    (substLower p r).eval t = evalReal p (Fin.snoc r t) := by
  have h := MvPolynomial.polynomial_eval_map_finSuccEquiv' (algebraMap ℚ ℝ) (Fin.last j) r t p
  simpa [substLower, toUnivPoly, evalReal, Fin.insertNth_last] using h

/-- `substLower` is multiplicative in the polynomial. -/
theorem substLower_mul {j : ℕ} (p q : Poly (j + 1)) (r : Fin j → ℝ) :
    substLower (p * q) r = substLower p r * substLower q r := by
  simp [substLower, map_mul]

/-- `substLower` of an embedded lower-level polynomial is a constant polynomial. -/
theorem substLower_embedPoly_succ {j : ℕ} (p : Poly j) (r : Fin j → ℝ) :
    substLower (embedPoly (Nat.le_succ j) p) r = Polynomial.C (evalReal p r) := by
  simp [substLower, toUnivPoly_embedPoly_succ, evalReal]

/-- A polynomial in `ℚ[x₁, …, xⱼ₊₁]` is not top-level iff it lies in the image of `embedPoly`. -/
theorem not_isTopLevel_iff_exists_embedPoly {j : ℕ} (p : Poly (j + 1)) :
    ¬ IsTopLevel p ↔ ∃ q : Poly j, embedPoly (Nat.le_succ j) q = p := by
  rw [IsTopLevel, not_lt, Nat.le_zero, degInLast, Polynomial.natDegree_eq_zero]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, (toUnivPoly j).injective ?_⟩
    rw [toUnivPoly_embedPoly_succ, hq]
  · rintro ⟨q, rfl⟩
    exact ⟨q, (toUnivPoly_embedPoly_succ q).symm⟩

private noncomputable def initExponent {j : ℕ} (d : Fin (j + 1) →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k : Fin j ↦ d k.castSucc

private lemma initExponent_apply {j : ℕ} (d : Fin (j + 1) →₀ ℕ) (k : Fin j) :
    initExponent d k = d k.castSucc := rfl

private lemma toUnivPoly_monomial {j : ℕ} (d : Fin (j + 1) →₀ ℕ) (a : ℚ) :
    toUnivPoly j (MvPolynomial.monomial d a) =
      Polynomial.C (MvPolynomial.monomial (initExponent d) a) *
        Polynomial.X ^ (d (Fin.last j)) := by
  have hdecomp : MvPolynomial.monomial d a =
      embedPoly (Nat.le_succ j) (MvPolynomial.monomial (initExponent d) a) *
        MvPolynomial.X (Fin.last j) ^ (d (Fin.last j)) := by
    rw [embedPoly, MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun u ↦ MvPolynomial.monomial u a) ?_
    ext k
    refine Fin.lastCases ?_ ?_ k
    · have hnot : Fin.last j ∉ Set.range (Fin.castLE (Nat.le_succ j)) := by
        rintro ⟨m, hm⟩
        exact (Fin.castSucc_lt_last m).ne hm
      simp [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    · intro m
      change d m.castSucc =
        Finsupp.mapDomain (Fin.castLE (Nat.le_succ j)) (initExponent d)
          (Fin.castLE (Nat.le_succ j) m) +
        Finsupp.single (Fin.last j) (d (Fin.last j)) m.castSucc
      have hinj : Function.Injective (Fin.castLE (Nat.le_succ j)) :=
        Fin.castLE_injective (Nat.le_succ j)
      rw [Finsupp.mapDomain_apply_of_injective hinj,
        Finsupp.single_eq_of_ne (Fin.castSucc_lt_last m).ne, add_zero, initExponent_apply]
  rw [hdecomp, map_mul, map_pow, toUnivPoly_embedPoly_succ, toUnivPoly,
    MvPolynomial.finSuccEquiv'_X_self]

private lemma toUnivPoly_eq_sum {j : ℕ} (p : Poly (j + 1)) :
    toUnivPoly j p = ∑ m ∈ p.support,
      Polynomial.C (MvPolynomial.monomial (initExponent m) (p.coeff m)) *
        Polynomial.X ^ (m (Fin.last j)) := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ toUnivPoly_monomial m (p.coeff m)

private lemma coeff_toUnivPoly_apply {j : ℕ} (p : Poly (j + 1)) (n : ℕ) :
    (toUnivPoly j p).coeff n = ∑ m ∈ p.support,
      if m (Fin.last j) = n then MvPolynomial.monomial (initExponent m) (p.coeff m) else 0 := by
  rw [toUnivPoly_eq_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m (Fin.last j) = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- The degree in the last variable equals `MvPolynomial.degreeOf (Fin.last j)`. -/
theorem degInLast_eq_degreeOf {j : ℕ} (p : Poly (j + 1)) :
    degInLast p = p.degreeOf (Fin.last j) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [degInLast]
    by_cases hp : toUnivPoly j p = 0
    · simp [hp]
    · have hne : (toUnivPoly j p).coeff (toUnivPoly j p).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hp
      rw [coeff_toUnivPoly_apply] at hne
      obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hterm with hlast
      · rw [← hlast]
        exact MvPolynomial.le_degreeOf_of_mem_support (Fin.last j) hm
      · exact absurd rfl hterm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    have hcoeff_val : ((toUnivPoly j p).coeff (d (Fin.last j))).coeff (initExponent d) =
        p.coeff d := by
      rw [coeff_toUnivPoly_apply, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single d]
      · simp [MvPolynomial.coeff_monomial]
      · intro m _ hmd
        split_ifs with hlast
        · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
          intro hinit
          exfalso
          apply hmd
          ext k
          refine Fin.lastCases hlast (fun k' ↦ ?_) k
          have := DFunLike.congr_fun hinit k'
          simpa [initExponent_apply] using this
        · simp
      · intro hnot
        exact absurd hd hnot
    have hne : (toUnivPoly j p).coeff (d (Fin.last j)) ≠ 0 := by
      intro h0
      have hpd : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [← hcoeff_val, h0] at hpd
      exact hpd rfl
    exact Polynomial.le_natDegree_of_ne_zero hne

/-- The degree in any lower variable `k : Fin j` of a coefficient of `toUnivPoly j p` is bounded
by `p.degreeOf k.castSucc`. -/
theorem degreeOf_coeff_toUnivPoly_le {j : ℕ} (p : Poly (j + 1)) (n : ℕ) (k : Fin j) :
    ((toUnivPoly j p).coeff n).degreeOf k ≤ p.degreeOf k.castSucc := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro u hu
  have hne : ((toUnivPoly j p).coeff n).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
  rw [coeff_toUnivPoly_apply, MvPolynomial.coeff_sum] at hne
  obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hterm with hlast
  · rw [MvPolynomial.coeff_monomial] at hterm
    split_ifs at hterm with heq
    · have hmk : u k = m k.castSucc := by
        have := DFunLike.congr_fun heq k
        simpa [initExponent_apply] using this.symm
      rw [hmk]
      exact MvPolynomial.le_degreeOf_of_mem_support k.castSucc hm
    · exact absurd rfl hterm
  · simp at hterm

/-! ### Real Roots, Nullification, and Indexed Root Expressions -/

/-- The set `realRoots(p, r) = {t ∈ ℝ | p(r, t) = 0}` of real roots of `p` over `r ∈ ℝʲ`. -/
def realRoots {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) : Set ℝ :=
  {t : ℝ | evalReal p (Fin.snoc r t) = 0}

/-- A polynomial `p ∈ ℚ[x₁, …, xⱼ₊₁]` is *nullified over `r ∈ ℝʲ`* if `realRoots(p, r) = ℝ`. -/
def IsNullified {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) : Prop :=
  realRoots p r = Set.univ

/-- Characterization of `IsNullified`. -/
theorem isNullified_iff {j : ℕ} {p : Poly (j + 1)} {r : Fin j → ℝ} :
    IsNullified p r ↔ realRoots p r = Set.univ := Iff.rfl

/-- Membership in `realRoots p r` is equivalent to being a root of `substLower p r`. -/
theorem mem_realRoots_iff_isRoot {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) (t : ℝ) :
    t ∈ realRoots p r ↔ (substLower p r).IsRoot t := by
  simp [realRoots, Polynomial.IsRoot, eval_substLower]

/-- `p` is nullified over `r` iff the univariate specialization `p(r, xⱼ₊₁)` is the zero
polynomial. -/
theorem isNullified_iff_substLower_eq_zero {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) :
    IsNullified p r ↔ substLower p r = 0 := by
  constructor
  · intro h
    by_contra hne
    have hfin : (realRoots p r).Finite := by
      refine ((substLower p r).roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact (mem_realRoots_iff_isRoot p r t).mp ht
    rw [h] at hfin
    exact Set.infinite_univ hfin
  · intro h
    ext t
    simp [mem_realRoots_iff_isRoot, h]

/-- If `p` is not nullified over `r`, then `realRoots(p, r)` is finite. -/
theorem finite_realRoots_of_not_isNullified {j : ℕ} {p : Poly (j + 1)} {r : Fin j → ℝ}
    (h : ¬ IsNullified p r) : (realRoots p r).Finite := by
  have hne : substLower p r ≠ 0 := (isNullified_iff_substLower_eq_zero p r).not.mp h
  refine ((substLower p r).roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
  exact (mem_realRoots_iff_isRoot p r t).mp ht

/-- Over a real-algebraic point `r ∈ ℚ̄ʲ`, every root of a non-nullified polynomial `p` is a real
algebraic number (`IsAlgebraic ℚ t`). -/
theorem isAlgebraic_of_mem_realRoots {j : ℕ} {p : Poly (j + 1)} {r : Fin j → ℝ}
    (hr : ∀ k, IsAlgebraic ℚ (r k)) (hnull : ¬ IsNullified p r) {t : ℝ}
    (ht : t ∈ realRoots p r) : IsAlgebraic ℚ t := by
  classical
  let A : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range r)
  have hAalg : A.IsAlgebraic :=
    Algebra.isAlgebraic_adjoin_iff.mpr (by rintro _ ⟨k, rfl⟩; exact hr k)
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField hAalg
  have hKalg : Algebra.IsAlgebraic ℚ K := by
    rw [Algebra.isAlgebraic_def]
    intro x
    exact (IntermediateField.isAlgebraic_iff).mpr (hAalg x.1 x.2)
  have hcoeff_mem : ∀ n, (substLower p r).coeff n ∈ K := by
    intro n
    rw [substLower, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom]
    induction (toUnivPoly j p).coeff n using MvPolynomial.induction_on with
    | C a =>
      simp [K, A]
    | add f g hf hg =>
      rw [MvPolynomial.eval₂_add]
      exact K.add_mem hf hg
    | mul_X f k hf =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact K.mul_mem hf (Algebra.subset_adjoin ⟨k, rfl⟩)
  let q : K[X] := ∑ n ∈ (substLower p r).support,
    Polynomial.monomial n ⟨(substLower p r).coeff n, hcoeff_mem n⟩
  have hqmap : q.map K.val = substLower p r := by
    ext n
    rw [← Polynomial.lcoeff_apply, Polynomial.map_sum, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.map_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Polynomial.notMem_support_iff.mp h).symm
  have hqne : q ≠ 0 := by
    intro h0
    have hne : substLower p r ≠ 0 := (isNullified_iff_substLower_eq_zero p r).not.mp hnull
    rw [← hqmap, h0, Polynomial.map_zero] at hne
    exact hne rfl
  have hqroot : Polynomial.aeval t q = 0 := by
    have hval : Polynomial.aeval t q = (q.map K.val).eval t := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rfl
    rw [hval, hqmap]
    exact (mem_realRoots_iff_isRoot p r t).mp ht
  have htK : IsAlgebraic K t := ⟨q, hqne, hqroot⟩
  exact htK.restrictScalars ℚ

/-- Sorted list `z₁ < … < zₖ` of distinct real roots of `p` over `r` (empty if nullified). -/
noncomputable def sortedRealRoots {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) : List ℝ :=
  (substLower p r).roots.toFinset.sort (· ≤ ·)

/-- `sortedRealRoots p r` is strictly increasing. -/
theorem sortedRealRoots_pairwise_lt {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) :
    (sortedRealRoots p r).Pairwise (· < ·) := by
  have hle : (sortedRealRoots p r).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ (· ≤ ·)
  have hnd : (sortedRealRoots p r).Nodup :=
    Finset.sort_nodup _ _
  exact (hle.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- `sortedRealRoots p r` is duplicate-free. -/
theorem sortedRealRoots_nodup {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) :
    (sortedRealRoots p r).Nodup :=
  Finset.sort_nodup _ _

/-- For non-nullified `p`, membership in `sortedRealRoots p r` matches `realRoots p r`. -/
theorem mem_sortedRealRoots_iff {j : ℕ} {p : Poly (j + 1)} {r : Fin j → ℝ}
    (h : ¬ IsNullified p r) {t : ℝ} :
    t ∈ sortedRealRoots p r ↔ t ∈ realRoots p r := by
  have hne : substLower p r ≠ 0 := (isNullified_iff_substLower_eq_zero p r).not.mp h
  simp [sortedRealRoots, Finset.mem_sort, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    mem_realRoots_iff_isRoot]

/-- An *indexed root expression* `root_{xⱼ₊₁}[p, k]` of level `j + 1` (`IRE(j + 1)`), using 1-based
index `k` as in Section 2 of `arXiv:2512.14269`. -/
@[ext]
structure IndexedRootExpr (j : ℕ) where
  /-- The underlying polynomial `ξ.p ∈ ℚ[x₁, …, xⱼ₊₁]`. -/
  poly : Poly (j + 1)
  /-- The 1-based root index `k` (returns `none` if `k = 0` or `k > |realRoots(p, r)|`). -/
  index : ℕ

/-- Evaluation `root_{xⱼ₊₁}[p, k](r) ∈ ℝ ∪ {⊥}` of an indexed root expression over `r ∈ ℝʲ`. -/
noncomputable def IndexedRootExpr.eval {j : ℕ} (ξ : IndexedRootExpr j) (r : Fin j → ℝ) :
    Option ℝ := by
  classical
  exact if IsNullified ξ.poly r ∨ ξ.index = 0 then none
    else (sortedRealRoots ξ.poly r)[ξ.index - 1]?

/-- If `ξ.poly` is not nullified over `r` and `ξ.index ≠ 0`, `ξ.eval r` is the `(ξ.index - 1)`-th
element of `sortedRealRoots ξ.poly r`. -/
theorem IndexedRootExpr.eval_eq_getElem?_of_not_isNullified {j : ℕ} {ξ : IndexedRootExpr j}
    {r : Fin j → ℝ} (hnull : ¬ IsNullified ξ.poly r) (hidx : ξ.index ≠ 0) :
    ξ.eval r = (sortedRealRoots ξ.poly r)[ξ.index - 1]? := by
  classical
  simp [IndexedRootExpr.eval, hnull, hidx]

/-- An indexed root expression evaluates to `none` when its polynomial is nullified. -/
theorem IndexedRootExpr.eval_eq_none_of_isNullified {j : ℕ} {ξ : IndexedRootExpr j}
    {r : Fin j → ℝ} (hnull : IsNullified ξ.poly r) : ξ.eval r = none := by
  classical
  simp [IndexedRootExpr.eval, hnull]

/-- An indexed root expression with index `0` evaluates to `none`. -/
theorem IndexedRootExpr.eval_eq_none_of_index_zero {j : ℕ} {p : Poly (j + 1)} (r : Fin j → ℝ) :
    (IndexedRootExpr.mk p 0).eval r = none := by
  classical
  simp [IndexedRootExpr.eval]

/-- If `ξ.eval r = some t`, then `ξ.poly` is not nullified over `r` and `t ∈ realRoots ξ.poly r`.
-/
theorem IndexedRootExpr.mem_realRoots_of_eval_eq_some {j : ℕ} {ξ : IndexedRootExpr j}
    {r : Fin j → ℝ} {t : ℝ} (h : ξ.eval r = some t) :
    ¬ IsNullified ξ.poly r ∧ t ∈ realRoots ξ.poly r := by
  classical
  simp only [IndexedRootExpr.eval] at h
  by_cases hcond : IsNullified ξ.poly r ∨ ξ.index = 0
  · simp [hcond] at h
  · simp only [hcond, ↓reduceIte] at h
    push Not at hcond
    have hmem : t ∈ sortedRealRoots ξ.poly r := List.mem_of_getElem? h
    exact ⟨hcond.1, (mem_sortedRealRoots_iff hcond.1).mp hmem⟩

/-- The finite set `irExp(P, r)` of indexed root expressions of polynomials in `P` defined over `r`.
-/
noncomputable def irExp {j : ℕ} (P : Finset (Poly (j + 1))) (r : Fin j → ℝ) :
    Finset (IndexedRootExpr j) := by
  classical
  exact P.biUnion fun p ↦
    if IsNullified p r then ∅
    else (Finset.Icc 1 (sortedRealRoots p r).length).image fun k ↦ ⟨p, k⟩

/-- Characterization of `irExp(P, r)`: `ξ ∈ irExp P r ↔ ξ.poly ∈ P ∧ ξ.eval r ≠ none`. -/
theorem mem_irExp_iff {j : ℕ} {P : Finset (Poly (j + 1))} {r : Fin j → ℝ}
    {ξ : IndexedRootExpr j} :
    ξ ∈ irExp P r ↔ ξ.poly ∈ P ∧ ξ.eval r ≠ none := by
  classical
  simp only [irExp, Finset.mem_biUnion, IndexedRootExpr.eval]
  constructor
  · rintro ⟨p, hp, hξ⟩
    split_ifs at hξ with hnull
    · simp at hξ
    · simp only [Finset.mem_image, Finset.mem_Icc] at hξ
      obtain ⟨k, ⟨hk1, hkle⟩, rfl⟩ := hξ
      have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
      refine ⟨hp, ?_⟩
      simp only [hnull, hk0, or_self, ↓reduceIte, ne_eq, List.getElem?_eq_none_iff, not_le]
      omega
  · rintro ⟨hp, hne⟩
    refine ⟨ξ.poly, hp, ?_⟩
    by_cases hnull : IsNullified ξ.poly r
    · simp [hnull] at hne
    · simp only [hnull, false_or, ↓reduceIte] at hne ⊢
      by_cases hk0 : ξ.index = 0
      · simp [hk0] at hne
      · simp only [hk0, ↓reduceIte, ne_eq, List.getElem?_eq_none_iff, not_le] at hne
        simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨ξ.index, ⟨Nat.pos_of_ne_zero hk0, by omega⟩, rfl⟩

/-! ### Resultant, Discriminant, and Sylvester Degree Bounds -/

/-- The resultant `res_{xⱼ₊₁}[p, q] ∈ ℚ[x₁, …, xⱼ]` of `p, q ∈ ℚ[x₁, …, xⱼ₊₁]` in `xⱼ₊₁`. -/
noncomputable def polyResultant {j : ℕ} (p q : Poly (j + 1)) : Poly j :=
  Polynomial.resultant (toUnivPoly j p) (toUnivPoly j q)

/-- The paper's discriminant `disc_{xⱼ₊₁}[p] := res_{xⱼ₊₁}[p, p'] ∈ ℚ[x₁, …, xⱼ]` (line 339). -/
noncomputable def polyDiscriminant {j : ℕ} (p : Poly (j + 1)) : Poly j :=
  Polynomial.resultant (toUnivPoly j p) (toUnivPoly j p).derivative

/-- The standard normalized discriminant `Polynomial.discr` of `p` in `xⱼ₊₁`. -/
noncomputable def polyDiscr {j : ℕ} (p : Poly (j + 1)) : Poly j :=
  (toUnivPoly j p).discr

/-- `polyResultant p q` equals `Polynomial.resultant (toUnivPoly j p) (toUnivPoly j q)`. -/
theorem polyResultant_eq_resultant {j : ℕ} (p q : Poly (j + 1)) :
    polyResultant p q = Polynomial.resultant (toUnivPoly j p) (toUnivPoly j q) := (rfl)

/-- `polyDiscr p` equals `(toUnivPoly j p).discr`. -/
theorem polyDiscr_eq_discr {j : ℕ} (p : Poly (j + 1)) :
    polyDiscr p = (toUnivPoly j p).discr := (rfl)

/-- `polyDiscriminant p` equals `Polynomial.resultant (toUnivPoly j p) (toUnivPoly j p).derivative`.
-/
theorem polyDiscriminant_eq_resultant {j : ℕ} (p : Poly (j + 1)) :
    polyDiscriminant p =
      Polynomial.resultant (toUnivPoly j p) (toUnivPoly j p).derivative := (rfl)

/-- Fundamental common-root property of the resultant (`main.tex:338`): if `p` and `q` (not both
constant in `xⱼ₊₁`) share a real root `(r, t)`, then `res_{xⱼ₊₁}[p, q](r) = 0`. -/
theorem evalReal_polyResultant_eq_zero_of_common_root {j : ℕ} {p q : Poly (j + 1)}
    (hdeg : degInLast p ≠ 0 ∨ degInLast q ≠ 0) {r : Fin j → ℝ} {t : ℝ}
    (hp : evalReal p (Fin.snoc r t) = 0) (hq : evalReal q (Fin.snoc r t) = 0) :
    evalReal (polyResultant p q) r = 0 := by
  obtain ⟨u, v, -, -, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (toUnivPoly j p) (toUnivPoly j q) le_rfl le_rfl hdeg
  have heval := congrArg
    (fun f : Polynomial (Poly j) ↦ (f.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r)).eval t) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, MvPolynomial.coe_eval₂Hom] at heval
  have hp' : ((toUnivPoly j p).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r)).eval t = 0 := by
    simpa [substLower] using (eval_substLower p r t).trans hp
  have hq' : ((toUnivPoly j q).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r)).eval t = 0 := by
    simpa [substLower] using (eval_substLower q r t).trans hq
  rw [hp', hq', zero_mul, zero_mul, add_zero] at heval
  exact heval.symm

/-- Relation between `res(p, p')` (`polyDiscriminant`) and `Polynomial.discr` (`polyDiscr`) for
polynomials of degree `> 0` in characteristic `0`. -/
theorem polyDiscriminant_eq_mul_polyDiscr {j : ℕ} {p : Poly (j + 1)} (hp : 0 < degInLast p) :
    polyDiscriminant p =
      (-1) ^ (degInLast p * (degInLast p - 1) / 2) * ldcfInLast p * polyDiscr p := by
  have h0 : toUnivPoly j p ≠ 0 := by
    intro h0
    simp [degInLast, h0] at hp
  have hdegpos : 0 < (toUnivPoly j p).degree := by
    rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr hp
  have hp' : 0 < (toUnivPoly j p).natDegree := hp
  have hderiv_deg : (toUnivPoly j p).derivative.natDegree = (toUnivPoly j p).natDegree - 1 := by
    have hld : (toUnivPoly j p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
    refine le_antisymm (Polynomial.natDegree_derivative_le (toUnivPoly j p)) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp', Polynomial.coeff_natDegree]
    have hnat : ((toUnivPoly j p).natDegree : Poly j) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp')
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hp']
    exact mul_ne_zero hld hnat
  unfold polyDiscriminant polyDiscr ldcfInLast degInLast
  rw [Polynomial.resultant, hderiv_deg]
  exact Polynomial.resultant_deriv hdegpos

/-- Sylvester coordinatewise degree bound (`main.tex:519`): for every lower variable `k : Fin j`,
`deg_{xₖ}[res_{xⱼ₊₁}[p, q]] ≤ deg_{xⱼ₊₁}[p] * deg_{xₖ}[q] + deg_{xₖ}[p] * deg_{xⱼ₊₁}[q]`. -/
theorem degreeOf_polyResultant_le {j : ℕ} (p q : Poly (j + 1)) (k : Fin j) :
    (polyResultant p q).degreeOf k ≤
      degInLast p * q.degreeOf k.castSucc + p.degreeOf k.castSucc * degInLast q := by
  classical
  let m := degInLast p
  let n := degInLast q
  have hdet : polyResultant p q =
      (Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n).det := rfl
  rw [hdet, Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans ?_
  refine Finset.sup_le fun σ _ ↦ ?_
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (m + n),
      Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n (σ i) i).degreeOf k ≤
      (∏ i : Fin (m + n),
        Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n (σ i) i).degreeOf k := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    have hconst : ((Equiv.Perm.sign σ : ℤ) : Poly j).degreeOf k = 0 := by
      have hC : ((Equiv.Perm.sign σ : ℤ) : Poly j) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by simp
      rw [hC, MvPolynomial.degreeOf_C]
    rw [hconst, zero_add]
  refine hsmul.trans ?_
  have hprod : (∏ i : Fin (m + n),
      Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n (σ i) i).degreeOf k ≤
      ∑ i : Fin (m + n),
        (Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n (σ i) i).degreeOf k := by
    clear hsmul
    induction (Finset.univ : Finset (Fin (m + n))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.degreeOf_mul_le k _ _).trans (Nat.add_le_add_left ih _)
  refine hprod.trans ?_
  rw [Fin.sum_univ_add]
  have hleft : (∑ a : Fin m,
      (Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n
        (σ (Fin.castAdd n a)) (Fin.castAdd n a)).degreeOf k) ≤
      m * q.degreeOf k.castSucc := by
    calc
      _ ≤ ∑ _a : Fin m, q.degreeOf k.castSucc := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact degreeOf_coeff_toUnivPoly_le q _ k
        · simp
      _ = m * q.degreeOf k.castSucc := by simp
  have hright : (∑ b : Fin n,
      (Polynomial.sylvester (toUnivPoly j p) (toUnivPoly j q) m n
        (σ (Fin.natAdd m b)) (Fin.natAdd m b)).degreeOf k) ≤
      n * p.degreeOf k.castSucc := by
    calc
      _ ≤ ∑ _b : Fin n, p.degreeOf k.castSucc := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact degreeOf_coeff_toUnivPoly_le p _ k
        · simp
      _ = n * p.degreeOf k.castSucc := by simp
  have hadd := Nat.add_le_add hleft hright
  simpa only [m, n, Nat.mul_comm (degInLast q)] using hadd

/-! ### QF-NRA Constraints, Extended Constraints, and Formulas -/

/-- Comparison operators `<, >, =, ≤, ≥, ≠` used in polynomial and extended constraints. -/
inductive RelOp : Type
  | lt
  | gt
  | eq
  | le
  | ge
  | ne
  deriving DecidableEq, Repr

/-- Semantics of a comparison operator on `ℝ`. -/
def RelOp.eval : RelOp → ℝ → ℝ → Prop
  | .lt, a, b => a < b
  | .gt, a, b => a > b
  | .eq, a, b => a = b
  | .le, a, b => a ≤ b
  | .ge, a, b => a ≥ b
  | .ne, a, b => a ≠ b

@[simp] theorem RelOp.eval_lt (a b : ℝ) : RelOp.lt.eval a b ↔ a < b := Iff.rfl
@[simp] theorem RelOp.eval_gt (a b : ℝ) : RelOp.gt.eval a b ↔ a > b := Iff.rfl
@[simp] theorem RelOp.eval_eq (a b : ℝ) : RelOp.eq.eval a b ↔ a = b := Iff.rfl
@[simp] theorem RelOp.eval_le (a b : ℝ) : RelOp.le.eval a b ↔ a ≤ b := Iff.rfl
@[simp] theorem RelOp.eval_ge (a b : ℝ) : RelOp.ge.eval a b ↔ a ≥ b := Iff.rfl
@[simp] theorem RelOp.eval_ne (a b : ℝ) : RelOp.ne.eval a b ↔ a ≠ b := Iff.rfl

/-- Logical negation of a comparison operator. -/
def RelOp.neg : RelOp → RelOp
  | .lt => .ge
  | .gt => .le
  | .eq => .ne
  | .le => .gt
  | .ge => .lt
  | .ne => .eq

/-- Evaluating `RelOp.neg` matches logical negation on `ℝ`. -/
theorem RelOp.eval_neg (op : RelOp) (a b : ℝ) : op.neg.eval a b ↔ ¬ op.eval a b := by
  cases op <;> simp [RelOp.neg, RelOp.eval, not_lt, not_le]

/-- A polynomial constraint `p ~ 0` in `QF-NRA` (`main.tex:342`). -/
@[ext]
structure Constraint (n : ℕ) where
  /-- The polynomial `p ∈ ℚ[x₁, …, xₙ]`. -/
  poly : Poly n
  /-- The comparison operator `~ ∈ {<, >, =, ≤, ≥, ≠}`. -/
  op : RelOp

/-- Semantics of a polynomial constraint `p ~ 0` at `r ∈ ℝⁿ`. -/
def Constraint.eval {n : ℕ} (c : Constraint n) (r : Fin n → ℝ) : Prop :=
  c.op.eval (evalReal c.poly r) 0

/-- Quantifier-free non-linear real arithmetic (`QF-NRA`) formulas (`main.tex:342`). -/
inductive QFNRAFormula (n : ℕ) : Type
  | atom (c : Constraint n)
  | top
  | bot
  | not (φ : QFNRAFormula n)
  | and (φ ψ : QFNRAFormula n)
  | or (φ ψ : QFNRAFormula n)

/-- Semantics of a `QF-NRA` formula at `r ∈ ℝⁿ`. -/
def QFNRAFormula.eval {n : ℕ} : QFNRAFormula n → (Fin n → ℝ) → Prop
  | .atom c, r => c.eval r
  | .top, _ => True
  | .bot, _ => False
  | .not φ, r => ¬ φ.eval r
  | .and φ ψ, r => φ.eval r ∧ ψ.eval r
  | .or φ ψ, r => φ.eval r ∨ ψ.eval r

/-- An *extended constraint* `xⱼ₊₁ ~ ξ` with `ξ ∈ IRE(j + 1)` (`main.tex:343`). -/
@[ext]
structure ExtendedConstraint (j : ℕ) where
  /-- The comparison operator `~`. -/
  op : RelOp
  /-- The indexed root expression `ξ ∈ IRE(j + 1)`. -/
  rootExpr : IndexedRootExpr j

/-- Semantics of an extended constraint `xⱼ₊₁ ~ ξ` at `(r, t) ∈ ℝʲ⁺¹`: satisfied when
`ξ(r) = some v` and `t ~ v`. -/
def ExtendedConstraint.eval {j : ℕ} (ec : ExtendedConstraint j) (r : Fin (j + 1) → ℝ) : Prop :=
  ∃ v : ℝ, ec.rootExpr.eval (Fin.init r) = some v ∧ ec.op.eval (r (Fin.last j)) v

/-- Characterization of `ExtendedConstraint.eval`. -/
theorem ExtendedConstraint.eval_iff {j : ℕ} (ec : ExtendedConstraint j) (r : Fin (j + 1) → ℝ) :
    ec.eval r ↔
      ∃ v : ℝ, ec.rootExpr.eval (Fin.init r) = some v ∧ ec.op.eval (r (Fin.last j)) v := Iff.rfl

/-! ### Cells, Symbolic Intervals, Sign-Invariance, and Single Cell Construction -/

/-- A *cell* in `ℝⁱ` is a non-empty connected subset (`main.tex:346`). -/
def IsCell {i : ℕ} (S : Set (Fin i → ℝ)) : Prop :=
  IsConnected S

/-- `IsCell S` holds iff `S` is connected (and hence nonempty). -/
theorem isCell_iff {i : ℕ} {S : Set (Fin i → ℝ)} : IsCell S ↔ IsConnected S := Iff.rfl

/-- A polynomial `p ∈ ℚ[x₁, …, xᵢ]` is *sign-invariant* over `S ⊆ ℝⁱ` (`main.tex:348`), reusing
`TauCeti.SignInvariant`. -/
def IsSignInvariantOn {i : ℕ} (p : Poly i) (S : Set (Fin i → ℝ)) : Prop :=
  TauCeti.SignInvariant (evalReal p) S

/-- Characterization of `IsSignInvariantOn`. -/
theorem isSignInvariantOn_iff {i : ℕ} {p : Poly i} {S : Set (Fin i → ℝ)} :
    IsSignInvariantOn p S ↔ TauCeti.SignInvariant (evalReal p) S := Iff.rfl

/-- A set `S ⊆ ℝⁱ` is *sign-invariant for `P`* if every `p ∈ P` is sign-invariant over `S`
(`main.tex:349`). -/
def IsSignInvariantSet {i : ℕ} (P : Finset (Poly i)) (S : Set (Fin i → ℝ)) : Prop :=
  ∀ p ∈ P, IsSignInvariantOn p S

/-- Characterization of `IsSignInvariantSet`. -/
theorem isSignInvariantSet_iff {i : ℕ} {P : Finset (Poly i)} {S : Set (Fin i → ℝ)} :
    IsSignInvariantSet P S ↔ ∀ p ∈ P, IsSignInvariantOn p S := Iff.rfl

/-- Monotonicity of sign-invariance in the polynomial set `P`. -/
theorem IsSignInvariantSet.mono_polys {i : ℕ} {P Q : Finset (Poly i)} {S : Set (Fin i → ℝ)}
    (h : IsSignInvariantSet Q S) (hPQ : P ⊆ Q) : IsSignInvariantSet P S :=
  fun p hp ↦ h p (hPQ hp)

/-- Monotonicity of sign-invariance in the set `S`. -/
theorem IsSignInvariantSet.mono_set {i : ℕ} {P : Finset (Poly i)} {S T : Set (Fin i → ℝ)}
    (h : IsSignInvariantSet P T) (hST : S ⊆ T) : IsSignInvariantSet P S :=
  fun p hp ↦ (h p hp).mono hST

/-- A *symbolic interval* `I_{j+1}` bounding `x_{j+1}` relative to indexed root expressions in
`IRE(j + 1)` (`main.tex:385`). -/
inductive SymbolicInterval (j : ℕ) : Type
  | univ
  | sec (ξ : IndexedRootExpr j)
  | lower (ξ : IndexedRootExpr j)
  | upper (ξ : IndexedRootExpr j)
  | sector (lo hi : IndexedRootExpr j)

/-- Concrete interval `I_{j+1}(r) ⊆ ℝ` defined by a symbolic interval over `r ∈ ℝʲ`
(`main.tex:386`). -/
def SymbolicInterval.eval {j : ℕ} : SymbolicInterval j → (Fin j → ℝ) → Set ℝ
  | .univ, _ => Set.univ
  | .sec ξ, r => {t | ξ.eval r = some t}
  | .lower ξ, r => {t | ∃ v, ξ.eval r = some v ∧ v < t}
  | .upper ξ, r => {t | ∃ v, ξ.eval r = some v ∧ t < v}
  | .sector lo hi, r => {t | ∃ u v, lo.eval r = some u ∧ hi.eval r = some v ∧ u < t ∧ t < v}

/-- Equation lemma for `SymbolicInterval.univ.eval`. -/
@[simp]
theorem SymbolicInterval.eval_univ {j : ℕ} (r : Fin j → ℝ) :
    (SymbolicInterval.univ : SymbolicInterval j).eval r = Set.univ := (rfl)

/-- Equation lemma for `(SymbolicInterval.sec ξ).eval`. -/
@[simp]
theorem SymbolicInterval.eval_sec {j : ℕ} (ξ : IndexedRootExpr j) (r : Fin j → ℝ) :
    (SymbolicInterval.sec ξ).eval r = {t | ξ.eval r = some t} := (rfl)

/-- Equation lemma for `(SymbolicInterval.lower ξ).eval`. -/
@[simp]
theorem SymbolicInterval.eval_lower {j : ℕ} (ξ : IndexedRootExpr j) (r : Fin j → ℝ) :
    (SymbolicInterval.lower ξ).eval r = {t | ∃ v, ξ.eval r = some v ∧ v < t} := (rfl)

/-- Equation lemma for `(SymbolicInterval.upper ξ).eval`. -/
@[simp]
theorem SymbolicInterval.eval_upper {j : ℕ} (ξ : IndexedRootExpr j) (r : Fin j → ℝ) :
    (SymbolicInterval.upper ξ).eval r = {t | ∃ v, ξ.eval r = some v ∧ t < v} := (rfl)

/-- Equation lemma for `(SymbolicInterval.sector lo hi).eval`. -/
@[simp]
theorem SymbolicInterval.eval_sector {j : ℕ} (lo hi : IndexedRootExpr j) (r : Fin j → ℝ) :
    (SymbolicInterval.sector lo hi).eval r =
      {t | ∃ u v, lo.eval r = some u ∧ hi.eval r = some v ∧ u < t ∧ t < v} := (rfl)

/-- The set of indexed root expressions occurring as bounds of a symbolic interval. -/
noncomputable def SymbolicInterval.bounds {j : ℕ} :
    SymbolicInterval j → Finset (IndexedRootExpr j)
  | .univ => ∅
  | .sec ξ => {ξ}
  | .lower ξ => {ξ}
  | .upper ξ => {ξ}
  | .sector lo hi => by classical exact {lo, hi}

/-- Equation lemma for `SymbolicInterval.univ.bounds`. -/
@[simp]
theorem SymbolicInterval.bounds_univ {j : ℕ} :
    (SymbolicInterval.univ : SymbolicInterval j).bounds = ∅ := (rfl)

/-- Equation lemma for `(SymbolicInterval.sec ξ).bounds`. -/
@[simp]
theorem SymbolicInterval.bounds_sec {j : ℕ} (ξ : IndexedRootExpr j) :
    (SymbolicInterval.sec ξ).bounds = {ξ} := (rfl)

/-- Equation lemma for `(SymbolicInterval.lower ξ).bounds`. -/
@[simp]
theorem SymbolicInterval.bounds_lower {j : ℕ} (ξ : IndexedRootExpr j) :
    (SymbolicInterval.lower ξ).bounds = {ξ} := (rfl)

/-- Equation lemma for `(SymbolicInterval.upper ξ).bounds`. -/
@[simp]
theorem SymbolicInterval.bounds_upper {j : ℕ} (ξ : IndexedRootExpr j) :
    (SymbolicInterval.upper ξ).bounds = {ξ} := (rfl)

/-- Equation lemma for `(SymbolicInterval.sector lo hi).bounds`. -/
@[simp]
theorem SymbolicInterval.mem_bounds_sector {j : ℕ} (lo hi ξ : IndexedRootExpr j) :
    ξ ∈ (SymbolicInterval.sector lo hi).bounds ↔ ξ = lo ∨ ξ = hi := by
  classical
  simp [SymbolicInterval.bounds]

/-- A locally cylindrical symbolic cell description `(I₁, …, Iᵢ)` (`main.tex:388-389`). -/
inductive SymbolicCell : ℕ → Type
  | nil : SymbolicCell 0
  | snoc {j : ℕ} (base : SymbolicCell j) (top : SymbolicInterval j) : SymbolicCell (j + 1)

/-- The concrete locally cylindrical cell `Sᵢ ⊆ ℝⁱ` described by a `SymbolicCell i`
(`main.tex:389`). -/
def SymbolicCell.toSet : {i : ℕ} → SymbolicCell i → Set (Fin i → ℝ)
  | 0, .nil => Set.univ
  | _ + 1, .snoc base top =>
      {r | Fin.init r ∈ base.toSet ∧ r (Fin.last _) ∈ top.eval (Fin.init r)}

/-- Equation lemma for `SymbolicCell.nil.toSet`. -/
@[simp]
theorem SymbolicCell.toSet_nil : SymbolicCell.nil.toSet = Set.univ := (rfl)

/-- Equation lemma for `(SymbolicCell.snoc base top).toSet`. -/
@[simp]
theorem SymbolicCell.toSet_snoc {j : ℕ} (base : SymbolicCell j) (top : SymbolicInterval j) :
    (base.snoc top).toSet =
      {r : Fin (j + 1) → ℝ | Fin.init r ∈ base.toSet ∧ r (Fin.last j) ∈ top.eval (Fin.init r)} :=
  (rfl)

/-- Membership in `(base.snoc top).toSet` at a `Fin.snoc` point. -/
theorem SymbolicCell.snoc_mem_toSet_iff {j : ℕ} (base : SymbolicCell j) (top : SymbolicInterval j)
    (r : Fin j → ℝ) (t : ℝ) :
    Fin.snoc r t ∈ (base.snoc top).toSet ↔ r ∈ base.toSet ∧ t ∈ top.eval r := by
  simp [Fin.init_snoc, Fin.snoc_last]

/-- Definition 1 (`main.tex:357-359`): `S ⊆ ℝⁱ` solves the *single cell construction (SCC)* problem
for `(P, s)` if `S` is a semialgebraic cell containing `s` over which all `p ∈ P` are
sign-invariant. -/
def IsSCCSolution {i : ℕ} (P : Finset (Poly i)) (s : Fin i → ℝ) (S : Set (Fin i → ℝ)) : Prop :=
  IsCell S ∧ TauCeti.IsSemialgebraic S ∧ s ∈ S ∧ IsSignInvariantSet P S

/-- Characterization of `IsSCCSolution`. -/
theorem isSCCSolution_iff {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {S : Set (Fin i → ℝ)} :
    IsSCCSolution P s S ↔
      IsCell S ∧ TauCeti.IsSemialgebraic S ∧ s ∈ S ∧ IsSignInvariantSet P S := Iff.rfl

/-- The *maximal sign-invariant cell* `S_max` around `s` for `P`: the connected component of `s` in
the set of all points where every `p ∈ P` has the same sign as at `s` (`main.tex:662`). -/
noncomputable def maximalSignInvariantCell {i : ℕ} (P : Finset (Poly i)) (s : Fin i → ℝ) :
    Set (Fin i → ℝ) :=
  connectedComponentIn {r | ∀ p ∈ P, SignType.sign (evalReal p r) = SignType.sign (evalReal p s)} s

/-- Any connected sign-invariant set for `P` containing `s` is contained in the maximal
sign-invariant cell around `s`. -/
theorem subset_maximalSignInvariantCell {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ}
    {S : Set (Fin i → ℝ)} (hconn : IsConnected S) (hs : s ∈ S) (hsign : IsSignInvariantSet P S) :
    S ⊆ maximalSignInvariantCell P s := by
  have hsub : S ⊆ {r | ∀ p ∈ P, SignType.sign (evalReal p r) = SignType.sign (evalReal p s)} := by
    intro r hr p hp
    exact (TauCeti.signInvariant_def.mp (hsign p hp)) r hr s hs
  exact hconn.isPreconnected.subset_connectedComponentIn hs hsub

/-! ### Delineability (Definition 2) and Order-Invariance (Definition 3) -/

/-- Definition 2 (`main.tex:397-400`, Collins 1975): a non-zero polynomial `p ∈ ℚ[x₁, …, xⱼ₊₁]` is
*delineable over `S ⊆ ℝʲ`* if there exist `k ≥ 0` continuous functions `θ₁ < … < θₖ : S → ℝ` and
constant multiplicities `m₁, …, mₖ ∈ ℕ` such that for all `r ∈ S`, `realRoots(p, r) = {θₗ(r)}` and
the multiplicity of `θₗ(r)` in `p(r, xⱼ₊₁)` is `mₗ`. -/
def IsDelineableOn {j : ℕ} (p : Poly (j + 1)) (S : Set (Fin j → ℝ)) : Prop :=
  p ≠ 0 ∧ ∃ (k : ℕ) (θ : Fin k → S → ℝ) (m : Fin k → ℕ),
    (∀ l, Continuous (θ l)) ∧
    (∀ r : S, StrictMono fun l ↦ θ l r) ∧
    (∀ r : S, realRoots p r.1 = Set.range fun l ↦ θ l r) ∧
    (∀ l (r : S), (substLower p r.1).rootMultiplicity (θ l r) = m l)

/-- Characterization of `IsDelineableOn`. -/
theorem isDelineableOn_iff {j : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)} :
    IsDelineableOn p S ↔ p ≠ 0 ∧ ∃ (k : ℕ) (θ : Fin k → S → ℝ) (m : Fin k → ℕ),
      (∀ l, Continuous (θ l)) ∧
      (∀ r : S, StrictMono fun l ↦ θ l r) ∧
      (∀ r : S, realRoots p r.1 = Set.range fun l ↦ θ l r) ∧
      (∀ l (r : S), (substLower p r.1).rootMultiplicity (θ l r) = m l) := Iff.rfl

/-- Definition 3 (`main.tex:401-404`, McCallum 1985): the *order of `p ∈ ℚ[x₁, …, xᵢ]` at
`r ∈ ℝⁱ`*, backed by `MvPolynomial.orderAt` in `TauCeti`. -/
noncomputable def polyOrder {i : ℕ} (p : Poly i) (r : Fin i → ℝ) : ℕ∞ :=
  (polyToReal p).orderAt r

/-- `polyOrder p r` equals `(polyToReal p).orderAt r`. -/
theorem polyOrder_eq_orderAt {i : ℕ} (p : Poly i) (r : Fin i → ℝ) :
    polyOrder p r = (polyToReal p).orderAt r := (rfl)

/-- `polyOrder p r = 0` iff `evalReal p r ≠ 0`. -/
theorem polyOrder_eq_zero_iff {i : ℕ} (p : Poly i) (r : Fin i → ℝ) :
    polyOrder p r = 0 ↔ evalReal p r ≠ 0 := by
  rw [polyOrder, MvPolynomial.orderAt_eq_zero_iff, ← evalReal_eq_eval_polyToReal]

/-- Equal orders imply identical vanishing at the two points. -/
theorem evalReal_eq_zero_iff_of_polyOrder_eq {i : ℕ} {p : Poly i} {r r' : Fin i → ℝ}
    (h : polyOrder p r = polyOrder p r') : evalReal p r = 0 ↔ evalReal p r' = 0 := by
  rw [evalReal_eq_eval_polyToReal, evalReal_eq_eval_polyToReal]
  exact TauCeti.eval_eq_zero_iff_of_orderAt_eq h

/-- `polyOrder` is additive on products. -/
theorem polyOrder_mul {i : ℕ} (p q : Poly i) (r : Fin i → ℝ) :
    polyOrder (p * q) r = polyOrder p r + polyOrder q r := by
  simp [polyOrder, polyToReal_mul, MvPolynomial.orderAt_mul]

/-- `polyOrder` of a finite product is the sum of orders. -/
theorem polyOrder_prod {i : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly i) (r : Fin i → ℝ) :
    polyOrder (∏ k ∈ s, f k) r = ∑ k ∈ s, polyOrder (f k) r := by
  simp [polyOrder, polyToReal, map_prod, MvPolynomial.orderAt_prod]

/-- `polyOrder` of a power `p ^ n` is `n • polyOrder p`. -/
theorem polyOrder_pow {i : ℕ} (p : Poly i) (n : ℕ) (r : Fin i → ℝ) :
    polyOrder (p ^ n) r = n • polyOrder p r := by
  simp [polyOrder, polyToReal, map_pow, MvPolynomial.orderAt_pow]

/-- `polyOrder` of an embedded polynomial equals its order at the prefix point. -/
theorem polyOrder_embedPoly {j i : ℕ} (h : j ≤ i) (p : Poly j) (r : Fin i → ℝ) :
    polyOrder (embedPoly h p) r = polyOrder p (prefixVec h r) := by
  have hren : polyToReal (embedPoly h p) =
      MvPolynomial.rename (Fin.castLE h) (polyToReal p) := by
    simp [polyToReal, embedPoly, MvPolynomial.map_rename]
  rw [polyOrder, hren, MvPolynomial.orderAt_rename (Fin.castLE_injective h)]
  rfl

/-- Any unit in `Poly i` has order `0` everywhere. -/
theorem polyOrder_eq_zero_of_isUnit {i : ℕ} {u : Poly i} (hu : IsUnit u) (r : Fin i → ℝ) :
    polyOrder u r = 0 := by
  rw [polyOrder_eq_zero_iff, evalReal_eq_eval_polyToReal]
  have hu' : IsUnit (polyToReal u) := hu.map (MvPolynomial.map (algebraMap ℚ ℝ))
  exact (hu'.map (MvPolynomial.eval r)).ne_zero

/-- Exact equivalence between `polyOrder` and the paper's partial-derivative characterization
(`main.tex:402`): `k ≤ polyOrder p r` iff every iterated partial derivative of `p` of total order
strictly less than `k` vanishes at `r`. -/
theorem le_polyOrder_iff_pderiv {i : ℕ} (p : Poly i) (r : Fin i → ℝ) (k : ℕ) :
    (k : ℕ∞) ≤ polyOrder p r ↔
      ∀ l : List (Fin i), l.length < k → evalReal (l.foldl (fun q v ↦ pderiv v q) p) r = 0 := by
  have hfold : ∀ (l : List (Fin i)) (q : Poly i),
      polyToReal (l.foldl (fun q v ↦ pderiv v q) q) =
        l.foldl (fun q v ↦ pderiv v q) (polyToReal q) := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons v vs ih =>
      intro q
      simp only [List.foldl_cons]
      rw [ih]
      have hp : polyToReal (pderiv v q) = pderiv v (polyToReal q) := by
        simpa [polyToReal] using (MvPolynomial.pderiv_map (φ := algebraMap ℚ ℝ) (i := v)).symm
      rw [hp]
  rw [polyOrder, MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
  refine forall₂_congr fun l _ ↦ ?_
  rw [evalReal_eq_eval_polyToReal, hfold]

/-- `p` is *order-invariant* on `R ⊆ ℝⁱ` if `polyOrder p r = polyOrder p r'` for all `r, r' ∈ R`
(`main.tex:403`). -/
def IsOrderInvariantOn {i : ℕ} (p : Poly i) (R : Set (Fin i → ℝ)) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, polyOrder p r = polyOrder p r'

/-- Characterization of `IsOrderInvariantOn`. -/
theorem isOrderInvariantOn_iff {i : ℕ} {p : Poly i} {R : Set (Fin i → ℝ)} :
    IsOrderInvariantOn p R ↔ ∀ r ∈ R, ∀ r' ∈ R, polyOrder p r = polyOrder p r' := Iff.rfl

/-- Over a preconnected set, order-invariance implies sign-invariance (`main.tex:395`). -/
theorem IsOrderInvariantOn.isSignInvariantOn {i : ℕ} {p : Poly i} {S : Set (Fin i → ℝ)}
    (hS : IsPreconnected S) (h : IsOrderInvariantOn p S) : IsSignInvariantOn p S := by
  rw [IsSignInvariantOn]
  have hreal := hS.signInvariant_eval_of_orderAt_eq h
  exact hreal.congr fun r _ ↦ (evalReal_eq_eval_polyToReal p r).symm

/-- Order-invariance is monotone under taking subsets. -/
theorem IsOrderInvariantOn.mono {i : ℕ} {p : Poly i} {S T : Set (Fin i → ℝ)}
    (h : IsOrderInvariantOn p T) (hST : S ⊆ T) : IsOrderInvariantOn p S :=
  fun r hr r' hr' ↦ h r (hST hr) r' (hST hr')

/-- Order-invariance is preserved under multiplication of polynomials. -/
theorem IsOrderInvariantOn.mul {i : ℕ} {p q : Poly i} {S : Set (Fin i → ℝ)}
    (hp : IsOrderInvariantOn p S) (hq : IsOrderInvariantOn q S) :
    IsOrderInvariantOn (p * q) S := by
  intro r hr r' hr'
  simp only [polyOrder, polyToReal, map_mul, MvPolynomial.orderAt_mul]
  exact congrArg₂ (· + ·) (hp r hr r' hr') (hq r hr r' hr')

/-- Order-invariance of a constant polynomial holds on any set. -/
theorem isOrderInvariantOn_C {i : ℕ} (c : ℚ) (S : Set (Fin i → ℝ)) :
    IsOrderInvariantOn (MvPolynomial.C c : Poly i) S := by
  intro r _ r' _
  by_cases hc : c = 0
  · simp [hc, polyOrder, polyToReal]
  · simp only [polyOrder, polyToReal, MvPolynomial.map_C]
    have hcr : (algebraMap ℚ ℝ) c ≠ 0 := (map_ne_zero (algebraMap ℚ ℝ)).mpr hc
    rw [MvPolynomial.orderAt_C_of_ne_zero hcr, MvPolynomial.orderAt_C_of_ne_zero hcr]

end Papers.arxiv_2512_14269
