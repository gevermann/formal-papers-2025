module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import Papers.arxiv_2509_07148.ArbitraryLabelings

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Young Conjugacy Class Algebras and Colored Hurwitz Numbers

This module formalizes the algebra $\mathbb{C}[S_N /\!/ Y]$ of group algebra elements constant on
Young conjugacy classes, the colored Hurwitz structure constants, the **Main Theorem** on products
of Young conjugacy class sums, non-degeneracy and non-commutativity witnesses on colored models
($N = 3$), and explicit counterexamples ($N = 2$, $m_1 = m_2 = 1$) documenting the missing factor
$\prod m_j! / N!$ in the intermediate displays Eq. `\eqref{eq:2}` and
`\label{obs:last-correspondence}` of Yury A. Neretin, *On algebras of conjugacy classes of
symmetric groups with respect to Young subgroups* (`arXiv:2509.07148v1`).

## Main declarations

- `Papers.«arxiv-2509.07148».youngClassSubalgebra`: the subalgebra $k[S_N /\!/ Y] \le k[S_N]$ of
  group algebra elements whose coefficients are constant on `Y`-conjugacy classes, identified with
  the centralizer of `youngSubgroup color` in `MonoidAlgebra k (Equiv.Perm Ω)`.
- `Papers.«arxiv-2509.07148».youngClassSubalgebra_eq_center`: when `ι` has at most one color,
  `youngClassSubalgebra k color = Subalgebra.center k (MonoidAlgebra k (Equiv.Perm Ω))`.
- `Papers.«arxiv-2509.07148».youngClassSum`, `youngClassSumAlg`, `youngClassSumOfNeckMess`:
  class sums $\gamma(\theta) = \sum_{p \in \Gamma[\theta]} p$.
- `Papers.«arxiv-2509.07148».youngClassSumBasis`: `Module.Basis` of `youngClassSubalgebra k color`
  formed by the `Y`-conjugacy class sums.
- `Papers.«arxiv-2509.07148».coloredHurwitzNumber`: the colored Hurwitz structure constant
  $c_{\mu\lambda}^\nu = (\#\mathrm{Aut}(\nu)) \sum_{\mathcal{H}^\circ \in
  \mathbf{Kop}_{\{m_j\}}[\lambda,\mu,\nu]} \frac{1}{\#\mathrm{Aut}(\mathcal{H}^\circ)}
  \in \mathbb{C}$, together with its exact natural-number ratio formula
  `coloredHurwitzNumber_eq_natCast`.
- `Papers.«arxiv-2509.07148».main_theorem_youngClassSum_mul`,
  `main_theorem_youngClassSumAlg_mul`, and `main_theorem_youngClassSumOfNeckMess_mul`: the
  **Main Theorem** proved verbatim over $\mathbb{C}$:
  $\gamma[\mu] \cdot \gamma[\lambda] = \sum_{\nu \in S_N /\!/ Y} c_{\mu\lambda}^\nu \cdot
  \gamma[\nu]$.
- `Papers.«arxiv-2509.07148».n3_youngSubgroup_proper`, `n3_main_theorem_instance`,
  `n3_youngClassSubalgebra_noncomm`: intended-domain witnesses at $N = 3$.
- `Papers.«arxiv-2509.07148».counterexample_unamended_eq2` and `counterexample_unamended_obs4`:
  formal disproofs of the unamended $N!$ displays at $N = 2, m_0 = m_1 = 1$.

## Source correspondence

- Section 4 (`hurwitz.tex:452-454`): `youngClassSubalgebra`.
- Section 9 (`hurwitz.tex:708-728`): `youngClassSum`,
  `coloredHurwitzNumber`, `main_theorem_youngClassSumOfNeckMess_mul`,
  `main_theorem_youngClassSum_mul`, `main_theorem_youngClassSumAlg_mul`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_07148

/-! ### 1. The Algebra `k[S_N // Y]` and its Class-Sum Basis -/

section Algebra

variable {Ω ι : Type*}

/-- Multiplication in `MonoidAlgebra k (Equiv.Perm Ω)` commutes with `single h 1` for every
`h ∈ youngSubgroup color` if and only if the coefficient function is constant on `Y`-conjugacy
classes. -/
theorem comm_single_youngSubgroup_iff_isYoungClassFunction {k : Type*} [Semiring k]
    (color : Ω → ι) (x : MonoidAlgebra k (Equiv.Perm Ω)) :
    (∀ h ∈ youngSubgroup color,
        MonoidAlgebra.single (h : Equiv.Perm Ω) (1 : k) * x =
          x * MonoidAlgebra.single (h : Equiv.Perm Ω) (1 : k)) ↔
      IsYoungClassFunction color x.coeff := by
  rw [isYoungClassFunction_iff_conj]
  constructor
  · intro hcomm h hh g
    have hc := congrArg (fun a : MonoidAlgebra k (Equiv.Perm Ω) => a.coeff (h * g)) (hcomm h hh)
    simpa [mul_assoc] using hc.symm
  · intro hconj h hh
    ext g
    have hc := hconj h hh (h⁻¹ * g)
    simpa [mul_assoc] using hc.symm

/-- The subalgebra `k[S_N // Y] ≤ MonoidAlgebra k (Equiv.Perm Ω)` consisting of group algebra
elements whose coefficients are constant on `Y`-conjugacy classes. Closure under multiplication is
established directly via commutation with the group basis elements of `youngSubgroup color`. -/
def youngClassSubalgebra (k : Type*) [CommSemiring k] (color : Ω → ι) :
    Subalgebra k (MonoidAlgebra k (Equiv.Perm Ω)) where
  carrier := {x : MonoidAlgebra k (Equiv.Perm Ω) | IsYoungClassFunction color x.coeff}
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, ← comm_single_youngSubgroup_iff_isYoungClassFunction] at hx hy ⊢
    intro h hh
    rw [← mul_assoc, hx h hh, mul_assoc, hy h hh, ← mul_assoc]
  one_mem' := by
    rw [Set.mem_ofPred_eq, ← comm_single_youngSubgroup_iff_isYoungClassFunction]
    intro h _
    rw [mul_one, one_mul]
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, ← comm_single_youngSubgroup_iff_isYoungClassFunction] at hx hy ⊢
    intro h hh
    rw [mul_add, add_mul, hx h hh, hy h hh]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, ← comm_single_youngSubgroup_iff_isYoungClassFunction]
    intro h _
    rw [mul_zero, zero_mul]
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq, ← comm_single_youngSubgroup_iff_isYoungClassFunction]
    intro h _
    exact (Algebra.commutes r (MonoidAlgebra.single (h : Equiv.Perm Ω) (1 : k))).symm

@[simp]
theorem mem_youngClassSubalgebra_iff {k : Type*} [CommSemiring k] (color : Ω → ι)
    (x : MonoidAlgebra k (Equiv.Perm Ω)) :
    x ∈ youngClassSubalgebra k color ↔ IsYoungClassFunction color x.coeff :=
  Iff.rfl

/-- Characterization of `youngClassSubalgebra k color` as the centralizer in `k[S_N]` of the
generators `single h 1` for `h ∈ youngSubgroup color`. -/
theorem mem_youngClassSubalgebra_iff_comm {k : Type*} [CommSemiring k] (color : Ω → ι)
    (x : MonoidAlgebra k (Equiv.Perm Ω)) :
    x ∈ youngClassSubalgebra k color ↔
      ∀ h ∈ youngSubgroup color,
        MonoidAlgebra.single (h : Equiv.Perm Ω) (1 : k) * x =
          x * MonoidAlgebra.single (h : Equiv.Perm Ω) (1 : k) :=
  (comm_single_youngSubgroup_iff_isYoungClassFunction color x).symm

/-- When all elements of `Ω` share a single color (`[Subsingleton ι]`), `youngSubgroup color = ⊤`
and `youngClassSubalgebra k color` specializes to the center `Subalgebra.center k k[S_N]`. -/
theorem youngClassSubalgebra_eq_center (k : Type*) [CommSemiring k] [Subsingleton ι]
    (color : Ω → ι) :
    youngClassSubalgebra k color = Subalgebra.center k (MonoidAlgebra k (Equiv.Perm Ω)) := by
  ext x
  rw [mem_youngClassSubalgebra_iff, isYoungClassFunction_iff_conj,
    MonoidAlgebra.mem_center_iff_coeff_conj]
  simp [youngSubgroup_eq_top color]

/-- The class sum `γ(θ) = ∑_{p ∈ Γ[θ]} p` in `MonoidAlgebra k (Equiv.Perm Ω)`. -/
noncomputable def youngClassSum (k : Type*) [Semiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (θ : YoungConjClasses color) : MonoidAlgebra k (Equiv.Perm Ω) :=
  ∑ p ∈ youngConjugacyClass color θ, MonoidAlgebra.single p (1 : k)

/-- Explicit coefficient formula for `youngClassSum k color θ` at `g : Equiv.Perm Ω`. -/
theorem coeff_youngClassSum (k : Type*) [Semiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) [DecidableEq (YoungConjClasses color)] (θ : YoungConjClasses color)
    (g : Equiv.Perm Ω) :
    (youngClassSum k color θ).coeff g =
      if Quotient.mk (youngConjSetoid color) g = θ then (1 : k) else 0 := by
  classical
  rw [youngClassSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (youngConjugacyClass color θ) g (fun _ => (1 : k))]
  simp [mem_youngConjugacyClass_iff]

/-- Every class sum `youngClassSum k color θ` belongs to `youngClassSubalgebra k color`. -/
theorem youngClassSum_mem_subalgebra (k : Type*) [CommSemiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (θ : YoungConjClasses color) :
    youngClassSum k color θ ∈ youngClassSubalgebra k color := by
  classical
  rw [mem_youngClassSubalgebra_iff]
  intro g₁ g₂ hg
  rw [coeff_youngClassSum, coeff_youngClassSum, Quotient.sound hg]

/-- The class sum `γ(θ)` bundled as an element of `youngClassSubalgebra k color`. -/
noncomputable def youngClassSumAlg (k : Type*) [CommSemiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (θ : YoungConjClasses color) : youngClassSubalgebra k color :=
  ⟨youngClassSum k color θ, youngClassSum_mem_subalgebra k color θ⟩

@[simp]
theorem coe_youngClassSumAlg (k : Type*) [CommSemiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (θ : YoungConjClasses color) :
    (youngClassSumAlg k color θ : MonoidAlgebra k (Equiv.Perm Ω)) = youngClassSum k color θ := by
  rfl

/-- Constant coefficient function on `YoungConjClasses color` induced by an element
`x ∈ youngClassSubalgebra k color`. -/
noncomputable def youngClassCoeffFn {k : Type*} [CommSemiring k]
    (color : Ω → ι) {x : MonoidAlgebra k (Equiv.Perm Ω)}
    (hx : x ∈ youngClassSubalgebra k color) : YoungConjClasses color → k :=
  Quotient.lift x.coeff fun g₁ g₂ hg => by
    obtain ⟨φ, hφ⟩ := (isYoungClassFunction_iff_factors color x.coeff).mp
      ((mem_youngClassSubalgebra_iff color x).mp hx)
    rw [hφ g₁, hφ g₂, Quotient.sound hg]

@[simp]
theorem youngClassCoeffFn_mk {k : Type*} [CommSemiring k]
    (color : Ω → ι) {x : MonoidAlgebra k (Equiv.Perm Ω)}
    (hx : x ∈ youngClassSubalgebra k color) (g : Equiv.Perm Ω) :
    youngClassCoeffFn color hx (Quotient.mk (youngConjSetoid color) g) = x.coeff g := by
  rfl

/-- Expansion of any element `x ∈ youngClassSubalgebra k color` as a linear combination of the
`Y`-conjugacy class sums `youngClassSum k color θ` weighted by its constant coefficient on each
class. -/
theorem eq_sum_youngClassSum_of_mem {k : Type*} [CommSemiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) {x : MonoidAlgebra k (Equiv.Perm Ω)} (hx : x ∈ youngClassSubalgebra k color) :
    x = ∑ θ : YoungConjClasses color,
      youngClassCoeffFn color hx θ • youngClassSum k color θ := by
  classical
  ext g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_youngClassSum, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (Quotient.mk (youngConjSetoid color) g)
    (youngClassCoeffFn color hx)]
  simp

/-- Coordinate isomorphism sending `x ∈ youngClassSubalgebra k color` to the function on
`YoungConjClasses color` reading its constant coefficient on each `Y`-conjugacy class. -/
noncomputable def youngClassCoordLinearEquiv (k : Type*) [CommSemiring k] [Fintype Ω]
    [DecidableEq Ω] (color : Ω → ι) :
    youngClassSubalgebra k color ≃ₗ[k] (YoungConjClasses color →₀ k) := by
  classical
  refine LinearEquiv.ofLinearMap
    { toFun := fun x => Finsupp.equivFunOnFinite.symm (youngClassCoeffFn color x.2)
      map_add' := fun x y => by
        ext θ
        exact Quotient.inductionOn θ fun g => rfl
      map_smul' := fun r x => by
        ext θ
        exact Quotient.inductionOn θ fun g => rfl }
    { toFun := fun f =>
        ⟨∑ θ : YoungConjClasses color, f θ • youngClassSum k color θ,
          Subalgebra.sum_mem _ fun θ _ => Subalgebra.smul_mem _
            (youngClassSum_mem_subalgebra k color θ) _⟩
      map_add' := fun f₁ f₂ => Subtype.ext <| by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => Subtype.ext <| by
        simp [Finset.smul_sum, mul_smul] }
    (LinearMap.ext fun f => by
      ext θ
      refine Quotient.inductionOn θ fun g => ?_
      change (∑ τ : YoungConjClasses color, f τ • youngClassSum k color τ).coeff g =
        f (Quotient.mk (youngConjSetoid color) g)
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_youngClassSum, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ (Quotient.mk (youngConjSetoid color) g)]
      simp)
    (LinearMap.ext fun x => Subtype.ext (eq_sum_youngClassSum_of_mem color x.2).symm)

/-- The `Y`-conjugacy class sums `γ(θ)` form a canonical `k`-module basis of
`youngClassSubalgebra k color`. -/
noncomputable def youngClassSumBasis (k : Type*) [CommSemiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) :
    Module.Basis (YoungConjClasses color) k (youngClassSubalgebra k color) :=
  Module.Basis.ofRepr (youngClassCoordLinearEquiv k color)

@[simp]
theorem youngClassSumBasis_apply (k : Type*) [CommSemiring k] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (θ : YoungConjClasses color) :
    youngClassSumBasis k color θ = youngClassSumAlg k color θ := by
  classical
  apply Subtype.ext
  change ∑ τ : YoungConjClasses color,
      (Finsupp.single θ (1 : k)) τ • youngClassSum k color τ =
    youngClassSum k color θ
  simp [Finsupp.single_apply]

/-- Class sum `γ[θ]` indexed by an isomorphism class of neck messes `θ` with bead multiplicities
`colorMult color` via `youngConjugacyClassOfNeckMess`. -/
noncomputable def youngClassSumOfNeckMess (k : Type*) [Semiring k] [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (color : Ω → ι) (θ : NeckMessClassWithMult (colorMult color)) :
    MonoidAlgebra k (Equiv.Perm Ω) :=
  ∑ p ∈ youngConjugacyClassOfNeckMess color θ, MonoidAlgebra.single p (1 : k)

@[simp]
theorem youngClassSumOfNeckMess_eq_youngClassSum (k : Type*) [Semiring k] [Fintype Ω]
    [DecidableEq Ω] [DecidableEq ι] (color : Ω → ι)
    (θ : NeckMessClassWithMult (colorMult color)) :
    youngClassSumOfNeckMess k color θ =
      youngClassSum k color ((observation1_youngConjClasses_equiv color).symm θ) := by
  rw [youngClassSumOfNeckMess, youngClassSum, youngConjugacyClassOfNeckMess_def]

/-- Compatibility between `youngClassSum` on `YoungConjClasses color` and `youngClassSumOfNeckMess`
under `permNeckMessClass`. -/
theorem youngClassSum_eq_youngClassSumOfNeckMess (k : Type*) [Semiring k] [Fintype Ω]
    [DecidableEq Ω] [DecidableEq ι] (color : Ω → ι) (θ : YoungConjClasses color) :
    youngClassSum k color θ = youngClassSumOfNeckMess k color (permNeckMessClass color θ) := by
  rw [youngClassSumOfNeckMess_eq_youngClassSum, ← observation1_youngConjClasses_equiv_apply,
    Equiv.symm_apply_apply]

end Algebra

/-! ### 2. Colored Hurwitz Numbers and the Main Theorem (Section 9) -/

section MainTheorem

variable {Ω ι : Type*}

/-- **Colored Hurwitz number** `c_{μ,λ}^ν ∈ ℂ`:
`c_{μ,λ}^ν := (#Aut(ν)) ∑_{H° ∈ \kop_{\{m_j\}}[λ,μ,ν]} (1 / #Aut(H°))`.
In `γ[μ] · γ[λ] = ∑_ν c_{μ,λ}^ν · γ[ν]`, the first subscript `μ` corresponds to the left factor
`v ∈ Γ[μ]` (`midIR-farUV`) and the second subscript `λ` corresponds to the right factor
`u ∈ Γ[λ]` (`nearIR-farUV`) in `w = v * u` (`plus nearIR-midIR`). -/
noncomputable def coloredHurwitzNumber [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (lam mu nu : NeckMessClass ι) : ℂ :=
  (nu.autCard : ℂ) *
    ∑ H : ColoredSurfaceWithProfile m lam mu nu, ((H.1.autCard : ℂ))⁻¹

/-- Combinatorial factorization triple count: for fixed `w : Equiv.Perm Ω`, the number of pairs
`(u, v) ∈ Γ[λ] × Γ[μ]` satisfying `v * u = w` depends only on the `Y`-conjugacy class of `w`. -/
theorem card_factorPairs_eq_of_youngConj [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    (θ₁ θ₂ : YoungConjClasses color) {w₁ w₂ : Equiv.Perm Ω} (hw : YoungConj color w₁ w₂) :
    #{uv : Equiv.Perm Ω × Equiv.Perm Ω |
        uv.1 ∈ youngConjugacyClass color θ₁ ∧
        uv.2 ∈ youngConjugacyClass color θ₂ ∧
        uv.2 * uv.1 = w₁} =
      #{uv : Equiv.Perm Ω × Equiv.Perm Ω |
        uv.1 ∈ youngConjugacyClass color θ₁ ∧
        uv.2 ∈ youngConjugacyClass color θ₂ ∧
        uv.2 * uv.1 = w₂} := by
  obtain ⟨h, hh, rfl⟩ := hw
  have hinv : h⁻¹ ∈ youngSubgroup color := (youngSubgroup color).inv_mem hh
  refine Finset.card_bij (fun uv _ => (h * uv.1 * h⁻¹, h * uv.2 * h⁻¹)) ?_ ?_ ?_
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_youngConjugacyClass_iff] at huv ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [← huv.1]
      exact Quotient.sound ⟨h⁻¹, hinv, by group⟩
    · rw [← huv.2.1]
      exact Quotient.sound ⟨h⁻¹, hinv, by group⟩
    · calc
        (h * uv.2 * h⁻¹) * (h * uv.1 * h⁻¹)
          = h * (uv.2 * uv.1) * h⁻¹ := by group
        _ = h * w₁ * h⁻¹ := by rw [huv.2.2]
  · intro uv₁ _ uv₂ _ heq
    have h1 : h * uv₁.1 * h⁻¹ = h * uv₂.1 * h⁻¹ := congrArg Prod.fst heq
    have h2 : h * uv₁.2 * h⁻¹ = h * uv₂.2 * h⁻¹ := congrArg Prod.snd heq
    refine Prod.ext ?_ ?_
    · calc
        uv₁.1 = h⁻¹ * (h * uv₁.1 * h⁻¹) * h := by group
        _ = h⁻¹ * (h * uv₂.1 * h⁻¹) * h := by rw [h1]
        _ = uv₂.1 := by group
    · calc
        uv₁.2 = h⁻¹ * (h * uv₁.2 * h⁻¹) * h := by group
        _ = h⁻¹ * (h * uv₂.2 * h⁻¹) * h := by rw [h2]
        _ = uv₂.2 := by group
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_youngConjugacyClass_iff] at huv
    refine ⟨(h⁻¹ * uv.1 * h, h⁻¹ * uv.2 * h), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_youngConjugacyClass_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [← huv.1]
        exact Quotient.sound ⟨h, hh, by group⟩
      · rw [← huv.2.1]
        exact Quotient.sound ⟨h, hh, by group⟩
      · calc
          (h⁻¹ * uv.2 * h) * (h⁻¹ * uv.1 * h)
            = h⁻¹ * (uv.2 * uv.1) * h := by group
          _ = h⁻¹ * (h * w₁ * h⁻¹) * h := by rw [huv.2.2]
          _ = w₁ := by group
    · refine Prod.ext (by group) (by group)

/-- Summing the fiber sizes over `w ∈ Γ[ν]` equals the total number of triples
`(u, v, w) ∈ Γ[λ] × Γ[μ] × Γ[ν]` with `w = v * u`, which by
`observation4_colorLabeled_equiv_triples` equals
`Fintype.card (ColorLabeledSurfaceWithProfile color lam.1 mu.1 nu.1)`. -/
theorem card_colorLabeledSurfaceWithProfile_eq_mul_card_class [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (color : Ω → ι)
    (lam mu nu : NeckMessClassWithMult (colorMult color))
    {w₀ : Equiv.Perm Ω} (hw₀ : w₀ ∈ youngConjugacyClassOfNeckMess color nu) :
    Fintype.card (ColorLabeledSurfaceWithProfile color lam.1 mu.1 nu.1) =
      #{uv : Equiv.Perm Ω × Equiv.Perm Ω |
          uv.1 ∈ youngConjugacyClassOfNeckMess color lam ∧
          uv.2 ∈ youngConjugacyClassOfNeckMess color mu ∧
          uv.2 * uv.1 = w₀} *
        (youngConjugacyClassOfNeckMess color nu).card := by
  classical
  let θlam := (observation1_youngConjClasses_equiv color).symm lam
  let θmu := (observation1_youngConjClasses_equiv color).symm mu
  let θnu := (observation1_youngConjClasses_equiv color).symm nu
  let S : Finset (Equiv.Perm Ω × Equiv.Perm Ω × Equiv.Perm Ω) :=
    Finset.univ.filter fun t =>
      t.1 ∈ youngConjugacyClassOfNeckMess color lam ∧
      t.2.1 ∈ youngConjugacyClassOfNeckMess color mu ∧
      t.2.2 ∈ youngConjugacyClassOfNeckMess color nu ∧
      t.2.2 = t.2.1 * t.1
  have hS : Fintype.card (ColorLabeledSurfaceWithProfile color lam.1 mu.1 nu.1) = S.card := by
    rw [Fintype.card_congr (observation4_colorLabeled_equiv_triples color lam mu nu),
      Fintype.card_subtype]
  rw [hS]
  have hpart : S.card = ∑ w ∈ youngConjugacyClassOfNeckMess color nu,
      #{t ∈ S | t.2.2 = w} := by
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun t : Equiv.Perm Ω × Equiv.Perm Ω × Equiv.Perm Ω => t.2.2)
      (s := S) (t := youngConjugacyClassOfNeckMess color nu) ?_
    intro t ht
    exact ((Finset.mem_filter.mp ht).2).2.2.1
  rw [hpart]
  have hconst : ∀ w ∈ youngConjugacyClassOfNeckMess color nu,
      #{t ∈ S | t.2.2 = w} =
        #{uv : Equiv.Perm Ω × Equiv.Perm Ω |
          uv.1 ∈ youngConjugacyClassOfNeckMess color lam ∧
          uv.2 ∈ youngConjugacyClassOfNeckMess color mu ∧
          uv.2 * uv.1 = w₀} := by
    intro w hw
    have hbij : #{t ∈ S | t.2.2 = w} =
        #{uv : Equiv.Perm Ω × Equiv.Perm Ω |
          uv.1 ∈ youngConjugacyClassOfNeckMess color lam ∧
          uv.2 ∈ youngConjugacyClassOfNeckMess color mu ∧
          uv.2 * uv.1 = w} := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
      · intro t ht
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.2.symm.trans ht.2⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter] at ht₁ ht₂
        exact Prod.ext (Prod.mk.inj heq).1
          (Prod.ext (Prod.mk.inj heq).2 (ht₁.2.trans ht₂.2.symm))
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        refine ⟨(uv.1, uv.2, w), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨huv.1, huv.2.1, hw, huv.2.2.symm⟩, trivial⟩
    rw [hbij]
    have hw_conj : YoungConj color w w₀ := by
      rw [youngConjugacyClassOfNeckMess_def] at hw hw₀
      have h1 := (mem_youngConjugacyClass_iff color θnu w).mp hw
      have h2 := (mem_youngConjugacyClass_iff color θnu w₀).mp hw₀
      exact Quotient.exact (h1.trans h2.symm)
    simp only [youngConjugacyClassOfNeckMess_def]
    exact card_factorPairs_eq_of_youngConj color θlam θmu hw_conj
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Ratio formula showing that `coloredHurwitzNumber` equals
`#\wh\kop^{\mathrm{col}}[λ,μ,ν] / #Γ[ν]` over `ℂ`. -/
theorem coloredHurwitzNumber_eq_ratio [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (color : Ω → ι) (lam mu nu : NeckMessClassWithMult (colorMult color)) :
    coloredHurwitzNumber (colorMult color) lam.1 mu.1 nu.1 =
      (Fintype.card (ColorLabeledSurfaceWithProfile color lam.1 mu.1 nu.1) : ℂ) /
        ((youngConjugacyClassOfNeckMess color nu).card : ℂ) := by
  have hY_pos : (0 : ℕ) < Nat.card (youngSubgroup color) := Nat.card_pos
  have hY_ne : (Nat.card (youngSubgroup color) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hY_pos.ne'
  have hclass_mul := congrArg (Nat.cast (R := ℂ))
    (card_youngConjugacyClassOfNeckMess_mul_autCard color nu)
  rw [Nat.cast_mul] at hclass_mul
  have hclass_pos : 0 < (youngConjugacyClassOfNeckMess color nu).card := by
    rw [youngConjugacyClassOfNeckMess_def]
    exact (youngConjugacyClass_nonempty color
      ((observation1_youngConjClasses_equiv color).symm nu)).card_pos
  have hclass_ne : ((youngConjugacyClassOfNeckMess color nu).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hclass_pos.ne'
  have hsurf := card_colorLabeledSurfaceWithProfile_eq_sum ℂ color lam.1 mu.1 nu.1
  rw [eq_div_iff hclass_ne]
  apply mul_left_cancel₀ hY_ne
  calc
    (Nat.card (youngSubgroup color) : ℂ) *
        (coloredHurwitzNumber (colorMult color) lam.1 mu.1 nu.1 *
          ((youngConjugacyClassOfNeckMess color nu).card : ℂ))
      = (((youngConjugacyClassOfNeckMess color nu).card : ℂ) * (nu.1.autCard : ℂ)) *
          ((Nat.card (youngSubgroup color) : ℂ) *
            ∑ H : ColoredSurfaceWithProfile (colorMult color) lam.1 mu.1 nu.1,
              ((H.1.autCard : ℂ))⁻¹) := by
          unfold coloredHurwitzNumber
          ring
    _ = (Nat.card (youngSubgroup color) : ℂ) *
          (Fintype.card (ColorLabeledSurfaceWithProfile color lam.1 mu.1 nu.1) : ℂ) := by
          rw [hclass_mul, ← hsurf]

/-- For any representative `w₀ ∈ Γ[ν]`, the colored Hurwitz number `c_{μ,λ}^ν` equals the natural
number of pairs `(u, v) ∈ Γ[λ] × Γ[μ]` with `v * u = w₀`. -/
theorem coloredHurwitzNumber_eq_natCast [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (color : Ω → ι) (lam mu nu : NeckMessClassWithMult (colorMult color))
    {w₀ : Equiv.Perm Ω} (hw₀ : w₀ ∈ youngConjugacyClassOfNeckMess color nu) :
    coloredHurwitzNumber (colorMult color) lam.1 mu.1 nu.1 =
      ((#{uv : Equiv.Perm Ω × Equiv.Perm Ω |
          uv.1 ∈ youngConjugacyClassOfNeckMess color lam ∧
          uv.2 ∈ youngConjugacyClassOfNeckMess color mu ∧
          uv.2 * uv.1 = w₀} : ℕ) : ℂ) := by
  have hclass_pos : 0 < (youngConjugacyClassOfNeckMess color nu).card :=
    Finset.Nonempty.card_pos ⟨w₀, hw₀⟩
  have hclass_ne : ((youngConjugacyClassOfNeckMess color nu).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hclass_pos.ne'
  rw [coloredHurwitzNumber_eq_ratio color lam mu nu,
    card_colorLabeledSurfaceWithProfile_eq_mul_card_class color lam mu nu hw₀,
    Nat.cast_mul, mul_div_cancel_right₀ _ hclass_ne]

/-- Coefficient of the product `youngClassSum R color θ₂ * youngClassSum R color θ₁` at any
permutation `w : Equiv.Perm Ω`: it counts pairs `(u, v) ∈ Γ[θ₁] × Γ[θ₂]` with `v * u = w`. -/
theorem coeff_youngClassSum_mul {R : Type*} [Semiring R] [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (θ₁ θ₂ : YoungConjClasses color) (w : Equiv.Perm Ω) :
    (youngClassSum R color θ₂ * youngClassSum R color θ₁).coeff w =
      ((#{uv : Equiv.Perm Ω × Equiv.Perm Ω |
          uv.1 ∈ youngConjugacyClass color θ₁ ∧
          uv.2 ∈ youngConjugacyClass color θ₂ ∧
          uv.2 * uv.1 = w} : ℕ) : R) := by
  classical
  rw [youngClassSum, youngClassSum, Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product']
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun vu _ => (vu.2, vu.1)) ?_ ?_ ?_
  · intro vu hvu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hvu ⊢
    exact ⟨hvu.1.2, hvu.1.1, hvu.2⟩
  · intro vu₁ _ vu₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    exact ⟨(uv.2, uv.1), by simp [huv.1, huv.2.1, huv.2.2], rfl⟩

/-- **Main Theorem** (indexed by neck-mess classes via `observation1_youngConjClasses_equiv`):
for all `λ, μ ∈ S_N // Y`,
`γ[μ] · γ[λ] = ∑_{ν ∈ S_N // Y} c_{μ,λ}^ν · γ[ν]` in `MonoidAlgebra ℂ (Equiv.Perm Ω)`. -/
theorem main_theorem_youngClassSumOfNeckMess_mul [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    [DecidableEq ι] (color : Ω → ι)
    (lam mu : NeckMessClassWithMult (colorMult color)) :
    youngClassSumOfNeckMess ℂ color mu * youngClassSumOfNeckMess ℂ color lam =
      ∑ nu : NeckMessClassWithMult (colorMult color),
        coloredHurwitzNumber (colorMult color) lam.1 mu.1 nu.1 •
          youngClassSumOfNeckMess ℂ color nu := by
  classical
  ext w
  rw [youngClassSumOfNeckMess_eq_youngClassSum, youngClassSumOfNeckMess_eq_youngClassSum,
    coeff_youngClassSum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  let nu₀ : NeckMessClassWithMult (colorMult color) :=
    permNeckMessClass color (Quotient.mk (youngConjSetoid color) w)
  have hw₀ : w ∈ youngConjugacyClassOfNeckMess color nu₀ := by
    rw [mem_youngConjugacyClassOfNeckMess_iff, permNeckMessClass_mk]
  have hsum : ∑ nu : NeckMessClassWithMult (colorMult color),
        (coloredHurwitzNumber (colorMult color) lam.1 mu.1 nu.1 •
          youngClassSumOfNeckMess ℂ color nu).coeff w =
      coloredHurwitzNumber (colorMult color) lam.1 mu.1 nu₀.1 := by
    simp only [youngClassSumOfNeckMess_eq_youngClassSum, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, coeff_youngClassSum, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hiff : ∀ nu : NeckMessClassWithMult (colorMult color),
        (Quotient.mk (youngConjSetoid color) w =
          (observation1_youngConjClasses_equiv color).symm nu) ↔ nu = nu₀ := by
      intro nu
      rw [Equiv.eq_symm_apply, observation1_youngConjClasses_equiv_apply]
      exact eq_comm
    simp only [hiff]
    rw [Finset.sum_ite_eq' Finset.univ nu₀]
    simp
  rw [hsum, coloredHurwitzNumber_eq_natCast color lam mu nu₀ hw₀]
  simp only [youngConjugacyClassOfNeckMess_def]

/-- **Main Theorem** (indexed directly by `YoungConjClasses color = S_N // Y`):
for all `λ, μ ∈ YoungConjClasses color`,
`γ(μ) · γ(λ) = ∑_{ν ∈ S_N // Y} c_{μ,λ}^ν · γ(ν)` in `MonoidAlgebra ℂ (Equiv.Perm Ω)`. -/
theorem main_theorem_youngClassSum_mul [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (color : Ω → ι) (lam mu : YoungConjClasses color) :
    youngClassSum ℂ color mu * youngClassSum ℂ color lam =
      ∑ nu : YoungConjClasses color,
        coloredHurwitzNumber (colorMult color)
          (permNeckMessClass color lam).1
          (permNeckMessClass color mu).1
          (permNeckMessClass color nu).1 •
          youngClassSum ℂ color nu := by
  rw [youngClassSum_eq_youngClassSumOfNeckMess ℂ color mu,
    youngClassSum_eq_youngClassSumOfNeckMess ℂ color lam,
    main_theorem_youngClassSumOfNeckMess_mul color
      (permNeckMessClass color lam) (permNeckMessClass color mu)]
  refine (Equiv.sum_comp (observation1_youngConjClasses_equiv color)
    (fun nu => coloredHurwitzNumber (colorMult color)
      (permNeckMessClass color lam).1
      (permNeckMessClass color mu).1
      nu.1 • youngClassSumOfNeckMess ℂ color nu)).symm.trans ?_
  refine Finset.sum_congr rfl fun nu _ => ?_
  simp only [observation1_youngConjClasses_equiv_apply,
    ← youngClassSum_eq_youngClassSumOfNeckMess ℂ color nu]

/-- **Main Theorem** inside the subalgebra `youngClassSubalgebra ℂ color = ℂ[S_N // Y]`. -/
theorem main_theorem_youngClassSumAlg_mul [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (color : Ω → ι) (lam mu : YoungConjClasses color) :
    youngClassSumAlg ℂ color mu * youngClassSumAlg ℂ color lam =
      ∑ nu : YoungConjClasses color,
        coloredHurwitzNumber (colorMult color)
          (permNeckMessClass color lam).1
          (permNeckMessClass color mu).1
          (permNeckMessClass color nu).1 •
          youngClassSumAlg ℂ color nu := by
  apply Subtype.ext
  push_cast
  exact main_theorem_youngClassSum_mul color lam mu

end MainTheorem

/-! ### 3. Intended-Domain Non-Vacuity ($N = 3$) and Counterexamples for Unamended Section 8
Displays ($N = 2$) -/

section NonVacuityAndCounterexamples

/-- Non-degenerate 2-coloring on `Fin 3` with color multiplicities `m 0 = 2`, `m 1 = 1`:
elements `0, 1` have color `0` and element `2` has color `1`. -/
def n3Color (i : Fin 3) : Fin 2 :=
  if i.1 < 2 then 0 else 1

/-- On `(Fin 3, n3Color)`, the Young subgroup `Y ≅ S_2 × S_1` has order `2`, hence is strictly
nontrivial (`⊥ < Y`) and strictly proper (`Y < ⊤`, since `#S_3 = 6`). -/
theorem n3_youngSubgroup_proper :
    ⊥ < youngSubgroup n3Color ∧ youngSubgroup n3Color < ⊤ := by
  have hcard : Nat.card (youngSubgroup n3Color) = 2 := by
    rw [card_youngSubgroup n3Color]
    have hm0 : colorMult n3Color 0 = 2 := by decide
    have hm1 : colorMult n3Color 1 = 1 := by decide
    rw [Fin.prod_univ_two, hm0, hm1]
    decide
  constructor
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  · rw [lt_top_iff_ne_top]
    intro htop
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [htop, Subgroup.card_top, h6] at hcard
    omega

/-- Non-trivial Main Theorem witness on `(Fin 3, n3Color)`: for the transposition `s₀₂ = swap 0 2`
that exchanges colors `0` and `1`, its `Y`-conjugacy class `Γ[θ]` has `2` elements (`swap 0 2` and
`swap 1 2`), and the Main Theorem expands `γ(θ) * γ(θ)` with a positive colored Hurwitz number
`c_{θ,θ}^{[1]} = 2` at the identity class (`swap 0 2 * swap 0 2 = 1` and `swap 1 2 * swap 1 2 = 1`)
plus a positive contribution on the 3-cycle class. -/
theorem n3_main_theorem_instance :
    let θ : YoungConjClasses n3Color := Quotient.mk (youngConjSetoid n3Color) (Equiv.swap 0 2)
    let idClass : YoungConjClasses n3Color := Quotient.mk (youngConjSetoid n3Color) 1
    (youngConjugacyClass n3Color θ).card = 2 ∧
      coloredHurwitzNumber (colorMult n3Color)
        (permNeckMessClass n3Color θ).1
        (permNeckMessClass n3Color θ).1
        (permNeckMessClass n3Color idClass).1 = 2 ∧
      youngClassSum ℂ n3Color θ * youngClassSum ℂ n3Color θ =
        ∑ nu : YoungConjClasses n3Color,
          coloredHurwitzNumber (colorMult n3Color)
            (permNeckMessClass n3Color θ).1
            (permNeckMessClass n3Color θ).1
            (permNeckMessClass n3Color nu).1 •
            youngClassSum ℂ n3Color nu := by
  intro θ idClass
  have hcard : (youngConjugacyClass n3Color θ).card = 2 := by
    have h := card_youngConjugacyClass_mul_card_youngCentralizer n3Color (Equiv.swap 0 2)
    have hY : Nat.card (youngSubgroup n3Color) = 2 := by
      rw [card_youngSubgroup n3Color, Fin.prod_univ_two]
      have hm0 : colorMult n3Color 0 = 2 := by decide
      have hm1 : colorMult n3Color 1 = 1 := by decide
      rw [hm0, hm1]
      decide
    have hcent : Nat.card (youngCentralizer n3Color (Equiv.swap 0 2)) = 1 := by
      have htriv : ∀ h : youngSubgroup n3Color,
          h ∈ youngCentralizer n3Color (Equiv.swap 0 2) → h = 1 := by
        intro h hh
        have hhcomm : (h : Equiv.Perm (Fin 3)) * Equiv.swap 0 2 =
            Equiv.swap 0 2 * (h : Equiv.Perm (Fin 3)) :=
          (mem_youngCentralizer_iff_commute n3Color (Equiv.swap 0 2) h).mp hh
        have hfix2 : (h : Equiv.Perm (Fin 3)) 2 = 2 := by
          have hc := (mem_youngSubgroup_iff n3Color (h : Equiv.Perm (Fin 3))).mp h.2 2
          have h2 : n3Color 2 = 1 := by decide
          rw [h2] at hc
          generalize h2val : (h : Equiv.Perm (Fin 3)) 2 = j at hc
          fin_cases j
          · exfalso; revert hc; decide
          · exfalso; revert hc; decide
          · rfl
        have hfix0 : (h : Equiv.Perm (Fin 3)) 0 = 0 := by
          have hc := DFunLike.congr_fun hhcomm 2
          simpa [Equiv.Perm.mul_apply, hfix2, Equiv.swap_apply_right] using hc
        apply Subtype.ext
        refine Equiv.ext fun i => ?_
        fin_cases i
        · exact hfix0
        · have hinj0 : (h : Equiv.Perm (Fin 3)) 1 ≠ 0 := fun heq => by
            have := (h : Equiv.Perm (Fin 3)).injective (heq.trans hfix0.symm)
            revert this; decide
          have hinj2 : (h : Equiv.Perm (Fin 3)) 1 ≠ 2 := fun heq => by
            have := (h : Equiv.Perm (Fin 3)).injective (heq.trans hfix2.symm)
            revert this; decide
          generalize h1val : (h : Equiv.Perm (Fin 3)) 1 = j at hinj0 hinj2
          fin_cases j
          · exact False.elim (hinj0 rfl)
          · exact h1val
          · exact False.elim (hinj2 rfl)
        · exact hfix2
      have hsub : Subsingleton (youngCentralizer n3Color (Equiv.swap 0 2)) :=
        ⟨fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => Subtype.ext ((htriv h₁ hh₁).trans (htriv h₂ hh₂).symm)⟩
      exact Nat.card_unique
    rw [hY, hcent, mul_one] at h
    exact h
  refine ⟨hcard, ?_, main_theorem_youngClassSum_mul n3Color θ θ⟩
  have hid : (1 : Equiv.Perm (Fin 3)) ∈
      youngConjugacyClassOfNeckMess n3Color (permNeckMessClass n3Color idClass) := by
    rw [mem_youngConjugacyClassOfNeckMess_iff, permNeckMessClass_mk]
  rw [coloredHurwitzNumber_eq_natCast n3Color
    (permNeckMessClass n3Color θ) (permNeckMessClass n3Color θ)
    (permNeckMessClass n3Color idClass) hid]
  have hcount : #{uv : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) |
      uv.1 ∈ youngConjugacyClassOfNeckMess n3Color (permNeckMessClass n3Color θ) ∧
      uv.2 ∈ youngConjugacyClassOfNeckMess n3Color (permNeckMessClass n3Color θ) ∧
      uv.2 * uv.1 = (1 : Equiv.Perm (Fin 3))} = 2 := by
    have hcl : youngConjugacyClassOfNeckMess n3Color (permNeckMessClass n3Color θ) =
        youngConjugacyClass n3Color θ := by
      rw [youngConjugacyClassOfNeckMess_def, ← observation1_youngConjClasses_equiv_apply,
        Equiv.symm_apply_apply]
    rw [hcl]
    have hbij : #{uv : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) |
        uv.1 ∈ youngConjugacyClass n3Color θ ∧
        uv.2 ∈ youngConjugacyClass n3Color θ ∧
        uv.2 * uv.1 = (1 : Equiv.Perm (Fin 3))} =
      (youngConjugacyClass n3Color θ).card := by
      refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
      · intro uv huv
        exact ((Finset.mem_filter.mp huv).2).1
      · intro uv₁ huv₁ uv₂ huv₂ heq
        have h₁ := ((Finset.mem_filter.mp huv₁).2).2.2
        have h₂ := ((Finset.mem_filter.mp huv₂).2).2.2
        have hv₁ : uv₁.2 = uv₁.1⁻¹ := mul_eq_one_iff_eq_inv.mp h₁
        have hv₂ : uv₂.2 = uv₂.1⁻¹ := mul_eq_one_iff_eq_inv.mp h₂
        exact Prod.ext heq (by rw [hv₁, hv₂, heq])
      · intro u hu
        have hu_sq : u * u = 1 := by
          obtain ⟨h, _, rfl⟩ := (mem_youngConjugacyClass_mk_iff n3Color (Equiv.swap 0 2) u).mp hu
          calc
            (h * Equiv.swap 0 2 * h⁻¹) * (h * Equiv.swap 0 2 * h⁻¹)
              = h * (Equiv.swap 0 2 * Equiv.swap 0 2) * h⁻¹ := by group
            _ = 1 := by simp
        refine ⟨(u, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hu, hu, hu_sq⟩
    rw [hbij, hcard]
  rw [hcount]
  norm_num

/-- Non-commutativity of `youngClassSubalgebra ℂ id` at $N = 3$ with distinct colors `m = (1,1,1)`:
unlike the center $\mathbb{C}[S_N /\!/ S_N]$, the algebra $\mathbb{C}[S_N /\!/ Y]$ is
non-commutative in general — there exist two `Y`-conjugacy class sums in `ℂ[S_3 // Y]` whose
product does not commute. -/
theorem n3_youngClassSubalgebra_noncomm :
    ∃ a b : youngClassSubalgebra ℂ (id : Fin 3 → Fin 3), a * b ≠ b * a := by
  let θ₁ : YoungConjClasses (id : Fin 3 → Fin 3) :=
    Quotient.mk (youngConjSetoid id) (Equiv.swap 0 1)
  let θ₂ : YoungConjClasses (id : Fin 3 → Fin 3) :=
    Quotient.mk (youngConjSetoid id) (Equiv.swap 1 2)
  refine ⟨youngClassSumAlg ℂ id θ₁, youngClassSumAlg ℂ id θ₂, ?_⟩
  intro hcomm
  have hval := congrArg (fun z : youngClassSubalgebra ℂ (id : Fin 3 → Fin 3) =>
    z.1.coeff (Equiv.swap 0 1 * Equiv.swap 1 2)) hcomm
  have hsingle : ∀ g : Equiv.Perm (Fin 3),
      youngConjugacyClass (id : Fin 3 → Fin 3) (Quotient.mk (youngConjSetoid id) g) = {g} := by
    intro g
    ext x
    rw [mem_youngConjugacyClass_mk_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hid : h = 1 := Equiv.ext fun i => (mem_youngSubgroup_iff id h).mp hh i
      subst hid
      simp
    · rintro rfl
      exact youngConj_refl id x
  change (youngClassSum ℂ id θ₁ * youngClassSum ℂ id θ₂).coeff
      (Equiv.swap 0 1 * Equiv.swap 1 2) =
    (youngClassSum ℂ id θ₂ * youngClassSum ℂ id θ₁).coeff
      (Equiv.swap 0 1 * Equiv.swap 1 2) at hval
  simp only [θ₁, θ₂, youngClassSum, hsingle, Finset.sum_singleton,
    MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hval
  have hne : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠
      Equiv.swap 0 1 * Equiv.swap 1 2 := by
    intro heq
    have h0 := DFunLike.congr_fun heq 0
    revert h0
    decide
  simp [hne] at hval

/-- **Counterexample for unamended Eq. (2)** (`hurwitz.tex`, line 681):
at $N = 2$ with 2 distinct colors `id : Fin 2 → Fin 2` ($m_0 = m_1 = 1$) and the identity neck mess
`θ = [1]`, we have `#Aut(θ) = 1` and `#Γ[θ] = 1` (matching repaired Eq. (2): `1! · 1! / 1 = 1`),
whereas the printed formula `N! / #Aut(θ)` evaluates to `2! / 1 = 2 ≠ 1`. -/
theorem counterexample_unamended_eq2 :
    let color : Fin 2 → Fin 2 := id
    let θ := permNeckMessClass color (Quotient.mk (youngConjSetoid color) (1 : Equiv.Perm (Fin 2)))
    (youngConjugacyClassOfNeckMess color θ).card = 1 ∧
      (Fintype.card (Fin 2)).factorial / θ.1.autCard = 2 ∧
      (youngConjugacyClassOfNeckMess color θ).card ≠
        (Fintype.card (Fin 2)).factorial / θ.1.autCard := by
  intro color θ
  have hcent : Nat.card (youngCentralizer color (1 : Equiv.Perm (Fin 2))) = 1 := by
    have hsub : Subsingleton (youngCentralizer color (1 : Equiv.Perm (Fin 2))) := by
      refine ⟨fun ⟨h₁, _⟩ ⟨h₂, _⟩ => Subtype.ext (Subtype.ext (Equiv.ext fun i => ?_))⟩
      have h1 : (h₁ : Equiv.Perm (Fin 2)) i = i :=
        (mem_youngSubgroup_iff color (h₁ : Equiv.Perm (Fin 2))).mp h₁.2 i
      have h2 : (h₂ : Equiv.Perm (Fin 2)) i = i :=
        (mem_youngSubgroup_iff color (h₂ : Equiv.Perm (Fin 2))).mp h₂.2 i
      exact h1.trans h2.symm
    exact Nat.card_unique
  have haut : θ.1.autCard = 1 := by
    rw [permNeckMessClass_mk, ← card_youngCentralizer_eq_autCard color 1, hcent]
  have hY : Nat.card (youngSubgroup color) = 1 := by
    rw [card_youngSubgroup color, Fin.prod_univ_two]
    have hm0 : colorMult color 0 = 1 := by decide
    have hm1 : colorMult color 1 = 1 := by decide
    rw [hm0, hm1]
    decide
  have hcl : (youngConjugacyClassOfNeckMess color θ).card = 1 := by
    have hmul := card_youngConjugacyClassOfNeckMess_mul_autCard color θ
    rw [haut, hY, mul_one] at hmul
    exact hmul
  have hrhs : (Fintype.card (Fin 2)).factorial / θ.1.autCard = 2 := by
    rw [haut, Fintype.card_fin]
    decide
  exact ⟨hcl, hrhs, by omega⟩

/-- **Counterexample for unamended Observation 4** (`hurwitz.tex`,
lines 690–700): at $N = 2$ with 2 distinct colors `id : Fin 2 → Fin 2` ($m_0 = m_1 = 1$) and
`λ = μ = ν = [1]`, arbitrary `{1, 2}` chamber labelings give `#\wh\kop^{\mathrm{arb}}[λ,μ,ν] = 2`
(since swapping the labels `1 ↔ 2` between the `0`-colored chamber and the `1`-colored chamber
produces a distinct labeled colored surface), whereas the triple set
`{(u, v, w) ∈ Γ[λ] × Γ[μ] × Γ[ν] : w = v * u}` has cardinality `1` (`{(1, 1, 1)}`), matching
`#\wh\kop^{\mathrm{col}}[λ,μ,ν] = 1`. -/
theorem counterexample_unamended_obs4 :
    let color : Fin 2 → Fin 2 := id
    let θ := permNeckMessClass color (Quotient.mk (youngConjSetoid color) (1 : Equiv.Perm (Fin 2)))
    Fintype.card (ColorLabeledSurfaceWithProfile color θ.1 θ.1 θ.1) = 1 ∧
      Fintype.card (ArbLabeledColoredSurfaceWithProfile (colorMult color) θ.1 θ.1 θ.1) = 2 ∧
      ¬ Nonempty
        (ArbLabeledColoredSurfaceWithProfile (colorMult color) θ.1 θ.1 θ.1 ≃
          { t : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) //
            t.1 ∈ youngConjugacyClassOfNeckMess color θ ∧
            t.2.1 ∈ youngConjugacyClassOfNeckMess color θ ∧
            t.2.2 ∈ youngConjugacyClassOfNeckMess color θ ∧
            t.2.2 = t.2.1 * t.1 }) := by
  intro color θ
  have hsymm : (observation1_youngConjClasses_equiv color).symm θ =
      Quotient.mk (youngConjSetoid color) (1 : Equiv.Perm (Fin 2)) := by
    rw [Equiv.symm_apply_eq, observation1_youngConjClasses_equiv_apply]
  have hcl : youngConjugacyClassOfNeckMess color θ = {(1 : Equiv.Perm (Fin 2))} := by
    ext g
    rw [youngConjugacyClassOfNeckMess_def, hsymm, mem_youngConjugacyClass_mk_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hid : h = 1 := Equiv.ext fun i => (mem_youngSubgroup_iff color h).mp hh i
      subst hid
      simp
    · rintro rfl
      exact youngConj_refl color 1
  have htriples : Fintype.card
      { t : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) //
        t.1 ∈ youngConjugacyClassOfNeckMess color θ ∧
        t.2.1 ∈ youngConjugacyClassOfNeckMess color θ ∧
        t.2.2 ∈ youngConjugacyClassOfNeckMess color θ ∧
        t.2.2 = t.2.1 * t.1 } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(1, 1, 1), by simp [hcl]⟩, fun ⟨⟨u, v, w⟩, ht⟩ => Subtype.ext ?_⟩
    simp only [hcl, Finset.mem_singleton] at ht
    rcases ht with ⟨rfl, rfl, rfl, _⟩
    rfl
  have hcol : Fintype.card (ColorLabeledSurfaceWithProfile color θ.1 θ.1 θ.1) = 1 := by
    rw [Fintype.card_congr (observation4_colorLabeled_equiv_triples color θ θ θ), htriples]
  have hY : Nat.card (youngSubgroup color) = 1 := by
    rw [card_youngSubgroup color, Fin.prod_univ_two]
    have hm0 : colorMult color 0 = 1 := by decide
    have hm1 : colorMult color 1 = 1 := by decide
    rw [hm0, hm1]
    decide
  have harb :
      Fintype.card (ArbLabeledColoredSurfaceWithProfile (colorMult color) θ.1 θ.1 θ.1) = 2 := by
    have hmul := card_arbLabeled_mul_youngSubgroup color θ.1 θ.1 θ.1
    have hfac : (Fintype.card (Fin 2)).factorial = 2 := by decide
    rw [hY, hcol, hfac] at hmul
    omega
  refine ⟨hcol, harb, ?_⟩
  rintro ⟨e⟩
  have heq := Fintype.card_congr e
  rw [harb, htriples] at heq
  omega

end NonVacuityAndCounterexamples

end Papers.arxiv_2509_07148
