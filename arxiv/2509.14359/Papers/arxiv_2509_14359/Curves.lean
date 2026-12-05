module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2509_14359.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Plane Curves, Line and Conic Conditions, and Infinite Point Generation

This module develops the geometric definitions and auxiliary point-generation lemmas needed for
Sections 1.2 and 2 of Hakopian and Khachatryan (*On the extension of a class of Hermite
multivariate interpolation problems*, `arXiv:2509.14359`):

1. Algebraic curve schemes $\Delta^f_{\mathcal{X}}$ and multiplicity counts
   $f^\#_{\mathcal{N}, \mathcal{X}}$ (Definition 1.11, `\eqref{delta}`,
   `\eqref{N-N+1}`), together with affine-line and plane-curve multiplicity counts and the
   $l/(n+1)$- and $c/(2n+1)$-conditions.
2. Exact bridges between affine hyperplanes/lines and linear polynomials, and equivalences showing
   that the multivariate `SatisfiesLineCond` and `SatisfiesConicCond` specialize to bivariate
   curve-count bounds in dimension `2` and plane-curve line bounds in dimensions `k ≥ 2`.
3. Infinite rational point generation along any line (`totalDegree = 1`) and any conic
   (`totalDegree = 2`) carrying at least two distinct points over a characteristic-zero field,
   allowing extension sets $\mathcal{S}_1$ to avoid any prescribed finite set of points.

## Main declarations

* `Papers.arxiv_2509_14359.curveDelta`, `Papers.arxiv_2509_14359.curveCount`,
  `Papers.arxiv_2509_14359.schemeCard_sub_curveDelta_add`,
  `Papers.arxiv_2509_14359.curveCount_eq_schemeCard_sub`: curve scheme $\Delta^f_\mathcal{X}$,
  count $f^\#_{\mathcal{N},\mathcal{X}}$, and identity `\eqref{N-N+1}`.
* `Papers.arxiv_2509_14359.affineSubspaceDelta`, `Papers.arxiv_2509_14359.affineSubspaceCount`,
  `Papers.arxiv_2509_14359.OnPlaneCurve`, `Papers.arxiv_2509_14359.planeCurveCount`,
  `Papers.arxiv_2509_14359.SatisfiesLineCond`, `Papers.arxiv_2509_14359.SatisfiesConicCond`:
  affine-subspace and plane-curve counts and the $l/(n+1)$- and $c/(2n+1)$-conditions.
* `Papers.arxiv_2509_14359.exists_linear_eq_zero_of_finrank_eq`,
  `Papers.arxiv_2509_14359.exists_affineSubspace_eq_zeroSet`,
  `Papers.arxiv_2509_14359.exists_line_through_two`,
  `Papers.arxiv_2509_14359.exists_affineSubspace_line_through_two`,
  `Papers.arxiv_2509_14359.satisfiesLineCond_two_iff`,
  `Papers.arxiv_2509_14359.satisfiesConicCond_two_iff`,
  `Papers.arxiv_2509_14359.satisfiesLineCond_iff_planeCurve`: affine and polynomial bridges.
* `Papers.arxiv_2509_14359.exists_inj_eval_zero_avoiding_of_line`,
  `Papers.arxiv_2509_14359.exists_inj_eval_zero_avoiding_of_conic`: infinite distinct points
  avoiding any finite set on lines and on conics with two distinct points.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{qNX}`, `\eqref{delta}`, `\eqref{N-N+1}` — `Papers.arxiv_2509_14359.curveDelta`,
    `Papers.arxiv_2509_14359.curveCount`,
    `Papers.arxiv_2509_14359.schemeCard_sub_curveDelta_add`,
    `Papers.arxiv_2509_14359.curveCount_eq_schemeCard_sub`
  * `\label{nes2}` (definitions) — `Papers.arxiv_2509_14359.SatisfiesLineCond`,
    `Papers.arxiv_2509_14359.SatisfiesConicCond`

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section CurveDefinitions

/-- Characteristic indicator $\delta(i) \in \{0, 1\}$ of whether $x^{(i)}$ lies on the
bivariate curve $f(x, y) = 0$ (`\eqref{delta}`). -/
noncomputable def curveDelta {ι K : Type*} [CommSemiring K] (x : ι → (Fin 2 → K))
    (f : MvPolynomial (Fin 2) K) (i : ι) : ℕ :=
  by classical exact if eval (x i) f = 0 then 1 else 0

theorem curveDelta_def {ι K : Type*} [CommSemiring K] (x : ι → (Fin 2 → K))
    (f : MvPolynomial (Fin 2) K) (i : ι) :
    curveDelta x f i = by classical exact if eval (x i) f = 0 then 1 else 0 := rfl

@[simp]
theorem curveDelta_eq_one_iff {ι K : Type*} [CommSemiring K] {x : ι → (Fin 2 → K)}
    {f : MvPolynomial (Fin 2) K} {i : ι} :
    curveDelta x f i = 1 ↔ eval (x i) f = 0 := by
  classical
  simp only [curveDelta_def]
  split_ifs with h <;> simp [h]

@[simp]
theorem curveDelta_eq_zero_iff {ι K : Type*} [CommSemiring K] {x : ι → (Fin 2 → K)}
    {f : MvPolynomial (Fin 2) K} {i : ι} :
    curveDelta x f i = 0 ↔ eval (x i) f ≠ 0 := by
  classical
  simp only [curveDelta_def]
  split_ifs with h <;> simp [h]

theorem curveDelta_le_one {ι K : Type*} [CommSemiring K] (x : ι → (Fin 2 → K))
    (f : MvPolynomial (Fin 2) K) (i : ι) : curveDelta x f i ≤ 1 := by
  classical
  simp only [curveDelta_def]
  split_ifs <;> omega

/-- Multiplicity count $f^\#_{\mathcal{N}, \mathcal{X}}$ of points from $\mathcal{X}$ lying on
the bivariate curve $f = 0$, weighted by $\mathcal{N}$ (`\eqref{N-N+1}`). -/
noncomputable def curveCount {ι K : Type*} [Fintype ι] [CommSemiring K] (m : ι → ℕ)
    (x : ι → (Fin 2 → K)) (f : MvPolynomial (Fin 2) K) : ℕ :=
  by classical exact ∑ i, if eval (x i) f = 0 then m i else 0

theorem curveCount_def {ι K : Type*} [Fintype ι] [CommSemiring K] (m : ι → ℕ)
    (x : ι → (Fin 2 → K)) (f : MvPolynomial (Fin 2) K) :
    curveCount m x f = by classical exact ∑ i, if eval (x i) f = 0 then m i else 0 := rfl

theorem curveCount_eq_sum_mul_curveDelta {ι K : Type*} [Fintype ι] [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) (f : MvPolynomial (Fin 2) K) :
    curveCount m x f = ∑ i, curveDelta x f i * m i := by
  classical
  rw [curveCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [curveDelta_def]
  split_ifs <;> simp

/-- Identity `\eqref{N-N+1}`: $\mathcal{N}_\#^2 = (\mathcal{N} - \Delta^f_\mathcal{X})_\#^2 +
f^\#_{\mathcal{N}, \mathcal{X}}$. -/
theorem schemeCard_sub_curveDelta_add {ι K : Type*} [Fintype ι] [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) (f : MvPolynomial (Fin 2) K) :
    schemeCard 2 (fun i ↦ m i - curveDelta x f i) + curveCount m x f = schemeCard 2 m := by
  classical
  rw [schemeCard_def, schemeCard_def, curveCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pointParamCount_two, curveDelta_def]
  split_ifs with h
  · rcases hmi : m i with _ | d
    · simp
    · simp [tri_succ]
  · simp

theorem curveCount_eq_schemeCard_sub {ι K : Type*} [Fintype ι] [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) (f : MvPolynomial (Fin 2) K) :
    curveCount m x f = schemeCard 2 m - schemeCard 2 (fun i ↦ m i - curveDelta x f i) := by
  have h := schemeCard_sub_curveDelta_add m x f
  omega

/-- Characteristic indicator of whether $x^{(i)}$ lies in an affine subspace `L`. -/
noncomputable def affineSubspaceDelta {k : ℕ} {ι K : Type*} [Field K] (x : ι → (Fin k → K))
    (L : AffineSubspace K (Fin k → K)) (i : ι) : ℕ :=
  by classical exact if x i ∈ L then 1 else 0

theorem affineSubspaceDelta_def {k : ℕ} {ι K : Type*} [Field K] (x : ι → (Fin k → K))
    (L : AffineSubspace K (Fin k → K)) (i : ι) :
    affineSubspaceDelta x L i = by classical exact if x i ∈ L then 1 else 0 := rfl

/-- Multiplicity count of points from $\mathcal{X}$ lying in an affine subspace `L`. -/
noncomputable def affineSubspaceCount {k : ℕ} {ι K : Type*} [Fintype ι] [Field K] (m : ι → ℕ)
    (x : ι → (Fin k → K)) (L : AffineSubspace K (Fin k → K)) : ℕ :=
  by classical exact ∑ i, if x i ∈ L then m i else 0

theorem affineSubspaceCount_def {k : ℕ} {ι K : Type*} [Fintype ι] [Field K] (m : ι → ℕ)
    (x : ι → (Fin k → K)) (L : AffineSubspace K (Fin k → K)) :
    affineSubspaceCount m x L = by classical exact ∑ i, if x i ∈ L then m i else 0 := rfl

/-- Point membership on the plane curve defined by an affine parameterization `φ : K^2 → K^k`
and a bivariate polynomial `f : MvPolynomial (Fin 2) K`. -/
def OnPlaneCurve {k : ℕ} {K : Type*} [Field K] (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K))
    (f : MvPolynomial (Fin 2) K) (z : Fin k → K) : Prop :=
  ∃ u : Fin 2 → K, φ u = z ∧ eval u f = 0

theorem onPlaneCurve_iff {k : ℕ} {K : Type*} [Field K] (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K))
    (f : MvPolynomial (Fin 2) K) (z : Fin k → K) :
    OnPlaneCurve φ f z ↔ ∃ u : Fin 2 → K, φ u = z ∧ eval u f = 0 := Iff.rfl

/-- Multiplicity count $f^\#_{\mathcal{N}, \mathcal{X}}$ of points lying on a plane curve
$(\varphi, f)$ in $\mathbb{K}^k$. -/
noncomputable def planeCurveCount {k : ℕ} {ι K : Type*} [Fintype ι] [Field K] (m : ι → ℕ)
    (x : ι → (Fin k → K)) (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K))
    (f : MvPolynomial (Fin 2) K) : ℕ :=
  by classical exact ∑ i, if OnPlaneCurve φ f (x i) then m i else 0

theorem planeCurveCount_def {k : ℕ} {ι K : Type*} [Fintype ι] [Field K] (m : ι → ℕ)
    (x : ι → (Fin k → K)) (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K))
    (f : MvPolynomial (Fin 2) K) :
    planeCurveCount m x φ f = by classical exact ∑ i, if OnPlaneCurve φ f (x i) then m i else 0 :=
  rfl

/-- The $l/(n+1)$-condition: every affine line in $\mathbb{K}^k$ passes through at most $n + 1$
points of $(\mathcal{N}, \mathcal{X})^k$ counted with multiplicity. -/
def SatisfiesLineCond (k n : ℕ) {ι K : Type*} [Fintype ι] [Field K] (m : ι → ℕ)
    (x : ι → (Fin k → K)) : Prop :=
  ∀ L : AffineSubspace K (Fin k → K), Module.finrank K L.direction = 1 →
    affineSubspaceCount m x L ≤ n + 1

/-- The $c/(2n+1)$-condition: every plane conic in $\mathbb{K}^k$ passes through at most $2n + 1$
points of $(\mathcal{N}, \mathcal{X})^k$ counted with multiplicity. -/
def SatisfiesConicCond (k n : ℕ) {ι K : Type*} [Fintype ι] [Field K] (m : ι → ℕ)
    (x : ι → (Fin k → K)) : Prop :=
  ∀ (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K)), Function.Injective φ →
    ∀ β : MvPolynomial (Fin 2) K, β.totalDegree = 2 → planeCurveCount m x φ β ≤ 2 * n + 1

end CurveDefinitions

section AffineLinearAndConicGeometry

private lemma exists_nonzero_linear_on_proper_submodule {d : ℕ} {K : Type*} [Field K]
    (W : Submodule K (Fin (d + 1) → K)) (hW : Module.finrank K W = d) :
    ∃ f : (Fin (d + 1) → K) →ₗ[K] K, f ≠ 0 ∧ LinearMap.ker f = W := by
  have hW_ne : W ≠ ⊤ := fun h ↦ by
    have := h ▸ hW
    simp at this
  obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top W hW_ne
  have hmk : W.mkQ v ≠ 0 := fun h ↦ hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  let b := Module.Free.chooseBasis K ((Fin (d + 1) → K) ⧸ W)
  have hex : ∃ idx, b.repr (W.mkQ v) idx ≠ 0 := by
    by_contra hall; push Not at hall
    exact hmk (b.repr.injective (Finsupp.ext fun idx ↦ by simpa using hall idx))
  obtain ⟨idx, hidx⟩ := hex
  let f : (Fin (d + 1) → K) →ₗ[K] K := (b.coord idx).comp W.mkQ
  have hle : W ≤ LinearMap.ker f := fun w hw ↦ by
    change b.repr (W.mkQ w) idx = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero,
      Finsupp.zero_apply]
  have hf_ne : f ≠ 0 := fun h0 ↦ hidx (by simpa [f] using LinearMap.congr_fun h0 v)
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrng : Module.finrank K (LinearMap.range f) = 1 := by
    refine le_antisymm (by simpa using Submodule.finrank_le (LinearMap.range f)) ?_
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    intro hbot
    apply hf_ne
    apply LinearMap.ext
    intro z
    have hz : f z ∈ (⊥ : Submodule K K) := hbot ▸ LinearMap.mem_range_self f z
    simpa using hz
  have hker_dim : Module.finrank K (LinearMap.ker f) = d := by
    rw [hrng] at hrk
    simp only [Module.finrank_fin_fun] at hrk
    omega
  refine ⟨f, hf_ne, (Submodule.eq_of_le_of_finrank_eq hle (hW.trans hker_dim.symm)).symm⟩

private lemma totalDegree_linear_sum_sub_C {d : ℕ} {K : Type*} [Field K]
    (a : Fin d → K) (ha : a ≠ 0) (c : K) :
    (∑ i : Fin d, C (a i) * X i - C c : MvPolynomial (Fin d) K).totalDegree = 1 := by
  classical
  have hex : ∃ j : Fin d, a j ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨j, hj⟩ := hex
  refine le_antisymm ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    rw [← smul_eq_C_mul]
    exact (totalDegree_smul_le _ _).trans (by simp [totalDegree_X])
  · have hcf : (∑ i : Fin d, C (a i) * X i - C c : MvPolynomial (Fin d) K).coeff
        (Finsupp.single j 1) = a j := by
      rw [coeff_sub, coeff_sum, coeff_C]
      have hne0 : (0 : Fin d →₀ ℕ) ≠ Finsupp.single j 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hne0, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp only [← smul_eq_C_mul, coeff_smul, coeff_X, ↓reduceIte, smul_eq_mul, mul_one]
      · intro i _ hij
        rw [← smul_eq_C_mul, coeff_smul, coeff_X]
        have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
          intro h; apply hij; exact (Finsupp.single_left_inj one_ne_zero).mp h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hmem : Finsupp.single j 1 ∈
        (∑ i : Fin d, C (a i) * X i - C c : MvPolynomial (Fin d) K).support :=
      mem_support_iff.mpr (hcf ▸ hj)
    simpa using le_totalDegree hmem

/-- Every nonempty affine hyperplane (`finrank direction = d`) in `Fin (d + 1) → K` is the zero
set of a linear polynomial of total degree `1`. -/
theorem exists_linear_eq_zero_of_finrank_eq {d : ℕ} {K : Type*} [Field K]
    (H : AffineSubspace K (Fin (d + 1) → K)) (hH : Module.finrank K H.direction = d)
    (hH_ne : (H : Set (Fin (d + 1) → K)).Nonempty) :
    ∃ α : MvPolynomial (Fin (d + 1)) K, α.totalDegree = 1 ∧ ∀ z, eval z α = 0 ↔ z ∈ H := by
  obtain ⟨p₀, hp₀⟩ := hH_ne
  obtain ⟨f, hf_ne, hker⟩ := exists_nonzero_linear_on_proper_submodule H.direction hH
  let a : Fin (d + 1) → K := fun j ↦ f (Pi.single j 1)
  have ha : a ≠ 0 := fun h0 ↦ hf_ne (LinearMap.ext fun z ↦ by
    have hz : z = ∑ j : Fin (d + 1), z j • Pi.single (M := fun _ ↦ K) j 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    have h0' : ∀ j, f (Pi.single j 1) = 0 := fun j ↦ congrFun h0 j
    simp [map_sum, map_smul, h0'])
  let α : MvPolynomial (Fin (d + 1)) K := ∑ j : Fin (d + 1), C (a j) * X j - C (f p₀)
  refine ⟨α, totalDegree_linear_sum_sub_C a ha (f p₀), fun z ↦ ?_⟩
  have hev : eval z α = f (z - p₀) := by
    have hz : z = ∑ j : Fin (d + 1), z j • Pi.single (M := fun _ ↦ K) j 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [map_sub]
    have hsum : eval z (∑ j : Fin (d + 1), C (a j) * X j) = f z := by
      rw [map_sum]
      conv_rhs => rw [hz, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [a, mul_comm]
    rw [hsum, eval_C, map_sub]
  rw [hev, ← LinearMap.mem_ker, hker]
  exact ⟨fun hz ↦ by simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hz hp₀,
    fun hz ↦ AffineSubspace.vsub_mem_direction hz hp₀⟩

private lemma linear_bivariate_form {K : Type*} [Field K] (α : MvPolynomial (Fin 2) K)
    (hα : α.totalDegree = 1) :
    α = C (α.coeff (Finsupp.single 0 1)) * X 0 +
        C (α.coeff (Finsupp.single 1 1)) * X 1 + C (α.coeff 0) ∧
      (α.coeff (Finsupp.single 0 1) ≠ 0 ∨ α.coeff (Finsupp.single 1 1) ≠ 0) := by
  let a₀ : K := α.coeff (Finsupp.single 0 1)
  let a₁ : K := α.coeff (Finsupp.single 1 1)
  let c : K := α.coeff 0
  have hα_form : α = C a₀ * X 0 + C a₁ * X 1 + C c := by
    ext μ
    have hdeg_le : ∀ ν ∈ α.support, ν.degree ≤ 1 := fun ν hν ↦
      (le_totalDegree hν).trans_eq hα
    have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
      map_add (lcoeff K μ) p q
    rw [hadd, hadd, coeff_C, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_smul, coeff_smul, coeff_X,
      coeff_X, smul_eq_mul, smul_eq_mul]
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp [c]
    · by_cases hμs0 : μ = Finsupp.single 0 1
      · subst hμs0
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [a₀, hne0, hne1]
      · by_cases hμs1 : μ = Finsupp.single 1 1
        · subst hμs1
          have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
            intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
          simp [a₁, hne0, hne1]
        · have hnot : μ ∉ α.support := by
            intro hmem
            have hd := hdeg_le μ hmem
            have hsum : μ 0 + μ 1 ≤ 1 := by
              simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hd
            rcases hm0 : μ 0 with _ | _ | k0
            · rcases hm1 : μ 1 with _ | _ | k1
              · exact hμ0 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · omega
            · rcases hm1 : μ 1 with _ | k1
              · exact hμs0 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · omega
            · omega
          rw [notMem_support_iff.mp hnot]
          have h0' : (0 : Fin 2 →₀ ℕ) ≠ μ := Ne.symm hμ0
          have hs0' : Finsupp.single (0 : Fin 2) 1 ≠ μ := Ne.symm hμs0
          have hs1' : Finsupp.single (1 : Fin 2) 1 ≠ μ := Ne.symm hμs1
          simp [h0', hs0', hs1']
  have hne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hα_form
    have hdeg0 : (C c : MvPolynomial (Fin 2) K).totalDegree = 0 := totalDegree_C c
    have hC : α = C c := by simpa using hα_form
    rw [hC, hdeg0] at hα
    exact zero_ne_one hα
  exact ⟨hα_form, hne⟩

/-- Every linear polynomial in `MvPolynomial (Fin 2) K` of total degree `1` cuts out a
1-dimensional affine line in `Fin 2 → K`. -/
theorem exists_affineSubspace_eq_zeroSet {K : Type*} [Field K] (α : MvPolynomial (Fin 2) K)
    (hα : α.totalDegree = 1) :
    ∃ L : AffineSubspace K (Fin 2 → K), Module.finrank K L.direction = 1 ∧
      ∀ z, z ∈ L ↔ eval z α = 0 := by
  classical
  let a₀ : K := α.coeff (Finsupp.single 0 1)
  let a₁ : K := α.coeff (Finsupp.single 1 1)
  let c : K := α.coeff 0
  obtain ⟨hα_form, hne⟩ := linear_bivariate_form α hα
  change α = C a₀ * X 0 + C a₁ * X 1 + C c at hα_form
  change a₀ ≠ 0 ∨ a₁ ≠ 0 at hne
  let v : Fin 2 → K := ![-a₁, a₀]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rcases hne with ha₀ | ha₁
    · exact ha₀ (by simpa [v] using congrFun hv0 1)
    · exact ha₁ (neg_eq_zero.mp (by simpa [v] using congrFun hv0 0))
  let p₀ : Fin 2 → K := if a₀ ≠ 0 then ![-c / a₀, 0] else ![0, -c / a₁]
  have hp₀_eval : eval p₀ α = 0 := by
    rw [hα_form]
    simp only [map_add, map_mul, eval_C, eval_X]
    dsimp only [p₀]
    split_ifs with ha₀
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [mul_div_cancel₀ _ ha₀]
      ring
    · have ha₁ : a₁ ≠ 0 := hne.resolve_left ha₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [mul_div_cancel₀ _ ha₁]
      ring
  refine ⟨AffineSubspace.mk' p₀ (K ∙ v), ?_, fun z ↦ ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_span_singleton hv_ne]
  · rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    have hev_eq (w : Fin 2 → K) : eval w α = a₀ * w 0 + a₁ * w 1 + c := by
      rw [hα_form]; simp [map_add, map_mul]
    constructor
    · rintro ⟨t, ht⟩
      have hzp : z = p₀ + t • v := eq_add_of_sub_eq' ht.symm
      rw [hzp, hev_eq]
      have hp0' : a₀ * p₀ 0 + a₁ * p₀ 1 + c = 0 := by simpa [hev_eq] using hp₀_eval
      calc
        a₀ * (p₀ + t • v) 0 + a₁ * (p₀ + t • v) 1 + c
            = (a₀ * p₀ 0 + a₁ * p₀ 1 + c) + t * (a₀ * v 0 + a₁ * v 1) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        _ = 0 := by simp only [hp0', v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · intro hz
      have hlin : a₀ * (z 0 - p₀ 0) + a₁ * (z 1 - p₀ 1) = 0 := by
        have hz' := hev_eq z ▸ hz
        have hp' := hev_eq p₀ ▸ hp₀_eval
        calc
          a₀ * (z 0 - p₀ 0) + a₁ * (z 1 - p₀ 1)
              = (a₀ * z 0 + a₁ * z 1 + c) - (a₀ * p₀ 0 + a₁ * p₀ 1 + c) := by ring
          _ = 0 - 0 := by rw [hz', hp']
          _ = 0 := sub_zero 0
      rcases hne with ha₀ | ha₁
      · refine ⟨(z 1 - p₀ 1) / a₀, ?_⟩
        ext i; fin_cases i
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v]
          change (z 1 - p₀ 1) / a₀ * (-a₁) = z 0 - p₀ 0
          apply mul_left_cancel₀ ha₀
          calc
            a₀ * ((z 1 - p₀ 1) / a₀ * -a₁) = (a₀ * ((z 1 - p₀ 1) / a₀)) * -a₁ := by ring
            _ = (z 1 - p₀ 1) * -a₁ := by rw [mul_div_cancel₀ _ ha₀]
            _ = -(a₁ * (z 1 - p₀ 1)) := by ring
            _ = a₀ * (z 0 - p₀ 0) := (eq_neg_of_add_eq_zero_left hlin).symm
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v]
          change (z 1 - p₀ 1) / a₀ * a₀ = z 1 - p₀ 1
          exact div_mul_cancel₀ _ ha₀
      · refine ⟨-(z 0 - p₀ 0) / a₁, ?_⟩
        ext i; fin_cases i
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v]
          change -(z 0 - p₀ 0) / a₁ * (-a₁) = z 0 - p₀ 0
          rw [mul_neg, neg_div, neg_mul, div_mul_cancel₀ _ ha₁, neg_neg]
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v]
          change -(z 0 - p₀ 0) / a₁ * a₀ = z 1 - p₀ 1
          apply mul_left_cancel₀ ha₁
          calc
            a₁ * (-(z 0 - p₀ 0) / a₁ * a₀) = (a₁ * (-(z 0 - p₀ 0) / a₁)) * a₀ := by ring
            _ = -(z 0 - p₀ 0) * a₀ := by rw [mul_div_cancel₀ _ ha₁]
            _ = -(a₀ * (z 0 - p₀ 0)) := by ring
            _ = a₁ * (z 1 - p₀ 1) := (eq_neg_of_add_eq_zero_right hlin).symm

/-- Any two points in `Fin 2 → K` lie on at least one linear polynomial of total degree `1`. -/
theorem exists_line_through_two {K : Type*} [Field K] (a b : Fin 2 → K) :
    ∃ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 ∧ eval a α = 0 ∧ eval b α = 0 := by
  by_cases hab : a = b
  · subst hab
    refine ⟨X 0 - C (a 0), totalDegree_linear_sum_sub_C ![1, 0] (fun h ↦ by
      have := congrFun h 0; simp at this) (a 0) |> fun h ↦ by
        simpa [Fin.sum_univ_two] using h, by simp, by simp⟩
  · let L : AffineSubspace K (Fin 2 → K) := line[K, a, b]
    have hL : Module.finrank K L.direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
    obtain ⟨α, hdeg, hmem⟩ := exists_linear_eq_zero_of_finrank_eq L hL
      ⟨a, left_mem_affineSpan_pair K a b⟩
    exact ⟨α, hdeg, (hmem a).mpr (left_mem_affineSpan_pair K a b),
      (hmem b).mpr (right_mem_affineSpan_pair K a b)⟩

/-- For `1 ≤ k`, any two points in `Fin k → K` lie on a `1`-dimensional affine line. -/
theorem exists_affineSubspace_line_through_two {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K]
    (a b : Fin k → K) :
    ∃ L : AffineSubspace K (Fin k → K), Module.finrank K L.direction = 1 ∧ a ∈ L ∧ b ∈ L := by
  by_cases hab : a = b
  · subst hab
    let e0 : Fin k → K := Pi.single ⟨0, hk⟩ 1
    have he0 : e0 ≠ 0 := fun h ↦ by
      have := congrFun h ⟨0, hk⟩
      simp [e0] at this
    exact ⟨AffineSubspace.mk' a (K ∙ e0), by
      rw [AffineSubspace.direction_mk', finrank_span_singleton he0],
      AffineSubspace.self_mem_mk' a _, AffineSubspace.self_mem_mk' a _⟩
  · exact ⟨line[K, a, b], by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)],
      left_mem_affineSpan_pair K a b, right_mem_affineSpan_pair K a b⟩

/-- Equivalence between `SatisfiesLineCond 2 n m x` and the bivariate polynomial line condition
$\alpha^\#_{\mathcal{N}, \mathcal{X}} \le n + 1$. -/
theorem satisfiesLineCond_two_iff (n : ℕ) {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) :
    SatisfiesLineCond 2 n m x ↔
      ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 → curveCount m x α ≤ n + 1 := by
  classical
  constructor
  · intro h α hα
    obtain ⟨L, hL, hmem⟩ := exists_affineSubspace_eq_zeroSet α hα
    have hcnt : curveCount m x α = affineSubspaceCount m x L := by
      rw [curveCount_def, affineSubspaceCount_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hmem (x i)]
    rw [hcnt]
    exact h L hL
  · intro h L hL
    have hL_ne : (L : Set (Fin 2 → K)).Nonempty := by
      rw [AffineSubspace.nonempty_iff_ne_bot]
      intro hbot
      rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hL
      omega
    obtain ⟨α, hα, hmem⟩ := exists_linear_eq_zero_of_finrank_eq L hL hL_ne
    have hcnt : affineSubspaceCount m x L = curveCount m x α := by
      rw [curveCount_def, affineSubspaceCount_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hmem (x i)]
    rw [hcnt]
    exact h α hα

/-- Equivalence between `SatisfiesConicCond 2 n m x` and the bivariate polynomial conic condition
$\beta^\#_{\mathcal{N}, \mathcal{X}} \le 2n + 1$. -/
theorem satisfiesConicCond_two_iff (n : ℕ) {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) :
    SatisfiesConicCond 2 n m x ↔
      ∀ β : MvPolynomial (Fin 2) K, β.totalDegree = 2 → curveCount m x β ≤ 2 * n + 1 := by
  classical
  constructor
  · intro h β hβ
    have hinj : Function.Injective (AffineMap.id K (Fin 2 → K)) := Function.injective_id
    have hcnt : curveCount m x β = planeCurveCount m x (AffineMap.id K (Fin 2 → K)) β := by
      rw [curveCount_def, planeCurveCount_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [OnPlaneCurve]
    rw [hcnt]
    exact h _ hinj β hβ
  · intro h φ hφ β hβ
    have hinj_lin : Function.Injective φ.linear := fun u v huv ↦ hφ (by
      have h1 := φ.map_vadd 0 u
      have h2 := φ.map_vadd 0 v
      simp only [vadd_eq_add, add_zero] at h1 h2
      rw [h1, h2, huv])
    have hsurj_lin := LinearMap.injective_iff_surjective.mp hinj_lin
    let e_lin : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
      LinearEquiv.ofBijective φ.linear ⟨hinj_lin, hsurj_lin⟩
    let e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K) :=
      e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K (φ 0))
    have he_eq : ∀ u, e u = φ u := fun u ↦ by
      have h1 := φ.map_vadd 0 u
      simp only [vadd_eq_add, add_zero] at h1
      ext j
      have he_lin : e_lin u = φ.linear u := rfl
      change (e_lin u +ᵥ φ 0) j = φ u j
      rw [he_lin, vadd_eq_add, ← congrFun h1 j]
    let β' : MvPolynomial (Fin 2) K := affinePullback e.symm β
    have hβ' : β'.totalDegree = 2 := by simpa [β'] using hβ
    have hcnt : planeCurveCount m x φ β = curveCount m x β' := by
      rw [planeCurveCount_def, curveCount_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heqv : OnPlaneCurve φ β (x i) ↔ eval (x i) β' = 0 := by
        simp only [OnPlaneCurve, β', eval_affinePullback]
        constructor
        · rintro ⟨u, hu_eq, hu⟩
          have hu' : u = e.symm (x i) := by
            rw [← hu_eq, ← he_eq u, e.symm_apply_apply]
          simpa [hu'] using hu
        · intro hx
          refine ⟨e.symm (x i), ?_, hx⟩
          rw [← he_eq, e.apply_symm_apply]
      simp [heqv]
    rw [hcnt]
    exact h β' hβ'

/-- Equivalence between `SatisfiesLineCond k n m x` and the plane-curve line condition for
`k ≥ 2`. -/
theorem satisfiesLineCond_iff_planeCurve {k n : ℕ} (hk : 2 ≤ k) {ι K : Type*} [Fintype ι]
    [Field K] (m : ι → ℕ) (x : ι → (Fin k → K)) :
    SatisfiesLineCond k n m x ↔
      ∀ (φ : (Fin 2 → K) →ᵃ[K] (Fin k → K)), Function.Injective φ →
        ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
          planeCurveCount m x φ α ≤ n + 1 := by
  classical
  constructor
  · intro h φ hφ α hα
    obtain ⟨L₀, hL₀, hmem₀⟩ := exists_affineSubspace_eq_zeroSet α hα
    let L : AffineSubspace K (Fin k → K) := L₀.map φ
    have hL_dim : Module.finrank K L.direction = 1 := by
      have hinj_lin : Function.Injective φ.linear := fun u v huv ↦ hφ (by
        have h1 := φ.map_vadd 0 u
        have h2 := φ.map_vadd 0 v
        simp only [vadd_eq_add, add_zero] at h1 h2
        rw [h1, h2, huv])
      rw [AffineSubspace.map_direction]
      exact ((Submodule.equivMapOfInjective φ.linear hinj_lin L₀.direction).symm.finrank_eq).trans
        hL₀
    have hcnt : planeCurveCount m x φ α = affineSubspaceCount m x L := by
      rw [planeCurveCount_def, affineSubspaceCount_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heqv : OnPlaneCurve φ α (x i) ↔ x i ∈ L := by
        simp only [OnPlaneCurve, L, AffineSubspace.mem_map]
        constructor
        · rintro ⟨u, hu_eq, hu⟩; exact ⟨u, (hmem₀ u).mpr hu, hu_eq⟩
        · rintro ⟨u, hu, hu_eq⟩; exact ⟨u, hu_eq, (hmem₀ u).mp hu⟩
      simp [heqv]
    rw [hcnt]
    exact h L hL_dim
  · intro h L hL
    have hL_ne : (L : Set (Fin k → K)).Nonempty := by
      rw [AffineSubspace.nonempty_iff_ne_bot]
      intro hbot
      rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hL
      omega
    obtain ⟨p₀, hp₀⟩ := hL_ne
    have hdir_lt : Module.finrank K L.direction < k := by rw [hL]; omega
    have hdir_ne_top : L.direction ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hdir_lt
      omega
    obtain ⟨w, hw_not⟩ := SetLike.exists_notMem_of_ne_top L.direction hdir_ne_top
    let bL := Module.finBasisOfFinrankEq K L.direction hL
    let v₀ : Fin k → K := (bL 0).1
    have hv₀_ne : v₀ ≠ 0 := fun hv ↦ (bL.ne_zero 0) (Subtype.ext hv)
    let φ_lin : (Fin 2 → K) →ₗ[K] (Fin k → K) :=
      { toFun := fun u ↦ u 0 • v₀ + u 1 • w
        map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← smul_smul, smul_add] }
    have hinj_lin : Function.Injective φ_lin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      by_cases hu1 : u 1 = 0
      · have h0 : u 0 • v₀ = 0 := by simpa [φ_lin, hu1] using hu
        have hu0 : u 0 = 0 := (smul_eq_zero.mp h0).resolve_right hv₀_ne
        ext i; fin_cases i <;> assumption
      · have hw_in : w ∈ L.direction := by
          have hsum : u 0 • v₀ + u 1 • w = 0 := hu
          have : w = (-(u 0 / u 1)) • v₀ := by
            have hsc := congrArg ((u 1)⁻¹ • ·) hsum
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hu1, one_smul, smul_zero] at hsc
            have hw' := eq_neg_of_add_eq_zero_right hsc
            rw [hw', ← neg_smul]
            congr 1
            ring
          rw [this]
          exact L.direction.smul_mem _ (bL 0).2
        exact absurd hw_in hw_not
    let φ : (Fin 2 → K) →ᵃ[K] (Fin k → K) :=
      { toFun := fun u ↦ p₀ + φ_lin u
        linear := φ_lin
        map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }
    have hφ_inj : Function.Injective φ := fun u v huv ↦ hinj_lin (by
      have := congrArg (· - p₀) huv
      simpa [φ] using this)
    let α : MvPolynomial (Fin 2) K := X 1
    have hα : α.totalDegree = 1 := totalDegree_X 1
    have hsub (z : Fin k → K) : z ∈ L → OnPlaneCurve φ α z := by
      intro hz
      have hz_dir : z - p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hz hp₀
      let c : K := bL.repr ⟨z - p₀, hz_dir⟩ 0
      have hc : z - p₀ = c • v₀ := by
        have hsum := bL.sum_repr ⟨z - p₀, hz_dir⟩
        rw [Fin.sum_univ_one] at hsum
        exact congrArg Subtype.val hsum.symm
      refine ⟨![c, 0], ?_, by simp [α]⟩
      have hzp : z = p₀ + (z - p₀) := (add_sub_cancel p₀ z).symm
      rw [hzp, hc]
      simp [φ, φ_lin]
    have hle : affineSubspaceCount m x L ≤ planeCurveCount m x φ α := by
      rw [affineSubspaceCount_def, planeCurveCount_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hsub (x i) h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    exact hle.trans (h φ hφ_inj α hα)

end AffineLinearAndConicGeometry

section InfinitePoints

private lemma exists_inj_avoiding_finset {A : Type*} (f : ℕ → A) (hf : Function.Injective f)
    (F : Finset A) (r : ℕ) :
    ∃ S : Fin r → A, Function.Injective S ∧ (∀ j, S j ∈ Set.range f) ∧ ∀ j, S j ∉ F := by
  classical
  let M : Finset ℕ := F.preimage f hf.injOn
  let n₀ : ℕ := M.sup id + 1
  refine ⟨fun j ↦ f (n₀ + j.1), ?_, fun j ↦ ⟨n₀ + j.1, rfl⟩, ?_⟩
  · intro j₁ j₂ h
    have hnat : n₀ + j₁.1 = n₀ + j₂.1 := hf h
    exact Fin.ext (by omega)
  · intro j hmem
    have hj_mem : n₀ + j.1 ∈ M := Finset.mem_preimage.mpr hmem
    have hj_le : n₀ + j.1 ≤ M.sup id := Finset.le_sup (f := id) hj_mem
    dsimp only [n₀] at hj_le
    omega

/-- Any degree-1 line in `Fin 2 → K` (`CharZero K`) contains `r` distinct points avoiding any
finite set `F`. -/
theorem exists_inj_eval_zero_avoiding_of_line {K : Type*} [Field K] [CharZero K]
    (α : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1) (F : Finset (Fin 2 → K)) (r : ℕ) :
    ∃ S : Fin r → (Fin 2 → K),
      Function.Injective S ∧ (∀ j, eval (S j) α = 0) ∧ ∀ j, S j ∉ F := by
  classical
  let a₀ : K := α.coeff (Finsupp.single 0 1)
  let a₁ : K := α.coeff (Finsupp.single 1 1)
  let c : K := α.coeff 0
  obtain ⟨hα_form, hne⟩ := linear_bivariate_form α hα
  change α = C a₀ * X 0 + C a₁ * X 1 + C c at hα_form
  change a₀ ≠ 0 ∨ a₁ ≠ 0 at hne
  let v : Fin 2 → K := ![-a₁, a₀]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rcases hne with ha₀ | ha₁
    · exact ha₀ (by simpa [v] using congrFun hv0 1)
    · exact ha₁ (neg_eq_zero.mp (by simpa [v] using congrFun hv0 0))
  let p₀ : Fin 2 → K := if a₀ ≠ 0 then ![-c / a₀, 0] else ![0, -c / a₁]
  have hp₀_eval : eval p₀ α = 0 := by
    rw [hα_form]
    simp only [map_add, map_mul, eval_C, eval_X]
    dsimp only [p₀]
    split_ifs with ha₀
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [mul_div_cancel₀ _ ha₀]
      ring
    · have ha₁ : a₁ ≠ 0 := hne.resolve_left ha₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [mul_div_cancel₀ _ ha₁]
      ring
  let f : ℕ → (Fin 2 → K) := fun n ↦ p₀ + (n : K) • v
  have hf_inj : Function.Injective f := fun m n h ↦ by
    have h' : (m : K) • v = (n : K) • v := by simpa [f] using h
    exact Nat.cast_injective (smul_left_injective K hv_ne h')
  have hf_zero (n : ℕ) : eval (f n) α = 0 := by
    have hev_eq (w : Fin 2 → K) : eval w α = a₀ * w 0 + a₁ * w 1 + c := by
      rw [hα_form]; simp [map_add, map_mul]
    rw [hev_eq]
    have hp0' : a₀ * p₀ 0 + a₁ * p₀ 1 + c = 0 := by simpa [hev_eq] using hp₀_eval
    calc
      a₀ * (f n) 0 + a₁ * (f n) 1 + c
          = (a₀ * p₀ 0 + a₁ * p₀ 1 + c) + (n : K) * (a₀ * v 0 + a₁ * v 1) := by
            simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = 0 := by simp only [hp0', v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  obtain ⟨S, hS_inj, hS_rng, hS_avoid⟩ := exists_inj_avoiding_finset f hf_inj F r
  refine ⟨S, hS_inj, fun j ↦ ?_, hS_avoid⟩
  obtain ⟨n, hn⟩ := hS_rng j
  exact hn ▸ hf_zero n

private lemma quad_bivariate_form {K : Type*} [Field K] (β : MvPolynomial (Fin 2) K)
    (hβ : β.totalDegree = 2) :
    β = C (β.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
        C (β.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
        C (β.coeff (Finsupp.single 1 2)) * X 1 ^ 2 +
        C (β.coeff (Finsupp.single 0 1)) * X 0 +
        C (β.coeff (Finsupp.single 1 1)) * X 1 + C (β.coeff 0) ∧
      (β.coeff (Finsupp.single 0 2) ≠ 0 ∨
        β.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 ∨
        β.coeff (Finsupp.single 1 2) ≠ 0) := by
  let d20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let d10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let d01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let d00 : Fin 2 →₀ ℕ := 0
  let a₂₀ := β.coeff d20
  let a₁₁ := β.coeff d11
  let a₀₂ := β.coeff d02
  let b₀ := β.coeff d10
  let b₁ := β.coeff d01
  let c := β.coeff d00
  have hd20_pow : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) = monomial d20 1 := by
    rw [X_pow_eq_monomial]
  have hd11_mul : (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) K) = monomial d11 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hd02_pow : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) = monomial d02 1 := by
    rw [X_pow_eq_monomial]
  have hd10_x : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = monomial d10 1 := rfl
  have hd01_x : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = monomial d01 1 := rfl
  have hβ_form : β = C a₂₀ * X 0 ^ 2 + C a₁₁ * X 0 * X 1 + C a₀₂ * X 1 ^ 2 +
      C b₀ * X 0 + C b₁ * X 1 + C c := by
    rw [mul_assoc (C a₁₁), hd20_pow, hd11_mul, hd02_pow, hd10_x, hd01_x,
      C_mul_monomial, C_mul_monomial, C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one,
      mul_one, mul_one, mul_one, mul_one, C_apply]
    ext μ
    have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
      map_add (lcoeff K μ) p q
    simp only [hadd, coeff_monomial]
    have hsum_le : μ ∈ β.support → μ 0 + μ 1 ≤ 2 := fun hmem ↦ by
      have hd := (le_totalDegree hmem).trans_eq hβ
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
      exact hd
    by_cases h20 : d20 = μ
    · subst h20
      have n1 : d11 ≠ d20 := fun h ↦ by have := congrArg (· 0) h; simp [d11, d20] at this
      have n2 : d02 ≠ d20 := fun h ↦ by have := congrArg (· 0) h; simp [d02, d20] at this
      have n3 : d10 ≠ d20 := fun h ↦ by have := congrArg (· 0) h; simp [d10, d20] at this
      have n4 : d01 ≠ d20 := fun h ↦ by have := congrArg (· 0) h; simp [d01, d20] at this
      have n5 : (0 : Fin 2 →₀ ℕ) ≠ d20 := fun h ↦ by have := congrArg (· 0) h; simp [d20] at this
      simp [a₂₀, n1, n2, n3, n4, n5]
    · by_cases h11 : d11 = μ
      · subst h11
        have n2 : d02 ≠ d11 := fun h ↦ by have := congrArg (· 0) h; simp [d02, d11] at this
        have n3 : d10 ≠ d11 := fun h ↦ by have := congrArg (· 1) h; simp [d10, d11] at this
        have n4 : d01 ≠ d11 := fun h ↦ by have := congrArg (· 0) h; simp [d01, d11] at this
        have n5 : (0 : Fin 2 →₀ ℕ) ≠ d11 := fun h ↦ by
          have := congrArg (· 0) h; simp [d11] at this
        simp [a₁₁, h20, n2, n3, n4, n5]
      · by_cases h02 : d02 = μ
        · subst h02
          have n3 : d10 ≠ d02 := fun h ↦ by have := congrArg (· 0) h; simp [d10, d02] at this
          have n4 : d01 ≠ d02 := fun h ↦ by have := congrArg (· 1) h; simp [d01, d02] at this
          have n5 : (0 : Fin 2 →₀ ℕ) ≠ d02 := fun h ↦ by
            have := congrArg (· 1) h; simp [d02] at this
          simp [a₀₂, h20, h11, n3, n4, n5]
        · by_cases h10 : d10 = μ
          · subst h10
            have n4 : d01 ≠ d10 := fun h ↦ by have := congrArg (· 0) h; simp [d01, d10] at this
            have n5 : (0 : Fin 2 →₀ ℕ) ≠ d10 := fun h ↦ by
              have := congrArg (· 0) h; simp [d10] at this
            simp [b₀, h20, h11, h02, n4, n5]
          · by_cases h01 : d01 = μ
            · subst h01
              have n5 : (0 : Fin 2 →₀ ℕ) ≠ d01 := fun h ↦ by
                have := congrArg (· 1) h; simp [d01] at this
              simp [b₁, h20, h11, h02, h10, n5]
            · by_cases h00 : (0 : Fin 2 →₀ ℕ) = μ
              · subst h00
                simp [c, d00, h20, h11, h02, h10, h01]
              · have hnot : μ ∉ β.support := by
                  intro hmem
                  have hs := hsum_le hmem
                  rcases hm0 : μ 0 with _ | _ | _ | k0
                  · rcases hm1 : μ 1 with _ | _ | _ | k1
                    · exact h00 (by ext i; fin_cases i <;> simp [hm0, hm1])
                    · exact h01 (by ext i; fin_cases i <;> simp [d01, hm0, hm1])
                    · exact h02 (by ext i; fin_cases i <;> simp [d02, hm0, hm1])
                    · omega
                  · rcases hm1 : μ 1 with _ | _ | k1
                    · exact h10 (by ext i; fin_cases i <;> simp [d10, hm0, hm1])
                    · exact h11 (by ext i; fin_cases i <;> simp [d11, hm0, hm1])
                    · omega
                  · rcases hm1 : μ 1 with _ | k1
                    · exact h20 (by ext i; fin_cases i <;> simp [d20, hm0, hm1])
                    · omega
                  · omega
                rw [notMem_support_iff.mp hnot]
                simp [h20, h11, h02, h10, h01, h00]
  have hne : a₂₀ ≠ 0 ∨ a₁₁ ≠ 0 ∨ a₀₂ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    rw [h1, h2, h3] at hβ_form
    have hlin : β = C b₀ * X 0 + C b₁ * X 1 + C c := by simpa using hβ_form
    have hdeg_le : β.totalDegree ≤ 1 := by
      rw [hlin]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_))
        (by simp))
      · rw [← smul_eq_C_mul]; exact (totalDegree_smul_le _ _).trans (by simp [totalDegree_X])
      · rw [← smul_eq_C_mul]; exact (totalDegree_smul_le _ _).trans (by simp [totalDegree_X])
    omega
  exact ⟨hβ_form, hne⟩

/-- Any degree-2 plane conic (`totalDegree = 2`) over a characteristic-zero field passing through
two distinct points `p₀ ≠ p₁` contains `r` distinct points avoiding any finite set `F`. -/
theorem exists_inj_eval_zero_avoiding_of_conic {K : Type*} [Field K] [CharZero K]
    (β : MvPolynomial (Fin 2) K) (hβ : β.totalDegree = 2) {p₀ p₁ : Fin 2 → K}
    (hp : p₀ ≠ p₁) (hp₀ : eval p₀ β = 0) (hp₁ : eval p₁ β = 0)
    (F : Finset (Fin 2 → K)) (r : ℕ) :
    ∃ S : Fin r → (Fin 2 → K),
      Function.Injective S ∧ (∀ j, eval (S j) β = 0) ∧ ∀ j, S j ∉ F := by
  classical
  let u₁ : Fin 2 → K := p₁ - p₀
  have hu₁ : u₁ ≠ 0 := sub_ne_zero.mpr hp.symm
  let W : Submodule K (Fin 2 → K) := K ∙ u₁
  have hW_lt : Module.finrank K W < 2 :=
    (finrank_span_singleton hu₁).trans_lt (by norm_num)
  have hW_ne : W ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW_lt
    omega
  obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top W hW_ne
  let e_lin_fun : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun z ↦ z 0 • u₁ + z 1 • v
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← smul_smul, smul_add] }
  have hinj_lin : Function.Injective e_lin_fun := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_cases hz1 : z 1 = 0
    · have h0 : z 0 • u₁ = 0 := by simpa [e_lin_fun, hz1] using hz
      have hz0 : z 0 = 0 := (smul_eq_zero.mp h0).resolve_right hu₁
      ext i; fin_cases i <;> assumption
    · exfalso
      apply hv
      have hsum : z 0 • u₁ + z 1 • v = 0 := hz
      have hv_eq : v = (-(z 0 / z 1)) • u₁ := by
        have hsc := congrArg ((z 1)⁻¹ • ·) hsum
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hz1, one_smul, smul_zero] at hsc
        rw [eq_neg_of_add_eq_zero_right hsc, ← neg_smul]
        congr 1; ring
      rw [hv_eq]
      exact Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_singleton u₁))
  let e_lin : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofBijective e_lin_fun ⟨hinj_lin, LinearMap.injective_iff_surjective.mp hinj_lin⟩
  let e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K) :=
    e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K p₀)
  have he0 : e 0 = p₀ := by
    ext i
    have he_lin : e_lin 0 = e_lin_fun 0 := rfl
    change (e_lin 0 +ᵥ p₀) i = p₀ i
    rw [he_lin, map_zero, zero_vadd]
  have he1 : e ![1, 0] = p₁ := by
    ext i
    have he_lin : e_lin ![1, 0] = e_lin_fun ![1, 0] := rfl
    change (e_lin ![1, 0] +ᵥ p₀) i = p₁ i
    rw [he_lin, vadd_eq_add]
    simp [e_lin_fun, u₁]
  let βtilde : MvPolynomial (Fin 2) K := affinePullback e β
  have hβtilde : βtilde.totalDegree = 2 := by simpa [βtilde] using hβ
  have h0_eval : eval 0 βtilde = 0 := by rw [eval_affinePullback, he0, hp₀]
  have h1_eval : eval ![1, 0] βtilde = 0 := by rw [eval_affinePullback, he1, hp₁]
  let a₂₀ := βtilde.coeff (Finsupp.single 0 2)
  let a₁₁ := βtilde.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let a₀₂ := βtilde.coeff (Finsupp.single 1 2)
  let b₀ := βtilde.coeff (Finsupp.single 0 1)
  let b₁ := βtilde.coeff (Finsupp.single 1 1)
  let c := βtilde.coeff 0
  obtain ⟨hform, hquad⟩ := quad_bivariate_form βtilde hβtilde
  change βtilde = C a₂₀ * X 0 ^ 2 + C a₁₁ * X 0 * X 1 + C a₀₂ * X 1 ^ 2 +
      C b₀ * X 0 + C b₁ * X 1 + C c at hform
  change a₂₀ ≠ 0 ∨ a₁₁ ≠ 0 ∨ a₀₂ ≠ 0 at hquad
  have hc0 : c = 0 := by
    have := h0_eval
    rw [hform] at this
    simpa using this
  have hb0_eq : b₀ = -a₂₀ := by
    have := h1_eval
    rw [hform, hc0] at this
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [hb0_eq, hc0, C_0, add_zero] at hform
  by_cases hline : a₂₀ = 0 ∧ b₁ = 0
  · let f : ℕ → (Fin 2 → K) := fun n ↦ e ![(n : K), 0]
    have hf_inj : Function.Injective f := fun m n h ↦ by
      have hm := congrFun (e.injective h) 0
      simpa using Nat.cast_injective hm
    have hf_zero (n : ℕ) : eval (f n) β = 0 := by
      rw [← eval_affinePullback e]
      change eval ![(n : K), 0] βtilde = 0
      rw [hform, hline.1, hline.2]
      simp
    obtain ⟨S, hS_inj, hS_rng, hS_avoid⟩ := exists_inj_avoiding_finset f hf_inj F r
    refine ⟨S, hS_inj, fun j ↦ ?_, hS_avoid⟩
    obtain ⟨n, hn⟩ := hS_rng j
    exact hn ▸ hf_zero n
  · let Q : Polynomial K :=
      Polynomial.C a₂₀ + Polynomial.C a₁₁ * Polynomial.X + Polynomial.C a₀₂ * Polynomial.X ^ 2
    let L : Polynomial K := Polynomial.C (-a₂₀) + Polynomial.C b₁ * Polynomial.X
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc0' : Q.coeff 0 = 0 := by rw [hQ0, Polynomial.coeff_zero]
      have hc1' : Q.coeff 1 = 0 := by rw [hQ0, Polynomial.coeff_zero]
      have hc2' : Q.coeff 2 = 0 := by rw [hQ0, Polynomial.coeff_zero]
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc0' hc1' hc2'
      norm_num at hc0' hc1' hc2'
      rcases hquad with h | h | h
      · exact h hc0'
      · exact h hc1'
      · exact h hc2'
    have hL_ne : L ≠ 0 := by
      intro hL0
      apply hline
      have hc0' : L.coeff 0 = 0 := by rw [hL0, Polynomial.coeff_zero]
      have hc1' : L.coeff 1 = 0 := by rw [hL0, Polynomial.coeff_zero]
      simp only [L, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X] at hc0' hc1'
      norm_num at hc0' hc1'
      exact ⟨hc0', hc1'⟩
    let bad_m : Finset K := Q.roots.toFinset ∪ L.roots.toFinset
    let bad_n : Finset ℕ := bad_m.preimage Nat.cast (Nat.cast_injective.injOn)
    let n₀ : ℕ := bad_n.sup id + 1
    let g : ℕ → K := fun n ↦ (n₀ + n : K)
    have hg_not (n : ℕ) : g n ∉ bad_m := fun hmem ↦ by
      have hn_mem : n₀ + n ∈ bad_n := Finset.mem_preimage.mpr (by simpa [g] using hmem)
      have hn_le : n₀ + n ≤ bad_n.sup id := Finset.le_sup (f := id) hn_mem
      dsimp only [n₀] at hn_le
      omega
    have hQ_ev (n : ℕ) : Q.eval (g n) ≠ 0 := fun hrt ↦ hg_not n
      (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hrt)))
    have hL_ev (n : ℕ) : L.eval (g n) ≠ 0 := fun hrt ↦ hg_not n
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL_ne).mpr hrt)))
    let t (n : ℕ) : K := -(L.eval (g n)) / Q.eval (g n)
    have ht_ne (n : ℕ) : t n ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hL_ev n)) (hQ_ev n)
    let f : ℕ → (Fin 2 → K) := fun n ↦ e ![t n, g n * t n]
    have hf_inj : Function.Injective f := fun m n h ↦ by
      have h' := e.injective h
      have h0 : t m = t n := by simpa using congrFun h' 0
      have h1 : g m * t m = g n * t n := by simpa using congrFun h' 1
      rw [h0] at h1
      have hg_eq : g m = g n := mul_right_cancel₀ (ht_ne n) h1
      exact by simpa [g] using hg_eq
    have hf_zero (n : ℕ) : eval (f n) β = 0 := by
      rw [← eval_affinePullback e]
      change eval ![t n, g n * t n] βtilde = 0
      rw [hform]
      have hlin_val : t n * Q.eval (g n) + L.eval (g n) = 0 := by
        dsimp only [t]
        rw [div_mul_cancel₀ _ (hQ_ev n)]
        ring
      have hexp :
          eval ![t n, g n * t n]
              (C a₂₀ * X 0 ^ 2 + C a₁₁ * X 0 * X 1 + C a₀₂ * X 1 ^ 2 +
                C (-a₂₀) * X 0 + C b₁ * X 1) =
            t n * (t n * Q.eval (g n) + L.eval (g n)) := by
        simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Q, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow]
        ring
      rw [hexp, hlin_val, mul_zero]
    obtain ⟨S, hS_inj, hS_rng, hS_avoid⟩ := exists_inj_avoiding_finset f hf_inj F r
    refine ⟨S, hS_inj, fun j ↦ ?_, hS_avoid⟩
    obtain ⟨n, hn⟩ := hS_rng j
    exact hn ▸ hf_zero n

end InfinitePoints

end Papers.arxiv_2509_14359
