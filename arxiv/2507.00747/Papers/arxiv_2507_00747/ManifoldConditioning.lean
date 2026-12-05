module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_00747.SnapshotRegression

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Manifold-Agnostic Ill-Conditioning, Conditioning Preservation, and Concrete Witnesses

Formalization of polynomial linear dependence and universal rank deficiency / quantitative
ill-conditioning of manifold-agnostic libraries (Section 3.2), spectral conditioning preservation of
manifold-informed libraries (Sections 3.4–3.5), and concrete joint intended-domain witnesses for
Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds*
(`arXiv:2507.00747v1`, 2025-07-01).

## Main declarations

- `not_linearIndependent_eval_denseMonomialExponents`,
  `not_linearIndependent_eval_denseMonomialExponents_of_forall`,
  `not_linearIndependent_eval_denseMonomialExponentsNoBias`,
  `linearIndependent_eval_denseMonomialExponentsNoBias_const_one`.
- `manifoldAgnosticMatrix_exists_universal_kernel`,
  `manifoldAgnosticMatrix_rank_deficient_on_manifold`,
  `manifoldAgnosticMatrix_rank_deficient_on_manifold_of_forall`,
  `manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold`,
  `manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold_of_forall`,
  `manifoldAgnosticMatrix_minSingularValue_le_of_approx`,
  `manifoldAgnosticMatrix_cond_lower_bound_of_approx`,
  `manifoldAgnosticMatrix_cond_lower_bound_of_manifold_error`,
  `l2CondNumberRect_manifoldInformedMatrix_le`,
  `l2CondNumberRect_manifoldInformedMatrixNoBias_le`.
- `slowManifold_quadratic_witness`, `slowManifold_quadratic_noBias_witness`,
  `slowManifold_quadratic_three_snapshots_witness`,
  `slowManifold_cubic_strict_reduction_witness`.

## Source correspondence

Compiled source: `manuscript_arxiv.tex` (`arXiv:2507.00747v1`,
2025-07-01), Sections 3.2, 3.4, and 3.5.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

section AgnosticDependenceSection
open MvPolynomial

/-! ### 1. Manifold-Agnostic Polynomial Linear Dependence and Sharpness (Section 3.2) -/

private lemma eval_eq_sum_of_support_subset' {σ R : Type*} [CommSemiring R]
    {S : Finset (σ →₀ ℕ)} {q : MvPolynomial σ R} (hq : q.support ⊆ S) (x : σ → R) :
    eval x q = ∑ β : S, q.coeff β.1 * eval x (monomial β.1 (1 : R)) := by
  have hsum : q = ∑ β ∈ S, monomial β (q.coeff β) := by
    conv_lhs => rw [q.as_sum]
    exact Finset.sum_subset hq fun β _ hβ ↦ by
      rw [notMem_support_iff.1 hβ, monomial_zero]
  conv_lhs => rw [hsum, map_sum]
  have hcongr : ∑ β ∈ S, eval x (monomial β (q.coeff β)) =
      ∑ β ∈ S, q.coeff β * eval x (monomial β (1 : R)) :=
    Finset.sum_congr rfl fun β _ ↦ by simp only [eval_monomial, one_mul]
  rw [hcongr, ← Finset.sum_attach S fun β ↦ q.coeff β * eval x (monomial β (1 : R)),
    Finset.univ_eq_attach]

private lemma not_linearIndependent_eval_of_finset
    {σ τ R : Type*} [CommRing R] [Nontrivial R] {h : τ → MvPolynomial σ R}
    {S_σ : Finset (σ →₀ ℕ)} {S_z : Finset (σ ⊕ τ →₀ ℕ)}
    (r : τ) (hr_mem : Finsupp.single (Sum.inr r) 1 ∈ S_z)
    (h_sub : (h r).support ⊆ S_σ)
    (h_inl : ∀ β ∈ S_σ, Finsupp.mapDomain Sum.inl β ∈ S_z) :
    ¬ LinearIndependent R
      (fun α : S_z ↦ fun x : σ → R ↦
        eval (Sum.elim x (fun r' ↦ eval x (h r'))) (monomial α.1 (1 : R))) := by
  classical
  let α₀ : σ ⊕ τ →₀ ℕ := Finsupp.single (Sum.inr r) 1
  let v : S_z → (σ → R) → R := fun α x ↦
    eval (Sum.elim x (fun r' ↦ eval x (h r'))) (monomial α.1 (1 : R))
  let g : S_z → R := fun α ↦
    (if α.1 = α₀ then (1 : R) else 0) -
      ∑ β ∈ S_σ.attach, if α.1 = Finsupp.mapDomain Sum.inl β.1 then (h r).coeff β.1 else 0
  have hne_inl : ∀ β : σ →₀ ℕ, α₀ ≠ Finsupp.mapDomain Sum.inl β := by
    intro β heq
    have hval := congrArg (fun f : σ ⊕ τ →₀ ℕ ↦ f (Sum.inr r)) heq
    simp [α₀, Finsupp.mapDomain_of_notMem_range] at hval
  have hg0 : g ⟨α₀, hr_mem⟩ ≠ 0 := by
    have hsum0 : (∑ β ∈ S_σ.attach,
        if (⟨α₀, hr_mem⟩ : S_z).1 = Finsupp.mapDomain Sum.inl β.1 then
          (h r).coeff β.1 else 0) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun h ↦ absurd h (hne_inl β.1)
    simp [g, hsum0]
  have hsum : ∑ α : S_z, g α • v α = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, sub_mul,
      Finset.sum_sub_distrib]
    have hfirst : (∑ α : S_z, (if α.1 = α₀ then (1 : R) else 0) * v α x) = eval x (h r) := by
      have heq_iff : ∀ α : S_z, (α.1 = α₀ ↔ α = ⟨α₀, hr_mem⟩) :=
        fun α ↦ by simp [Subtype.ext_iff]
      simp_rw [heq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [v, α₀, ← X_pow_eq_monomial]
    have hsecond : (∑ α : S_z, (∑ β ∈ S_σ.attach,
          if α.1 = Finsupp.mapDomain Sum.inl β.1 then (h r).coeff β.1 else 0) * v α x) =
        eval x (h r) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ β ∈ S_σ.attach, ∑ α : S_z,
            (if α.1 = Finsupp.mapDomain Sum.inl β.1 then (h r).coeff β.1 else 0) * v α x
          = ∑ β ∈ S_σ.attach, (h r).coeff β.1 * eval x (monomial β.1 (1 : R)) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            let γ : S_z := ⟨Finsupp.mapDomain Sum.inl β.1, h_inl β.1 β.2⟩
            have heq_iff : ∀ α : S_z, (α.1 = Finsupp.mapDomain Sum.inl β.1 ↔ α = γ) :=
              fun α ↦ by simp [γ, Subtype.ext_iff]
            simp_rw [heq_iff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            congr 1
            simp [v, γ, ← eval_substSlowFast, substSlowFast_monomial_mapDomain_inl]
        _ = eval x (h r) := (eval_eq_sum_of_support_subset' h_sub x).symm
    rw [hfirst, hsecond, sub_self]
  intro hlin
  exact hg0 ((Fintype.linearIndependent_iff.1 hlin) g hsum ⟨α₀, hr_mem⟩)

section AgnosticDependence

variable {σ τ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [CommRing R] [Nontrivial R]

/-- **Manifold-agnostic linear dependence (Section 3.2)**: over any nontrivial commutative ring `R`,
if `1 ≤ d_z` and some fast component `h r` has total degree at most `d_z`, then the pulled-back
dense monomial dictionary on `σ ⊕ τ` of degree at most `d_z` is linearly dependent as functions
`σ → R`. -/
theorem not_linearIndependent_eval_denseMonomialExponents {h : τ → MvPolynomial σ R} {d_z : ℕ}
    (hd_z : 1 ≤ d_z) (hr : ∃ r : τ, (h r).totalDegree ≤ d_z) :
    ¬ LinearIndependent R
      (fun α : denseMonomialExponents (σ ⊕ τ) d_z ↦ fun x : σ → R ↦
        eval (Sum.elim x (fun r' ↦ eval x (h r'))) (monomial α.1 (1 : R))) := by
  obtain ⟨r, hdeg⟩ := hr
  refine not_linearIndependent_eval_of_finset (S_σ := denseMonomialExponents σ d_z) r
    (mem_denseMonomialExponents.2 (by simpa using hd_z))
    (fun β hβ ↦ mem_denseMonomialExponents.2 ((le_totalDegree hβ).trans hdeg))
    (fun β hβ ↦ mem_denseMonomialExponents.2 (by simpa using mem_denseMonomialExponents.1 hβ))

/-- Manifold-agnostic linear dependence when every fast manifold component has total degree at most
`d_z` and `τ` is nonempty. -/
theorem not_linearIndependent_eval_denseMonomialExponents_of_forall [Nonempty τ]
    {h : τ → MvPolynomial σ R} {d_z : ℕ} (hd_z : 1 ≤ d_z)
    (hh : ∀ r : τ, (h r).totalDegree ≤ d_z) :
    ¬ LinearIndependent R
      (fun α : denseMonomialExponents (σ ⊕ τ) d_z ↦ fun x : σ → R ↦
        eval (Sum.elim x (fun r' ↦ eval x (h r'))) (monomial α.1 (1 : R))) :=
  not_linearIndependent_eval_denseMonomialExponents hd_z ⟨Classical.arbitrary τ, hh _⟩

/-- **Bias-free manifold-agnostic linear dependence**: over any nontrivial commutative ring `R`, if
`1 ≤ d_z` and some fast component `h r` has total degree at most `d_z` and zero constant term
`(h r).coeff 0 = 0`, then the pulled-back bias-free dense monomial dictionary on `σ ⊕ τ` of degree
at most `d_z` is linearly dependent. -/
theorem not_linearIndependent_eval_denseMonomialExponentsNoBias {h : τ → MvPolynomial σ R}
    {d_z : ℕ} (hd_z : 1 ≤ d_z) (hr : ∃ r : τ, (h r).totalDegree ≤ d_z ∧ (h r).coeff 0 = 0) :
    ¬ LinearIndependent R
      (fun α : denseMonomialExponentsNoBias (σ ⊕ τ) d_z ↦ fun x : σ → R ↦
        eval (Sum.elim x (fun r' ↦ eval x (h r'))) (monomial α.1 (1 : R))) := by
  obtain ⟨r, hdeg, hr0⟩ := hr
  refine not_linearIndependent_eval_of_finset (S_σ := denseMonomialExponentsNoBias σ d_z) r
    (mem_denseMonomialExponentsNoBias.2 (by simpa using hd_z))
    (fun β hβ ↦ mem_denseMonomialExponentsNoBias.2
      ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hd ↦
        (mem_support_iff.1 hβ) (((Finsupp.degree_eq_zero_iff β).1 hd) ▸ hr0)),
      (le_totalDegree hβ).trans hdeg⟩)
    (fun β hβ ↦ mem_denseMonomialExponentsNoBias.2 (by
      simpa using mem_denseMonomialExponentsNoBias.1 hβ))

end AgnosticDependence

/-- **Sharpness converse for the zero-constant-term hypothesis in the bias-free theorem**:
when `h(x) = 1` (`totalDegree = 0 ≤ 1`, `coeff 0 = 1 ≠ 0`), the pulled-back bias-free degree-`1`
monomial dictionary `{x, y}|_{y=1} = {x, 1}` is linearly independent over any commutative ring `R`.
-/
theorem linearIndependent_eval_denseMonomialExponentsNoBias_const_one {R : Type*} [CommRing R] :
    let h : Fin 1 → MvPolynomial (Fin 1) R := fun _ ↦ 1
    LinearIndependent R
      (fun α : denseMonomialExponentsNoBias (Fin 1 ⊕ Fin 1) 1 ↦ fun x : Fin 1 → R ↦
        eval (Sum.elim x (fun r' ↦ eval x (h r'))) (monomial α.1 (1 : R))) := by
  dsimp only
  let S := denseMonomialExponentsNoBias (Fin 1 ⊕ Fin 1) 1
  let α_x : S := ⟨Finsupp.single (Sum.inl 0) 1, mem_denseMonomialExponentsNoBias.2 (by simp)⟩
  let α_y : S := ⟨Finsupp.single (Sum.inr 0) 1, mem_denseMonomialExponentsNoBias.2 (by simp)⟩
  have hne : α_x ≠ α_y := fun h ↦ by
    have hval := congrArg (fun a : S ↦ a.1 (Sum.inl 0)) h
    simp [α_x, α_y] at hval
  have huniv : (Finset.univ : Finset S) = {α_x, α_y} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hd := mem_denseMonomialExponentsNoBias.1 α.2
    have hsum : α.1 (Sum.inl 0) + α.1 (Sum.inr 0) = 1 := by
      have hdeg : α.1.degree = α.1 (Sum.inl 0) + α.1 (Sum.inr 0) := by
        rw [Finsupp.degree_eq_sum]; simp [Fintype.sum_sum_type]
      omega
    have hcases : (α.1 (Sum.inl 0) = 1 ∧ α.1 (Sum.inr 0) = 0) ∨
        (α.1 (Sum.inl 0) = 0 ∧ α.1 (Sum.inr 0) = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact Subtype.ext (Finsupp.ext fun i ↦ by
        rcases i with (i | i) <;> fin_cases i <;> simp [α_x, h1, h2])
    · right
      exact Subtype.ext (Finsupp.ext fun i ↦ by
        rcases i with (i | i) <;> fin_cases i <;> simp [α_y, h1, h2])
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have heval (x : Fin 1 → R) : c α_x * x 0 + c α_y = 0 := by
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [huniv, Finset.sum_pair hne] at hx
    simpa [α_x, α_y, ← X_pow_eq_monomial] using hx
  have hcy : c α_y = 0 := by simpa using heval (fun _ ↦ 0)
  have hcx : c α_x = 0 := by simpa [hcy] using heval (fun _ ↦ 1)
  have hmem : α ∈ ({α_x, α_y} : Finset S) := huniv ▸ Finset.mem_univ α
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> assumption

end AgnosticDependenceSection

section ConditioningSection
open Matrix

/-! ### 3. Rank Deficiency and Quantitative Ill-Conditioning (Section 3.2) -/

section RankDeficiencyAndIllConditioning

private lemma kernel_and_singularity_of_not_linearIndependent
    {n_x n_y : ℕ} {S : Finset (Fin n_x ⊕ Fin n_y →₀ ℕ)}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ}
    (hnot : ¬ LinearIndependent ℝ
      (fun α : S ↦ fun x : Fin n_x → ℝ ↦
        MvPolynomial.eval (Sum.elim x (fun r ↦ MvPolynomial.eval x (h r)))
          (MvPolynomial.monomial α.1 (1 : ℝ)))) :
    ∃ c : S → ℝ, c ≠ 0 ∧
      ∀ {m : ℕ} (x_pts : Fin m → Fin n_x → ℝ),
        let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
        let Θ := monomialLibraryMatrix S (fun j ↦ Sum.elim (x_pts j) (y_pts j))
        Θ *ᵥ c = 0 ∧ Θ.minSingularValue = 0 ∧ (Θᵀ * Θ).det = 0 := by
  classical
  let v : S → (Fin n_x → ℝ) → ℝ := fun α x ↦
    MvPolynomial.eval (Sum.elim x (fun r ↦ MvPolynomial.eval x (h r)))
      (MvPolynomial.monomial α.1 (1 : ℝ))
  have hnot' : ∃ c : S → ℝ, ∑ α : S, c α • v α = 0 ∧ ∃ α : S, c α ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot (Fintype.linearIndependent_iff.2 fun c hc α ↦ hall c hc α)
  obtain ⟨c, hsum, α₀, hα₀⟩ := hnot'
  have hcne : c ≠ 0 := Function.ne_iff.mpr ⟨α₀, hα₀⟩
  refine ⟨c, hcne, fun {m} x_pts ↦ ?_⟩
  let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
  let Θ := monomialLibraryMatrix S (fun j ↦ Sum.elim (x_pts j) (y_pts j))
  have hmul : Θ *ᵥ c = 0 := by
    ext j
    simp only [Θ, mulVec, dotProduct, monomialLibraryMatrix_apply, Pi.zero_apply]
    have hj := congrFun hsum (x_pts j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hj
    calc
      ∑ α : S, MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j))
          (MvPolynomial.monomial α.1 (1 : ℝ)) * c α
        = ∑ α : S, c α * MvPolynomial.eval
            (Sum.elim (x_pts j) (fun r ↦ MvPolynomial.eval (x_pts j) (h r)))
            (MvPolynomial.monomial α.1 (1 : ℝ)) :=
          Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      _ = 0 := hj
  have hsing := minSingularValue_eq_zero_of_mulVec_eq_zero hcne hmul
  refine ⟨hmul, hsing.1, ?_⟩
  simpa only [conjTranspose_eq_transpose_of_trivial] using hsing.2

/-- **Universal kernel vector for manifold-agnostic SINDy**: whenever `1 ≤ d_z` and some fast
coordinate satisfies `(h r).totalDegree ≤ d_z`, there exists a single nonzero coefficient vector
`c ≠ 0` lying in the kernel of `manifoldAgnosticMatrix d_z x_pts (fun j r ↦ eval (x_pts j) (h r))`
for every sample count `m` and every choice of slow snapshots `x_pts`. -/
theorem manifoldAgnosticMatrix_exists_universal_kernel {n_x n_y d_z : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hd_z : 1 ≤ d_z)
    (hr : ∃ r : Fin n_y, (h r).totalDegree ≤ d_z) :
    ∃ c : denseMonomialExponents (Fin n_x ⊕ Fin n_y) d_z → ℝ, c ≠ 0 ∧
      ∀ {m : ℕ} (x_pts : Fin m → Fin n_x → ℝ),
        let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
        let Θ_z := manifoldAgnosticMatrix d_z x_pts y_pts
        Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 :=
  kernel_and_singularity_of_not_linearIndependent
    (not_linearIndependent_eval_denseMonomialExponents hd_z hr)

/-- **Origin of ill-conditioning in manifold-agnostic SINDy (Section 3.2)**: whenever `1 ≤ d_z` and
`∃ r : Fin n_y, (h r).totalDegree ≤ d_z`, for every `m` slow snapshots `x_pts` with fast snapshots
`y_pts j r := eval (x_pts j) (h r)` on the slow manifold, `Θ_z` has a nonzero kernel vector
`c ≠ 0` with `Θ_z *ᵥ c = 0`, forcing `Θ_z.minSingularValue = 0` and `(Θ_zᵀ * Θ_z).det = 0`. -/
theorem manifoldAgnosticMatrix_rank_deficient_on_manifold {n_x n_y m d_z : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hd_z : 1 ≤ d_z)
    (hr : ∃ r : Fin n_y, (h r).totalDegree ≤ d_z) (x_pts : Fin m → Fin n_x → ℝ) :
    let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrix d_z x_pts y_pts
    ∃ c : denseMonomialExponents (Fin n_x ⊕ Fin n_y) d_z → ℝ,
      c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 := by
  obtain ⟨c, hc, hall⟩ := manifoldAgnosticMatrix_exists_universal_kernel hd_z hr
  exact ⟨c, hc, hall x_pts⟩

/-- Rank deficiency of `manifoldAgnosticMatrix` when `1 ≤ n_y`, `1 ≤ d_z`, and every fast
component satisfies `(h r).totalDegree ≤ d_z`. -/
theorem manifoldAgnosticMatrix_rank_deficient_on_manifold_of_forall {n_x n_y m d_z : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hn_y : 1 ≤ n_y) (hd_z : 1 ≤ d_z)
    (hh : ∀ r : Fin n_y, (h r).totalDegree ≤ d_z) (x_pts : Fin m → Fin n_x → ℝ) :
    let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrix d_z x_pts y_pts
    ∃ c : denseMonomialExponents (Fin n_x ⊕ Fin n_y) d_z → ℝ,
      c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 :=
  manifoldAgnosticMatrix_rank_deficient_on_manifold hd_z ⟨⟨0, hn_y⟩, hh _⟩ x_pts

/-- **Bias-free rank deficiency in manifold-agnostic SINDy**: whenever `1 ≤ d_z` and some fast
component has `(h r).totalDegree ≤ d_z` and `(h r).coeff 0 = 0`, `manifoldAgnosticMatrixNoBias`
is rank-deficient on every slow snapshot family `x_pts` with `y_pts j r := eval (x_pts j) (h r)`.
-/
theorem manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold {n_x n_y m d_z : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hd_z : 1 ≤ d_z)
    (hr : ∃ r : Fin n_y, (h r).totalDegree ≤ d_z ∧ (h r).coeff 0 = 0)
    (x_pts : Fin m → Fin n_x → ℝ) :
    let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrixNoBias d_z x_pts y_pts
    ∃ c : denseMonomialExponentsNoBias (Fin n_x ⊕ Fin n_y) d_z → ℝ,
      c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 := by
  obtain ⟨c, hc, hall⟩ := kernel_and_singularity_of_not_linearIndependent
    (not_linearIndependent_eval_denseMonomialExponentsNoBias hd_z hr)
  exact ⟨c, hc, hall x_pts⟩

/-- Bias-free rank deficiency in manifold-agnostic SINDy when `1 ≤ n_y`, `1 ≤ d_z`, every
`(h r).totalDegree ≤ d_z`, and every `(h r).coeff 0 = 0`. -/
theorem manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold_of_forall {n_x n_y m d_z : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hn_y : 1 ≤ n_y) (hd_z : 1 ≤ d_z)
    (hh : ∀ r : Fin n_y, (h r).totalDegree ≤ d_z) (hh0 : ∀ r : Fin n_y, (h r).coeff 0 = 0)
    (x_pts : Fin m → Fin n_x → ℝ) :
    let y_pts : Fin m → Fin n_y → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrixNoBias d_z x_pts y_pts
    ∃ c : denseMonomialExponentsNoBias (Fin n_x ⊕ Fin n_y) d_z → ℝ,
      c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0 :=
  manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold hd_z
    ⟨⟨0, hn_y⟩, hh _, hh0 _⟩ x_pts

open scoped Matrix.Norms.L2Operator in
/-- **Quantitative minimum-singular-value upper bound** for near-null vectors of `Θ_z`:
if `c ≠ 0` satisfies `‖Θ_z.toEuclideanLin c‖ ≤ ε * ‖c‖`, then `Θ_z.minSingularValue ≤ ε`. -/
theorem manifoldAgnosticMatrix_minSingularValue_le_of_approx {n_x n_y m d_z : ℕ}
    {x_pts : Fin m → Fin n_x → ℝ} {y_pts : Fin m → Fin n_y → ℝ}
    {c : EuclideanSpace ℝ (denseMonomialExponents (Fin n_x ⊕ Fin n_y) d_z)}
    {ε : ℝ} (hc : c ≠ 0)
    (hle : ‖(manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c‖ ≤ ε * ‖c‖) :
    (manifoldAgnosticMatrix d_z x_pts y_pts).minSingularValue ≤ ε :=
  minSingularValue_le_div_of_norm_mulVec_le (manifoldAgnosticMatrix d_z x_pts y_pts) hc hle

open scoped Matrix.Norms.L2Operator in
/-- **Quantitative ill-conditioning lower bound (Section 3.2)**: if `Θ_z` is full-column-rank
(`0 < Θ_z.minSingularValue`) and admits a nonzero near-null vector `c ≠ 0` with
`‖Θ_z.toEuclideanLin c‖ ≤ ε * ‖c‖` for `ε > 0`, then `Θ_z.minSingularValue ≤ ε` and
`‖Θ_z‖ / ε ≤ Θ_z.l2CondNumberRect`. -/
theorem manifoldAgnosticMatrix_cond_lower_bound_of_approx {n_x n_y m d_z : ℕ}
    {x_pts : Fin m → Fin n_x → ℝ} {y_pts : Fin m → Fin n_y → ℝ}
    {c : EuclideanSpace ℝ (denseMonomialExponents (Fin n_x ⊕ Fin n_y) d_z)}
    {ε : ℝ} (hσ : 0 < (manifoldAgnosticMatrix d_z x_pts y_pts).minSingularValue) (hε : 0 < ε)
    (hc : c ≠ 0)
    (hle : ‖(manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c‖ ≤ ε * ‖c‖) :
    (manifoldAgnosticMatrix d_z x_pts y_pts).minSingularValue ≤ ε ∧
      ‖manifoldAgnosticMatrix d_z x_pts y_pts‖ / ε ≤
        (manifoldAgnosticMatrix d_z x_pts y_pts).l2CondNumberRect :=
  ⟨manifoldAgnosticMatrix_minSingularValue_le_of_approx hc hle,
    div_le_l2CondNumberRect_of_norm_mulVec_le hσ hε hc hle⟩

open scoped Matrix.Norms.L2Operator in
/-- **Ill-conditioning lower bound from off-manifold measurement or approximation residual**:
whenever `1 ≤ d_z`, `(h r).totalDegree ≤ d_z`, `1 ≤ m`, and the fast snapshots satisfy
`|y_pts j r - MvPolynomial.eval (x_pts j) (h r)| ≤ δ` with `0 < δ`, any full-column-rank
manifold-agnostic library matrix `Θ_z` satisfies `Θ_z.minSingularValue ≤ Real.sqrt m * δ` and
`‖Θ_z‖ / (Real.sqrt m * δ) ≤ Θ_z.l2CondNumberRect`. -/
theorem manifoldAgnosticMatrix_cond_lower_bound_of_manifold_error {n_x n_y m d_z : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hm : 1 ≤ m) (hd_z : 1 ≤ d_z) (r : Fin n_y)
    (hr : (h r).totalDegree ≤ d_z) {x_pts : Fin m → Fin n_x → ℝ}
    {y_pts : Fin m → Fin n_y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hdev : ∀ j : Fin m, |y_pts j r - MvPolynomial.eval (x_pts j) (h r)| ≤ δ)
    (hσ : 0 < (manifoldAgnosticMatrix d_z x_pts y_pts).minSingularValue) :
    (manifoldAgnosticMatrix d_z x_pts y_pts).minSingularValue ≤ Real.sqrt m * δ ∧
      ‖manifoldAgnosticMatrix d_z x_pts y_pts‖ / (Real.sqrt m * δ) ≤
        (manifoldAgnosticMatrix d_z x_pts y_pts).l2CondNumberRect := by
  classical
  let S_σ := denseMonomialExponents (Fin n_x) d_z
  let S_z := denseMonomialExponents (Fin n_x ⊕ Fin n_y) d_z
  let α₀ : Fin n_x ⊕ Fin n_y →₀ ℕ := Finsupp.single (Sum.inr r) 1
  have hα₀_mem : α₀ ∈ S_z := by rw [mem_denseMonomialExponents]; simpa [α₀] using hd_z
  let c_fun : S_z → ℝ := fun α ↦
    (if α.1 = α₀ then (1 : ℝ) else 0) -
      ∑ β ∈ S_σ.attach,
        if α.1 = Finsupp.mapDomain Sum.inl β.1 then (h r).coeff β.1 else 0
  have hne_inl : ∀ β : Fin n_x →₀ ℕ, α₀ ≠ Finsupp.mapDomain Sum.inl β := by
    intro β heq
    have hval := congrArg (fun f : Fin n_x ⊕ Fin n_y →₀ ℕ ↦ f (Sum.inr r)) heq
    simp [α₀, Finsupp.mapDomain_of_notMem_range] at hval
  have hc_at_α₀ : c_fun ⟨α₀, hα₀_mem⟩ = 1 := by
    have hsum0 : (∑ β ∈ S_σ.attach,
        if (⟨α₀, hα₀_mem⟩ : S_z).1 = Finsupp.mapDomain Sum.inl β.1 then
          (h r).coeff β.1 else 0) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun h ↦ absurd h (hne_inl β.1)
    simp [c_fun, hsum0]
  let c : EuclideanSpace ℝ S_z := WithLp.toLp 2 c_fun
  have hc_one_le : (1 : ℝ) ≤ ‖c‖ := by
    rw [EuclideanSpace.norm_eq]
    have hle_sum : (1 : ℝ) ≤ ∑ α : S_z, ‖c_fun α‖ ^ 2 := by
      have hsq : ‖c_fun ⟨α₀, hα₀_mem⟩‖ ^ 2 = 1 := by simp [hc_at_α₀]
      rw [← hsq]
      exact Finset.single_le_sum (f := fun α : S_z ↦ ‖c_fun α‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨α₀, hα₀_mem⟩ : S_z))
    simpa using Real.sqrt_le_sqrt hle_sum
  have hcne : c ≠ 0 := by intro hc0; rw [hc0, norm_zero] at hc_one_le; linarith
  have hrow : ∀ j : Fin m,
      ((manifoldAgnosticMatrix d_z x_pts y_pts) *ᵥ c_fun) j =
        y_pts j r - MvPolynomial.eval (x_pts j) (h r) := by
    intro j
    simp only [mulVec, dotProduct, manifoldAgnosticMatrix_apply]
    simp_rw [mul_comm (MvPolynomial.eval _ _)]
    simp only [c_fun, sub_mul, Finset.sum_sub_distrib]
    have hfirst : (∑ α : S_z, (if α.1 = α₀ then (1 : ℝ) else 0) *
        MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j))
          (MvPolynomial.monomial α.1 (1 : ℝ))) = y_pts j r := by
      have heq_iff : ∀ α : S_z, (α.1 = α₀ ↔ α = ⟨α₀, hα₀_mem⟩) :=
        fun α ↦ by simp [Subtype.ext_iff]
      simp_rw [heq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [α₀, ← MvPolynomial.X_pow_eq_monomial]
    have hsub : (h r).support ⊆ S_σ := fun β hβ ↦
      mem_denseMonomialExponents.2 ((MvPolynomial.le_totalDegree hβ).trans hr)
    have h_inl : ∀ β ∈ S_σ, Finsupp.mapDomain Sum.inl β ∈ S_z := fun β hβ ↦
      mem_denseMonomialExponents.2 (by simpa using mem_denseMonomialExponents.1 hβ)
    have hsecond : (∑ α : S_z, (∑ β ∈ S_σ.attach,
          if α.1 = Finsupp.mapDomain Sum.inl β.1 then (h r).coeff β.1 else 0) *
        MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j))
          (MvPolynomial.monomial α.1 (1 : ℝ))) =
        MvPolynomial.eval (x_pts j) (h r) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hterm : (∑ β ∈ S_σ.attach, ∑ α : S_z,
          (if α.1 = Finsupp.mapDomain Sum.inl β.1 then (h r).coeff β.1 else 0) *
            MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j))
              (MvPolynomial.monomial α.1 (1 : ℝ))) =
          ∑ β ∈ S_σ.attach, (h r).coeff β.1 *
            MvPolynomial.eval (x_pts j) (MvPolynomial.monomial β.1 (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        let γ : S_z := ⟨Finsupp.mapDomain Sum.inl β.1, h_inl β.1 β.2⟩
        have heq_iff : ∀ α : S_z, (α.1 = Finsupp.mapDomain Sum.inl β.1 ↔ α = γ) :=
          fun α ↦ by simp [γ, Subtype.ext_iff]
        simp_rw [heq_iff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        simp [γ, MvPolynomial.eval_monomial,
          Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rw [hterm]
      exact (eval_eq_sum_of_support_subset' hsub (x_pts j)).symm
    rw [hfirst, hsecond]
  have hnorm_lin :
      ‖(manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c‖ ≤ Real.sqrt m * δ := by
    rw [EuclideanSpace.norm_eq]
    have hsum_le :
        (∑ j : Fin m,
          ‖((manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c).ofLp j‖ ^ 2) ≤
        (m : ℝ) * δ ^ 2 := by
      have hterm_le : ∀ j : Fin m,
          ‖((manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c).ofLp j‖ ^ 2 ≤ δ ^ 2 := by
        intro j
        change ‖((manifoldAgnosticMatrix d_z x_pts y_pts) *ᵥ c_fun) j‖ ^ 2 ≤ δ ^ 2
        rw [hrow j, Real.norm_eq_abs]
        exact sq_le_sq.mpr (by simpa [abs_of_pos hδ] using hdev j)
      calc
        ∑ j : Fin m, ‖((manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin m, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (m : ℝ) * δ ^ 2 := by simp
    calc
      Real.sqrt (∑ j : Fin m,
          ‖((manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c).ofLp j‖ ^ 2)
        ≤ Real.sqrt ((m : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt m * Real.sqrt (δ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg m) _
      _ = Real.sqrt m * δ := by rw [Real.sqrt_sq hδ.le]
  have hε : 0 < Real.sqrt m * δ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) hδ
  have hle :
      ‖(manifoldAgnosticMatrix d_z x_pts y_pts).toEuclideanLin c‖ ≤
        (Real.sqrt m * δ) * ‖c‖ :=
    hnorm_lin.trans (le_mul_of_one_le_right hε.le hc_one_le)
  exact manifoldAgnosticMatrix_cond_lower_bound_of_approx hσ hε hcne hle

end RankDeficiencyAndIllConditioning

/-! ### 4. Conditioning Preservation of Manifold-Informed Libraries (Sections 3.4–3.5) -/

section ConditioningPreservation

/-- **Conditioning preservation / improvement (Sections 3.4–3.5)**: whenever `1 ≤ d_y`,
`∀ r, (h r).totalDegree ≤ d_y`, and the dense manifold-aware snapshot matrix
`Θ_x := manifoldAwareMatrix (d_z * d_y) x_pts` has full column rank (`0 < Θ_x.minSingularValue`),
the manifold-informed snapshot matrix `Θ_bar := manifoldInformedMatrix h d_z x_pts` has full
column rank (`0 < Θ_bar.minSingularValue`) and satisfies
`Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect`. -/
theorem l2CondNumberRect_manifoldInformedMatrix_le {n_x n_y m d_z d_y : ℕ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hd_y : 1 ≤ d_y) (hh : ∀ r, (h r).totalDegree ≤ d_y)
    (x_pts : Fin m → Fin n_x → ℝ)
    (hσ : 0 < (manifoldAwareMatrix (d_z * d_y) x_pts).minSingularValue) :
    0 < (manifoldInformedMatrix h d_z x_pts).minSingularValue ∧
      (manifoldInformedMatrix h d_z x_pts).l2CondNumberRect ≤
        (manifoldAwareMatrix (d_z * d_y) x_pts).l2CondNumberRect := by
  have hne : Nonempty (manifoldInformedLibrary h d_z) :=
    ⟨⟨0, zero_mem_manifoldInformedLibrary h d_z⟩⟩
  rw [manifoldInformedMatrix_eq_submatrix_manifoldAwareMatrix hd_y hh x_pts]
  exact l2CondNumberRect_submatrix_cols_le hσ (Subtype.impEmbedding _ _ _).injective

/-- **Bias-free conditioning preservation / improvement**: whenever `1 ≤ n_x`, `1 ≤ d_z`,
`1 ≤ d_y`, `∀ r, (h r).totalDegree ≤ d_y`, `∀ r, (h r).coeff 0 = 0`, and
`Θ_x := manifoldAwareMatrixNoBias (d_z * d_y) x_pts` has `0 < Θ_x.minSingularValue`,
the bias-free manifold-informed matrix `Θ_bar := manifoldInformedMatrixNoBias h d_z x_pts` has
`0 < Θ_bar.minSingularValue` and `Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect`. -/
theorem l2CondNumberRect_manifoldInformedMatrixNoBias_le {n_x n_y m d_z d_y : ℕ}
    (hn_x : 1 ≤ n_x) (hd_z : 1 ≤ d_z) (hd_y : 1 ≤ d_y) {h : Fin n_y → MvPolynomial (Fin n_x) ℝ}
    (hh : ∀ r, (h r).totalDegree ≤ d_y) (hh0 : ∀ r, (h r).coeff 0 = 0)
    (x_pts : Fin m → Fin n_x → ℝ)
    (hσ : 0 < (manifoldAwareMatrixNoBias (d_z * d_y) x_pts).minSingularValue) :
    0 < (manifoldInformedMatrixNoBias h d_z x_pts).minSingularValue ∧
      (manifoldInformedMatrixNoBias h d_z x_pts).l2CondNumberRect ≤
        (manifoldAwareMatrixNoBias (d_z * d_y) x_pts).l2CondNumberRect := by
  let α₁ : Fin n_x →₀ ℕ := Finsupp.single ⟨0, hn_x⟩ 1
  have hα₁_mem : α₁ ∈ manifoldInformedLibraryNoBias h d_z := by
    refine denseMonomialExponentsNoBias_subset_manifoldInformedLibraryNoBias h d_z ?_
    rw [mem_denseMonomialExponentsNoBias]
    simpa [α₁] using hd_z
  have hne : Nonempty (manifoldInformedLibraryNoBias h d_z) := ⟨⟨α₁, hα₁_mem⟩⟩
  rw [manifoldInformedMatrixNoBias_eq_submatrix_manifoldAwareMatrixNoBias hd_y hh hh0 x_pts]
  exact l2CondNumberRect_submatrix_cols_le hσ (Subtype.impEmbedding _ _ _).injective

end ConditioningPreservation

/-! ### 5. Concrete Joint Intended-Domain Witnesses -/

section ConcreteWitnesses

private lemma minSingularValue_pos_of_submatrix_equiv_isUnit {m : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty (Fin m)]
    {A : Matrix (Fin m) S ℝ} (e : Fin m ≃ S) (hunit : IsUnit (A.submatrix id e)) :
    0 < A.minSingularValue := by
  have hneS : Nonempty S := ⟨e (Classical.arbitrary (Fin m))⟩
  rw [A.minSingularValue_pos_iff]
  refine ⟨hneS, fun u v huv ↦ ?_⟩
  have hmul0 : A *ᵥ (u.ofLp - v.ofLp) = 0 := by
    have h0 : A.toEuclideanLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact congrArg WithLp.ofLp h0
  let w : Fin m → ℝ := fun k ↦ (u.ofLp - v.ofLp) (e k)
  have hBmul : (A.submatrix id e) *ᵥ w = 0 := by
    ext j
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, Pi.zero_apply, w]
    calc
      ∑ k : Fin m, A j (e k) * (u.ofLp - v.ofLp) (e k)
        = ∑ α : S, A j α * (u.ofLp - v.ofLp) α :=
          Equiv.sum_comp e (fun α ↦ A j α * (u.ofLp - v.ofLp) α)
      _ = (A *ᵥ (u.ofLp - v.ofLp)) j := rfl
      _ = 0 := congrFun hmul0 j
  have hw0 : w = 0 := Matrix.mulVec_injective_of_isUnit hunit (hBmul.trans (mulVec_zero _).symm)
  apply WithLp.ofLp_injective 2
  ext α
  have hα := congrFun hw0 (e.symm α)
  simp only [w, Equiv.apply_symm_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hα
  exact hα

private lemma minSingularValue_pos_denseLibraryMatrix_fin_one (d : ℕ)
    (x_pts : Fin (d + 1) → Fin 1 → ℝ) (hx : Function.Injective (fun j ↦ x_pts j 0)) :
    0 < (denseLibraryMatrix d x_pts).minSingularValue := by
  let e : Fin (d + 1) ≃ denseMonomialExponents (Fin 1) d :=
    { toFun := fun k ↦ ⟨Finsupp.single 0 k.1,
        mem_denseMonomialExponents.2 (by simpa using Nat.le_of_lt_succ k.2)⟩
      invFun := fun α ↦ ⟨α.1 0, Nat.lt_succ_of_le (by
        have h := mem_denseMonomialExponents.1 α.2
        simpa [Finsupp.degree_eq_sum] using h)⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun α ↦ Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i; simp) }
  have hsub : (denseLibraryMatrix d x_pts).submatrix id e =
      Matrix.vandermonde (fun j ↦ x_pts j 0) := by
    ext j k
    simp [e, denseLibraryMatrix_apply, MvPolynomial.eval_monomial, Finsupp.prod_single_index]
  have hdet : ((denseLibraryMatrix d x_pts).submatrix id e).det ≠ 0 := by
    rw [hsub]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  exact minSingularValue_pos_of_submatrix_equiv_isUnit e
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)

private lemma minSingularValue_pos_denseLibraryMatrixNoBias_fin_one {d : ℕ} (hd : 1 ≤ d)
    (x_pts : Fin d → Fin 1 → ℝ) (hx : Function.Injective (fun j ↦ x_pts j 0))
    (hx0 : ∀ j, x_pts j 0 ≠ 0) :
    0 < (denseLibraryMatrixNoBias d x_pts).minSingularValue := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let e : Fin d ≃ denseMonomialExponentsNoBias (Fin 1) d :=
    { toFun := fun k ↦ ⟨Finsupp.single 0 (k.1 + 1),
        mem_denseMonomialExponentsNoBias.2 ⟨by simp, by simp [Nat.succ_le_of_lt k.2]⟩⟩
      invFun := fun α ↦ ⟨α.1 0 - 1, by
        have h := mem_denseMonomialExponentsNoBias.1 α.2
        simp only [Finsupp.degree_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton] at h
        omega⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun α ↦ Subtype.ext (Finsupp.ext fun i ↦ by
        have h := mem_denseMonomialExponentsNoBias.1 α.2
        simp only [Finsupp.degree_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton] at h
        fin_cases i; simp; omega) }
  have hsub : (denseLibraryMatrixNoBias d x_pts).submatrix id e =
      Matrix.diagonal (fun j ↦ x_pts j 0) * Matrix.vandermonde (fun j ↦ x_pts j 0) := by
    ext j k
    simp [e, denseLibraryMatrixNoBias_apply, MvPolynomial.eval_monomial,
      Matrix.diagonal_mul, pow_succ']
  have hdet : ((denseLibraryMatrixNoBias d x_pts).submatrix id e).det ≠ 0 := by
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦ hx0 j)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  exact minSingularValue_pos_of_submatrix_equiv_isUnit e
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)

private lemma totalDegree_X_pow_fin_one (k : ℕ) :
    (MvPolynomial.X (0 : Fin 1) ^ k : MvPolynomial (Fin 1) ℝ).totalDegree = k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  simp

private lemma injective_natCast_add_one (m : ℕ) :
    Function.Injective (fun j : Fin m ↦ (j : ℝ) + 1) := fun _ _ hij ↦
  Fin.ext (Nat.cast_injective (add_right_cancel hij))

/-- **Joint intended-domain witness for `y = x^2` (`Fin 1` slow, `Fin 1` fast, `d_z = 2`, `d_y = 2`,
`d_x = 4`, `5` snapshots `x = 1, 2, 3, 4, 5`)**. -/
theorem slowManifold_quadratic_witness :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2
    let x_pts : Fin 5 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
    let y_pts : Fin 5 → Fin 1 → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
    let Θ_x := manifoldAwareMatrix (2 * 2) x_pts
    let Θ_bar := manifoldInformedMatrix h 2 x_pts
    (h 0).totalDegree = 2 ∧
      (∃ c, c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0) ∧
      0 < Θ_x.minSingularValue ∧ 0 < Θ_bar.minSingularValue ∧
      Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect ∧
      denseLibrarySize 1 2 + (2 - 2 / 2) ≤ (manifoldInformedLibrary h 2).card ∧
      (manifoldInformedLibrary h 2).card ≤ denseLibrarySize 1 (2 * 2) := by
  dsimp only
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2
  let x_pts : Fin 5 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
  have hdeg : (h 0).totalDegree = 2 := totalDegree_X_pow_fin_one 2
  have hh : ∀ r : Fin 1, (h r).totalDegree ≤ 2 := fun r ↦ by fin_cases r; exact hdeg.le
  have hΘ_x : 0 < (manifoldAwareMatrix (2 * 2) x_pts).minSingularValue := by
    rw [manifoldAwareMatrix_def]
    exact minSingularValue_pos_denseLibraryMatrix_fin_one (2 * 2) x_pts
      (injective_natCast_add_one 5)
  have hcond := l2CondNumberRect_manifoldInformedMatrix_le (hd_y := by decide) hh x_pts hΘ_x
  have hsup : (2 : ℕ) = Finset.univ.sup (fun r : Fin 1 ↦ (h r).totalDegree) := by simp [hdeg]
  have hlb := le_card_manifoldInformedLibrary h 2 hsup (by decide)
  have hub := card_manifoldInformedLibrary_le (d_z := 2) (by decide) hh
  rw [Fintype.card_fin] at hlb hub
  exact ⟨hdeg, manifoldAgnosticMatrix_rank_deficient_on_manifold (by decide) ⟨0, hdeg.le⟩ x_pts,
    hΘ_x, hcond.1, hcond.2, hlb, hub⟩

/-- **Bias-free joint intended-domain witness for `y = x^2` (`4` snapshots `x = 1, 2, 3, 4`)**. -/
theorem slowManifold_quadratic_noBias_witness :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2
    let x_pts : Fin 4 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
    let y_pts : Fin 4 → Fin 1 → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrixNoBias 2 x_pts y_pts
    let Θ_x := manifoldAwareMatrixNoBias (2 * 2) x_pts
    let Θ_bar := manifoldInformedMatrixNoBias h 2 x_pts
    (∃ c, c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0) ∧
      0 < Θ_x.minSingularValue ∧ 0 < Θ_bar.minSingularValue ∧
      Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect ∧
      denseLibrarySizeNoBias 1 2 + (2 - 2 / 2) ≤ (manifoldInformedLibraryNoBias h 2).card ∧
      (manifoldInformedLibraryNoBias h 2).card ≤ denseLibrarySizeNoBias 1 (2 * 2) := by
  dsimp only
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2
  let x_pts : Fin 4 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
  have hdeg : (h 0).totalDegree = 2 := totalDegree_X_pow_fin_one 2
  have h0 : ∀ r : Fin 1, (h r).coeff 0 = 0 := fun r ↦ by
    fin_cases r
    rw [show h 0 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℝ) by
      simp [h, MvPolynomial.X_pow_eq_monomial], MvPolynomial.coeff_monomial]
    simp [Finsupp.single_eq_zero]
  have hh : ∀ r : Fin 1, (h r).totalDegree ≤ 2 := fun r ↦ by fin_cases r; exact hdeg.le
  have hx0 : ∀ j : Fin 4, x_pts j 0 ≠ 0 := fun j ↦ by simp only [x_pts]; positivity
  have hΘ_x : 0 < (manifoldAwareMatrixNoBias (2 * 2) x_pts).minSingularValue := by
    rw [manifoldAwareMatrixNoBias_def]
    exact minSingularValue_pos_denseLibraryMatrixNoBias_fin_one (by decide) x_pts
      (injective_natCast_add_one 4) hx0
  have hcond := l2CondNumberRect_manifoldInformedMatrixNoBias_le
    (by decide) (by decide) (by decide) hh h0 x_pts hΘ_x
  have hsup : (2 : ℕ) = Finset.univ.sup (fun r : Fin 1 ↦ (h r).totalDegree) := by simp [hdeg]
  have hlb := le_card_manifoldInformedLibraryNoBias h 2 hsup (by decide)
  have hub := card_manifoldInformedLibraryNoBias_le (d_z := 2) (by decide) hh h0
  rw [Fintype.card_fin] at hlb hub
  exact ⟨manifoldAgnosticMatrixNoBias_rank_deficient_on_manifold
      (by decide) ⟨0, hdeg.le, h0 0⟩ x_pts,
    hΘ_x, hcond.1, hcond.2, hlb, hub⟩

/-- **Three-snapshot witness for `y = x^2` (`x = 1, 2, 3`)**. -/
theorem slowManifold_quadratic_three_snapshots_witness :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2
    let x_pts : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
    let y_pts : Fin 3 → Fin 1 → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrix 2 x_pts y_pts
    let Θ_x := manifoldAwareMatrix (1 * 2) x_pts
    let Θ_bar := manifoldInformedMatrix h 1 x_pts
    (∃ c, c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0) ∧
      0 < Θ_x.minSingularValue ∧ 0 < Θ_bar.minSingularValue ∧
      Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect := by
  dsimp only
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 2
  let x_pts : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
  have hdeg : (h 0).totalDegree = 2 := totalDegree_X_pow_fin_one 2
  have hh : ∀ r : Fin 1, (h r).totalDegree ≤ 2 := fun r ↦ by fin_cases r; exact hdeg.le
  have hΘ_x : 0 < (manifoldAwareMatrix (1 * 2) x_pts).minSingularValue := by
    rw [manifoldAwareMatrix_def]
    exact minSingularValue_pos_denseLibraryMatrix_fin_one (1 * 2) x_pts
      (injective_natCast_add_one 3)
  have hcond := l2CondNumberRect_manifoldInformedMatrix_le (hd_y := by decide) hh x_pts hΘ_x
  exact ⟨manifoldAgnosticMatrix_rank_deficient_on_manifold (by decide) ⟨0, hdeg.le⟩ x_pts,
    hΘ_x, hcond.1, hcond.2⟩

/-- **Joint strict library-size reduction and conditioning witness (`y = x^3`, `d_z = 3`,
`d_y = 3`, `d_x = 9`, `10` snapshots `x = 1, ..., 10`)**: `manifoldInformedLibrary h 3` omits
`x^8`, achieving strict size reduction `9 < 10` above the lower bound `6`. -/
theorem slowManifold_cubic_strict_reduction_witness :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 3
    let x_pts : Fin 10 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
    let y_pts : Fin 10 → Fin 1 → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
    let Θ_z := manifoldAgnosticMatrix 3 x_pts y_pts
    let Θ_x := manifoldAwareMatrix (3 * 3) x_pts
    let Θ_bar := manifoldInformedMatrix h 3 x_pts
    (∃ c, c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0) ∧
      0 < Θ_x.minSingularValue ∧ 0 < Θ_bar.minSingularValue ∧
      Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect ∧
      denseLibrarySize 1 3 + (3 - 3 / 3) = 6 ∧
      (manifoldInformedLibrary h 3).card = 9 ∧
      denseLibrarySize 1 (3 * 3) = 10 ∧
      (manifoldInformedLibrary h 3).card < denseLibrarySize 1 (3 * 3) := by
  dsimp only
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0 ^ 3
  let x_pts : Fin 10 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
  have hdeg : (h 0).totalDegree = 3 := totalDegree_X_pow_fin_one 3
  have hh : ∀ r : Fin 1, (h r).totalDegree ≤ 3 := fun r ↦ by fin_cases r; exact hdeg.le
  have hΘ_x : 0 < (manifoldAwareMatrix (3 * 3) x_pts).minSingularValue := by
    rw [manifoldAwareMatrix_def]
    exact minSingularValue_pos_denseLibraryMatrix_fin_one (3 * 3) x_pts
      (injective_natCast_add_one 10)
  have hcond := l2CondNumberRect_manifoldInformedMatrix_le (hd_y := by decide) hh x_pts hΘ_x
  have hset : manifoldInformedLibrary h 3 =
      ({0, 1, 2, 3, 4, 5, 6, 7, 9} : Finset ℕ).image (Finsupp.single (0 : Fin 1)) := by
    have hsubst (α : Fin 1 ⊕ Fin 1 →₀ ℕ) :
        substSlowFast h (MvPolynomial.monomial α (1 : ℝ)) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 1)
            (α (Sum.inl 0) + 3 * α (Sum.inr 0))) (1 : ℝ) := by
      have hα : α = Finsupp.single (Sum.inl (0 : Fin 1)) (α (Sum.inl 0)) +
          Finsupp.single (Sum.inr (0 : Fin 1)) (α (Sum.inr 0)) := by
        ext (i | i) <;> fin_cases i <;> simp
      conv_lhs => rw [hα, ← one_mul (1 : ℝ), ← MvPolynomial.monomial_mul_monomial]
      simp only [map_mul, substSlowFast_def, MvPolynomial.aeval_monomial,
        map_one, one_mul, Finsupp.prod_single_index, pow_zero, Sum.elim_inl, Sum.elim_inr, h]
      rw [← pow_mul, ← pow_add, MvPolynomial.X_pow_eq_monomial]
    ext β
    simp only [mem_manifoldInformedLibrary, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    have hmem (α : Fin 1 ⊕ Fin 1 →₀ ℕ) :
        β ∈ (substSlowFast h (MvPolynomial.monomial α (1 : ℝ))).support ↔
          β = Finsupp.single (0 : Fin 1) (α (Sum.inl 0) + 3 * α (Sum.inr 0)) := by
      rw [hsubst α]; simp [MvPolynomial.support_monomial, one_ne_zero]
    simp_rw [hmem]
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hdeg_α : α.degree = α (Sum.inl 0) + α (Sum.inr 0) := by
        rw [Finsupp.degree_eq_sum]; simp [Fintype.sum_sum_type]
      have hle : α (Sum.inl 0) + α (Sum.inr 0) ≤ 3 := hdeg_α ▸ hα
      refine ⟨α (Sum.inl 0) + 3 * α (Sum.inr 0), ?_, rfl⟩
      omega
    · rintro ⟨k, hk, rfl⟩
      rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 1, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 2, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 3, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 2 + Finsupp.single (Sum.inr 0) 1, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inr 0) 2, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 2, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inr 0) 3, by simp, by simp⟩
  have hcard : (manifoldInformedLibrary h 3).card = 9 := by
    rw [hset, Finset.card_image_of_injective _ (Finsupp.single_injective 0)]; decide
  have hlb : denseLibrarySize 1 3 + (3 - 3 / 3) = 6 := by
    rw [denseLibrarySize_eq_choose 1 3]; decide
  have hub : denseLibrarySize 1 (3 * 3) = 10 := by
    rw [denseLibrarySize_eq_choose 1 (3 * 3)]; decide
  refine ⟨manifoldAgnosticMatrix_rank_deficient_on_manifold (by decide) ⟨0, hdeg.le⟩ x_pts,
    hΘ_x, hcond.1, hcond.2, hlb, hcard, hub, ?_⟩
  change (manifoldInformedLibrary h 3).card < denseLibrarySize 1 (3 * 3)
  rw [hcard, hub]; decide

end ConcreteWitnesses

end ConditioningSection

end Papers.arxiv_2507_00747
