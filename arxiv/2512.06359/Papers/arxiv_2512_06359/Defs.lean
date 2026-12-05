module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions for Polyhedral-SDP and Low-Rank ALM Relaxations

This module defines the mathematical objects for the polynomial optimization problem (POP),
its homogeneous conic reformulation, completely positive programming (CPP), polyhedral-SDP
relaxations with consistency constraints, facial reduction subspaces, and augmented Lagrangian /
Burer--Monteiro subproblems inside `Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix

private theorem finsupp_sum_eq_sum {m : ℕ} (α : Fin m →₀ ℕ) :
    (α.sum fun _ k ↦ k) = ∑ i : Fin m, α i :=
  Finsupp.sum_fintype _ _ (fun _ ↦ rfl)

private theorem finsupp_prod_pow_eq_prod {m : ℕ} (x : Fin m → ℝ) (α : Fin m →₀ ℕ) :
    (α.prod fun i k ↦ x i ^ k) = ∏ i : Fin m, x i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)

/-! ### Conic Domains and Polynomial Homogenization -/

/-- A subset `D` of a real scalar-multiplication space is a cone if `0 ≤ c` and `x ∈ D` imply
`c • x ∈ D`. -/
def IsCone {E : Type*} [SMul ℝ E] (D : Set E) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ x ∈ D, c • x ∈ D

theorem isCone_def {E : Type*} [SMul ℝ E] (D : Set E) :
    IsCone D = (∀ c : ℝ, 0 ≤ c → ∀ x ∈ D, c • x ∈ D) := by dsimp [IsCone]

@[simp] theorem isCone_iff {E : Type*} [SMul ℝ E] {D : Set E} :
    IsCone D ↔ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ D, c • x ∈ D := Iff.rfl

theorem isCone_univ (E : Type*) [SMul ℝ E] : IsCone (Set.univ : Set E) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- The componentwise nonnegative orthant $\mathbb{R}_+^n$ in `n → ℝ`. -/
def nonnegOrthantSet (n : Type*) : Set (n → ℝ) := {w | ∀ i, 0 ≤ w i}

theorem nonnegOrthantSet_def (n : Type*) :
    nonnegOrthantSet n = {w | ∀ i, 0 ≤ w i} := by dsimp [nonnegOrthantSet]

@[simp] theorem mem_nonnegOrthantSet_iff {n : Type*} {w : n → ℝ} :
    w ∈ nonnegOrthantSet n ↔ ∀ i, 0 ≤ w i := Iff.rfl

theorem isCone_nonnegOrthant (n : Type*) : IsCone (nonnegOrthantSet n) :=
  fun _ hc _ hw i ↦ mul_nonneg hc (hw i)

/-- The lifted cone $\overline{D} := \mathbb{R}_+ \times D \subseteq \mathbb{R}^{n+1}$. -/
def liftedCone {n : ℕ} (D : Set (Fin n → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {x | 0 ≤ x 0 ∧ (fun i : Fin n ↦ x i.succ) ∈ D}

theorem liftedCone_def {n : ℕ} (D : Set (Fin n → ℝ)) :
    liftedCone D = {x | 0 ≤ x 0 ∧ (fun i : Fin n ↦ x i.succ) ∈ D} := by dsimp [liftedCone]

@[simp] theorem mem_liftedCone_iff {n : ℕ} {D : Set (Fin n → ℝ)} {x : Fin (n + 1) → ℝ} :
    x ∈ liftedCone D ↔ 0 ≤ x 0 ∧ (fun i : Fin n ↦ x i.succ) ∈ D := Iff.rfl

theorem cons_mem_liftedCone_iff {n : ℕ} {D : Set (Fin n → ℝ)} (x₀ : ℝ) (w : Fin n → ℝ) :
    Fin.cons x₀ w ∈ liftedCone D ↔ 0 ≤ x₀ ∧ w ∈ D := by simp [liftedCone]

theorem isCone_liftedCone {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCone D) :
    IsCone (liftedCone D) := by
  intro c hc x hx
  refine ⟨mul_nonneg hc hx.1, ?_⟩
  change c • (fun i : Fin n ↦ x i.succ) ∈ D
  exact hD c hc _ hx.2

theorem liftedCone_nonnegOrthant (n : ℕ) :
    liftedCone (nonnegOrthantSet (Fin n)) = nonnegOrthantSet (Fin (n + 1)) := by
  ext x
  simp only [mem_liftedCone_iff, mem_nonnegOrthantSet_iff]
  exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

/-- Lifts `α : Fin n →₀ ℕ` to `Fin (n + 1) →₀ ℕ` by prepending `d - (α.sum fun _ k ↦ k)`. -/
noncomputable def liftHomogExp {n : ℕ} (d : ℕ) (α : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (d - (α.sum fun _ k ↦ k)) α)

theorem liftHomogExp_def {n : ℕ} (d : ℕ) (α : Fin n →₀ ℕ) :
    liftHomogExp d α =
      Finsupp.equivFunOnFinite.symm (Fin.cons (d - (α.sum fun _ k ↦ k)) α) := by
  dsimp [liftHomogExp]

@[simp] theorem liftHomogExp_zero {n : ℕ} (d : ℕ) (α : Fin n →₀ ℕ) :
    liftHomogExp d α 0 = d - (α.sum fun _ k ↦ k) := by simp [liftHomogExp]

@[simp] theorem liftHomogExp_succ {n : ℕ} (d : ℕ) (α : Fin n →₀ ℕ) (i : Fin n) :
    liftHomogExp d α i.succ = α i := by simp [liftHomogExp]

theorem sum_liftHomogExp {n d : ℕ} {α : Fin n →₀ ℕ} (hα : (α.sum fun _ k ↦ k) ≤ d) :
    ((liftHomogExp d α).sum fun _ k ↦ k) = d := by
  rw [finsupp_sum_eq_sum, Fin.sum_univ_succ]
  simp only [liftHomogExp_zero, liftHomogExp_succ, ← finsupp_sum_eq_sum]
  omega

theorem liftHomogExp_injective {n : ℕ} (d : ℕ) :
    Function.Injective (liftHomogExp d : (Fin n →₀ ℕ) → (Fin (n + 1) →₀ ℕ)) := by
  intro α β h; ext i
  simpa only [liftHomogExp_succ] using DFunLike.congr_fun h i.succ

/-- Degree-`d` homogenization $\bar{p}(x_0, w) = \sum_\alpha p_\alpha w^\alpha x_0^{d - |\alpha|}$
of `p : MvPolynomial (Fin n) ℝ`. -/
noncomputable def homogenizePoly {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ α ∈ p.support, MvPolynomial.monomial (liftHomogExp d α) (p.coeff α)

theorem homogenizePoly_def {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogenizePoly d p =
      ∑ α ∈ p.support, MvPolynomial.monomial (liftHomogExp d α) (p.coeff α) := by
  dsimp [homogenizePoly]

private theorem homogenizePoly_eq_sum_of_subset {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s) :
    homogenizePoly d p = ∑ α ∈ s, MvPolynomial.monomial (liftHomogExp d α) (p.coeff α) := by
  rw [homogenizePoly_def]
  refine Finset.sum_subset hs (fun α _ hα ↦ ?_)
  rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]

theorem isHomogeneous_homogenizePoly {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) : (homogenizePoly d p).IsHomogeneous d := by
  rw [homogenizePoly_def]
  refine MvPolynomial.IsHomogeneous.sum p.support
    (fun α ↦ MvPolynomial.monomial (liftHomogExp d α) (p.coeff α)) d (fun α hα ↦ ?_)
  exact @MvPolynomial.isHomogeneous_monomial (Fin (n + 1)) ℝ _ (liftHomogExp d α) (p.coeff α) d
    (sum_liftHomogExp (le_trans (MvPolynomial.le_totalDegree hα) hp))

@[simp] theorem eval_cons_one_homogenizePoly {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (w : Fin n → ℝ) :
    MvPolynomial.eval (Fin.cons 1 w) (homogenizePoly d p) = MvPolynomial.eval w p := by
  rw [homogenizePoly_def, map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rw [MvPolynomial.eval_monomial, finsupp_prod_pow_eq_prod, Fin.prod_univ_succ]
  simp [mul_comm]

theorem eval_cons_pos_homogenizePoly {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (w : Fin n → ℝ) :
    MvPolynomial.eval (Fin.cons x₀ w) (homogenizePoly d p) =
      x₀ ^ d * MvPolynomial.eval (x₀⁻¹ • w) p := by
  rw [homogenizePoly_def, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α hα ↦ ?_)
  have hdeg : (α.sum fun _ k ↦ k) ≤ d := le_trans (MvPolynomial.le_totalDegree hα) hp
  rw [MvPolynomial.eval_monomial, finsupp_prod_pow_eq_prod, Fin.prod_univ_succ]
  simp only [liftHomogExp_zero, liftHomogExp_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  have hpow : x₀ ^ d * ∏ i : Fin n, (x₀⁻¹) ^ α i = x₀ ^ (d - (α.sum fun _ k ↦ k)) := by
    have hprod : ∏ i : Fin n, (x₀⁻¹) ^ α i = (x₀⁻¹) ^ (α.sum fun _ k ↦ k) := by
      rw [finsupp_sum_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    rw [hprod, inv_pow, ← pow_sub₀ x₀ hx₀ hdeg]
  calc p.coeff α * (x₀ ^ (d - (α.sum fun _ k ↦ k)) * ∏ i : Fin n, w i ^ α i)
      = p.coeff α * ((x₀ ^ d * ∏ i : Fin n, (x₀⁻¹) ^ α i) * ∏ i : Fin n, w i ^ α i) := by
          rw [hpow]
    _ = x₀ ^ d * (p.coeff α * ((∏ i : Fin n, (x₀⁻¹) ^ α i) * ∏ i : Fin n, w i ^ α i)) := by
          ring

@[simp] theorem homogenizePoly_zero {n : ℕ} (d : ℕ) :
    homogenizePoly d (0 : MvPolynomial (Fin n) ℝ) = 0 := by simp [homogenizePoly]

theorem homogenizePoly_C {n : ℕ} (d : ℕ) (r : ℝ) :
    homogenizePoly d (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 d) r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [homogenizePoly_def, MvPolynomial.support_C,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hr h)), Finset.sum_singleton]
    have hcoeff : (MvPolynomial.C r : MvPolynomial (Fin n) ℝ).coeff 0 = r := by simp
    have hexp : liftHomogExp d (0 : Fin n →₀ ℕ) = Finsupp.single 0 d := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
    rw [hcoeff, hexp]

theorem homogenizePoly_add {n : ℕ} (d : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    homogenizePoly d (p + q) = homogenizePoly d p + homogenizePoly d q := by
  rw [homogenizePoly_eq_sum_of_subset d (p + q) MvPolynomial.support_add,
    homogenizePoly_eq_sum_of_subset d p Finset.subset_union_left,
    homogenizePoly_eq_sum_of_subset d q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  simp [AddMonoidAlgebra.coeff_add, map_add]

theorem homogenizePoly_smul {n : ℕ} (d : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    homogenizePoly d (c • p) = c • homogenizePoly d p := by
  rw [homogenizePoly_eq_sum_of_subset d (c • p) MvPolynomial.support_smul,
    homogenizePoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul]

/-! ### Degree-τ Monomial Exponents, Monomial Basis Vector, and Lifted Matrices -/

/-- The set $\mathcal{A}_\tau = \{\alpha \in \mathbb{N}^{n+1} \mid |\alpha| = \tau\}$ of
degree-`τ` monomial exponents in `n + 1` variables. -/
abbrev HomogExp (n τ : ℕ) : Type :=
  {α : Fin (n + 1) →₀ ℕ // (α.sum fun _ k ↦ k) = τ}

/-- Canonical equivalence between `HomogExp n τ` and
`Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ`. -/
noncomputable def homogExpEquivBoundedDegreeIndex (n τ : ℕ) :
    HomogExp n τ ≃ Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ where
  toFun α :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ α.1 i.succ), by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      have htot : α.1 0 + ∑ i : Fin n, α.1 i.succ = τ := by
        simpa only [finsupp_sum_eq_sum, Fin.sum_univ_succ] using α.2
      simp; omega⟩
  invFun β := ⟨liftHomogExp τ β.1, sum_liftHomogExp β.2⟩
  left_inv α := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have htot : α.1 0 + ∑ i : Fin n, α.1 i.succ = τ := by
        simpa only [finsupp_sum_eq_sum, Fin.sum_univ_succ] using α.2
      have hsub : ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm fun k : Fin n ↦ α.1 k.succ) i =
          ∑ i : Fin n, α.1 i.succ := by simp
      simp only [liftHomogExp_zero, finsupp_sum_eq_sum, hsub]
      omega
    · simp
  right_inv β := by ext i; simp

noncomputable instance instFintypeHomogExp (n τ : ℕ) : Fintype (HomogExp n τ) :=
  Fintype.ofEquiv _ (homogExpEquivBoundedDegreeIndex n τ).symm

instance instDecidableEqHomogExp (n τ : ℕ) : DecidableEq (HomogExp n τ) := inferInstance

theorem card_homogExp (n τ : ℕ) : Fintype.card (HomogExp n τ) = (n + τ).choose τ := by
  rw [Fintype.card_congr (homogExpEquivBoundedDegreeIndex n τ),
    Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm τ n,
    Nat.choose_symm_add]

/-- The leading exponent $e_1^\tau = (\tau, 0, \dots, 0) \in \mathcal{A}_\tau$. -/
noncomputable def leadExp (n τ : ℕ) : HomogExp n τ := ⟨Finsupp.single 0 τ, by simp⟩

theorem leadExp_def (n τ : ℕ) :
    leadExp n τ = ⟨Finsupp.single 0 τ, by simp⟩ := by dsimp [leadExp]

@[simp] theorem leadExp_zero (n τ : ℕ) : (leadExp n τ).1 0 = τ := by simp [leadExp]

@[simp] theorem leadExp_succ (n τ : ℕ) (i : Fin n) : (leadExp n τ).1 i.succ = 0 := by simp [leadExp]

theorem eq_leadExp_of_add_eq_two_smul {n τ : ℕ} {α β : HomogExp n τ}
    (h : α.1 + β.1 = (leadExp n τ).1 + (leadExp n τ).1) :
    α = leadExp n τ ∧ β = leadExp n τ := by
  have h0 : α.1 0 + β.1 0 = τ + τ := by
    simpa only [Finsupp.add_apply, leadExp_zero] using DFunLike.congr_fun h 0
  have hα_sum : α.1 0 + ∑ i : Fin n, α.1 i.succ = τ := by
    simpa only [finsupp_sum_eq_sum, Fin.sum_univ_succ] using α.2
  have hβ_sum : β.1 0 + ∑ i : Fin n, β.1 i.succ = τ := by
    simpa only [finsupp_sum_eq_sum, Fin.sum_univ_succ] using β.2
  have hα0 : α.1 0 = τ := by omega
  have hβ0 : β.1 0 = τ := by omega
  have hα_rest : ∀ i : Fin n, α.1 i.succ = 0 := by
    have hsum0 : ∑ i : Fin n, α.1 i.succ = 0 := by omega
    exact fun i ↦ Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  have hβ_rest : ∀ i : Fin n, β.1 i.succ = 0 := by
    have hsum0 : ∑ i : Fin n, β.1 i.succ = 0 := by omega
    exact fun i ↦ Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;> ext j <;> refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [hα0, leadExp_zero]
  · rw [hα_rest i, leadExp_succ]
  · rw [hβ0, leadExp_zero]
  · rw [hβ_rest i, leadExp_succ]

/-- Monomial evaluation $x^\alpha = \prod_{i} x_i^{\alpha_i}$. -/
def evalExp {m : ℕ} (x : Fin m → ℝ) (α : Fin m →₀ ℕ) : ℝ := ∏ i : Fin m, x i ^ α i

theorem evalExp_def {m : ℕ} (x : Fin m → ℝ) (α : Fin m →₀ ℕ) :
    evalExp x α = ∏ i : Fin m, x i ^ α i := by dsimp [evalExp]

@[simp] theorem evalExp_zero {m : ℕ} (x : Fin m → ℝ) : evalExp x 0 = 1 := by simp [evalExp]

theorem evalExp_add {m : ℕ} (x : Fin m → ℝ) (α β : Fin m →₀ ℕ) :
    evalExp x (α + β) = evalExp x α * evalExp x β := by
  simp only [evalExp, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp] theorem evalExp_leadExp {n τ : ℕ} (x : Fin (n + 1) → ℝ) :
    evalExp x (leadExp n τ).1 = x 0 ^ τ := by
  rw [evalExp_def, Fin.prod_univ_succ]; simp

theorem evalExp_smul {m : ℕ} (c : ℝ) (x : Fin m → ℝ) (α : Fin m →₀ ℕ) :
    evalExp (c • x) α = c ^ (α.sum fun _ k ↦ k) * evalExp x α := by
  simp only [evalExp, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← finsupp_sum_eq_sum]

/-- The monomial basis column vector $u^{\mathcal{A}}(x) = (x^\alpha)_{\alpha \in \mathcal{A}}$. -/
def monomialBasisVec {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (x : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ 𝒜 :=
  WithLp.toLp 2 (fun α : 𝒜 ↦ evalExp x α.1.1)

theorem monomialBasisVec_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (x : Fin (n + 1) → ℝ) :
    monomialBasisVec 𝒜 x = WithLp.toLp 2 (fun α : 𝒜 ↦ evalExp x α.1.1) := by
  dsimp [monomialBasisVec]

@[simp] theorem monomialBasisVec_apply {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (x : Fin (n + 1) → ℝ) (α : 𝒜) :
    (monomialBasisVec 𝒜 x).ofLp α = evalExp x α.1.1 := by dsimp [monomialBasisVec]

/-- The rank-one lifted monomial matrix $u^{\mathcal{A}}(x) u^{\mathcal{A}}(x)^\top$. -/
def liftedMonomialMatrix {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (x : Fin (n + 1) → ℝ) :
    Matrix.SymmFrobenius 𝒜 :=
  Matrix.SymmFrobenius.outerSelf (monomialBasisVec 𝒜 x)

theorem liftedMonomialMatrix_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (x : Fin (n + 1) → ℝ) :
    liftedMonomialMatrix 𝒜 x = Matrix.SymmFrobenius.outerSelf (monomialBasisVec 𝒜 x) := by
  dsimp [liftedMonomialMatrix]

@[simp] theorem toMatrix_liftedMonomialMatrix_apply {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (x : Fin (n + 1) → ℝ) (α β : 𝒜) :
    (liftedMonomialMatrix 𝒜 x).toMatrix α β = evalExp x α.1.1 * evalExp x β.1.1 := by
  dsimp [liftedMonomialMatrix, monomialBasisVec]

theorem liftedMonomialMatrix_mem_psdCone {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (x : Fin (n + 1) → ℝ) :
    liftedMonomialMatrix 𝒜 x ∈ ProperCone.psdCone 𝒜 :=
  ProperCone.outerSelf_mem_psdCone (monomialBasisVec 𝒜 x)

/-- The normalization matrix $H^0 \in \mathbb{S}^{\mathcal{A}}$ with `1` at
$(e_1^\tau, e_1^\tau)$. -/
noncomputable def normMatrix {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜) :
    Matrix.SymmFrobenius 𝒜 :=
  Matrix.SymmFrobenius.symmSingle ⟨leadExp n τ, he⟩ ⟨leadExp n τ, he⟩

theorem normMatrix_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜) :
    normMatrix 𝒜 he =
      Matrix.SymmFrobenius.symmSingle ⟨leadExp n τ, he⟩ ⟨leadExp n τ, he⟩ := by
  dsimp [normMatrix]

@[simp] theorem inner_normMatrix_eq_apply {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (X : Matrix.SymmFrobenius 𝒜) :
    inner ℝ (normMatrix 𝒜 he) X = X.toMatrix ⟨leadExp n τ, he⟩ ⟨leadExp n τ, he⟩ := by
  let e0 : 𝒜 := ⟨leadExp n τ, he⟩
  rw [normMatrix_def, Matrix.SymmFrobenius.inner_eq_sum]
  have hsum : ∀ α ∈ (Finset.univ : Finset 𝒜),
      ∑ β : 𝒜, (Matrix.SymmFrobenius.symmSingle e0 e0).toMatrix α β * X.toMatrix α β =
        if α = e0 then X.toMatrix e0 e0 else 0 := by
    intro α _
    by_cases hα : α = e0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hα)), Finset.sum_eq_single α]
      · simp [hα]
      · intro β _ hβ
        rw [hα] at hβ ⊢
        rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inr hβ) (Or.inr hβ),
          zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hα h))]
      refine Finset.sum_eq_zero (fun β _ ↦ ?_)
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl hα) (Or.inl hα),
        zero_mul]
  rw [Finset.sum_congr rfl hsum]
  simp [e0]

theorem inner_normMatrix_liftedMonomialMatrix {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (x : Fin (n + 1) → ℝ) :
    inner ℝ (normMatrix 𝒜 he) (liftedMonomialMatrix 𝒜 x) = x 0 ^ (2 * τ) := by
  rw [inner_normMatrix_eq_apply, toMatrix_liftedMonomialMatrix_apply, evalExp_leadExp,
    ← sq, ← pow_mul, mul_comm τ 2]

/-! ### POP, Conic Reformulations, CPP, Consistency, and Polyhedral-SDP Relaxations -/

/-- Extended-real infimum objective value $\inf \{\mathrm{obj}(x) \mid x \in S\}$ in `EReal`. -/
noncomputable def infObjVal {α : Type*} (obj : α → ℝ) (S : Set α) : EReal :=
  sInf ((fun x ↦ (obj x : EReal)) '' S)

theorem infObjVal_def {α : Type*} (obj : α → ℝ) (S : Set α) :
    infObjVal obj S = sInf ((fun x ↦ (obj x : EReal)) '' S) := by dsimp [infObjVal]

@[simp] theorem infObjVal_empty {α : Type*} (obj : α → ℝ) : infObjVal obj ∅ = ⊤ := by
  simp [infObjVal]

theorem infObjVal_anti {α : Type*} (obj : α → ℝ) {S₁ S₂ : Set α} (h : S₁ ⊆ S₂) :
    infObjVal obj S₂ ≤ infObjVal obj S₁ := sInf_le_sInf (Set.image_mono h)

theorem le_infObjVal_iff {α : Type*} {obj : α → ℝ} {S : Set α} {z : EReal} :
    z ≤ infObjVal obj S ↔ ∀ x ∈ S, z ≤ (obj x : EReal) := by simp [infObjVal, le_sInf_iff]

theorem infObjVal_lt_top_iff_nonempty {α : Type*} {obj : α → ℝ} {S : Set α} :
    infObjVal obj S < ⊤ ↔ S.Nonempty := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, infObjVal_empty] at hlt
    exact lt_irrefl _ hlt
  · exact lt_of_le_of_lt (sInf_le ⟨x, hx, rfl⟩) (EReal.coe_lt_top _)

theorem bot_lt_infObjVal_iff_bddBelow {α : Type*} {obj : α → ℝ} {S : Set α} :
    ⊥ < infObjVal obj S ↔ BddBelow (obj '' S) := by
  refine ⟨fun hbot ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨z, hzbot, hzlt⟩ := exists_between hbot
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) ≤ z := by
      cases z with
      | bot => exact False.elim (lt_irrefl _ hzbot)
      | top => exact ⟨0, le_top⟩
      | coe r => exact ⟨r, le_rfl⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxle : (r : EReal) ≤ (obj x : EReal) :=
      le_trans hr (le_trans (le_of_lt hzlt) ((le_infObjVal_iff.mp le_rfl) x hx))
    exact EReal.coe_le_coe_iff.mp hxle
  · refine lt_of_lt_of_le (EReal.bot_lt_coe b) (le_infObjVal_iff.mpr (fun x hx ↦ ?_))
    exact EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩)

/-- Feasible set $\{w \in D \mid f_i(w) = 0 \ \forall i\}$ of `(POP)`. -/
def popFeasibleSet {n m : ℕ} (D : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {w ∈ D | ∀ i, MvPolynomial.eval w (f i) = 0}

theorem popFeasibleSet_def {n m : ℕ} (D : Set (Fin n → ℝ))
    (f : Fin m → MvPolynomial (Fin n) ℝ) :
    popFeasibleSet D f = {w ∈ D | ∀ i, MvPolynomial.eval w (f i) = 0} := by
  dsimp [popFeasibleSet]

@[simp] theorem mem_popFeasibleSet_iff {n m : ℕ} {D : Set (Fin n → ℝ)}
    {f : Fin m → MvPolynomial (Fin n) ℝ} {w : Fin n → ℝ} :
    w ∈ popFeasibleSet D f ↔ w ∈ D ∧ ∀ i, MvPolynomial.eval w (f i) = 0 := Iff.rfl

/-- Optimal value $\zeta^*$ of `(POP)` in `EReal`. -/
noncomputable def popOptVal {n m : ℕ} (D : Set (Fin n → ℝ)) (f₀ : MvPolynomial (Fin n) ℝ)
    (f : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  infObjVal (fun w ↦ MvPolynomial.eval w f₀) (popFeasibleSet D f)

theorem popOptVal_def {n m : ℕ} (D : Set (Fin n → ℝ)) (f₀ : MvPolynomial (Fin n) ℝ)
    (f : Fin m → MvPolynomial (Fin n) ℝ) :
    popOptVal D f₀ f = infObjVal (fun w ↦ MvPolynomial.eval w f₀) (popFeasibleSet D f) := by
  dsimp [popOptVal]

/-- Feasible set of the degree-`2τ` homogenized polynomial optimization problem. -/
def homogPopFeasibleSet {n m : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ liftedCone D | x 0 = 1 ∧ ∀ i, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) = 0}

theorem homogPopFeasibleSet_def {n m : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f : Fin m → MvPolynomial (Fin n) ℝ) :
    homogPopFeasibleSet τ D f =
      {x ∈ liftedCone D | x 0 = 1 ∧
        ∀ i, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) = 0} := by
  dsimp [homogPopFeasibleSet]

@[simp] theorem mem_homogPopFeasibleSet_iff {n m : ℕ} {τ : ℕ} {D : Set (Fin n → ℝ)}
    {f : Fin m → MvPolynomial (Fin n) ℝ} {x : Fin (n + 1) → ℝ} :
    x ∈ homogPopFeasibleSet τ D f ↔
      x ∈ liftedCone D ∧ x 0 = 1 ∧ ∀ i, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) = 0 :=
  Iff.rfl

/-- Optimal value of the degree-`2τ` homogenized polynomial optimization problem in `EReal`. -/
noncomputable def homogPopOptVal {n m : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  infObjVal (fun x ↦ MvPolynomial.eval x (homogenizePoly (2 * τ) f₀)) (homogPopFeasibleSet τ D f)

theorem homogPopOptVal_def {n m : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    homogPopOptVal τ D f₀ f =
      infObjVal (fun x ↦ MvPolynomial.eval x (homogenizePoly (2 * τ) f₀))
        (homogPopFeasibleSet τ D f) := by dsimp [homogPopOptVal]

/-- The lifted rank-one monomial cone $K = \{u^{\mathcal{A}}(x) u^{\mathcal{A}}(x)^\top \mid
x \in \overline{D}\}$. -/
def liftedConeSet {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (D : Set (Fin n → ℝ)) :
    Set (Matrix.SymmFrobenius 𝒜) :=
  liftedMonomialMatrix 𝒜 '' liftedCone D

theorem liftedConeSet_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (D : Set (Fin n → ℝ)) :
    liftedConeSet 𝒜 D = liftedMonomialMatrix 𝒜 '' liftedCone D := by dsimp [liftedConeSet]

@[simp] theorem mem_liftedConeSet_iff {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {D : Set (Fin n → ℝ)} {X : Matrix.SymmFrobenius 𝒜} :
    X ∈ liftedConeSet 𝒜 D ↔ ∃ x ∈ liftedCone D, liftedMonomialMatrix 𝒜 x = X := Iff.rfl

theorem liftedConeSet_subset_psdCone {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (D : Set (Fin n → ℝ)) :
    liftedConeSet 𝒜 D ⊆ (ProperCone.psdCone 𝒜 : Set (Matrix.SymmFrobenius 𝒜)) := by
  rintro _ ⟨x, _, rfl⟩; exact liftedMonomialMatrix_mem_psdCone 𝒜 x

/-- The convex conic slice $J = \{X \in \mathrm{co}(K) \mid \langle Q^i, X \rangle = 0 \
\forall i\}$. -/
def conicSliceSet {ι : Type*} [Fintype ι] {m : ℕ} (K : Set (Matrix.SymmFrobenius ι))
    (Q : Fin m → Matrix.SymmFrobenius ι) : Set (Matrix.SymmFrobenius ι) :=
  {X ∈ convexHull ℝ K | ∀ i, inner ℝ (Q i) X = 0}

theorem conicSliceSet_def {ι : Type*} [Fintype ι] {m : ℕ} (K : Set (Matrix.SymmFrobenius ι))
    (Q : Fin m → Matrix.SymmFrobenius ι) :
    conicSliceSet K Q = {X ∈ convexHull ℝ K | ∀ i, inner ℝ (Q i) X = 0} := by
  dsimp [conicSliceSet]

@[simp] theorem mem_conicSliceSet_iff {ι : Type*} [Fintype ι] {m : ℕ}
    {K : Set (Matrix.SymmFrobenius ι)} {Q : Fin m → Matrix.SymmFrobenius ι}
    {X : Matrix.SymmFrobenius ι} :
    X ∈ conicSliceSet K Q ↔ X ∈ convexHull ℝ K ∧ ∀ i, inner ℝ (Q i) X = 0 := Iff.rfl

/-- Feasible set $\{X \in S \mid \langle H^0, X \rangle = 1\}$ of `COP(S)`. -/
def copFeasibleSet {ι : Type*} [Fintype ι] (S : Set (Matrix.SymmFrobenius ι))
    (H0 : Matrix.SymmFrobenius ι) : Set (Matrix.SymmFrobenius ι) :=
  {X ∈ S | inner ℝ H0 X = 1}

theorem copFeasibleSet_def {ι : Type*} [Fintype ι] (S : Set (Matrix.SymmFrobenius ι))
    (H0 : Matrix.SymmFrobenius ι) :
    copFeasibleSet S H0 = {X ∈ S | inner ℝ H0 X = 1} := by dsimp [copFeasibleSet]

@[simp] theorem mem_copFeasibleSet_iff {ι : Type*} [Fintype ι]
    {S : Set (Matrix.SymmFrobenius ι)} {H0 X : Matrix.SymmFrobenius ι} :
    X ∈ copFeasibleSet S H0 ↔ X ∈ S ∧ inner ℝ H0 X = 1 := Iff.rfl

/-- Optimal value of `COP(S)` in `EReal`. -/
noncomputable def copOptVal {ι : Type*} [Fintype ι] (S : Set (Matrix.SymmFrobenius ι))
    (Q0 H0 : Matrix.SymmFrobenius ι) : EReal :=
  infObjVal (fun X ↦ inner ℝ Q0 X) (copFeasibleSet S H0)

theorem copOptVal_def {ι : Type*} [Fintype ι] (S : Set (Matrix.SymmFrobenius ι))
    (Q0 H0 : Matrix.SymmFrobenius ι) :
    copOptVal S Q0 H0 = infObjVal (fun X ↦ inner ℝ Q0 X) (copFeasibleSet S H0) := by
  dsimp [copOptVal]

/-- The completely positive cone $\mathrm{CPP}(\iota) = \mathrm{co}\{v v^\top \mid v \ge 0\}$. -/
def cppCone (ι : Type*) : Set (Matrix.SymmFrobenius ι) :=
  convexHull ℝ {X | ∃ v : EuclideanSpace ℝ ι, (∀ i, 0 ≤ v.ofLp i) ∧
    X = Matrix.SymmFrobenius.outerSelf v}

theorem cppCone_def (ι : Type*) :
    cppCone ι = convexHull ℝ {X | ∃ v : EuclideanSpace ℝ ι, (∀ i, 0 ≤ v.ofLp i) ∧
      X = Matrix.SymmFrobenius.outerSelf v} := by dsimp [cppCone]

theorem cppCone_subset_psdCone (ι : Type*) [Fintype ι] :
    cppCone ι ⊆ (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) := by
  refine convexHull_min ?_ (ProperCone.psdCone ι).convex
  rintro _ ⟨v, _, rfl⟩; exact ProperCone.outerSelf_mem_psdCone v

/-- The proper cone $\mathcal{N}^\iota$ of componentwise nonnegative symmetric matrices. -/
noncomputable def nonnegSymmCone (ι : Type*) [Fintype ι] :
    ProperCone ℝ (Matrix.SymmFrobenius ι) where
  carrier := {X | ∀ i j, 0 ≤ X.toMatrix i j}
  add_mem' {X Y} hX hY i j := add_nonneg (hX i j) (hY i j)
  zero_mem' _ _ := le_rfl
  smul_mem' c {X} hX i j := mul_nonneg c.2 (hX i j)
  isClosed' := by
    have heq : {X : Matrix.SymmFrobenius ι | ∀ i j, 0 ≤ X.toMatrix i j} =
        ⋂ i, ⋂ j, {X : Matrix.SymmFrobenius ι | 0 ≤ X.toMatrix i j} := by ext X; simp
    rw [heq]
    refine isClosed_iInter (fun i ↦ isClosed_iInter (fun j ↦ ?_))
    have hcont : Continuous (fun X : Matrix.SymmFrobenius ι ↦ X.toMatrix i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp Matrix.SymmFrobenius.continuous_toMatrix)
    exact isClosed_Ici.preimage hcont

theorem nonnegSymmCone_def (ι : Type*) [Fintype ι] :
    (nonnegSymmCone ι : Set (Matrix.SymmFrobenius ι)) =
      {X | ∀ i j, 0 ≤ X.toMatrix i j} := by dsimp [nonnegSymmCone]; rfl

@[simp] theorem mem_nonnegSymmCone_iff {ι : Type*} [Fintype ι] {X : Matrix.SymmFrobenius ι} :
    X ∈ nonnegSymmCone ι ↔ ∀ i j, 0 ≤ X.toMatrix i j := Iff.rfl

theorem cppCone_subset_nonnegSymmCone (ι : Type*) [Fintype ι] :
    cppCone ι ⊆ (nonnegSymmCone ι : Set (Matrix.SymmFrobenius ι)) := by
  refine convexHull_min ?_ (nonnegSymmCone ι).convex
  rintro _ ⟨v, hv, rfl⟩ i j; exact mul_nonneg (hv i) (hv j)

/-- The monomial-consistency subspace $\mathcal{L}^{\mathcal{A}}$. -/
def consistencySubspace {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) :
    Submodule ℝ (Matrix.SymmFrobenius 𝒜) where
  carrier := {X | ∀ α β γ δ : 𝒜, α.1.1 + β.1.1 = γ.1.1 + δ.1.1 →
    X.toMatrix α β = X.toMatrix γ δ}
  add_mem' {X Y} hX hY α β γ δ h := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at hX hY ⊢
    rw [hX α β γ δ h, hY α β γ δ h]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c {X} hX α β γ δ h := by
    simp only [Set.mem_ofPred_eq, map_smul, Matrix.smul_apply, smul_eq_mul] at hX ⊢
    rw [hX α β γ δ h]

theorem consistencySubspace_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) :
    (consistencySubspace 𝒜 : Set (Matrix.SymmFrobenius 𝒜)) =
      {X | ∀ α β γ δ : 𝒜, α.1.1 + β.1.1 = γ.1.1 + δ.1.1 →
        X.toMatrix α β = X.toMatrix γ δ} := by dsimp [consistencySubspace]; rfl

@[simp] theorem mem_consistencySubspace_iff {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {X : Matrix.SymmFrobenius 𝒜} :
    X ∈ consistencySubspace 𝒜 ↔
      ∀ α β γ δ : 𝒜, α.1.1 + β.1.1 = γ.1.1 + δ.1.1 → X.toMatrix α β = X.toMatrix γ δ :=
  Iff.rfl

theorem liftedMonomialMatrix_mem_consistencySubspace {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (x : Fin (n + 1) → ℝ) :
    liftedMonomialMatrix 𝒜 x ∈ consistencySubspace 𝒜 := by
  intro α β γ δ h
  simp only [toMatrix_liftedMonomialMatrix_apply, ← evalExp_add, h]

/-- The normalized consistency affine subspace $\widetilde{\mathcal{L}}^{\mathcal{A}}$. -/
def normConsistencySet {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜) :
    Set (Matrix.SymmFrobenius 𝒜) :=
  (consistencySubspace 𝒜 : Set (Matrix.SymmFrobenius 𝒜)) ∩ {X | inner ℝ (normMatrix 𝒜 he) X = 1}

theorem normConsistencySet_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜) :
    normConsistencySet 𝒜 he =
      (consistencySubspace 𝒜 : Set (Matrix.SymmFrobenius 𝒜)) ∩
        {X | inner ℝ (normMatrix 𝒜 he) X = 1} := by dsimp [normConsistencySet]

@[simp] theorem mem_normConsistencySet_iff {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {he : leadExp n τ ∈ 𝒜} {X : Matrix.SymmFrobenius 𝒜} :
    X ∈ normConsistencySet 𝒜 he ↔
      X ∈ consistencySubspace 𝒜 ∧ inner ℝ (normMatrix 𝒜 he) X = 1 := Iff.rfl

/-- Feasible set of the polyhedral-SDP relaxation `(P)`. -/
def polySdpFeasibleSet {n τ m l : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜)
    (Pcone : Set (Matrix.SymmFrobenius 𝒜)) (A : Matrix (Fin m) 𝒜 ℝ)
    (Q : Fin l → Matrix.SymmFrobenius 𝒜) : Set (Matrix.SymmFrobenius 𝒜) :=
  {X | inner ℝ (normMatrix 𝒜 he) X = 1 ∧ A * X.toMatrix = 0 ∧ (∀ i, inner ℝ (Q i) X = 0) ∧
    X ∈ ProperCone.psdCone 𝒜 ∧ X ∈ Pcone ∧ X ∈ consistencySubspace 𝒜}

theorem polySdpFeasibleSet_def {n τ m l : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜)
    (Pcone : Set (Matrix.SymmFrobenius 𝒜)) (A : Matrix (Fin m) 𝒜 ℝ)
    (Q : Fin l → Matrix.SymmFrobenius 𝒜) :
    polySdpFeasibleSet 𝒜 he Pcone A Q =
      {X | inner ℝ (normMatrix 𝒜 he) X = 1 ∧ A * X.toMatrix = 0 ∧ (∀ i, inner ℝ (Q i) X = 0) ∧
        X ∈ ProperCone.psdCone 𝒜 ∧ X ∈ Pcone ∧ X ∈ consistencySubspace 𝒜} := by
  dsimp [polySdpFeasibleSet]

@[simp] theorem mem_polySdpFeasibleSet_iff {n τ m l : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {he : leadExp n τ ∈ 𝒜} {Pcone : Set (Matrix.SymmFrobenius 𝒜)}
    {A : Matrix (Fin m) 𝒜 ℝ} {Q : Fin l → Matrix.SymmFrobenius 𝒜}
    {X : Matrix.SymmFrobenius 𝒜} :
    X ∈ polySdpFeasibleSet 𝒜 he Pcone A Q ↔
      inner ℝ (normMatrix 𝒜 he) X = 1 ∧ A * X.toMatrix = 0 ∧ (∀ i, inner ℝ (Q i) X = 0) ∧
        X ∈ ProperCone.psdCone 𝒜 ∧ X ∈ Pcone ∧ X ∈ consistencySubspace 𝒜 := Iff.rfl

/-- Optimal value $\zeta^{\mathrm{relax}}$ of the polyhedral-SDP relaxation `(P)` in `EReal`. -/
noncomputable def polySdpOptVal {n τ m l : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜)
    (Pcone : Set (Matrix.SymmFrobenius 𝒜)) (A : Matrix (Fin m) 𝒜 ℝ)
    (Q0 : Matrix.SymmFrobenius 𝒜) (Q : Fin l → Matrix.SymmFrobenius 𝒜) : EReal :=
  infObjVal (fun X ↦ inner ℝ Q0 X) (polySdpFeasibleSet 𝒜 he Pcone A Q)

theorem polySdpOptVal_def {n τ m l : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜)
    (Pcone : Set (Matrix.SymmFrobenius 𝒜)) (A : Matrix (Fin m) 𝒜 ℝ)
    (Q0 : Matrix.SymmFrobenius 𝒜) (Q : Fin l → Matrix.SymmFrobenius 𝒜) :
    polySdpOptVal 𝒜 he Pcone A Q0 Q =
      infObjVal (fun X ↦ inner ℝ Q0 X) (polySdpFeasibleSet 𝒜 he Pcone A Q) := by
  dsimp [polySdpOptVal]

/-! ### General Polyhedral-SDP, Facial Subspace, Null Projector, and ALM Objectives -/

/-- The facial reduction subspace $\mathcal{F} = \{X \in \mathbb{S}^\iota \mid A X = 0\}$. -/
def facialSubspace {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    Submodule ℝ (Matrix.SymmFrobenius ι) where
  carrier := {X | A * X.toMatrix = 0}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.mul_add] at hX hY ⊢; rw [hX, hY, add_zero]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq, map_smul, Matrix.mul_smul] at hX ⊢; rw [hX, smul_zero]

theorem facialSubspace_def {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    (facialSubspace A : Set (Matrix.SymmFrobenius ι)) =
      {X | A * X.toMatrix = 0} := by dsimp [facialSubspace]

@[simp] theorem mem_facialSubspace_iff {m ι : Type*} [Fintype ι]
    {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι} :
    X ∈ facialSubspace A ↔ A * X.toMatrix = 0 := Iff.rfl

theorem mul_transpose_eq_zero_of_mem_facialSubspace {m ι : Type*} [Fintype ι]
    {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι} (hX : X ∈ facialSubspace A) :
    X.toMatrix * Aᵀ = 0 := by
  calc X.toMatrix * Aᵀ
      _ = X.toMatrixᵀ * Aᵀ := by rw [X.transpose_toMatrix]
      _ = (A * X.toMatrix)ᵀ := (Matrix.transpose_mul A X.toMatrix).symm
      _ = 0 := by rw [mem_facialSubspace_iff.mp hX, Matrix.transpose_zero]

/-- The orthogonal null-space projector $J := I - A^\top (A A^\top)^{-1} A$. -/
noncomputable def nullProjMatrix {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) : Matrix ι ι ℝ :=
  1 - Aᵀ * (A * Aᵀ)⁻¹ * A

theorem nullProjMatrix_def {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) :
    nullProjMatrix A = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := by dsimp [nullProjMatrix]

theorem isSymm_nullProjMatrix {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) :
    (nullProjMatrix A).IsSymm := by
  rw [nullProjMatrix_def]
  have h1 : (1 : Matrix ι ι ℝ).IsSymm := by ext i j; simp [Matrix.one_apply, eq_comm]
  have hAA : (A * Aᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
  have hinv : ((A * Aᵀ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hAA.eq]
  refine h1.sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hinv.eq, Matrix.mul_assoc]

/-- Feasible set $\{X \in \mathcal{F} \cap \mathcal{P} \cap \mathbb{S}_+^\iota \mid
\mathcal{Q}(X) = b\}$ of the general polyhedral-SDP `(SDP)`. -/
def generalSdpFeasibleSet {m ι d : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) :
    Set (Matrix.SymmFrobenius ι) :=
  {X | Q X = b ∧ X ∈ facialSubspace A ∧ X ∈ P ∧ X ∈ ProperCone.psdCone ι}

theorem generalSdpFeasibleSet_def {m ι d : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) :
    generalSdpFeasibleSet A Q b P =
      {X | Q X = b ∧ X ∈ facialSubspace A ∧ X ∈ P ∧ X ∈ ProperCone.psdCone ι} := by
  dsimp [generalSdpFeasibleSet]

@[simp] theorem mem_generalSdpFeasibleSet_iff {m ι d : Type*} [Fintype ι]
    {A : Matrix m ι ℝ} {Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d}
    {b : EuclideanSpace ℝ d} {P : Set (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι} :
    X ∈ generalSdpFeasibleSet A Q b P ↔
      Q X = b ∧ X ∈ facialSubspace A ∧ X ∈ P ∧ X ∈ ProperCone.psdCone ι := Iff.rfl

/-- Optimal value of the general polyhedral-SDP `(SDP)` in `EReal`. -/
noncomputable def generalSdpOptVal {m ι d : Type*} [Fintype ι]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) : EReal :=
  infObjVal (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P)

theorem generalSdpOptVal_def {m ι d : Type*} [Fintype ι]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) :
    generalSdpOptVal C A Q b P =
      infObjVal (fun X ↦ inner ℝ C X) (generalSdpFeasibleSet A Q b P) := by
  dsimp [generalSdpOptVal]

/-- The augmented Lagrangian function $L_\sigma(X, Y; y, W)$ for `(SDP)`. -/
noncomputable def almLagrange {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (σ : ℝ) (X Y : Matrix.SymmFrobenius ι)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) : ℝ :=
  inner ℝ C X - inner ℝ y (Q X - b) - inner ℝ W (X - Y) +
    (σ / 2) * ‖Q X - b‖ ^ 2 + (σ / 2) * ‖X - Y‖ ^ 2

theorem almLagrange_def {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (σ : ℝ) (X Y : Matrix.SymmFrobenius ι)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) :
    almLagrange C Q b σ X Y y W =
      inner ℝ C X - inner ℝ y (Q X - b) - inner ℝ W (X - Y) +
        (σ / 2) * ‖Q X - b‖ ^ 2 + (σ / 2) * ‖X - Y‖ ^ 2 := by dsimp [almLagrange]

/-- The reduced convex ALM subproblem objective $\phi(X)$. -/
noncomputable def almSubObj {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W X : Matrix.SymmFrobenius ι) : ℝ :=
  inner ℝ C X + (σ / 2) * ‖σ⁻¹ • y - (Q X - b)‖ ^ 2 +
    (σ / 2) * ‖X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W)‖ ^ 2

theorem almSubObj_def {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W X : Matrix.SymmFrobenius ι) :
    almSubObj C Q b P σ y W X =
      inner ℝ C X + (σ / 2) * ‖σ⁻¹ • y - (Q X - b)‖ ^ 2 +
        (σ / 2) * ‖X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W)‖ ^ 2 := by
  dsimp [almSubObj]

/-- Symmetric Burer--Monteiro factorization map $R \mapsto R R^\top \in \mathbb{S}^\iota$. -/
def bmOuter {ι r : Type*} [Fintype r] (R : Matrix ι r ℝ) :
    Matrix.SymmFrobenius ι :=
  Matrix.SymmFrobenius.ofIsSymm (R * Rᵀ) (by ext i j; simp [Matrix.mul_apply, mul_comm])

theorem bmOuter_def {ι r : Type*} [Fintype r] (R : Matrix ι r ℝ) :
    bmOuter R = Matrix.SymmFrobenius.ofIsSymm (R * Rᵀ)
      (by ext i j; simp [Matrix.mul_apply, mul_comm]) := by dsimp [bmOuter]

@[simp] theorem toMatrix_bmOuter {ι r : Type*} [Fintype r] (R : Matrix ι r ℝ) :
    (bmOuter R).toMatrix = R * Rᵀ := by
  dsimp [bmOuter]; exact Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

theorem bmOuter_mem_psdCone {ι r : Type*} [Fintype ι] [Fintype r] (R : Matrix ι r ℝ) :
    bmOuter R ∈ ProperCone.psdCone ι := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_bmOuter]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose R

theorem bmOuter_mem_facialSubspace_iff {m ι r : Type*} [Fintype ι] [Fintype r]
    (A : Matrix m ι ℝ) (R : Matrix ι r ℝ) :
    bmOuter R ∈ facialSubspace A ↔ A * R = 0 := by
  rw [mem_facialSubspace_iff, toMatrix_bmOuter, ← Matrix.mul_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.zero_mul]⟩
  have hsq : (A * R) * (A * R)ᵀ = 0 := by
    calc (A * R) * (A * R)ᵀ
        _ = (A * R) * (Rᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
        _ = ((A * R) * Rᵀ) * Aᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [h, Matrix.zero_mul]
  ext i j
  have hdiag : ((A * R) * (A * R)ᵀ) i i = 0 := by rw [hsq]; rfl
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ k : r, (A * R) i k ^ 2 = 0 := by
    simpa only [Matrix.transpose_apply, sq] using hdiag
  have hsq_zero : (A * R) i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hsum j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hsq_zero

/-- The low-rank ALM subproblem objective $f_r(R) := \phi(R R^\top)$. -/
noncomputable def bmSubObj {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) (R : Matrix ι r ℝ) : ℝ :=
  almSubObj C Q b P σ y W (bmOuter R)

theorem bmSubObj_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) (R : Matrix ι r ℝ) :
    bmSubObj C Q b P σ y W R = almSubObj C Q b P σ y W (bmOuter R) := by dsimp [bmSubObj]

end Papers.arxiv_2512_06359
