module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.Laplacian
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Circuit Polynomials and Explicit SOBS Decomposition (`arXiv:2502.03288`, Section 2.2 & Appendix A)

This module formalizes:
- Monomials in $\mathbb{R}[x_1,\ldots,x_d]$, even-exponent predicates, circuit polynomials, the
  circuit number $\Theta_f$ (eq. (19)), existence and uniqueness of the global minimizer $s^*_f$
  (eq. (20)), scaling identities (Appendix A, eq. (32)), and the nonnegativity characterization
  of circuit polynomials.
- Theorem 6 (`the:sobs`): explicit sum-of-binomial-squares (SOBS) decomposition of nonnegative
  circuit polynomials via $(L^+(G)_{V \setminus \mathcal{A}})^{-1}$ for both
  $\beta \notin (2\mathbb{Z})^d$ and $\beta \in (2\mathbb{Z})^d$, plus the SONC corollary.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Exponent Vectors, Monomials, and Even Exponents -/

/-- Canonical embedding of nonnegative integer exponent vectors $\mathbb{N}^d \hookrightarrow
\mathbb{R}^d$. -/
def natToReal {d : ℕ} (α : Fin d → ℕ) : Fin d → ℝ :=
  fun i => (α i : ℝ)

@[simp]
theorem natToReal_apply {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    natToReal α i = (α i : ℝ) := by rfl

theorem natToReal_injective (d : ℕ) : Function.Injective (@natToReal d) := by
  intro α β h
  ext i
  exact Nat.cast_injective (congrFun h i)

@[simp]
theorem natToReal_add {d : ℕ} (α β : Fin d → ℕ) :
    natToReal (α + β) = natToReal α + natToReal β := by
  ext i; simp [natToReal]

theorem natToReal_nsmul {d : ℕ} (n : ℕ) (α : Fin d → ℕ) :
    natToReal (n • α) = (n : ℝ) • natToReal α := by
  ext i; simp [natToReal]

theorem natToReal_mem_intLattice {d : ℕ} (α : Fin d → ℕ) :
    natToReal α ∈ intLattice d :=
  mem_intLattice_iff.mpr fun i => ⟨(α i : ℤ), by simp [natToReal]⟩

/-- Coordinatewise floor sending a nonnegative lattice point back to $\mathbb{N}^d$. -/
noncomputable def realToNat {d : ℕ} (v : Fin d → ℝ) : Fin d → ℕ :=
  fun i => ⌊v i⌋₊

@[simp]
theorem realToNat_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    realToNat v i = ⌊v i⌋₊ := by rfl

@[simp]
theorem realToNat_natToReal {d : ℕ} (α : Fin d → ℕ) :
    realToNat (natToReal α) = α := by
  ext i; simp [realToNat, natToReal]

theorem natToReal_realToNat_of_mem_intLattice {d : ℕ} {v : Fin d → ℝ}
    (hv_int : v ∈ intLattice d) (hv_nonneg : ∀ i, 0 ≤ v i) :
    natToReal (realToNat v) = v := by
  ext i
  rcases mem_intLattice_iff.mp hv_int i with ⟨z, hz⟩
  have hz0 : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ (z : ℝ) := hz ▸ hv_nonneg i
    exact_mod_cast this
  have hcast : (z.toNat : ℝ) = v i := by
    rw [hz]; exact_mod_cast Int.toNat_of_nonneg hz0
  simp only [natToReal_apply, realToNat_apply, ← hcast, Nat.floor_natCast]

/-- Conversion of a finite exponent vector `Fin d → ℕ` to a `Finsupp` `Fin d →₀ ℕ`. -/
noncomputable def natToFinsupp {d : ℕ} (α : Fin d → ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

@[simp]
theorem natToFinsupp_apply {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    natToFinsupp α i = α i := by rfl

theorem natToFinsupp_injective (d : ℕ) : Function.Injective (@natToFinsupp d) :=
  Finsupp.equivFunOnFinite.symm.injective

@[simp]
theorem natToFinsupp_add {d : ℕ} (α β : Fin d → ℕ) :
    natToFinsupp (α + β) = natToFinsupp α + natToFinsupp β := by
  ext i; simp

@[simp]
theorem natToFinsupp_zero {d : ℕ} :
    natToFinsupp (0 : Fin d → ℕ) = 0 := by
  ext i; simp

/-- The monomial $\mathbf{x}^{\alpha} \in \mathbb{R}[x_1,\ldots,x_d]$. -/
noncomputable def monom {d : ℕ} (α : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.monomial (natToFinsupp α) 1

theorem monom_def {d : ℕ} (α : Fin d → ℕ) :
    monom α = MvPolynomial.monomial (natToFinsupp α) 1 := by rfl

@[simp]
theorem monom_add {d : ℕ} (α β : Fin d → ℕ) :
    monom (α + β) = monom α * monom β := by
  simp [monom]

@[simp]
theorem monom_zero {d : ℕ} :
    monom (0 : Fin d → ℕ) = 1 := by
  simp [monom, MvPolynomial.monomial_zero']

@[simp]
theorem eval_monom {d : ℕ} (x : Fin d → ℝ) (α : Fin d → ℕ) :
    MvPolynomial.eval x (monom α) = ∏ i : Fin d, x i ^ α i := by
  rw [monom, MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype]
  · refine Finset.prod_congr rfl fun i _ => by simp
  · intro i; simp

theorem coeff_monom {d : ℕ} (α β : Fin d → ℕ) :
    (monom α).coeff (natToFinsupp β) = if α = β then 1 else 0 := by
  classical
  rw [monom_def, MvPolynomial.coeff_monomial]
  have hiff : natToFinsupp α = natToFinsupp β ↔ α = β :=
    (natToFinsupp_injective d).eq_iff
  simp [hiff]

/-- Predicate asserting that every coordinate of $\alpha \in \mathbb{N}^d$ is even. -/
def IsEvenExp {d : ℕ} (α : Fin d → ℕ) : Prop :=
  ∀ i : Fin d, Even (α i)

theorem isEvenExp_iff {d : ℕ} {α : Fin d → ℕ} :
    IsEvenExp α ↔ ∀ i : Fin d, Even (α i) := by rfl

instance instDecidableIsEvenExp {d : ℕ} (α : Fin d → ℕ) : Decidable (IsEvenExp α) :=
  decidable_of_iff (∀ i : Fin d, α i % 2 = 0) (by simp [isEvenExp_iff, Nat.even_iff])

theorem isEvenExp_iff_mem_evenIntLattice {d : ℕ} {α : Fin d → ℕ} :
    IsEvenExp α ↔ natToReal α ∈ evenIntLattice d := by
  rw [isEvenExp_iff, mem_evenIntLattice_iff]
  constructor
  · intro h i
    rcases h i with ⟨k, hk⟩
    exact ⟨(k : ℤ), by simp [natToReal, hk]; ring⟩
  · intro h i
    rcases h i with ⟨z, hz⟩
    have hz_eq : (α i : ℤ) = 2 * z := by
      have : ((α i : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by simpa [natToReal] using hz
      exact_mod_cast this
    have hz0 : (0 : ℤ) ≤ z := by omega
    refine ⟨z.toNat, ?_⟩
    have hnat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    omega

/-- Coordinatewise halving $\alpha / 2$ of an exponent vector. -/
def halfExp {d : ℕ} (α : Fin d → ℕ) : Fin d → ℕ :=
  fun i => α i / 2

@[simp]
theorem halfExp_apply {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    halfExp α i = α i / 2 := by rfl

theorem halfExp_add_halfExp_of_even {d : ℕ} {α : Fin d → ℕ} (h : IsEvenExp α) :
    halfExp α + halfExp α = α := by
  ext i
  rcases h i with ⟨k, hk⟩
  simp only [Pi.add_apply, halfExp_apply]
  omega

theorem monom_halfExp_sq {d : ℕ} {α : Fin d → ℕ} (h : IsEvenExp α) :
    (monom (halfExp α)) ^ 2 = monom α := by
  rw [sq, ← monom_add, halfExp_add_halfExp_of_even h]

theorem isEvenExp_realToNat_of_mem_evenIntLattice {d : ℕ} {v : Fin d → ℝ}
    (hv_even : v ∈ evenIntLattice d) (hv_nonneg : ∀ i, 0 ≤ v i) :
    IsEvenExp (realToNat v) := by
  rw [isEvenExp_iff_mem_evenIntLattice,
    natToReal_realToNat_of_mem_intLattice (evenIntLattice_subset_intLattice d hv_even) hv_nonneg]
  exact hv_even

/-! ### Sum-of-Squares Helpers -/

private theorem isSumSq_sq {R : Type*} [CommSemiring R] (p : R) : IsSumSq (p ^ 2) := by
  rw [sq]; exact IsSumSq.mul_self p

theorem isSumSq_C_mul_sq {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (p : MvPolynomial (Fin d) ℝ) :
    IsSumSq (MvPolynomial.C a * p ^ 2) := by
  have heq : MvPolynomial.C a * p ^ 2 = (MvPolynomial.C (Real.sqrt a) * p) ^ 2 := by
    rw [mul_pow, ← map_pow, Real.sq_sqrt ha]
  rw [heq]
  exact isSumSq_sq _

theorem isSumSq_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R) (hf : ∀ i ∈ s, IsSumSq (f i)) :
    IsSumSq (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsSumSq.zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact IsSumSq.add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Circuit Polynomials, Circuit Number, and Global Minimizer -/

/-- A circuit polynomial $f(\mathbf{x}) = \sum_{j=0}^d c_j \mathbf{x}^{\alpha(j)} +
c \mathbf{x}^{\beta} \in \mathbb{R}[x_1,\ldots,x_d]$. -/
noncomputable def circuitPoly {d : ℕ} (α : Fin (d + 1) → (Fin d → ℕ))
    (c_α : Fin (d + 1) → ℝ) (β : Fin d → ℕ) (c : ℝ) : MvPolynomial (Fin d) ℝ :=
  (∑ j : Fin (d + 1), MvPolynomial.C (c_α j) * monom (α j)) + MvPolynomial.C c * monom β

theorem circuitPoly_def {d : ℕ} (α : Fin (d + 1) → (Fin d → ℕ))
    (c_α : Fin (d + 1) → ℝ) (β : Fin d → ℕ) (c : ℝ) :
    circuitPoly α c_α β c =
      (∑ j : Fin (d + 1), MvPolynomial.C (c_α j) * monom (α j)) + MvPolynomial.C c * monom β := by
  rfl

/-- The circuit number $\Theta_f = \prod_{j=0}^d (c_j / \lambda_j)^{\lambda_j}$ (eq. (19)). -/
noncomputable def circuitNumber {d : ℕ} (c_α lam : Fin (d + 1) → ℝ) : ℝ :=
  ∏ j : Fin (d + 1), (c_α j / lam j) ^ (lam j)

theorem circuitNumber_def {d : ℕ} (c_α lam : Fin (d + 1) → ℝ) :
    circuitNumber c_α lam = ∏ j : Fin (d + 1), (c_α j / lam j) ^ (lam j) := by rfl

theorem circuitNumber_pos {d : ℕ} {c_α lam : Fin (d + 1) → ℝ}
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j) :
    0 < circuitNumber c_α lam := by
  rw [circuitNumber_def]
  exact Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (div_pos (hc_pos j) (hlam_pos j)) _

/-- Existence and uniqueness of the global minimizer $s^*_f \in \mathbb{R}^d$ (eq. (20) and
Appendix A, eq. (31)). -/
theorem exists_unique_circuitMinimizer {d : ℕ} {α : Fin (d + 1) → (Fin d → ℕ)}
    {c_α lam : Fin (d + 1) → ℝ}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j) :
    ∃! s : Fin d → ℝ, ∀ j : Fin (d + 1),
      ∑ k : Fin d, s k * (natToReal (α j) k - natToReal (α 0) k) =
        Real.log ((lam j * c_α 0) / (lam 0 * c_α j)) := by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i k => natToReal (α i.succ) k - natToReal (α 0) k
  let rhs : Fin d → ℝ :=
    fun i => Real.log ((lam i.succ * c_α 0) / (lam 0 * c_α i.succ))
  have hlin : LinearIndependent ℝ (fun i : Fin d => natToReal (α i.succ) - natToReal (α 0)) := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun j : Fin (d + 1) => natToReal (α j)) (0 : Fin (d + 1))).mp haff
    have hinj : Function.Injective (fun i : Fin d => (⟨i.succ, Fin.succ_ne_zero i⟩ :
        {j : Fin (d + 1) // j ≠ 0})) := fun _ _ h => Fin.succ_injective _ (congrArg Subtype.val h)
    exact hli.comp (fun i : Fin d => ⟨i.succ, Fin.succ_ne_zero i⟩) hinj
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h0T : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
    have hsum_zero : ∑ i : Fin d, v i • (natToReal (α i.succ) - natToReal (α 0)) = 0 := by
      ext k
      have hk := congrFun hv_ker k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Pi.zero_apply] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hk
    exact hv_ne (funext fun i => (Fintype.linearIndependent_iff.mp hlin v hsum_zero) i)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨M⁻¹.mulVec rhs, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ ?_ j
    · have hpos : lam 0 * c_α 0 ≠ 0 := mul_ne_zero (ne_of_gt (hlam_pos 0)) (ne_of_gt (hc_pos 0))
      simp [div_self hpos]
    · intro i
      have hmul : (M * M⁻¹).mulVec rhs = rhs := by
        rw [Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
      have hi := congrFun hmul i
      rw [← Matrix.mulVec_mulVec] at hi
      simpa [Matrix.mulVec, dotProduct, M, rhs, mul_comm] using hi
  · intro s hs
    have hMs : M.mulVec s = rhs := by
      ext i
      simpa [Matrix.mulVec, dotProduct, M, rhs, mul_comm] using hs i.succ
    calc
      s = (M⁻¹ * M).mulVec s := by rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      _ = M⁻¹.mulVec rhs := by rw [← Matrix.mulVec_mulVec, hMs]

/-- Scaling identities for the global minimizer $s^*_f$ (Appendix A, eq. (32)): letting
$K = \frac{c_0}{\lambda_0} e^{\langle s^*_f, \alpha(0) \rangle}$, we have $K > 0$,
$c_j e^{\langle s^*_f, \alpha(j) \rangle} = K \lambda_j$, and
$\Theta_f e^{\langle s^*_f, \beta \rangle} = K$. -/
theorem circuitMinimizer_scaling {d : ℕ} {α : Fin (d + 1) → (Fin d → ℕ)}
    {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {s : Fin d → ℝ}
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hs : ∀ j : Fin (d + 1),
      ∑ k : Fin d, s k * (natToReal (α j) k - natToReal (α 0) k) =
        Real.log ((lam j * c_α 0) / (lam 0 * c_α j))) :
    let K := (c_α 0 / lam 0) * Real.exp (∑ k : Fin d, s k * natToReal (α 0) k)
    0 < K ∧
    (∀ j : Fin (d + 1), c_α j * Real.exp (∑ k : Fin d, s k * natToReal (α j) k) = K * lam j) ∧
    circuitNumber c_α lam * Real.exp (∑ k : Fin d, s k * natToReal β k) = K := by
  intro K
  have hK_pos : 0 < K := mul_pos (div_pos (hc_pos 0) (hlam_pos 0)) (Real.exp_pos _)
  have hj_eq : ∀ j : Fin (d + 1),
      c_α j * Real.exp (∑ k : Fin d, s k * natToReal (α j) k) = K * lam j := by
    intro j
    have hsplit : ∑ k : Fin d, s k * natToReal (α j) k =
        (∑ k : Fin d, s k * natToReal (α 0) k) +
          ∑ k : Fin d, s k * (natToReal (α j) k - natToReal (α 0) k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, Real.exp_add, hs j,
      Real.exp_log (div_pos (mul_pos (hlam_pos j) (hc_pos 0)) (mul_pos (hlam_pos 0) (hc_pos j)))]
    have hc_ne : c_α j ≠ 0 := ne_of_gt (hc_pos j)
    have hlam0_ne : lam 0 ≠ 0 := ne_of_gt (hlam_pos 0)
    simp only [K]
    field_simp [hc_ne, hlam0_ne]
  have hβ_dot : ∑ k : Fin d, s k * natToReal β k =
      ∑ j : Fin (d + 1), lam j * ∑ k : Fin d, s k * natToReal (α j) k := by
    have hcoord : ∀ k : Fin d, natToReal β k = ∑ j : Fin (d + 1), lam j * natToReal (α j) k := by
      intro k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hlam_eq k).symm
    simp_rw [hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hβ_eq : circuitNumber c_α lam * Real.exp (∑ k : Fin d, s k * natToReal β k) = K := by
    rw [circuitNumber_def, hβ_dot, Real.exp_sum, ← Finset.prod_mul_distrib]
    have hterm : ∀ j : Fin (d + 1),
        (c_α j / lam j) ^ (lam j) *
          Real.exp (lam j * ∑ k : Fin d, s k * natToReal (α j) k) = K ^ (lam j) := by
      intro j
      rw [show Real.exp (lam j * ∑ k : Fin d, s k * natToReal (α j) k) =
          (Real.exp (∑ k : Fin d, s k * natToReal (α j) k)) ^ (lam j) by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]]
      rw [← Real.mul_rpow (le_of_lt (div_pos (hc_pos j) (hlam_pos j))) (le_of_lt (Real.exp_pos _))]
      congr 1
      have h1 := hj_eq j
      have hlam_ne : lam j ≠ 0 := ne_of_gt (hlam_pos j)
      field_simp [hlam_ne] at h1 ⊢
      linarith
    simp_rw [hterm]
    rw [← Real.rpow_sum_of_pos hK_pos, hlam_sum, Real.rpow_one]
  exact ⟨hK_pos, hj_eq, hβ_eq⟩

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Nonnegativity characterization of circuit polynomials (Iliman–de Wolff 2016; Section 2.2):
a circuit polynomial $f = \sum_j c_j \mathbf{x}^{\alpha(j)} + c \mathbf{x}^\beta$ with
$\alpha(j) \in (2\mathbb{N})^d$ and $c_j > 0$ is globally nonnegative if and only if
$c \ge -\Theta_f$ when $\beta \in (2\mathbb{N})^d$ and $|c| \le \Theta_f$ otherwise. -/
theorem circuitPoly_nonneg_iff {d : ℕ} {α : Fin (d + 1) → (Fin d → ℕ)}
    {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β) :
    (∀ x : Fin d → ℝ, 0 ≤ MvPolynomial.eval x (circuitPoly α c_α β c)) ↔
      (if IsEvenExp β then -circuitNumber c_α lam ≤ c else |c| ≤ circuitNumber c_α lam) := by
  have hΘ_pos : 0 < circuitNumber c_α lam := circuitNumber_pos hc_pos hlam_pos
  constructor
  · intro hnn
    obtain ⟨s, hs, _⟩ := exists_unique_circuitMinimizer haff hc_pos hlam_pos
    have hsc := circuitMinimizer_scaling hc_pos hlam_pos hlam_sum hlam_eq hs
    let K := (c_α 0 / lam 0) * Real.exp (∑ k : Fin d, s k * natToReal (α 0) k)
    have hK_pos : 0 < K := hsc.1
    have hβ_sc : circuitNumber c_α lam * Real.exp (∑ k : Fin d, s k * natToReal β k) = K :=
      hsc.2.2
    have heval_sign : ∀ σ : Fin d → ℝ, (∀ k, σ k ^ 2 = 1) →
        0 ≤ circuitNumber c_α lam + (∏ k : Fin d, σ k ^ β k) * c := by
      intro σ hσ
      let x : Fin d → ℝ := fun k => σ k * Real.exp (s k)
      have hpow_even : ∀ (γ : Fin d → ℕ), IsEvenExp γ →
          MvPolynomial.eval x (monom γ) = Real.exp (∑ k : Fin d, s k * natToReal γ k) := by
        intro γ hγ
        rw [eval_monom, Real.exp_sum]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [x, mul_pow, natToReal_apply]
        rcases hγ k with ⟨m, hm⟩
        have hσ1 : σ k ^ γ k = 1 := by rw [hm, ← two_mul, pow_mul, hσ k, one_pow]
        rw [hσ1, one_mul, ← Real.exp_nat_mul, mul_comm]
      have hpow_β : MvPolynomial.eval x (monom β) =
          (∏ k : Fin d, σ k ^ β k) * Real.exp (∑ k : Fin d, s k * natToReal β k) := by
        rw [eval_monom, Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [x, mul_pow, natToReal_apply, ← Real.exp_nat_mul, mul_comm]
      have hx_nn := hnn x
      rw [circuitPoly_def, map_add, map_sum] at hx_nn
      simp only [map_mul, MvPolynomial.eval_C] at hx_nn
      have hsum_α : ∑ j : Fin (d + 1), c_α j * MvPolynomial.eval x (monom (α j)) = K := by
        calc
          ∑ j : Fin (d + 1), c_α j * MvPolynomial.eval x (monom (α j))
              = ∑ j : Fin (d + 1), K * lam j :=
            Finset.sum_congr rfl fun j _ => by rw [hpow_even (α j) (hα_even j), hsc.2.1 j]
          _ = K * ∑ j : Fin (d + 1), lam j := by rw [← Finset.mul_sum]
          _ = K := by rw [hlam_sum, mul_one]
      rw [hsum_α, hpow_β] at hx_nn
      have hmul_pos : 0 ≤ circuitNumber c_α lam *
          (K + c * ((∏ k : Fin d, σ k ^ β k) * Real.exp (∑ k : Fin d, s k * natToReal β k))) :=
        mul_nonneg (le_of_lt hΘ_pos) hx_nn
      have hre : circuitNumber c_α lam *
          (K + c * ((∏ k : Fin d, σ k ^ β k) * Real.exp (∑ k : Fin d, s k * natToReal β k))) =
          K * (circuitNumber c_α lam + (∏ k : Fin d, σ k ^ β k) * c) := by
        calc
          circuitNumber c_α lam *
              (K + c * ((∏ k : Fin d, σ k ^ β k) * Real.exp (∑ k : Fin d, s k * natToReal β k)))
              = K * circuitNumber c_α lam +
                (∏ k : Fin d, σ k ^ β k) * c *
                  (circuitNumber c_α lam * Real.exp (∑ k : Fin d, s k * natToReal β k)) := by ring
          _ = K * (circuitNumber c_α lam + (∏ k : Fin d, σ k ^ β k) * c) := by
            rw [hβ_sc]; ring
      rw [hre] at hmul_pos
      exact nonneg_of_mul_nonneg_right hmul_pos hK_pos
    have hlow : -circuitNumber c_α lam ≤ c := by
      have h1 := heval_sign (fun _ => 1) (fun _ => by norm_num)
      simp only [one_pow, Finset.prod_const_one, one_mul] at h1
      linarith
    split_ifs with hβ
    · exact hlow
    · have hodd : ∃ k₀ : Fin d, ¬ Even (β k₀) := by
        by_contra hall; push Not at hall; exact hβ hall
      rcases hodd with ⟨k₀, hk₀⟩
      have hup : c ≤ circuitNumber c_α lam := by
        classical
        have h2 := heval_sign (fun k => if k = k₀ then (-1 : ℝ) else 1) (fun k => by
          split_ifs <;> norm_num)
        have hprod : ∏ k : Fin d, (if k = k₀ then (-1 : ℝ) else 1) ^ β k = -1 := by
          rw [Finset.prod_eq_single k₀]
          · simp only [↓reduceIte]
            exact (Nat.not_even_iff_odd.mp hk₀).neg_one_pow
          · intro k _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [hprod] at h2
        linarith
      exact abs_le.mpr ⟨hlow, hup⟩
  · intro hcond x
    rw [circuitPoly_def, map_add, map_sum]
    simp only [map_mul, MvPolynomial.eval_C]
    have hmon_even_nn : ∀ (γ : Fin d → ℕ), IsEvenExp γ → 0 ≤ MvPolynomial.eval x (monom γ) := by
      intro γ hγ
      rw [eval_monom]
      refine Finset.prod_nonneg fun k _ => ?_
      rcases hγ k with ⟨m, hm⟩
      rw [hm, ← two_mul, pow_mul]
      exact pow_nonneg (sq_nonneg _) m
    have hmon_even_abs : ∀ (γ : Fin d → ℕ), IsEvenExp γ →
        MvPolynomial.eval x (monom γ) = ∏ k : Fin d, |x k| ^ γ k := by
      intro γ hγ
      rw [eval_monom]
      refine Finset.prod_congr rfl fun k _ => ?_
      rcases hγ k with ⟨m, hm⟩
      rw [hm, ← two_mul, pow_mul, pow_mul, sq_abs]
    by_cases hβ0 : MvPolynomial.eval x (monom β) = 0
    · rw [hβ0, mul_zero, add_zero]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hc_pos j)) (hmon_even_nn (α j) (hα_even j))
    · have hzero_imp : ∀ k : Fin d, x k = 0 → β k = 0 ∧ ∀ j, α j k = 0 := by
        intro k hxk
        have hβk : β k = 0 := by
          by_contra hne
          apply hβ0
          rw [eval_monom]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hxk, zero_pow hne])
        refine ⟨hβk, fun j => ?_⟩
        have hsum_zero : ∑ j' : Fin (d + 1), lam j' * (α j' k : ℝ) = 0 := by
          have hk := congrFun hlam_eq k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natToReal_apply, hβk,
            Nat.cast_zero] at hk
          exact hk
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j' _ => mul_nonneg (le_of_lt (hlam_pos j')) (Nat.cast_nonneg _))).mp
          hsum_zero j (Finset.mem_univ j)
        exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hlam_pos j)))
      have hamgm : circuitNumber c_α lam * |MvPolynomial.eval x (monom β)| ≤
          ∑ j : Fin (d + 1), c_α j * MvPolynomial.eval x (monom (α j)) := by
        let z : Fin (d + 1) → ℝ := fun j => (c_α j / lam j) * MvPolynomial.eval x (monom (α j))
        have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ lam z
          (fun j _ => le_of_lt (hlam_pos j)) hlam_sum
          (fun j _ => mul_nonneg (le_of_lt (div_pos (hc_pos j) (hlam_pos j)))
            (hmon_even_nn (α j) (hα_even j)))
        have harith : ∑ j : Fin (d + 1), lam j * z j =
            ∑ j : Fin (d + 1), c_α j * MvPolynomial.eval x (monom (α j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [z]
          have hne : lam j ≠ 0 := ne_of_gt (hlam_pos j)
          field_simp [hne]
        have hgeom : ∏ j : Fin (d + 1), z j ^ lam j =
            circuitNumber c_α lam * |MvPolynomial.eval x (monom β)| := by
          rw [circuitNumber_def, eval_monom, Finset.abs_prod]
          simp_rw [abs_pow]
          have hsplit_z : ∏ j : Fin (d + 1), z j ^ lam j =
              (∏ j : Fin (d + 1), (c_α j / lam j) ^ lam j) *
                ∏ j : Fin (d + 1), (MvPolynomial.eval x (monom (α j))) ^ lam j := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ =>
              Real.mul_rpow (le_of_lt (div_pos (hc_pos j) (hlam_pos j)))
                (hmon_even_nn (α j) (hα_even j))
          rw [hsplit_z]
          congr 1
          have hmon_pow : ∀ j : Fin (d + 1),
              (MvPolynomial.eval x (monom (α j))) ^ lam j =
                ∏ k : Fin d, (|x k| ^ α j k) ^ lam j := fun j => by
            rw [hmon_even_abs (α j) (hα_even j), finset_prod_rpow]
            intro k _; exact pow_nonneg (abs_nonneg _) _
          simp_rw [hmon_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hxk : x k = 0
          · rcases hzero_imp k hxk with ⟨hβk, hαk⟩
            simp [hβk, hαk]
          · have habs_pos : 0 < |x k| := abs_pos.mpr hxk
            have hstep : ∀ j : Fin (d + 1),
                (|x k| ^ α j k) ^ lam j = |x k| ^ (lam j * (α j k : ℝ)) := fun j => by
              rw [← Real.rpow_natCast |x k| (α j k), ← Real.rpow_mul (le_of_lt habs_pos), mul_comm]
            simp_rw [hstep]
            rw [← Real.rpow_sum_of_pos habs_pos]
            have hcoord : ∑ j : Fin (d + 1), lam j * (α j k : ℝ) = (β k : ℝ) := by
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natToReal_apply] using
                congrFun hlam_eq k
            rw [hcoord, Real.rpow_natCast]
        rw [hgeom, harith] at hgm
        exact hgm
      split_ifs at hcond with hβ
      · have hβ_nn : 0 ≤ MvPolynomial.eval x (monom β) := hmon_even_nn β hβ
        rw [abs_of_nonneg hβ_nn] at hamgm
        nlinarith
      · have hle : |c| * |MvPolynomial.eval x (monom β)| ≤
            circuitNumber c_α lam * |MvPolynomial.eval x (monom β)| :=
          mul_le_mul_of_nonneg_right hcond (abs_nonneg _)
        have habs_c : -(c * MvPolynomial.eval x (monom β)) ≤
            |c| * |MvPolynomial.eval x (monom β)| := by
          rw [← abs_mul]; exact neg_le_abs _
        linarith

/-! ### Theorem 6 (`the:sobs`): Explicit Laplacian SOBS Decomposition -/

/-- The minus binomial
$\frac{\mathbf{x}^{w_1/2}}{\sqrt{e^{\langle s, w_1 \rangle}}} -
\frac{\mathbf{x}^{w_2/2}}{\sqrt{e^{\langle s, w_2 \rangle}}}$ appearing in Theorem 6. -/
noncomputable def binomMinus {d : ℕ} (s : Fin d → ℝ) (w₁ w₂ : Fin d → ℕ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
      monom (halfExp w₁) -
    MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) *
      monom (halfExp w₂)

/-- The plus binomial
$\frac{\mathbf{x}^{w_1/2}}{\sqrt{e^{\langle s, w_1 \rangle}}} +
\frac{\mathbf{x}^{w_2/2}}{\sqrt{e^{\langle s, w_2 \rangle}}}$ appearing in Theorem 6(1). -/
noncomputable def binomPlus {d : ℕ} (s : Fin d → ℝ) (w₁ w₂ : Fin d → ℕ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
      monom (halfExp w₁) +
    MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) *
      monom (halfExp w₂)

private noncomputable def scaledMonom {d : ℕ} (s : Fin d → ℝ) (u : Fin d → ℕ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (Real.exp (-(∑ k : Fin d, s k * natToReal u k))) * monom u

private theorem midpoint_half_and_cross {d : ℕ} (s : Fin d → ℝ) (w₁ w₂ u : Fin d → ℕ)
    (hw₁ : IsEvenExp w₁) (hw₂ : IsEvenExp w₂)
    (hmid : natToReal w₁ + natToReal w₂ = 2 • natToReal u) :
    halfExp w₁ + halfExp w₂ = u ∧
    (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
      (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) =
      Real.exp (-(∑ k : Fin d, s k * natToReal u k)) := by
  have hhalf : halfExp w₁ + halfExp w₂ = u := by
    ext k
    have hk := congrFun hmid k
    simp only [Pi.add_apply, natToReal_apply, two_nsmul] at hk
    have hnat : w₁ k + w₂ k = u k + u k := by exact_mod_cast hk
    rcases hw₁ k with ⟨m₁, hm₁⟩
    rcases hw₂ k with ⟨m₂, hm₂⟩
    simp only [Pi.add_apply, halfExp_apply]
    omega
  have hdot : (∑ k : Fin d, s k * natToReal w₁ k) + (∑ k : Fin d, s k * natToReal w₂ k) =
      2 * ∑ k : Fin d, s k * natToReal u k := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun hmid k
    simp only [Pi.add_apply, two_nsmul] at hk
    linear_combination s k * hk
  refine ⟨hhalf, ?_⟩
  rw [one_div_mul_one_div, ← Real.sqrt_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add,
    hdot, two_mul, Real.exp_add, Real.sqrt_mul_self (le_of_lt (Real.exp_pos _)),
    one_div, Real.exp_neg]

private theorem binomMinus_sq {d : ℕ} (s : Fin d → ℝ) (w₁ w₂ u : Fin d → ℕ)
    (hw₁ : IsEvenExp w₁) (hw₂ : IsEvenExp w₂)
    (hmid : natToReal w₁ + natToReal w₂ = 2 • natToReal u) :
    (binomMinus s w₁ w₂) ^ 2 =
      scaledMonom s w₁ + scaledMonom s w₂ - MvPolynomial.C 2 * scaledMonom s u := by
  rcases midpoint_half_and_cross s w₁ w₂ u hw₁ hw₂ hmid with ⟨hhalf, hcross⟩
  have hc : ∀ w : Fin d → ℕ,
      (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w k))) ^ 2 =
        Real.exp (-(∑ k : Fin d, s k * natToReal w k)) := fun w => by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (Real.exp_pos _)), one_div, Real.exp_neg]
  simp only [binomMinus, scaledMonom]
  calc
    (MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
        monom (halfExp w₁) -
      MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) *
        monom (halfExp w₂)) ^ 2
        = MvPolynomial.C ((1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) ^ 2) *
            (monom (halfExp w₁)) ^ 2 +
          MvPolynomial.C ((1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) ^ 2) *
            (monom (halfExp w₂)) ^ 2 -
          MvPolynomial.C 2 *
            (MvPolynomial.C ((1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
              (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k)))) *
              (monom (halfExp w₁) * monom (halfExp w₂))) := by
          simp only [map_pow, map_mul, map_ofNat]; ring
    _ = MvPolynomial.C (Real.exp (-(∑ k : Fin d, s k * natToReal w₁ k))) * monom w₁ +
        MvPolynomial.C (Real.exp (-(∑ k : Fin d, s k * natToReal w₂ k))) * monom w₂ -
        MvPolynomial.C 2 *
          (MvPolynomial.C (Real.exp (-(∑ k : Fin d, s k * natToReal u k))) * monom u) := by
          rw [hc w₁, hc w₂, hcross, monom_halfExp_sq hw₁, monom_halfExp_sq hw₂, ← monom_add, hhalf]

private theorem binomPlus_sq_sub_binomMinus_sq {d : ℕ} (s : Fin d → ℝ) (w₁ w₂ u : Fin d → ℕ)
    (hw₁ : IsEvenExp w₁) (hw₂ : IsEvenExp w₂)
    (hmid : natToReal w₁ + natToReal w₂ = 2 • natToReal u) :
    (binomPlus s w₁ w₂) ^ 2 - (binomMinus s w₁ w₂) ^ 2 =
      MvPolynomial.C 4 * scaledMonom s u := by
  rcases midpoint_half_and_cross s w₁ w₂ u hw₁ hw₂ hmid with ⟨hhalf, hcross⟩
  simp only [binomPlus, binomMinus, scaledMonom]
  calc
    (MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
        monom (halfExp w₁) +
      MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) *
        monom (halfExp w₂)) ^ 2 -
    (MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
        monom (halfExp w₁) -
      MvPolynomial.C (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k))) *
        monom (halfExp w₂)) ^ 2
        = MvPolynomial.C 4 *
            (MvPolynomial.C ((1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₁ k))) *
              (1 / Real.sqrt (Real.exp (∑ k : Fin d, s k * natToReal w₂ k)))) *
              (monom (halfExp w₁) * monom (halfExp w₂))) := by
          simp only [map_mul, map_ofNat]; ring
    _ = MvPolynomial.C 4 *
          (MvPolynomial.C (Real.exp (-(∑ k : Fin d, s k * natToReal u k))) * monom u) := by
          rw [hcross, ← monom_add, hhalf]

private theorem vertex_nonneg_of_nat_base {d : ℕ} {M : Set (Fin d → ℝ)}
    {α : Fin (d + 1) → (Fin d → ℕ)} {G : GeoDigraph d}
    (hG : IsMediatedGraph M (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    {v : Fin d → ℝ} (hv : v ∈ G.vertices) (k : Fin d) :
    0 ≤ v k := by
  have hv_conv := isMediatedGraph_vertices_subset_convexHull hG hv
  rw [Finset.convexHull_eq] at hv_conv
  rcases hv_conv with ⟨w, hw0, hw1, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun a ha => ?_
  rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
  exact mul_nonneg (hw0 _ ha) (Nat.cast_nonneg _)

private theorem children_props_of_reducedEven {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {G : GeoDigraph d}
    (hG : IsReducedEvenMediatedGraph
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    {v w₁ w₂ : Fin d → ℝ}
    (hv : v ∈ G.vertices \ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)))
    (hout : G.outNeighbors v = {w₁, w₂}) :
    IsEvenExp (realToNat w₁) ∧ IsEvenExp (realToNat w₂) ∧
    natToReal (realToNat w₁) + natToReal (realToNat w₂) = 2 • natToReal (realToNat v) := by
  have hGeven := isReducedEvenMediatedGraph_iff.mp hG
  have hGmed := (isReducedMediatedGraph_iff.mp hGeven.1).1
  have hGmed' := isMediatedGraph_iff.mp hGmed
  have hw1_out : w₁ ∈ G.outNeighbors v := by rw [hout]; simp
  have hw2_out : w₂ ∈ G.outNeighbors v := by rw [hout]; simp
  have hw1_V : w₁ ∈ G.vertices := G.outNeighbors_subset_vertices v hw1_out
  have hw2_V : w₂ ∈ G.vertices := G.outNeighbors_subset_vertices v hw2_out
  have hv_V : v ∈ G.vertices := (Finset.mem_sdiff.mp hv).1
  have hw1_even : w₁ ∈ evenIntLattice d := hGeven.2 v hv w₁ hw1_out
  have hw2_even : w₂ ∈ evenIntLattice d := hGeven.2 v hv w₂ hw2_out
  have hw1_nat : natToReal (realToNat w₁) = w₁ :=
    natToReal_realToNat_of_mem_intLattice (evenIntLattice_subset_intLattice d hw1_even)
      (vertex_nonneg_of_nat_base hGmed hw1_V)
  have hw2_nat : natToReal (realToNat w₂) = w₂ :=
    natToReal_realToNat_of_mem_intLattice (evenIntLattice_subset_intLattice d hw2_even)
      (vertex_nonneg_of_nat_base hGmed hw2_V)
  have hv_nat : natToReal (realToNat v) = v :=
    natToReal_realToNat_of_mem_intLattice (hGmed'.1 hv_V) (vertex_nonneg_of_nat_base hGmed hv_V)
  refine ⟨isEvenExp_realToNat_of_mem_evenIntLattice hw1_even
      (vertex_nonneg_of_nat_base hGmed hw1_V),
    isEvenExp_realToNat_of_mem_evenIntLattice hw2_even
      (vertex_nonneg_of_nat_base hGmed hw2_V), ?_⟩
  rw [hw1_nat, hw2_nat, hv_nat]
  have hsym : 2 • v - w₁ ∈ G.outNeighbors v := (hGmed'.2.2 v hv).2 w₁ hw1_out
  rw [hout, Finset.mem_insert, Finset.mem_singleton] at hsym
  rcases hsym with heq | heq
  · exfalso
    have hself : w₁ = v := by
      ext k
      have hk := congrFun heq k
      simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hk
      linarith
    exact G.not_mem_outNeighbors_self v (hself ▸ hw1_out)
  · ext k
    have hk := congrFun heq k
    simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hk ⊢
    linarith

/-- In dimension $d \ge 1$, a strictly positive convex combination of $d + 1$ affinely
independent points does not belong to the base set $\mathcal{A}$. -/
theorem not_mem_base_of_pos_barycentric {d : ℕ} (hd : 0 < d)
    {α : Fin (d + 1) → (Fin d → ℕ)} {lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β) :
    natToReal β ∉ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)) := by
  classical
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j₀, _, hj₀⟩
  have huniq := haff.eq_of_sum_eq_sum (s := Finset.univ)
    (w₁ := lam) (w₂ := fun j => if j = j₀ then (1 : ℝ) else 0)
    (by simp [hlam_sum])
    (by simp [hlam_eq, hj₀])
  have hex : ∃ j₁ : Fin (d + 1), j₁ ≠ j₀ := by
    by_cases h0 : j₀ = 0
    · exact ⟨⟨1, by omega⟩, by intro h; rw [h0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩
    · exact ⟨0, Ne.symm h0⟩
  rcases hex with ⟨j₁, hj₁⟩
  have h1 := huniq j₁ (Finset.mem_univ j₁)
  simp only [hj₁, ↓reduceIte] at h1
  linarith [hlam_pos j₁]

/-- Extremal Laplacian SOBS identity (Theorem 6 core identity): for any reduced even-children
$\mathcal{A}$-mediated graph $G$ containing $\beta \notin \mathcal{A}$, the extremal circuit
polynomial $f^*_1(\mathbf{x}) = \sum_j c_j \mathbf{x}^{\alpha(j)} - \Theta_f \mathbf{x}^\beta$
equals $K \sum_{\gamma \in V \setminus \mathcal{A}} c_{\beta\gamma} (\mathrm{binomMinus})^2$. -/
theorem circuitPoly_extremal_minus_eq_sobs {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ}
    {s : Fin d → ℝ} {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hs : ∀ j : Fin (d + 1),
      ∑ k : Fin d, s k * (natToReal (α j) k - natToReal (α 0) k) =
        Real.log ((lam j * c_α 0) / (lam 0 * c_α j)))
    (hG : IsReducedEvenMediatedGraph
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    (hβ_sdiff : natToReal β ∈ G.vertices \
      Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)))
    (child₁ child₂ :
      ↑(G.vertices \ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) →
        (Fin d → ℝ))
    (hchildren : ∀ γ, child₁ γ ≠ child₂ γ ∧ G.outNeighbors γ.1 = {child₁ γ, child₂ γ}) :
    let A := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
    let K := (c_α 0 / lam 0) * Real.exp (∑ k : Fin d, s k * natToReal (α 0) k)
    circuitPoly α c_α β (-circuitNumber c_α lam) =
      MvPolynomial.C K *
        ∑ γ : ↑(G.vertices \ A),
          MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ ⟨natToReal β, hβ_sdiff⟩ γ) *
            (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 := by
  classical
  intro A K
  have hGeven := isReducedEvenMediatedGraph_iff.mp hG
  have hGred := isReducedMediatedGraph_iff.mp hGeven.1
  have hGmed := hGred.1
  have hsc := circuitMinimizer_scaling hc_pos hlam_pos hlam_sum hlam_eq hs
  let β_sub : ↑(G.vertices \ A) := ⟨natToReal β, hβ_sdiff⟩
  have hterm : ∀ γ : ↑(G.vertices \ A),
      (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 =
        (∑ a ∈ A, MvPolynomial.C (arcInd G γ.1 a) * scaledMonom s (realToNat a)) -
        ∑ w : ↑(G.vertices \ A),
          MvPolynomial.C (G.laplacianSubmatrix A γ w) * scaledMonom s (realToNat w.1) := by
    intro γ
    rcases hchildren γ with ⟨hch_ne, hch_out⟩
    rcases children_props_of_reducedEven hG γ.2 hch_out with ⟨hc1_ev, hc2_ev, hmid⟩
    rw [binomMinus_sq s (realToNat (child₁ γ)) (realToNat (child₂ γ)) (realToNat γ.1)
      hc1_ev hc2_ev hmid]
    have hsum_out : scaledMonom s (realToNat (child₁ γ)) + scaledMonom s (realToNat (child₂ γ)) =
        ∑ w ∈ G.outNeighbors γ.1, scaledMonom s (realToNat w) := by
      rw [hch_out, Finset.sum_pair hch_ne]
    rw [hsum_out]
    have hpart : G.outNeighbors γ.1 = (G.outNeighbors γ.1 \ A) ∪ (G.outNeighbors γ.1 ∩ A) := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hdisj : Disjoint (G.outNeighbors γ.1 \ A) (G.outNeighbors γ.1 ∩ A) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ => (mem_sdiff.mp hx₁).2 (mem_inter.mp hx₂).2
    have hsum_split : ∑ w ∈ G.outNeighbors γ.1, scaledMonom s (realToNat w) =
        (∑ w ∈ G.outNeighbors γ.1 \ A, scaledMonom s (realToNat w)) +
          ∑ w ∈ G.outNeighbors γ.1 ∩ A, scaledMonom s (realToNat w) := by
      rw [← Finset.sum_union hdisj, ← hpart]
    have hA_sum : ∑ a ∈ A, MvPolynomial.C (arcInd G γ.1 a) * scaledMonom s (realToNat a) =
        ∑ w ∈ G.outNeighbors γ.1 ∩ A, scaledMonom s (realToNat w) := by
      have hrewrite : ∀ a ∈ A,
          MvPolynomial.C (arcInd G γ.1 a) * scaledMonom s (realToNat a) =
            if G.digraph.Adj γ.1 a then scaledMonom s (realToNat a) else 0 := by
        intro a _
        by_cases hadj : G.digraph.Adj γ.1 a
        · rw [arcInd_eq_one_of_adj G hadj]; simp [hadj]
        · rw [arcInd_eq_zero_of_not_adj G hadj]; simp [hadj]
      rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp [GeoDigraph.mem_outNeighbors_iff, and_comm]
    have hL_sum : ∑ w : ↑(G.vertices \ A),
        MvPolynomial.C (G.laplacianSubmatrix A γ w) * scaledMonom s (realToNat w.1) =
        MvPolynomial.C 2 * scaledMonom s (realToNat γ.1) -
          ∑ w ∈ G.outNeighbors γ.1 \ A, scaledMonom s (realToNat w) := by
      have hdeg2 : (G.outDeg γ.1 : ℝ) = 2 := by exact_mod_cast hGred.2.1 γ.1 γ.2
      have hexp : ∀ w : ↑(G.vertices \ A),
          MvPolynomial.C (G.laplacianSubmatrix A γ w) * scaledMonom s (realToNat w.1) =
            (if γ = w then MvPolynomial.C 2 * scaledMonom s (realToNat w.1) else 0) -
            (if G.digraph.Adj γ.1 w.1 then scaledMonom s (realToNat w.1) else 0) := by
        intro w
        rw [GeoDigraph.laplacianSubmatrix_apply, GeoDigraph.adjMatrix_apply, hdeg2, map_sub,
          sub_mul]
        congr 1 <;> (split_ifs <;> simp)
      simp_rw [hexp, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single γ]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ γ) h
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
        · intro w hw
          exact mem_sdiff.mpr ⟨G.mem_outNeighbors_iff.mpr (mem_filter.mp hw).2,
            (mem_sdiff.mp w.2).2⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          rcases mem_sdiff.mp hw with ⟨hw_out, hw_notA⟩
          exact ⟨⟨w, mem_sdiff.mpr ⟨G.outNeighbors_subset_vertices γ.1 hw_out, hw_notA⟩⟩,
            mem_filter.mpr ⟨Finset.mem_univ _, G.mem_outNeighbors_iff.mp hw_out⟩, rfl⟩
        · intro _ _; rfl
    rw [hsum_split, hA_sum, hL_sum]
    ring
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  let w_base : (Fin d → ℝ) → ℝ := fun a =>
    ∑ γ : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ β_sub γ * arcInd G γ.1 a
  have hpart1 :
      ∑ γ : ↑(G.vertices \ A), MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ β_sub γ) *
        ∑ a ∈ A, MvPolynomial.C (arcInd G γ.1 a) * scaledMonom s (realToNat a) =
      ∑ a ∈ A, MvPolynomial.C (w_base a) * scaledMonom s (realToNat a) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    rfl
  have hinv : (G.laplacianSubmatrix A)⁻¹ * G.laplacianSubmatrix A = 1 :=
    Matrix.nonsing_inv_mul _ (laplacianSubmatrix_isUnit hGmed)
  have hpart2 :
      ∑ γ : ↑(G.vertices \ A), MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ β_sub γ) *
        ∑ w : ↑(G.vertices \ A),
          MvPolynomial.C (G.laplacianSubmatrix A γ w) * scaledMonom s (realToNat w.1) =
      scaledMonom s β := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ w : ↑(G.vertices \ A),
        ∑ γ : ↑(G.vertices \ A),
          MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ β_sub γ) *
            (MvPolynomial.C (G.laplacianSubmatrix A γ w) * scaledMonom s (realToNat w.1)) =
          if β_sub = w then scaledMonom s (realToNat w.1) else 0 := by
      intro w
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      have hent : ∑ γ : ↑(G.vertices \ A),
          (G.laplacianSubmatrix A)⁻¹ β_sub γ * G.laplacianSubmatrix A γ w =
          if β_sub = w then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv β_sub) w
      rw [hent]
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single β_sub]
    · simp [β_sub]
    · intro w _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ β_sub) h
  change circuitPoly α c_α β (-circuitNumber c_α lam) =
    MvPolynomial.C K *
      ((∑ γ : ↑(G.vertices \ A), MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ β_sub γ) *
          ∑ a ∈ A, MvPolynomial.C (arcInd G γ.1 a) * scaledMonom s (realToNat a)) -
        ∑ γ : ↑(G.vertices \ A), MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ β_sub γ) *
          ∑ w : ↑(G.vertices \ A),
            MvPolynomial.C (G.laplacianSubmatrix A γ w) * scaledMonom s (realToNat w.1))
  rw [hpart1, hpart2]
  have hw_sum1 : ∑ a ∈ A, w_base a = 1 := by
    simp only [w_base]
    rw [Finset.sum_comm]
    have h1 : ∀ u : ↑(G.vertices \ A),
        ∑ a ∈ A, (G.laplacianSubmatrix A)⁻¹ β_sub u * arcInd G u.1 a =
          (G.laplacianSubmatrix A)⁻¹ β_sub u *
            ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w := fun u => by
      rw [← Finset.mul_sum, sum_laplacianSubmatrix_eq_base_outDeg u]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ w : ↑(G.vertices \ A),
        ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ β_sub u *
            G.laplacianSubmatrix A u w = if β_sub = w then 1 else 0 := fun w => by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv β_sub) w
    simp_rw [h2]
    simp
  have hw_smul : ∑ a ∈ A, w_base a • a = natToReal β := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w_base, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ u : ↑(G.vertices \ A),
        ∑ a ∈ A, (G.laplacianSubmatrix A)⁻¹ β_sub u * arcInd G u.1 a * a k =
          (G.laplacianSubmatrix A)⁻¹ β_sub u *
            ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w * w.1 k := fun u => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_laplacianSubmatrix_smul_eq_base hGmed u k]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ w : ↑(G.vertices \ A),
        ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ β_sub u *
            (G.laplacianSubmatrix A u w * w.1 k) =
          (if β_sub = w then 1 else 0) * w.1 k := fun w => by
      have hent : ∑ u : ↑(G.vertices \ A),
          (G.laplacianSubmatrix A)⁻¹ β_sub u * G.laplacianSubmatrix A u w =
          if β_sub = w then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv β_sub) w
      simp_rw [← mul_assoc, ← Finset.sum_mul, hent]
    simp_rw [h2]
    simp [β_sub]
  have hwt_eq : ∀ j : Fin (d + 1), w_base (natToReal (α j)) = lam j := by
    have hinj : Function.Injective (fun j : Fin (d + 1) => natToReal (α j)) := haff.injective
    have hsum1 : ∑ j : Fin (d + 1), w_base (natToReal (α j)) = 1 := by
      rwa [Finset.sum_image (fun x _ y _ hxy => hinj hxy)] at hw_sum1
    have hsum2 : ∑ j : Fin (d + 1), w_base (natToReal (α j)) • natToReal (α j) = natToReal β := by
      rwa [Finset.sum_image (fun x _ y _ hxy => hinj hxy)] at hw_smul
    have huniq := haff.eq_of_sum_eq_sum (s := Finset.univ)
      (w₁ := fun j => w_base (natToReal (α j)))
      (w₂ := lam) (by rw [hsum1, hlam_sum]) (by rw [hsum2, hlam_eq])
    intro j; exact huniq j (Finset.mem_univ j)
  have hsumA : ∑ a ∈ A, MvPolynomial.C (w_base a) * scaledMonom s (realToNat a) =
      ∑ j : Fin (d + 1), MvPolynomial.C (lam j) * scaledMonom s (α j) := by
    rw [Finset.sum_image (fun x _ y _ hxy => haff.injective hxy)]
    exact Finset.sum_congr rfl fun j _ => by rw [hwt_eq j, realToNat_natToReal]
  rw [hsumA, mul_sub, Finset.mul_sum, circuitPoly_def]
  have hα_terms : ∑ j : Fin (d + 1),
      MvPolynomial.C K * (MvPolynomial.C (lam j) * scaledMonom s (α j)) =
      ∑ j : Fin (d + 1), MvPolynomial.C (c_α j) * monom (α j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaledMonom, ← mul_assoc, ← map_mul]
    congr 2
    have h1 : c_α j * Real.exp (∑ k : Fin d, s k * natToReal (α j) k) = K * lam j := hsc.2.1 j
    calc
      K * lam j * Real.exp (-(∑ k : Fin d, s k * natToReal (α j) k))
          = (c_α j * Real.exp (∑ k : Fin d, s k * natToReal (α j) k)) *
              Real.exp (-(∑ k : Fin d, s k * natToReal (α j) k)) := by rw [← h1]
      _ = c_α j := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hβ_term : MvPolynomial.C K * scaledMonom s β =
      MvPolynomial.C (circuitNumber c_α lam) * monom β := by
    simp only [scaledMonom, ← mul_assoc, ← map_mul]
    congr 2
    have h2 : circuitNumber c_α lam * Real.exp (∑ k : Fin d, s k * natToReal β k) = K := hsc.2.2
    calc
      K * Real.exp (-(∑ k : Fin d, s k * natToReal β k))
          = (circuitNumber c_α lam * Real.exp (∑ k : Fin d, s k * natToReal β k)) *
              Real.exp (-(∑ k : Fin d, s k * natToReal β k)) := by rw [← h2]
      _ = circuitNumber c_α lam := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hα_terms, hβ_term, map_neg]
  ring

/-- If $\beta \notin (2\mathbb{Z})^d$ in a reduced even-children $\mathcal{A}$-mediated graph $G$,
then $\beta$ has no incoming arcs from $V \setminus \mathcal{A}$ and hence
$c_{\beta\beta} = (L^+(G)_{V \setminus \mathcal{A}})^{-1}_{\beta\beta} = 1/2$. -/
theorem c_inv_diag_eq_half_of_not_even {d : ℕ} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    {β : Fin d → ℕ}
    (hG : IsReducedEvenMediatedGraph A G)
    (hβ_sdiff : natToReal β ∈ G.vertices \ A)
    (hβ_not_even : ¬ IsEvenExp β) :
    (G.laplacianSubmatrix A)⁻¹ ⟨natToReal β, hβ_sdiff⟩ ⟨natToReal β, hβ_sdiff⟩ = 1 / 2 := by
  classical
  let β_sub : ↑(G.vertices \ A) := ⟨natToReal β, hβ_sdiff⟩
  have hGeven := isReducedEvenMediatedGraph_iff.mp hG
  have hGred := isReducedMediatedGraph_iff.mp hGeven.1
  have hno_in : ∀ γ : ↑(G.vertices \ A), ¬ G.digraph.Adj γ.1 (natToReal β) := by
    intro γ hadj
    have hmem : natToReal β ∈ G.outNeighbors γ.1 := G.mem_outNeighbors_iff.mpr hadj
    exact hβ_not_even (isEvenExp_iff_mem_evenIntLattice.mpr (hGeven.2 γ.1 γ.2 _ hmem))
  have hcol : ∀ γ : ↑(G.vertices \ A),
      G.laplacianSubmatrix A γ β_sub = if γ = β_sub then 2 else 0 := by
    intro γ
    rw [GeoDigraph.laplacianSubmatrix_apply, GeoDigraph.adjMatrix_apply]
    have hdeg2 : (G.outDeg γ.1 : ℝ) = 2 := by exact_mod_cast hGred.2.1 γ.1 γ.2
    rw [hdeg2, ite_eq_right_iff.mpr (fun h => absurd h (hno_in γ)), sub_zero]
  have hinv : (G.laplacianSubmatrix A)⁻¹ * G.laplacianSubmatrix A = 1 :=
    Matrix.nonsing_inv_mul _ (laplacianSubmatrix_isUnit hGred.1)
  have hent : ∑ γ : ↑(G.vertices \ A),
      (G.laplacianSubmatrix A)⁻¹ β_sub γ * G.laplacianSubmatrix A γ β_sub = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply_eq] using congrFun (congrFun hinv β_sub) β_sub
  have hsum : ∑ γ : ↑(G.vertices \ A),
      (G.laplacianSubmatrix A)⁻¹ β_sub γ * G.laplacianSubmatrix A γ β_sub =
      (G.laplacianSubmatrix A)⁻¹ β_sub β_sub * 2 := by
    rw [Finset.sum_eq_single β_sub]
    · simp [hcol β_sub]
    · intro γ _ hne; rw [hcol γ, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ β_sub) h
  linarith

/-- Theorem 6, Part 1 (`the:sobs`): when $\beta \notin (2\mathbb{Z})^d$ and $|c| \le \Theta_f$,
the circuit polynomial $f$ admits the explicit SOBS decomposition in terms of
$(L^+(G)_{V \setminus \mathcal{A}})^{-1}$ and is therefore a sum of squares. -/
theorem theorem6_sobs_not_even {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    {s : Fin d → ℝ} {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hs : ∀ j : Fin (d + 1),
      ∑ k : Fin d, s k * (natToReal (α j) k - natToReal (α 0) k) =
        Real.log ((lam j * c_α 0) / (lam 0 * c_α j)))
    (hβ_not_even : ¬ IsEvenExp β)
    (hc_le : |c| ≤ circuitNumber c_α lam)
    (hG : IsReducedEvenMediatedGraph
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    (hβV : natToReal β ∈ G.vertices)
    (child₁ child₂ :
      ↑(G.vertices \ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) →
        (Fin d → ℝ))
    (hchildren : ∀ γ, child₁ γ ≠ child₂ γ ∧ G.outNeighbors γ.1 = {child₁ γ, child₂ γ}) :
    let A := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
    let K := (c_α 0 / lam 0) * Real.exp (∑ k : Fin d, s k * natToReal (α 0) k)
    let Θ := circuitNumber c_α lam
    ∃ hβ_sdiff : natToReal β ∈ G.vertices \ A,
      let β_sub : ↑(G.vertices \ A) := ⟨natToReal β, hβ_sdiff⟩
      let c_inv : ↑(G.vertices \ A) → ℝ := fun γ => (G.laplacianSubmatrix A)⁻¹ β_sub γ
      circuitPoly α c_α β c =
        MvPolynomial.C (c_inv β_sub * K) *
          (MvPolynomial.C ((Θ + c) / (2 * Θ)) *
              (binomPlus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
            MvPolynomial.C ((Θ - c) / (2 * Θ)) *
              (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2) +
        MvPolynomial.C K *
          ∑ γ ∈ Finset.univ.erase β_sub,
            MvPolynomial.C (c_inv γ) *
              (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 ∧
      IsSumSq (circuitPoly α c_α β c) := by
  classical
  intro A K Θ
  have hβ_notA : natToReal β ∉ A := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact hβ_not_even ((natToReal_injective d hj.symm) ▸ hα_even j)
  have hβ_sdiff : natToReal β ∈ G.vertices \ A := Finset.mem_sdiff.mpr ⟨hβV, hβ_notA⟩
  refine ⟨hβ_sdiff, ?_⟩
  intro β_sub c_inv
  have hGeven := isReducedEvenMediatedGraph_iff.mp hG
  have hGmed := (isReducedMediatedGraph_iff.mp hGeven.1).1
  have hsc := circuitMinimizer_scaling hc_pos hlam_pos hlam_sum hlam_eq hs
  have hΘ_pos : 0 < Θ := circuitNumber_pos hc_pos hlam_pos
  have hdiag : c_inv β_sub = 1 / 2 := c_inv_diag_eq_half_of_not_even hG hβ_sdiff hβ_not_even
  have hext := circuitPoly_extremal_minus_eq_sobs haff hc_pos hlam_pos hlam_sum hlam_eq hs hG
    hβ_sdiff child₁ child₂ hchildren
  rcases children_props_of_reducedEven hG hβ_sdiff (hchildren β_sub).2 with ⟨hc1_ev, hc2_ev, hmid⟩
  rw [realToNat_natToReal] at hmid
  have hdiff_sq := binomPlus_sq_sub_binomMinus_sq s
    (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub)) β hc1_ev hc2_ev hmid
  have hsplit_sum :
      ∑ γ : ↑(G.vertices \ A),
        MvPolynomial.C (c_inv γ) *
          (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 =
      MvPolynomial.C (c_inv β_sub) *
          (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
        ∑ γ ∈ Finset.univ.erase β_sub,
          MvPolynomial.C (c_inv γ) *
            (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ β_sub)).symm
  have hpoly_diff : circuitPoly α c_α β c =
      circuitPoly α c_α β (-Θ) + MvPolynomial.C (Θ + c) * monom β := by
    simp only [circuitPoly_def, map_add, map_neg]; ring
  have hK_scaled : MvPolynomial.C (c_inv β_sub * K) *
      (MvPolynomial.C ((Θ + c) / (2 * Θ)) * (MvPolynomial.C 4 * scaledMonom s β)) =
      MvPolynomial.C (Θ + c) * monom β := by
    simp only [scaledMonom, ← mul_assoc, ← map_mul]
    congr 2
    rw [hdiag]
    have hΘ_ne : Θ ≠ 0 := ne_of_gt hΘ_pos
    have h2 : Θ * Real.exp (∑ k : Fin d, s k * natToReal β k) = K := hsc.2.2
    have hK_exp : K * Real.exp (-(∑ k : Fin d, s k * natToReal β k)) = Θ := by
      calc
        K * Real.exp (-(∑ k : Fin d, s k * natToReal β k))
            = (Θ * Real.exp (∑ k : Fin d, s k * natToReal β k)) *
                Real.exp (-(∑ k : Fin d, s k * natToReal β k)) := by rw [← h2]
        _ = Θ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc
      1 / 2 * K * ((Θ + c) / (2 * Θ)) * 4 * Real.exp (-(∑ k : Fin d, s k * natToReal β k))
          = ((Θ + c) / Θ) * (K * Real.exp (-(∑ k : Fin d, s k * natToReal β k))) := by
            field_simp [hΘ_ne]; ring
      _ = Θ + c := by rw [hK_exp]; field_simp [hΘ_ne]
  have hid : circuitPoly α c_α β c =
      MvPolynomial.C (c_inv β_sub * K) *
        (MvPolynomial.C ((Θ + c) / (2 * Θ)) *
            (binomPlus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
          MvPolynomial.C ((Θ - c) / (2 * Θ)) *
            (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2) +
      MvPolynomial.C K *
        ∑ γ ∈ Finset.univ.erase β_sub,
          MvPolynomial.C (c_inv γ) *
            (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 := by
    have hw_sum : (Θ + c) / (2 * Θ) + (Θ - c) / (2 * Θ) = 1 := by
      have hΘ_ne : Θ ≠ 0 := ne_of_gt hΘ_pos
      field_simp [hΘ_ne]; ring
    have hplus_eq : (binomPlus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 =
        (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
          MvPolynomial.C 4 * scaledMonom s β := by
      rw [← hdiff_sq]; ring
    rw [hpoly_diff, hext, hsplit_sum, mul_add, hplus_eq, ← hK_scaled]
    have hcomb :
        MvPolynomial.C ((Θ + c) / (2 * Θ)) *
            ((binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
              MvPolynomial.C 4 * scaledMonom s β) +
          MvPolynomial.C ((Θ - c) / (2 * Θ)) *
            (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 =
        (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
          MvPolynomial.C ((Θ + c) / (2 * Θ)) * (MvPolynomial.C 4 * scaledMonom s β) := by
      have h1 : (MvPolynomial.C ((Θ + c) / (2 * Θ)) : MvPolynomial (Fin d) ℝ) +
          MvPolynomial.C ((Θ - c) / (2 * Θ)) = 1 := by
        rw [← map_add, hw_sum, map_one]
      linear_combination
        (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 * h1
    rw [hcomb, mul_add]
    have hCK : (MvPolynomial.C (c_inv β_sub * K) : MvPolynomial (Fin d) ℝ) =
        MvPolynomial.C (c_inv β_sub) * MvPolynomial.C K := map_mul _ _ _
    rw [hCK]
    simp only [K]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hbounds := abs_le.mp hc_le
  have hw1 : 0 ≤ c_inv β_sub * K * ((Θ + c) / (2 * Θ)) :=
    mul_nonneg (mul_nonneg (laplacianSubmatrix_inv_nonneg hGmed β_sub β_sub) (le_of_lt hsc.1))
      (div_nonneg (by linarith) (by linarith))
  have hw2 : 0 ≤ c_inv β_sub * K * ((Θ - c) / (2 * Θ)) :=
    mul_nonneg (mul_nonneg (laplacianSubmatrix_inv_nonneg hGmed β_sub β_sub) (le_of_lt hsc.1))
      (div_nonneg (by linarith) (by linarith))
  have h1 : IsSumSq (MvPolynomial.C (c_inv β_sub * K) *
      (MvPolynomial.C ((Θ + c) / (2 * Θ)) *
          (binomPlus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
        MvPolynomial.C ((Θ - c) / (2 * Θ)) *
          (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2)) := by
    have hrew : MvPolynomial.C (c_inv β_sub * K) *
        (MvPolynomial.C ((Θ + c) / (2 * Θ)) *
            (binomPlus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
          MvPolynomial.C ((Θ - c) / (2 * Θ)) *
            (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2) =
        MvPolynomial.C (c_inv β_sub * K * ((Θ + c) / (2 * Θ))) *
            (binomPlus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 +
          MvPolynomial.C (c_inv β_sub * K * ((Θ - c) / (2 * Θ))) *
            (binomMinus s (realToNat (child₁ β_sub)) (realToNat (child₂ β_sub))) ^ 2 := by
      simp only [map_mul]; ring
    rw [hrew]
    exact IsSumSq.add (isSumSq_C_mul_sq hw1 _) (isSumSq_C_mul_sq hw2 _)
  have h2 : IsSumSq (MvPolynomial.C K *
      ∑ γ ∈ Finset.univ.erase β_sub,
        MvPolynomial.C (c_inv γ) *
          (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2) := by
    rw [Finset.mul_sum]
    refine isSumSq_finset_sum _ _ fun γ _ => ?_
    rw [← mul_assoc, ← map_mul]
    exact isSumSq_C_mul_sq (mul_nonneg (le_of_lt hsc.1)
      (laplacianSubmatrix_inv_nonneg hGmed β_sub γ)) _
  exact IsSumSq.add h1 h2

/-- Theorem 6, Part 2 (`the:sobs`): when $\beta \in (2\mathbb{Z})^d$ and $-\Theta_f \le c$,
the circuit polynomial $f$ admits the explicit SOBS decomposition
$f(\mathbf{x}) = (\Theta_f + c)(\mathbf{x}^{\beta/2})^2 +
K \sum_{\gamma \in V \setminus \mathcal{A}} c_{\beta\gamma} (\mathrm{binomMinus})^2$
and is therefore a sum of squares. -/
theorem theorem6_sobs_even {d : ℕ} (hd : 0 < d)
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    {s : Fin d → ℝ} {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hs : ∀ j : Fin (d + 1),
      ∑ k : Fin d, s k * (natToReal (α j) k - natToReal (α 0) k) =
        Real.log ((lam j * c_α 0) / (lam 0 * c_α j)))
    (hβ_even : IsEvenExp β)
    (hc_ge : -circuitNumber c_α lam ≤ c)
    (hG : IsReducedEvenMediatedGraph
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    (hβV : natToReal β ∈ G.vertices)
    (child₁ child₂ :
      ↑(G.vertices \ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) →
        (Fin d → ℝ))
    (hchildren : ∀ γ, child₁ γ ≠ child₂ γ ∧ G.outNeighbors γ.1 = {child₁ γ, child₂ γ}) :
    let A := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
    let K := (c_α 0 / lam 0) * Real.exp (∑ k : Fin d, s k * natToReal (α 0) k)
    ∃ hβ_sdiff : natToReal β ∈ G.vertices \ A,
      circuitPoly α c_α β c =
        MvPolynomial.C (circuitNumber c_α lam + c) * (monom (halfExp β)) ^ 2 +
        MvPolynomial.C K *
          ∑ γ : ↑(G.vertices \ A),
            MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ ⟨natToReal β, hβ_sdiff⟩ γ) *
              (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 ∧
      IsSumSq (circuitPoly α c_α β c) := by
  intro A K
  have hβ_notA : natToReal β ∉ A :=
    not_mem_base_of_pos_barycentric hd haff hlam_pos hlam_sum hlam_eq
  have hβ_sdiff : natToReal β ∈ G.vertices \ A := Finset.mem_sdiff.mpr ⟨hβV, hβ_notA⟩
  refine ⟨hβ_sdiff, ?_⟩
  have hGeven := isReducedEvenMediatedGraph_iff.mp hG
  have hGmed := (isReducedMediatedGraph_iff.mp hGeven.1).1
  have hsc := circuitMinimizer_scaling hc_pos hlam_pos hlam_sum hlam_eq hs
  have hext := circuitPoly_extremal_minus_eq_sobs haff hc_pos hlam_pos hlam_sum hlam_eq hs hG
    hβ_sdiff child₁ child₂ hchildren
  have hid : circuitPoly α c_α β c =
      MvPolynomial.C (circuitNumber c_α lam + c) * (monom (halfExp β)) ^ 2 +
      MvPolynomial.C K *
        ∑ γ : ↑(G.vertices \ A),
          MvPolynomial.C ((G.laplacianSubmatrix A)⁻¹ ⟨natToReal β, hβ_sdiff⟩ γ) *
            (binomMinus s (realToNat (child₁ γ)) (realToNat (child₂ γ))) ^ 2 := by
    rw [← hext, monom_halfExp_sq hβ_even]
    simp only [circuitPoly_def, map_add, map_neg]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  refine IsSumSq.add (isSumSq_C_mul_sq (by linarith) _) ?_
  rw [Finset.mul_sum]
  refine isSumSq_finset_sum _ _ fun γ _ => ?_
  rw [← mul_assoc, ← map_mul]
  exact isSumSq_C_mul_sq (mul_nonneg (le_of_lt hsc.1)
    (laplacianSubmatrix_inv_nonneg hGmed ⟨natToReal β, hβ_sdiff⟩ γ)) _

/-- A single nonnegative circuit polynomial whose inner exponent belongs to an even-children
$\mathcal{A}$-mediated graph is a sum of squares. -/
theorem circuitPoly_isSumSq_of_isEvenMediatedGraph {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hnonneg : if IsEvenExp β then -circuitNumber c_α lam ≤ c else |c| ≤ circuitNumber c_α lam)
    (hG : IsEvenMediatedGraph (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    (hβV : natToReal β ∈ G.vertices) :
    IsSumSq (circuitPoly α c_α β c) := by
  classical
  by_cases hd : 0 < d
  · rcases exists_reducedEven_of_isEvenMediatedGraph hG with ⟨G', hV, _, hG'⟩
    have hβV' : natToReal β ∈ G'.vertices := hV ▸ hβV
    have hG'red := (isReducedEvenMediatedGraph_iff.mp hG').1
    have hch : ∀ γ : ↑(G'.vertices \ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))),
        ∃ w₁ w₂ : Fin d → ℝ, w₁ ≠ w₂ ∧ G'.outNeighbors γ.1 = {w₁, w₂} := by
      intro γ
      rcases hG'red.exists_children_pair γ.2 with ⟨w₁, w₂, hne, hout, _⟩
      exact ⟨w₁, w₂, hne, hout⟩
    choose child₁ child₂ hchildren using hch
    obtain ⟨s, hs, _⟩ := exists_unique_circuitMinimizer haff hc_pos hlam_pos
    by_cases hβ_even : IsEvenExp β
    · simp only [hβ_even, ↓reduceIte] at hnonneg
      exact (theorem6_sobs_even hd haff hc_pos hlam_pos hlam_sum hlam_eq hs hβ_even hnonneg hG'
        hβV' child₁ child₂ hchildren).choose_spec.2
    · simp only [hβ_even, ↓reduceIte] at hnonneg
      exact (theorem6_sobs_not_even haff hα_even hc_pos hlam_pos hlam_sum hlam_eq hs hβ_even
        hnonneg hG' hβV' child₁ child₂ hchildren).choose_spec.2
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hβ_even : IsEvenExp β := fun i => Fin.elim0 i
    simp only [hβ_even, ↓reduceIte] at hnonneg
    have hα0 : α 0 = β := funext fun i => Fin.elim0 i
    have hlam0 : lam 0 = 1 := by simpa using hlam_sum
    have hΘ : circuitNumber c_α lam = c_α 0 := by simp [circuitNumber_def, hlam0]
    have hpoly : circuitPoly α c_α β c =
        MvPolynomial.C (c_α 0 + c) * (1 : MvPolynomial (Fin 0) ℝ) ^ 2 := by
      have hβ0 : β = 0 := funext fun i => Fin.elim0 i
      rw [circuitPoly_def, Fin.sum_univ_one, hα0, hβ0, monom_zero, mul_one, mul_one, map_add,
        one_pow, mul_one]
    rw [hpoly]
    exact isSumSq_C_mul_sq (by rw [hΘ] at hnonneg; linarith) 1

/-- SONC decomposition corollary (Section 2.2): any finite sum of nonnegative circuit polynomials
supported on $\mathcal{A} \cup \mathcal{B}$ admits a sum-of-squares decomposition whenever
$\mathcal{B}$ is contained in an even-children $\mathcal{A}$-mediated graph $G$. -/
theorem sonc_isSumSq_of_mediatedGraph {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)}
    (B : Finset (Fin d → ℕ))
    (c_α lam : (Fin d → ℕ) → Fin (d + 1) → ℝ)
    (c : (Fin d → ℕ) → ℝ)
    {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ b ∈ B, ∀ j, 0 < c_α b j)
    (hlam_pos : ∀ b ∈ B, ∀ j, 0 < lam b j)
    (hlam_sum : ∀ b ∈ B, ∑ j : Fin (d + 1), lam b j = 1)
    (hlam_eq : ∀ b ∈ B, ∑ j : Fin (d + 1), lam b j • natToReal (α j) = natToReal b)
    (hnonneg : ∀ b ∈ B,
      if IsEvenExp b then -circuitNumber (c_α b) (lam b) ≤ c b
      else |c b| ≤ circuitNumber (c_α b) (lam b))
    (hG : IsEvenMediatedGraph (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) G)
    (hBV : ∀ b ∈ B, natToReal b ∈ G.vertices) :
    IsSumSq (∑ b ∈ B, circuitPoly α (c_α b) b (c b)) :=
  isSumSq_finset_sum B _ fun b hb =>
    circuitPoly_isSumSq_of_isEvenMediatedGraph haff hα_even (hc_pos b hb) (hlam_pos b hb)
      (hlam_sum b hb) (hlam_eq b hb) (hnonneg b hb) hG (hBV b hb)

end Papers.arxiv_2502_03288
