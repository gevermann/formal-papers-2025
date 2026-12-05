module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Finite-Horizon Spectral Kernel Operators for Minimax Estimation of PC Processes

This module defines the complex sequence spaces `SeqL2`, `StateSpace`, `FinSpace`, and
`FinScalar`, the finite-horizon Hankel-type vector operator $A_N$ and self-adjoint positive block
kernel operator $Q_N = A_N A_N^*$, the index-reversed block operator $D_N$, and the general
Rayleigh-quotient eigenvector attainment theorem for compact self-adjoint positive operators.

## Main declarations

- `Papers.arxiv_2510_14033.SeqL2`: the complex sequence Hilbert space $\ell_2(\mathbb{N})$.
- `Papers.arxiv_2510_14033.StateSpace`: the block-sequence Hilbert space
  $\ell_2(\mathbb{N}; \ell_2)$.
- `Papers.arxiv_2510_14033.FinSpace`, `Papers.arxiv_2510_14033.FinScalar`: finite-horizon
  $\ell_2$ spaces on $\mathrm{Fin}(N + 1)$.
- `Papers.arxiv_2510_14033.finShiftOp`, `Papers.arxiv_2510_14033.finKernelOp`:
  finite-horizon operators $A_N$ and $Q_N = A_N A_N^*$, with explicit block-matrix entry formula
  and quadratic form expansion.
- `Papers.arxiv_2510_14033.finFlipKernelOp`: the index-reversed block operator $D_N$ with
  upper limit $\min(p, q)$ and unitary equivalence to $Q_N$.
- `Papers.arxiv_2510_14033.exists_unit_eigenvector_of_isCompact_isSelfAdjoint_nonneg`:
  existence of a unit eigenvector achieving the norm eigenvalue $\|Q\|$.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033v1`), Equations `(5)`–`(7)` and Section 3 (Theorem 1, lines 219–221 and
235–258).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal lp
open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2510_14033

/-- The complex sequence Hilbert space $\ell_2(\mathbb{N})$. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The block-sequence Hilbert space $\ell_2(\mathbb{N}; \ell_2(\mathbb{N}))$. -/
abbrev StateSpace : Type := lp (fun _ : ℕ => SeqL2) 2

/-- Finite-horizon block-sequence Hilbert space on $\{0, \dots, N\}$ with $\ell_2$ fibers. -/
abbrev FinSpace (N : ℕ) : Type := PiLp 2 (fun _ : Fin (N + 1) => SeqL2)

/-- Finite-horizon scalar Hilbert space on $\{0, \dots, N\}$. -/
abbrev FinScalar (N : ℕ) : Type := PiLp 2 (fun _ : Fin (N + 1) => ℂ)

/-- Standard Hilbert basis of $\ell_2(\mathbb{N})$. -/
noncomputable def stdSeqBasis : HilbertBasis ℕ ℂ SeqL2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ SeqL2)

@[simp]
lemma stdSeqBasis_apply (n : ℕ) : stdSeqBasis n = lp.single 2 n (1 : ℂ) := by
  have h : stdSeqBasis.repr (stdSeqBasis n) = lp.single 2 n 1 :=
    HilbertBasis.repr_self stdSeqBasis n
  simpa [stdSeqBasis] using h

/-- Componentwise complex conjugation on `SeqL2`. -/
noncomputable def starSeq (x : SeqL2) : SeqL2 :=
  ⟨fun k ↦ star (x k), memℓp_gen (by
    simpa only [RCLike.star_def, Complex.norm_conj] using (lp.memℓp x).summable (by simp))⟩

@[simp]
lemma starSeq_apply (x : SeqL2) (k : ℕ) : starSeq x k = star (x k) :=
  rfl

@[simp]
lemma norm_starSeq (x : SeqL2) : ‖starSeq x‖ = ‖x‖ := by
  have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two, ← Real.rpow_two, h2,
    lp.norm_rpow_eq_tsum (by simp), lp.norm_rpow_eq_tsum (by simp)]
  refine tsum_congr fun k ↦ ?_
  simp [RCLike.star_def]

@[simp]
lemma starSeq_starSeq (x : SeqL2) : starSeq (starSeq x) = x := by
  ext k; simp

lemma inner_starSeq (x y : SeqL2) : ⟪starSeq x, starSeq y⟫_ℂ = ⟪y, x⟫_ℂ := by
  simp only [lp.inner_eq_tsum, starSeq_apply, RCLike.inner_apply', RCLike.star_def,
    starRingEnd_self_apply]
  exact tsum_congr fun k ↦ mul_comm _ _

/-- Componentwise complex conjugation on `FinSpace N`. -/
noncomputable def starFin {N : ℕ} (x : FinSpace N) : FinSpace N :=
  WithLp.toLp 2 (fun p ↦ starSeq (x.ofLp p))

@[simp]
lemma starFin_apply {N : ℕ} (x : FinSpace N) (p : Fin (N + 1)) :
    (starFin x).ofLp p = starSeq (x.ofLp p) :=
  rfl

@[simp]
lemma norm_starFin {N : ℕ} (x : FinSpace N) : ‖starFin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp

/-- Componentwise complex conjugation on `StateSpace`. -/
noncomputable def starState (x : StateSpace) : StateSpace :=
  ⟨fun p ↦ starSeq (x p), memℓp_gen (by
    simpa only [norm_starSeq] using (lp.memℓp x).summable (by simp))⟩

@[simp]
lemma starState_apply (x : StateSpace) (p : ℕ) : starState x p = starSeq (x p) :=
  rfl

@[simp]
lemma norm_starState (x : StateSpace) : ‖starState x‖ = ‖x‖ := by
  have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two, ← Real.rpow_two, h2,
    lp.norm_rpow_eq_tsum (by simp), lp.norm_rpow_eq_tsum (by simp)]
  refine tsum_congr fun p ↦ ?_
  simp

section FiniteHorizon

/-- Underlying linear map for the finite-horizon operator $A_N$ sending
$x \in \mathrm{FinScalar}\,N$ to $(p \mapsto \sum_{q : p + q \le N} x_q \vec{a}_{p+q})$. -/
noncomputable def finShiftLinear (N : ℕ) (a : ℕ → SeqL2) : FinScalar N →ₗ[ℂ] FinSpace N where
  toFun x := WithLp.toLp 2 fun p : Fin (N + 1) ↦
    ∑ q : Fin (N + 1), if p.1 + q.1 ≤ N then x.ofLp q • a (p.1 + q.1) else 0
  map_add' x y := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, ite_add_zero,
      Finset.sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum, smul_ite, smul_zero]

/-- The finite-horizon Hankel-type vector operator $A_N : \mathrm{FinScalar}\,N \toL[\mathbb{C}]
\mathrm{FinSpace}\,N$ with vector columns $A_N(p, q) = \vec{a}_{p+q}$ for $p + q \le N$ and $0$
otherwise. -/
noncomputable def finShiftOp (N : ℕ) (a : ℕ → SeqL2) : FinScalar N →L[ℂ] FinSpace N :=
  (finShiftLinear N a).mkContinuous
    (Real.sqrt (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖a (p.1 + q.1)‖ ^ 2))
    fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        PiLp.norm_sq_eq_of_L2]
      simp only [finShiftLinear, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      calc
        ∑ p : Fin (N + 1),
            ‖∑ q : Fin (N + 1), if p.1 + q.1 ≤ N then x.ofLp q • a (p.1 + q.1) else 0‖ ^ 2
          ≤ ∑ p : Fin (N + 1),
              (∑ q : Fin (N + 1),
                ‖if p.1 + q.1 ≤ N then x.ofLp q • a (p.1 + q.1) else 0‖) ^ 2 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
              exact norm_sum_le _ _)
        _ ≤ ∑ p : Fin (N + 1),
              (∑ q : Fin (N + 1), ‖a (p.1 + q.1)‖ ^ 2) *
                (∑ q : Fin (N + 1), ‖x.ofLp q‖ ^ 2) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
              (fun q ↦ if p.1 + q.1 ≤ N then ‖a (p.1 + q.1)‖ else 0)
              (fun q ↦ ‖x.ofLp q‖)
            refine le_trans ?_ (le_trans hcs ?_)
            · refine sq_le_sq.mpr ?_
              have hnonneg : 0 ≤ ∑ q : Fin (N + 1),
                  (if p.1 + q.1 ≤ N then ‖a (p.1 + q.1)‖ else 0) * ‖x.ofLp q‖ :=
                Finset.sum_nonneg fun _ _ ↦
                  mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
                abs_of_nonneg hnonneg]
              refine Finset.sum_le_sum fun q _ ↦ ?_
              split_ifs <;> simp [norm_smul, mul_comm]
            · gcongr with q _
              split_ifs <;> simp
        _ = (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖a (p.1 + q.1)‖ ^ 2) * ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]

lemma finShiftOp_apply (N : ℕ) (a : ℕ → SeqL2) (x : FinScalar N) (p : Fin (N + 1)) :
    (finShiftOp N a x).ofLp p =
      ∑ q : Fin (N + 1), if p.1 + q.1 ≤ N then x.ofLp q • a (p.1 + q.1) else 0 :=
  rfl

/-- Explicit formula for the adjoint $A_N^* : \mathrm{FinSpace}\,N \toL[\mathbb{C}]
\mathrm{FinScalar}\,N$. -/
lemma finShiftOp_adjoint_apply (N : ℕ) (a : ℕ → SeqL2) (y : FinSpace N) (q : Fin (N + 1)) :
    ((finShiftOp N a).adjoint y).ofLp q =
      ∑ p : Fin (N + 1), if p.1 + q.1 ≤ N then ⟪a (p.1 + q.1), y.ofLp p⟫_ℂ else 0 := by
  let z : FinScalar N := WithLp.toLp 2 fun q' : Fin (N + 1) ↦
    ∑ p : Fin (N + 1), if p.1 + q'.1 ≤ N then ⟪a (p.1 + q'.1), y.ofLp p⟫_ℂ else 0
  suffices h : (finShiftOp N a).adjoint y = z by rw [h]
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [adjoint_inner_right]
  simp only [PiLp.inner_apply, finShiftOp_apply, z, RCLike.inner_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  split_ifs with h
  · rw [inner_smul_left]
  · simp

/-- The finite-horizon self-adjoint compact positive block kernel operator $Q_N = A_N A_N^*$
on $\mathrm{FinSpace}\,N$. -/
noncomputable def finKernelOp (N : ℕ) (a : ℕ → SeqL2) : FinSpace N →L[ℂ] FinSpace N :=
  (finShiftOp N a).comp (finShiftOp N a).adjoint

lemma finKernelOp_def (N : ℕ) (a : ℕ → SeqL2) :
    finKernelOp N a = (finShiftOp N a).comp (finShiftOp N a).adjoint := rfl

lemma isSelfAdjoint_finKernelOp (N : ℕ) (a : ℕ → SeqL2) : IsSelfAdjoint (finKernelOp N a) := by
  rw [IsSelfAdjoint, finKernelOp, star_eq_adjoint, adjoint_comp, adjoint_adjoint]

lemma re_inner_finKernelOp_nonneg (N : ℕ) (a : ℕ → SeqL2) (y : FinSpace N) :
    0 ≤ (⟪finKernelOp N a y, y⟫_ℂ).re := by
  rw [finKernelOp, comp_apply, ← adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg ‖(finShiftOp N a).adjoint y‖

lemma norm_finShiftOp_sq (N : ℕ) (a : ℕ → SeqL2) : ‖finShiftOp N a‖ ^ 2 = ‖finKernelOp N a‖ := by
  have h1 : ‖(finShiftOp N a).adjoint‖ = ‖finShiftOp N a‖ := LinearIsometryEquiv.norm_map _ _
  have h2 : (finShiftOp N a).comp (finShiftOp N a).adjoint =
      (finShiftOp N a).adjoint.adjoint.comp (finShiftOp N a).adjoint := by
    rw [adjoint_adjoint]
  rw [finKernelOp, h2, norm_adjoint_comp_self, h1, sq]

/-- Block-matrix entry formula for $Q_N$ matching equation `(7)`:
$$\langle e_{p, k}, Q_N e_{q, n} \rangle =
  \sum_{s=0}^{\min(N-p, N-q)} a_{k, s+p} \overline{a_{n, s+q}}.$$ -/
lemma inner_finKernelOp_basis (N : ℕ) (a : ℕ → SeqL2) (p q : Fin (N + 1)) (k n : ℕ) :
    ⟪(WithLp.toLp 2 (Pi.single p (stdSeqBasis k)) : FinSpace N),
      finKernelOp N a
        (WithLp.toLp 2 (Pi.single q (stdSeqBasis n)) : FinSpace N)⟫_ℂ =
      ∑ s ∈ Finset.range (min (N - p.1) (N - q.1) + 1),
        a (s + p.1) k * star (a (s + q.1) n) := by
  rw [finKernelOp, comp_apply]
  refine (inner_conj_symm _ _).symm.trans ?_
  refine (congrArg (starRingEnd ℂ)
    ((finShiftOp N a).adjoint_inner_right
      ((finShiftOp N a).adjoint (WithLp.toLp 2 (Pi.single q (stdSeqBasis n)) : FinSpace N))
      (WithLp.toLp 2 (Pi.single p (stdSeqBasis k)) : FinSpace N)).symm).trans ?_
  refine (inner_conj_symm _ _).trans ?_
  rw [PiLp.inner_apply]
  have hadj (y : FinSpace N) (r : Fin (N + 1)) :
      ((finShiftOp N a).adjoint y).ofLp r =
        ∑ u : Fin (N + 1), if u.1 + r.1 ≤ N then ⟪a (u.1 + r.1), y.ofLp u⟫_ℂ else 0 :=
    finShiftOp_adjoint_apply N a y r
  simp_rw [hadj]
  have hsum_single (z : Fin (N + 1)) (m : ℕ) (r : Fin (N + 1)) :
      (∑ u : Fin (N + 1), if u.1 + r.1 ≤ N then
          ⟪a (u.1 + r.1), (Pi.single z (stdSeqBasis m) : Fin (N + 1) → SeqL2) u⟫_ℂ else 0) =
        if z.1 + r.1 ≤ N then star (a (z.1 + r.1) m) else 0 := by
    rw [Finset.sum_eq_single z]
    · split_ifs with h
      · rw [Pi.single_eq_same, stdSeqBasis_apply, lp.inner_single_right]
        simp
      · rfl
    · intro u _ huz
      simp [Pi.single_eq_of_ne huz]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  simp_rw [hsum_single]
  have hpair :
      (∑ r : Fin (N + 1),
          ⟪if p.1 + r.1 ≤ N then star (a (p.1 + r.1) k) else 0,
            if q.1 + r.1 ≤ N then star (a (q.1 + r.1) n) else 0⟫_ℂ) =
        ∑ r : Fin (N + 1),
          if r.1 ≤ min (N - p.1) (N - q.1) then
            a (r.1 + p.1) k * star (a (r.1 + q.1) n)
          else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff : p.1 + r.1 ≤ N ∧ q.1 + r.1 ≤ N ↔ r.1 ≤ min (N - p.1) (N - q.1) := by omega
    by_cases hp : p.1 + r.1 ≤ N <;> by_cases hq : q.1 + r.1 ≤ N
    · have hm : r.1 ≤ min (N - p.1) (N - q.1) := hiff.mp ⟨hp, hq⟩
      simp [hp, hq, hm, add_comm, mul_comm]
    · have hm : ¬ r.1 ≤ min (N - p.1) (N - q.1) := fun h ↦ hq (hiff.mpr h).2
      simp [hp, hq, hm]
    · have hm : ¬ r.1 ≤ min (N - p.1) (N - q.1) := fun h ↦ hp (hiff.mpr h).1
      simp [hp, hq, hm]
    · have hm : ¬ r.1 ≤ min (N - p.1) (N - q.1) := fun h ↦ hp (hiff.mpr h).1
      simp [hp, hq, hm]
  rw [hpair, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ ↦ r.1)
    (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    (fun r₁ _ r₂ _ h ↦ Fin.ext h)
    (fun s hs ↦ by
      have hs' : s ≤ min (N - p.1) (N - q.1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsN : s < N + 1 := by omega
      exact ⟨⟨s, hsN⟩, by simp; omega, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Quadratic form of $Q_N$ on `FinSpace N` expanded as a sum of squared norms over $r \le N$,
matching equation `(9)`. -/
lemma inner_finKernelOp_self (N : ℕ) (a : ℕ → SeqL2) (g : FinSpace N) :
    (⟪finKernelOp N a (starFin g), starFin g⟫_ℂ).re =
      ∑ r ∈ Finset.range (N + 1),
        ‖∑ p : Fin (N + 1),
          if p.1 + r ≤ N then ⟪starSeq (a (p.1 + r)), g.ofLp p⟫_ℂ else 0‖ ^ 2 := by
  rw [finKernelOp, comp_apply, ← adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_bij (fun q _ ↦ q.1)
    (fun q _ ↦ Finset.mem_range.mpr q.2)
    (fun q₁ _ q₂ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
    (fun q _ ↦ ?_)
  rw [finShiftOp_adjoint_apply]
  congr 1
  have hconj :
      (∑ p : Fin (N + 1),
        if p.1 + q.1 ≤ N then ⟪a (p.1 + q.1), (starFin g).ofLp p⟫_ℂ else 0) =
      star (∑ p : Fin (N + 1),
        if p.1 + q.1 ≤ N then ⟪starSeq (a (p.1 + q.1)), g.ofLp p⟫_ℂ else 0) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rw [starFin_apply, ← starSeq_starSeq (a (p.1 + q.1)), inner_starSeq,
        starSeq_starSeq, ← inner_conj_symm]
      rfl
    · simp
  rw [hconj, norm_star]

/-- Index-reversal equivalence $p \mapsto N - p$ on $\mathrm{Fin}(N + 1)$. -/
def finRevEquiv (N : ℕ) : Fin (N + 1) ≃ Fin (N + 1) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

lemma finRevEquiv_def (N : ℕ) (p : Fin (N + 1)) : finRevEquiv N p = Fin.rev p := rfl

/-- Isometric coordinate reversal on $\ell_2(\mathrm{Fin}(N + 1); \ell_2(\mathbb{N}))$. -/
noncomputable def revFinSpace (N : ℕ) : FinSpace N ≃ₗᵢ[ℂ] FinSpace N where
  toFun x := WithLp.toLp 2 (fun p ↦ x.ofLp (Fin.rev p))
  invFun x := WithLp.toLp 2 (fun p ↦ x.ofLp (Fin.rev p))
  left_inv x := by apply PiLp.ext; intro p; simp
  right_inv x := by apply PiLp.ext; intro p; simp
  map_add' x y := by apply PiLp.ext; intro p; simp
  map_smul' c x := by apply PiLp.ext; intro p; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    exact Equiv.sum_comp (finRevEquiv N) (fun p ↦ ‖x.ofLp p‖ ^ 2)

/-- The corrected index-reversed block operator $D_N$ on `FinSpace N` with upper limit
$\min(p, q)$:
$$D_N(p, q) y_q = \sum_{s=0}^{\min(p, q)} \langle \vec{a}_{N - q + s}, y_q \rangle
\vec{a}_{N - p + s}.$$ -/
noncomputable def finFlipKernelOp (N : ℕ) (a : ℕ → SeqL2) : FinSpace N →L[ℂ] FinSpace N :=
  (revFinSpace N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((finKernelOp N a).comp (revFinSpace N).toContinuousLinearEquiv.toContinuousLinearMap)

lemma finFlipKernelOp_inner_eq_finKernelOp (N : ℕ) (a : ℕ → SeqL2) (x y : FinSpace N) :
    ⟪WithLp.toLp 2 (fun p ↦ x.ofLp (Fin.rev p)),
      finFlipKernelOp N a (WithLp.toLp 2 (fun q ↦ y.ofLp (Fin.rev q)))⟫_ℂ =
      ⟪x, finKernelOp N a y⟫_ℂ := by
  have hx : WithLp.toLp 2 (fun p ↦ x.ofLp (Fin.rev p)) = revFinSpace N x := rfl
  have hy : WithLp.toLp 2 (fun q ↦ y.ofLp (Fin.rev q)) = revFinSpace N y := rfl
  rw [hx, hy]
  change ⟪revFinSpace N x,
    (revFinSpace N).symm (finKernelOp N a (revFinSpace N (revFinSpace N y)))⟫_ℂ = _
  have h1 : revFinSpace N (revFinSpace N y) = y := (revFinSpace N).symm_apply_apply y
  rw [h1]
  exact (revFinSpace N).inner_map_map x (finKernelOp N a y)

lemma norm_finFlipKernelOp (N : ℕ) (a : ℕ → SeqL2) : ‖finFlipKernelOp N a‖ = ‖finKernelOp N a‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    calc
      ‖finFlipKernelOp N a y‖
        = ‖finKernelOp N a (revFinSpace N y)‖ := by
          change ‖(revFinSpace N).symm (finKernelOp N a (revFinSpace N y))‖ = _
          exact (revFinSpace N).symm.norm_map _
      _ ≤ ‖finKernelOp N a‖ * ‖revFinSpace N y‖ := le_opNorm _ _
      _ = ‖finKernelOp N a‖ * ‖y‖ := by rw [(revFinSpace N).norm_map]
  · refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hrev : finKernelOp N a y =
        (revFinSpace N).symm (finFlipKernelOp N a (revFinSpace N y)) := by
      change finKernelOp N a y =
        (revFinSpace N).symm
          ((revFinSpace N).symm (finKernelOp N a (revFinSpace N (revFinSpace N y))))
      have h1 : revFinSpace N (revFinSpace N y) = y := (revFinSpace N).symm_apply_apply y
      have h2 : (revFinSpace N).symm ((revFinSpace N).symm (finKernelOp N a y)) =
          finKernelOp N a y := (revFinSpace N).apply_symm_apply _
      rw [h1, h2]
    calc
      ‖finKernelOp N a y‖ = ‖finFlipKernelOp N a (revFinSpace N y)‖ := by
        rw [hrev, (revFinSpace N).symm.norm_map]
      _ ≤ ‖finFlipKernelOp N a‖ * ‖revFinSpace N y‖ := le_opNorm _ _
      _ = ‖finFlipKernelOp N a‖ * ‖y‖ := by rw [(revFinSpace N).norm_map]

end FiniteHorizon

section SpectralAttainment

/-- Any compact self-adjoint positive operator $Q$ on a nontrivial complex Hilbert space $E$
possesses a unit eigenvector with eigenvalue $\|Q\|$. -/
theorem exists_unit_eigenvector_of_isCompact_isSelfAdjoint_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {Q : E →L[ℂ] E} (hc : IsCompactOperator Q) (hsa : IsSelfAdjoint Q)
    (hpos : ∀ x : E, 0 ≤ (⟪Q x, x⟫_ℂ).re) :
    ∃ x : E, ‖x‖ = 1 ∧ Q x = (‖Q‖ : ℂ) • x := by
  by_cases hQ0 : Q = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · simp [hQ0]
  have hnorm_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hmem_spec : (‖Q‖ : ℂ) ∈ spectrum ℂ Q := by
    intro hres
    have hres' : algebraMap ℝ ℂ ‖Q‖ ∈ resolventSet ℂ Q := by
      simpa using hres
    obtain ⟨ε, hε, hbound⟩ := Q.rayleighQuotient_le_of_norm_mem_resolventSet hres'
    have hray_eq (x : E) : |Q.rayleighQuotient x| = Q.rayleighQuotient x := by
      rw [abs_of_nonneg]
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      exact div_nonneg (hpos x) (sq_nonneg _)
    have hsup : ‖Q‖ ≤ ‖Q‖ - ε := by
      calc
        ‖Q‖ = ⨆ x, |Q.rayleighQuotient x| := Q.norm_eq_iSup_rayleighQuotient hsa.isSymmetric
        _ ≤ ‖Q‖ - ε := ciSup_le fun x ↦ by rw [hray_eq]; exact hbound x
    linarith
  have heig : Module.End.HasEigenvalue (Q : Module.End ℂ E) (‖Q‖ : ℂ) :=
    (hc.hasEigenvalue_iff_mem_spectrum (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')).mpr
      hmem_spec
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · have hv_eq : Q v = (‖Q‖ : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hsmul : (‖v‖⁻¹ : ℝ) • v = ((‖v‖⁻¹ : ℝ) : ℂ) • v :=
      (IsScalarTower.algebraMap_smul ℂ (‖v‖⁻¹) v).symm
    rw [hsmul, map_smul, hv_eq, smul_comm]

end SpectralAttainment

end Papers.arxiv_2510_14033
