module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan-Hung Kuan, Jr-Shin Li, "EBIF: Exact
   Bilinearization Iterative Form for Control-Affine Nonlinear Systems", arXiv:2512.17036v1,
   https://arxiv.org/abs/2512.17036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17036.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# EBIF-Enabled Reachability Analysis

This module formalizes the reachability results from Section IV and the Appendix of Kuan and Li
(`arXiv:2512.17036`):

1. **Brockett's matrix reachability theorem** (`lemma:brockettreachability`): proved completely
   from first principles under standard Lean axioms, characterizing reachable states of the matrix
   ODE $\dot{\Phi}(t) = \bigl(A + \sum_{i=1}^m u_i(t) B_i\bigr)\Phi(t)$ under the abelian
   iterated-adjoint condition $[\mathrm{ad}_A^k B_i, B_j] = 0$.
2. **Reachable sets of exactly bilinearizable systems** (`thm:reachableset`): unconditional
   forward inclusion, exact equality under completeness of trajectories, global trajectory
   existence and exact equality whenever $\Psi(\mathbb{R}^n)$ is closed, and a counterexample
   showing that without completeness or closedness of $\Psi(\mathbb{R}^n)$ the exponential product
   $e^{AT} e^H \Psi(x_0)$ can exit $\Psi(\mathbb{R}^n)$.

## Source correspondence

- Appendix Lemma `lemma:brockettreachability`: `iteratedAd`, `brockettSubspace`,
  `HasAbelianAdCondition`, `brockett_matrix_reachability`.
- Lemma 1 (`thm:reachableset`): `reachableSet`, `trajectory_eq_leftInverse_comp`,
  `reachableSet_subset`, `reachableSet_eq_of_complete`, `exists_trajectory_of_isClosed_range`,
  `reachableSet_eq_of_isClosed_range`, and erratum counterexample `reachableset_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2512_17036

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology NNReal
open Set Filter MeasureTheory

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Brockett's Matrix Reachability Theorem (`lemma:brockettreachability`) -/

/-- The $k$-fold iterated adjoint operator $\mathrm{ad}_A^k B$ on $r \times r$ real matrices,
where $\mathrm{ad}_A X = [A, X] = AX - XA$. -/
def iteratedAd {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (k : ℕ)
    (B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ((LieAlgebra.ad ℝ (Matrix (Fin r) (Fin r) ℝ) A) ^ k) B

@[simp]
theorem iteratedAd_zero {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) :
    iteratedAd A 0 B = B :=
  rfl

@[simp]
theorem iteratedAd_succ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (k : ℕ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    iteratedAd A (k + 1) B = ⁅A, iteratedAd A k B⁆ := by
  simp only [iteratedAd, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]

/-- The Brockett Lie subspace
$\mathfrak{h} = \mathrm{span}\{\mathrm{ad}_A^k B_i : 1 \le i \le m,\; 0 \le k < r^2\}$
associated with a bilinear system $\Sigma_b$. -/
def brockettSubspace {r m : ℕ} (bsys : BilinearSystem r m) :
    Submodule ℝ (Matrix (Fin r) (Fin r) ℝ) :=
  Submodule.span ℝ
    {M | ∃ (i : Fin m) (k : ℕ), k < r ^ 2 ∧ M = iteratedAd bsys.A k (bsys.B i)}

theorem brockettSubspace_def {r m : ℕ} (bsys : BilinearSystem r m) :
    brockettSubspace bsys =
      Submodule.span ℝ
        {M | ∃ (i : Fin m) (k : ℕ), k < r ^ 2 ∧ M = iteratedAd bsys.A k (bsys.B i)} :=
  rfl

/-- Brockett's abelian iterated-adjoint condition $[\mathrm{ad}_A^k B_i, B_j] = 0$ for all
$i, j \in \{1, \dots, m\}$ and $0 \le k < r^2$. -/
def HasAbelianAdCondition {r m : ℕ} (bsys : BilinearSystem r m) : Prop :=
  ∀ (i j : Fin m) (k : ℕ), k < r ^ 2 → ⁅iteratedAd bsys.A k (bsys.B i), bsys.B j⁆ = 0

theorem hasAbelianAdCondition_def {r m : ℕ} (bsys : BilinearSystem r m) :
    HasAbelianAdCondition bsys =
      ∀ (i j : Fin m) (k : ℕ), k < r ^ 2 → ⁅iteratedAd bsys.A k (bsys.B i), bsys.B j⁆ = 0 :=
  rfl

private theorem iteratedAd_mem_span_r_sq {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    iteratedAd A k B ∈
      Submodule.span ℝ {M | ∃ j : ℕ, j < r ^ 2 ∧ M = iteratedAd A j B} := by
  let V : ℕ → Submodule ℝ (Matrix (Fin r) (Fin r) ℝ) :=
    fun p ↦ Submodule.span ℝ {M | ∃ j : ℕ, j < p ∧ M = iteratedAd A j B}
  have hV_mono : ∀ {p q : ℕ}, p ≤ q → V p ≤ V q := fun hpq ↦
    Submodule.span_mono fun _ ⟨j, hj, hM⟩ ↦ ⟨j, lt_of_lt_of_le hj hpq, hM⟩
  have hmem_succ : ∀ p : ℕ, iteratedAd A p B ∈ V (p + 1) := fun p ↦
    Submodule.subset_span ⟨p, Nat.lt_succ_self p, rfl⟩
  have hex : ∃ p ≤ r ^ 2, iteratedAd A p B ∈ V p := by
    by_contra h
    push Not at h
    have hstep : ∀ p ≤ r ^ 2, p ≤ Module.finrank ℝ (V p) := by
      intro p hp
      induction p with
      | zero => exact Nat.zero_le _
      | succ p ih =>
        have hlt : V p < V (p + 1) :=
          lt_of_le_of_ne (hV_mono (Nat.le_succ p)) fun heq ↦
            h p (Nat.le_of_succ_le hp) (heq ▸ hmem_succ p)
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt (ih (Nat.le_of_succ_le hp)) (Submodule.finrank_lt_finrank_of_lt hlt))
    have hfin_mat : Module.finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r ^ 2 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    have heq_fin :
        Module.finrank ℝ (V (r ^ 2)) = Module.finrank ℝ (Matrix (Fin r) (Fin r) ℝ) :=
      le_antisymm (Submodule.finrank_le _) (hfin_mat.symm ▸ hstep (r ^ 2) le_rfl)
    exact h (r ^ 2) le_rfl (Submodule.eq_top_of_finrank_eq heq_fin ▸ Submodule.mem_top)
  obtain ⟨p, hp_le, hp_mem⟩ := hex
  have hinv : ∀ X ∈ V p, ⁅A, X⁆ ∈ V p := by
    intro X hX
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [lie_add]; exact (V p).add_mem hx hy) (fun c x _ hx ↦ by
      rw [lie_smul]; exact (V p).smul_mem c hx) hX
    rintro _ ⟨j, hj, rfl⟩
    rw [← iteratedAd_succ]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt | heq
    · exact Submodule.subset_span ⟨j + 1, hlt, rfl⟩
    · exact heq ▸ hp_mem
  have hall : ∀ n : ℕ, iteratedAd A n B ∈ V p := by
    intro n
    induction n with
    | zero =>
      rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · simpa using hp_mem
      · exact Submodule.subset_span ⟨0, hp_pos, rfl⟩
    | succ n ih => rw [iteratedAd_succ]; exact hinv _ ih
  exact hV_mono hp_le (hall k)

/-- **Cayley–Hamilton closure**: for every $k \in \mathbb{N}$ and $i \in \mathrm{Fin}\, m$,
$\mathrm{ad}_A^k B_i \in \mathfrak{h}$. -/
theorem iteratedAd_mem_brockettSubspace {r m : ℕ} (bsys : BilinearSystem r m)
    (i : Fin m) (k : ℕ) :
    iteratedAd bsys.A k (bsys.B i) ∈ brockettSubspace bsys := by
  have hle :
      Submodule.span ℝ {M | ∃ j : ℕ, j < r ^ 2 ∧ M = iteratedAd bsys.A j (bsys.B i)} ≤
        brockettSubspace bsys :=
    Submodule.span_mono (by rintro _ ⟨j, hj, hM⟩; exact ⟨i, j, hj, hM⟩)
  exact hle (iteratedAd_mem_span_r_sq bsys.A (bsys.B i) k)

/-- The Brockett subspace $\mathfrak{h}$ is invariant under $\mathrm{ad}_A$. -/
theorem lie_mem_brockettSubspace {r m : ℕ} (bsys : BilinearSystem r m)
    {X : Matrix (Fin r) (Fin r) ℝ} (hX : X ∈ brockettSubspace bsys) :
    ⁅bsys.A, X⁆ ∈ brockettSubspace bsys := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [lie_add]; exact (brockettSubspace bsys).add_mem hx hy)
    (fun c x _ hx ↦ by rw [lie_smul]; exact (brockettSubspace bsys).smul_mem c hx) hX
  rintro _ ⟨i, k, _, rfl⟩
  rw [← iteratedAd_succ]
  exact iteratedAd_mem_brockettSubspace bsys i (k + 1)

/-- Under `HasAbelianAdCondition`, any two elements of `brockettSubspace bsys` have vanishing Lie
bracket. -/
theorem lie_eq_zero_of_mem_brockettSubspace {r m : ℕ} {bsys : BilinearSystem r m}
    (hAb : HasAbelianAdCondition bsys) {X Y : Matrix (Fin r) (Fin r) ℝ}
    (hX : X ∈ brockettSubspace bsys) (hY : Y ∈ brockettSubspace bsys) :
    ⁅X, Y⁆ = 0 := by
  have hgenB : ∀ Z ∈ brockettSubspace bsys, ∀ j : Fin m, ⁅Z, bsys.B j⁆ = 0 := by
    intro Z hZ j
    refine Submodule.span_induction (fun _ ⟨i, k, hk, hM⟩ ↦ hM ▸ hAb i j k hk) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [add_lie, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_lie, hx, smul_zero]) hZ
  have hiter : ∀ (l k : ℕ) (i j : Fin m),
      ⁅iteratedAd bsys.A k (bsys.B i), iteratedAd bsys.A l (bsys.B j)⁆ = 0 := by
    intro l
    induction l with
    | zero => exact fun k i j ↦ hgenB _ (iteratedAd_mem_brockettSubspace bsys i k) j
    | succ l ih =>
      intro k i j
      rw [iteratedAd_succ]
      have hjac :=
        leibniz_lie bsys.A (iteratedAd bsys.A k (bsys.B i)) (iteratedAd bsys.A l (bsys.B j))
      rw [ih k i j, lie_zero, ← iteratedAd_succ, ih (k + 1) i j, zero_add] at hjac
      exact hjac.symm
  have hgenX : ∀ Z ∈ brockettSubspace bsys, ∀ (j : Fin m) (l : ℕ),
      ⁅Z, iteratedAd bsys.A l (bsys.B j)⁆ = 0 := by
    intro Z hZ j l
    refine Submodule.span_induction (fun _ ⟨i, k, _, hM⟩ ↦ hM ▸ hiter l k i j) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [add_lie, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_lie, hx, smul_zero]) hZ
  refine Submodule.span_induction (fun _ ⟨j, l, _, hM⟩ ↦ hM ▸ hgenX X hX j l) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [lie_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [lie_smul, hx, smul_zero]) hY

/-- Under `HasAbelianAdCondition`, `brockettSubspace bsys` is a commutative family of matrices. -/
theorem commute_of_mem_brockettSubspace {r m : ℕ} {bsys : BilinearSystem r m}
    (hAb : HasAbelianAdCondition bsys) {X Y : Matrix (Fin r) (Fin r) ℝ}
    (hX : X ∈ brockettSubspace bsys) (hY : Y ∈ brockettSubspace bsys) :
    Commute X Y := by
  have h0 : ⁅X, Y⁆ = 0 := lie_eq_zero_of_mem_brockettSubspace hAb hX hY
  rw [Ring.lie_def] at h0
  exact sub_eq_zero.mp h0

private noncomputable def adCLM {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (Matrix (Fin r) (Fin r) ℝ) A)

private theorem adCLM_pow_apply {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    (adCLM A ^ k) B = iteratedAd A k B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, iteratedAd_succ]
    rfl

private theorem exp_smul_mul_exp_neg_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right (-s)),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private theorem exp_neg_smul_mul_exp_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    NormedSpace.exp ((-s) • A) * NormedSpace.exp (s • A) = 1 := by
  simpa using exp_smul_mul_exp_neg_smul A (-s)

private theorem hasDerivAt_exp_neg_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • x))
      (-(NormedSpace.exp ((-u) • x) * x)) u := by
  have h := (hasDerivAt_exp_smul_const x (-u)).scomp u (hasDerivAt_neg u)
  simpa only [Function.comp_def, neg_one_smul] using h

private theorem hasDerivAt_exp_neg_smul' {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • x))
      (-(x * NormedSpace.exp ((-u) • x))) u := by
  have h := (hasDerivAt_exp_smul_const' x (-u)).scomp u (hasDerivAt_neg u)
  simpa only [Function.comp_def, neg_one_smul] using h

private theorem exp_neg_mul_mul_exp_eq_exp_ad {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    NormedSpace.exp ((-s) • A) * B * NormedSpace.exp (s • A) =
      NormedSpace.exp ((-s) • adCLM A) B := by
  let G : ℝ → Matrix (Fin r) (Fin r) ℝ := fun u ↦ NormedSpace.exp ((-u) • adCLM A) B
  have hG : ∀ u : ℝ, HasDerivAt G (-(adCLM A (G u))) u := by
    intro u
    let ev := ContinuousLinearMap.apply ℝ (Matrix (Fin r) (Fin r) ℝ) B
    have h := ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_neg_smul' (adCLM A) u)
    simpa only [G, ev, Function.comp_def, ContinuousLinearMap.apply_apply, map_neg,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h
  let H : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun u ↦ NormedSpace.exp (u • A) * G u * NormedSpace.exp ((-u) • A)
  have hH_deriv : ∀ u : ℝ, HasDerivAt H 0 u := by
    intro u
    have hE1 : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A))
        (NormedSpace.exp (u • A) * A) u := hasDerivAt_exp_smul_const A u
    have hmul := (hE1.mul (hG u)).mul (hasDerivAt_exp_neg_smul' A u)
    have hzero :
        ((NormedSpace.exp (u • A) * A) * G u + NormedSpace.exp (u • A) * -(adCLM A (G u))) *
            NormedSpace.exp ((-u) • A) +
          (NormedSpace.exp (u • A) * G u) * -(A * NormedSpace.exp ((-u) • A)) = 0 := by
      have had : adCLM A (G u) = A * G u - G u * A := rfl
      rw [had]; noncomm_ring
    exact hmul.congr_deriv hzero
  have hHs : NormedSpace.exp (s • A) * G s * NormedSpace.exp ((-s) • A) = B :=
    (is_const_of_deriv_eq_zero (fun u ↦ (hH_deriv u).differentiableAt)
      (fun u ↦ (hH_deriv u).deriv) s 0).trans (by simp [H, G, NormedSpace.exp_zero])
  calc
    NormedSpace.exp ((-s) • A) * B * NormedSpace.exp (s • A)
        = (NormedSpace.exp ((-s) • A) * NormedSpace.exp (s • A)) * G s *
            (NormedSpace.exp ((-s) • A) * NormedSpace.exp (s • A)) := by
              rw [← hHs]; noncomm_ring
    _ = G s := by rw [exp_neg_smul_mul_exp_smul, one_mul, mul_one]

/-- Conjugation of any control matrix $B_i$ by $e^{\pm s A}$ stays inside
`brockettSubspace bsys`. -/
theorem exp_neg_mul_B_mul_exp_mem_brockettSubspace {r m : ℕ} (bsys : BilinearSystem r m)
    (i : Fin m) (s : ℝ) :
    NormedSpace.exp ((-s) • bsys.A) * bsys.B i * NormedSpace.exp (s • bsys.A) ∈
      brockettSubspace bsys := by
  rw [exp_neg_mul_mul_exp_eq_exp_ad]
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-s) • adCLM bsys.A)
  let ev := ContinuousLinearMap.apply ℝ (Matrix (Fin r) (Fin r) ℝ) (bsys.B i)
  have hsum_ev := hsum.map ev.toLinearMap ev.continuous
  refine (Submodule.isClosed_of_finiteDimensional (brockettSubspace bsys)).mem_of_tendsto
    hsum_ev.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ (brockettSubspace bsys).sum_mem fun k _ ↦ ?_)
  change ev (((k.factorial : ℝ)⁻¹) • ((-s) • adCLM bsys.A) ^ k) ∈ brockettSubspace bsys
  have hterm :
      ev (((k.factorial : ℝ)⁻¹) • ((-s) • adCLM bsys.A) ^ k) =
        ((k.factorial : ℝ)⁻¹ * (-s) ^ k) • iteratedAd bsys.A k (bsys.B i) := by
    simp only [ev, ContinuousLinearMap.apply_apply, smul_apply, smul_pow, adCLM_pow_apply,
      smul_smul]
  rw [hterm]
  exact (brockettSubspace bsys).smul_mem _ (iteratedAd_mem_brockettSubspace bsys i k)

/-- Derivative of $t \mapsto \exp(H(t))$ when $H(\tau)$ commutes with $H(t)$ for all
$\tau \in s$. -/
theorem hasDerivWithinAt_exp_of_commute {r : ℕ}
    {H : ℝ → Matrix (Fin r) (Fin r) ℝ} {H' : Matrix (Fin r) (Fin r) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hH : HasDerivWithinAt H H' s t) (hcomm : ∀ τ ∈ s, Commute (H τ) (H t)) :
    HasDerivWithinAt (fun τ ↦ NormedSpace.exp (H τ)) (H' * NormedSpace.exp (H t)) s t := by
  have hg : HasDerivWithinAt (fun τ ↦ H τ - H t) H' s t := hH.sub_const (H t)
  have hexp0 :
      HasFDerivAt (NormedSpace.exp : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ)
        (1 : Matrix (Fin r) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ) (H t - H t) := by
    rw [sub_self]; exact hasFDerivAt_exp_zero
  have hcomp : HasDerivWithinAt (fun τ ↦ NormedSpace.exp (H τ - H t)) H' s t := by
    simpa only [Function.comp_def, one_apply_eq_self] using hexp0.comp_hasDerivWithinAt t hg
  refine (hcomp.mul_const (NormedSpace.exp (H t))).congr (fun τ hτ ↦ ?_)
    (by simp [NormedSpace.exp_zero])
  rw [← NormedSpace.exp_add_of_commute ((hcomm τ hτ).sub_left (Commute.refl (H t))),
    sub_add_cancel]

private noncomputable def brockettKernel {r m : ℕ} (bsys : BilinearSystem r m) (i : Fin m)
    (s : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  NormedSpace.exp ((-s) • bsys.A) * bsys.B i * NormedSpace.exp (s • bsys.A)

private theorem continuous_brockettKernel {r m : ℕ} (bsys : BilinearSystem r m) (i : Fin m) :
    Continuous (brockettKernel bsys i) :=
  (((differentiable_exp_smul_const (𝕂 := ℝ) bsys.A).continuous.comp continuous_neg).mul
    continuous_const).mul (differentiable_exp_smul_const (𝕂 := ℝ) bsys.A).continuous

private theorem brockettIntegral_props {r m : ℕ} (bsys : BilinearSystem r m)
    {T : ℝ} {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun s ↦ ∑ i : Fin m, u s i • brockettKernel bsys i s
    let H : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, M s
    (∀ s : ℝ, M s ∈ brockettSubspace bsys) ∧
      (∀ t ∈ Icc 0 T, H t ∈ brockettSubspace bsys) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt H (M t) (Icc 0 T) t) := by
  intro M H
  have hM_mem : ∀ s : ℝ, M s ∈ brockettSubspace bsys := fun s ↦
    (brockettSubspace bsys).sum_mem fun i _ ↦
      (brockettSubspace bsys).smul_mem _ (exp_neg_mul_B_mul_exp_mem_brockettSubspace bsys i s)
  have hM_cont : ContinuousOn M (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp_continuousOn hu).smul
        (continuous_brockettKernel bsys i).continuousOn
  refine ⟨hM_mem, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let V := brockettSubspace bsys
    let Msub : ℝ → V := fun s ↦ ⟨M s, hM_mem s⟩
    have hMsub_cont : ContinuousOn Msub (Icc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hM_cont) _)
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hcomm := V.subtypeL.intervalIntegral_comp_comm
      ((hMsub_cont.mono hsub).intervalIntegrable (μ := volume))
    have heq : H t = (∫ s in (0 : ℝ)..t, Msub s : V) := hcomm
    rw [heq]; exact (∫ s in (0 : ℝ)..t, Msub s : V).2
  · have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hM_cont.mono hsub).intervalIntegrable (μ := volume))
      (hM_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hM_cont t ht)

private theorem exists_fundamentalMatrix_of_hasAbelianAdCondition {r m : ℕ}
    (bsys : BilinearSystem r m) (hAb : HasAbelianAdCondition bsys)
    {T : ℝ} {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun s ↦ ∑ i : Fin m, u s i • brockettKernel bsys i s
    let H : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, M s
    let Φ : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun t ↦ NormedSpace.exp (t • bsys.A) * NormedSpace.exp (H t)
    (∀ t ∈ Icc 0 T, H t ∈ brockettSubspace bsys) ∧
      Φ 0 = 1 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ
        ((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t) (Icc 0 T) t := by
  intro M H Φ
  obtain ⟨_, hH_mem, hH_deriv⟩ := brockettIntegral_props bsys hu
  refine ⟨hH_mem, by simp [Φ, H, NormedSpace.exp_zero], fun t ht ↦ ?_⟩
  have hE : HasDerivWithinAt (fun τ : ℝ ↦ NormedSpace.exp (τ • bsys.A))
      (bsys.A * NormedSpace.exp (t • bsys.A)) (Icc 0 T) t :=
    (hasDerivAt_exp_smul_const' bsys.A t).hasDerivWithinAt
  have hexpH : HasDerivWithinAt (fun τ : ℝ ↦ NormedSpace.exp (H τ))
      (M t * NormedSpace.exp (H t)) (Icc 0 T) t :=
    hasDerivWithinAt_exp_of_commute (hH_deriv t ht) fun τ hτ ↦
      commute_of_mem_brockettSubspace hAb (hH_mem τ hτ) (hH_mem t ht)
  have hconj :
      NormedSpace.exp (t • bsys.A) * M t =
        (∑ i : Fin m, u t i • bsys.B i) * NormedSpace.exp (t • bsys.A) := by
    simp only [M, brockettKernel, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    calc
      NormedSpace.exp (t • bsys.A) *
          (NormedSpace.exp ((-t) • bsys.A) * bsys.B i * NormedSpace.exp (t • bsys.A))
          = (NormedSpace.exp (t • bsys.A) * NormedSpace.exp ((-t) • bsys.A)) *
              bsys.B i * NormedSpace.exp (t • bsys.A) := by noncomm_ring
      _ = bsys.B i * NormedSpace.exp (t • bsys.A) := by rw [exp_smul_mul_exp_neg_smul, one_mul]
  have hrhs :
      bsys.A * NormedSpace.exp (t • bsys.A) * NormedSpace.exp (H t) +
          NormedSpace.exp (t • bsys.A) * (M t * NormedSpace.exp (H t)) =
        (bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t := by
    calc
      bsys.A * NormedSpace.exp (t • bsys.A) * NormedSpace.exp (H t) +
          NormedSpace.exp (t • bsys.A) * (M t * NormedSpace.exp (H t))
          = bsys.A * Φ t + (NormedSpace.exp (t • bsys.A) * M t) * NormedSpace.exp (H t) := by
              noncomm_ring
      _ = bsys.A * Φ t +
            ((∑ i : Fin m, u t i • bsys.B i) * NormedSpace.exp (t • bsys.A)) *
              NormedSpace.exp (H t) := by rw [hconj]
      _ = (bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t := by noncomm_ring
  have hprod := hE.mul hexpH
  rwa [hrhs] at hprod

private def frobInner {r : ℕ} (X Y : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ a : Fin r, ∑ b : Fin r, X a b * Y a b

private noncomputable def frobInnerCLM {r : ℕ} (W : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ frobInner W X
      map_add' := fun X Y ↦ by simp [frobInner, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [frobInner, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring }

private theorem frobInner_self_eq_zero_iff {r : ℕ} (W : Matrix (Fin r) (Fin r) ℝ) :
    frobInner W W = 0 ↔ W = 0 := by
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (W a b)).mp h
    ext a b
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_self_nonneg (W a b)).mp (h1 a (Finset.mem_univ a)) b (Finset.mem_univ b))
  · rintro rfl; simp [frobInner]

private theorem frobInner_iteratedAd_eq_zero_of_vanish {r : ℕ}
    (A B W : Matrix (Fin r) (Fin r) ℝ) {T : ℝ} (hT : 0 < T)
    (h0 : ∀ s ∈ Icc (0 : ℝ) T,
      frobInner W (NormedSpace.exp ((-s) • A) * B * NormedSpace.exp (s • A)) = 0)
    (k : ℕ) :
    frobInner W (iteratedAd A k B) = 0 := by
  let ψ : ℕ → ℝ → ℝ :=
    fun n s ↦ (-1 : ℝ) ^ n * frobInnerCLM W (NormedSpace.exp ((-s) • adCLM A) (iteratedAd A n B))
  have hψ_deriv : ∀ n (s : ℝ), HasDerivAt (ψ n) (ψ (n + 1) s) s := by
    intro n s
    let ev := ContinuousLinearMap.apply ℝ (Matrix (Fin r) (Fin r) ℝ) (iteratedAd A n B)
    have h2 :
        HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • adCLM A) (iteratedAd A n B))
          (-(NormedSpace.exp ((-s) • adCLM A) (iteratedAd A (n + 1) B))) s := by
      have h := ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_neg_smul (adCLM A) s)
      simpa only [ev, Function.comp_def, ContinuousLinearMap.apply_apply, map_neg,
        mul_apply_eq_comp, ContinuousLinearMap.comp_apply, adCLM,
        LinearMap.coe_toContinuousLinearMap', LieAlgebra.ad_apply, iteratedAd_succ] using h
    have h4 := ((frobInnerCLM W).hasFDerivAt.comp_hasDerivAt s h2).const_mul ((-1 : ℝ) ^ n)
    have hrhs :
        (-1 : ℝ) ^ n *
            frobInnerCLM W (-(NormedSpace.exp ((-s) • adCLM A) (iteratedAd A (n + 1) B))) =
          ψ (n + 1) s := by
      simp only [ψ, map_neg, pow_succ]; ring
    rwa [hrhs] at h4
  have hall : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ψ n s = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [ψ, pow_zero, one_mul, iteratedAd_zero]
      change frobInner W (NormedSpace.exp ((-s) • adCLM A) B) = 0
      rw [← exp_neg_mul_mul_exp_eq_exp_ad]
      exact h0 s hs
    | succ n ih =>
      intro s hs
      have hd1 : HasDerivWithinAt (ψ n) (ψ (n + 1) s) (Icc 0 T) s :=
        (hψ_deriv n s).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (ψ n) 0 (Icc 0 T) s :=
        (hasDerivWithinAt_const s (Icc 0 T) (0 : ℝ)).congr (fun τ hτ ↦ ih τ hτ) (ih s hs)
      have hu := uniqueDiffOn_Icc hT s hs
      exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)
  have hk0 : ψ k 0 = 0 := hall k 0 (left_mem_Icc.mpr hT.le)
  simp only [ψ, neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, frobInnerCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, mul_eq_zero] at hk0
  exact hk0.resolve_left (pow_ne_zero k (by norm_num))

private theorem exists_control_integral_eq {r m : ℕ} (bsys : BilinearSystem r m)
    {T : ℝ} (hT : 0 < T) {H : Matrix (Fin r) (Fin r) ℝ} (hH : H ∈ brockettSubspace bsys) :
    ∃ u : ℝ → Fin m → ℝ, Continuous u ∧
      (∫ s in (0 : ℝ)..T, ∑ i : Fin m, u s i • brockettKernel bsys i s) = H := by
  let V := brockettSubspace bsys
  let Ksub : Fin m → ℝ → V :=
    fun i s ↦ ⟨brockettKernel bsys i s, exp_neg_mul_B_mul_exp_mem_brockettSubspace bsys i s⟩
  have hKsub_cont : ∀ i : Fin m, Continuous (Ksub i) := fun i ↦
    Continuous.subtype_mk (continuous_brockettKernel bsys i) _
  let uOf : V → ℝ → Fin m → ℝ := fun W s i ↦ frobInner W.1 (brockettKernel bsys i s)
  have huOf_cont : ∀ W : V, Continuous (uOf W) := fun W ↦
    continuous_pi fun i ↦ (frobInnerCLM W.1).continuous.comp (continuous_brockettKernel bsys i)
  have hint : ∀ W : V,
      IntervalIntegrable (fun s ↦ ∑ i : Fin m, uOf W s i • Ksub i s) volume 0 T := fun W ↦
    (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (huOf_cont W)).smul (hKsub_cont i)).intervalIntegrable 0 T
  let Λ : V →ₗ[ℝ] V :=
    { toFun := fun W ↦ ∫ s in (0 : ℝ)..T, ∑ i : Fin m, uOf W s i • Ksub i s
      map_add' := fun W₁ W₂ ↦ by
        have hfun : (fun s ↦ ∑ i : Fin m, uOf (W₁ + W₂) s i • Ksub i s) =
            fun s ↦ (∑ i : Fin m, uOf W₁ s i • Ksub i s) +
              (∑ i : Fin m, uOf W₂ s i • Ksub i s) := by
          funext s; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← add_smul]; congr 1
          simp [uOf, frobInner, add_mul, Finset.sum_add_distrib]
        rw [hfun, intervalIntegral.integral_add (hint W₁) (hint W₂)]
      map_smul' := fun c W ↦ by
        have hfun : (fun s ↦ ∑ i : Fin m, uOf (c • W) s i • Ksub i s) =
            fun s ↦ c • ∑ i : Fin m, uOf W s i • Ksub i s := by
          funext s; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]; congr 1
          simp only [uOf, frobInner, Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hfun, intervalIntegral.integral_smul, RingHom.id_apply] }
  have hinj : Function.Injective Λ := by
    rw [injective_iff_map_eq_zero]
    intro W hW
    let φ : V →L[ℝ] ℝ := (frobInnerCLM W.1).comp V.subtypeL
    have hint_sq : (∫ s in (0 : ℝ)..T, ∑ i : Fin m, (uOf W s i) ^ 2) = 0 := by
      calc
        (∫ s in (0 : ℝ)..T, ∑ i : Fin m, (uOf W s i) ^ 2)
            = ∫ s in (0 : ℝ)..T, φ (∑ i : Fin m, uOf W s i • Ksub i s) :=
              intervalIntegral.integral_congr fun s _ ↦ by
                simp only [φ, ContinuousLinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, sq]
                rfl
        _ = φ (Λ W) := φ.intervalIntegral_comp_comm (hint W)
        _ = 0 := by rw [hW, map_zero]
    have hf_cont : Continuous (fun s : ℝ ↦ ∑ i : Fin m, (uOf W s i) ^ 2) :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp (huOf_cont W)).pow 2
    have hzero_Icc : ∀ s ∈ Icc (0 : ℝ) T, ∑ i : Fin m, (uOf W s i) ^ 2 = 0 := by
      have hae : (fun s : ℝ ↦ ∑ i : Fin m, (uOf W s i) ^ 2) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
          hf_cont.integrableOn_Ioc).mp
          (by rwa [intervalIntegral.integral_of_le hT.le] at hint_sq)
      have hzero_Ioo : Ioo (0 : ℝ) T ⊆ {τ | ∑ i : Fin m, (uOf W τ i) ^ 2 = 0} := by
        intro s hs
        by_contra hne
        have hpos : 0 < ∑ i : Fin m, (uOf W s i) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hne)
        have hopen : IsOpen (Ioo (0 : ℝ) T ∩ {τ | 0 < ∑ i : Fin m, (uOf W τ i) ^ 2}) :=
          isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)
        have hmeas_zero :
            volume (Ioc (0 : ℝ) T ∩ {τ | ∑ i : Fin m, (uOf W τ i) ^ 2 ≠ 0}) = 0 := by
          have h1 : ∀ᵐ τ ∂volume, τ ∈ Ioc (0 : ℝ) T → ∑ i : Fin m, (uOf W τ i) ^ 2 = 0 :=
            (ae_restrict_iff' measurableSet_Ioc).mp hae
          rw [ae_iff] at h1
          refine (congrArg volume ?_).trans h1
          ext τ; simp [Classical.not_imp, and_assoc]
        have hsub : Ioo (0 : ℝ) T ∩ {τ | 0 < ∑ i : Fin m, (uOf W τ i) ^ 2} ⊆
            Ioc (0 : ℝ) T ∩ {τ | ∑ i : Fin m, (uOf W τ i) ^ 2 ≠ 0} := by
          rintro τ ⟨h1, h2⟩; exact ⟨⟨h1.1, h1.2.le⟩, ne_of_gt h2⟩
        exact (hopen.measure_pos volume ⟨s, hs, hpos⟩).ne' (measure_mono_null hsub hmeas_zero)
      intro s hs
      have hcl : s ∈ closure (Ioo (0 : ℝ) T) := by rw [closure_Ioo hT.ne]; exact hs
      exact (isClosed_eq hf_cont continuous_const).closure_subset_iff.mpr hzero_Ioo hcl
    have hvanish : ∀ (i : Fin m), ∀ s ∈ Icc (0 : ℝ) T,
        frobInner W.1 (brockettKernel bsys i s) = 0 := fun i s hs ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
        (hzero_Icc s hs) i (Finset.mem_univ i))
    have hW_orth : ∀ Z ∈ brockettSubspace bsys, frobInner W.1 Z = 0 := by
      intro Z hZ
      refine Submodule.span_induction
        (fun _ ⟨i, k, _, hM⟩ ↦ hM ▸ frobInner_iteratedAd_eq_zero_of_vanish bsys.A (bsys.B i)
          W.1 hT (hvanish i) k) (by simp [frobInner])
        (fun x y _ _ hx hy ↦ by
          have := (frobInnerCLM W.1).map_add x y
          change frobInner W.1 (x + y) = frobInner W.1 x + frobInner W.1 y at this
          rw [this, hx, hy, add_zero])
        (fun c x _ hx ↦ by
          have := (frobInnerCLM W.1).map_smul c x
          change frobInner W.1 (c • x) = c * frobInner W.1 x at this
          rw [this, hx, mul_zero]) hZ
    exact Subtype.ext ((frobInner_self_eq_zero_iff W.1).mp (hW_orth W.1 W.2))
  obtain ⟨W, hW⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨H, hH⟩
  refine ⟨uOf W, huOf_cont W, ?_⟩
  simpa [Λ, Ksub] using (V.subtypeL.intervalIntegral_comp_comm (hint W)).trans
    (congrArg Subtype.val hW)

/-- **Appendix Lemma `lemma:brockettreachability` (Brockett 1972, Theorem 7)**:
For a bilinear system $\Sigma_b$ satisfying the abelian condition
$[\mathrm{ad}_A^k B_i, B_j] = 0$ ($0 \le k < r^2$) and any $T > 0$, there exists a continuous
control steering the matrix ODE $\dot{\Phi}(t) = (A + \sum_{i=1}^m u_i(t) B_i)\Phi(t)$ from
$\Phi(0) = X_0$ to $\Phi(T) = X_1$ if and only if $X_1 = e^{AT} e^H X_0$ for some
$H \in \mathfrak{h} = \mathrm{brockettSubspace}\,\Sigma_b$. -/
theorem brockett_matrix_reachability {r m : ℕ} (bsys : BilinearSystem r m)
    (hAb : HasAbelianAdCondition bsys) {T : ℝ} (hT : 0 < T)
    (X₀ X₁ : Matrix (Fin r) (Fin r) ℝ) :
    (∃ (u : ℝ → Fin m → ℝ) (Φ : ℝ → Matrix (Fin r) (Fin r) ℝ),
      ContinuousOn u (Icc 0 T) ∧ Φ 0 = X₀ ∧ Φ T = X₁ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ
        ((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t) (Icc 0 T) t) ↔
    (∃ H ∈ brockettSubspace bsys,
      X₁ = NormedSpace.exp (T • bsys.A) * NormedSpace.exp H * X₀) := by
  constructor
  · rintro ⟨u, Φ, hu, hΦ0, hΦT, hΦ'⟩
    let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun s ↦ ∑ i : Fin m, u s i • brockettKernel bsys i s
    let H : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, M s
    obtain ⟨hM_mem, hH_mem, hH_deriv⟩ := brockettIntegral_props bsys hu
    let Ψm : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun t ↦ NormedSpace.exp (-H t) * (NormedSpace.exp ((-t) • bsys.A) * Φ t)
    have hΨm_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ψm 0 (Icc 0 T) t := by
      intro t ht
      have h1 := (hasDerivAt_exp_neg_smul bsys.A t).hasDerivWithinAt (s := Icc 0 T)
      have h2 := h1.mul (hΦ' t ht)
      have h2_eq :
          -(NormedSpace.exp ((-t) • bsys.A) * bsys.A) * Φ t +
              NormedSpace.exp ((-t) • bsys.A) *
                ((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t) =
            M t * (NormedSpace.exp ((-t) • bsys.A) * Φ t) := by
        have hstep :
            NormedSpace.exp ((-t) • bsys.A) * (∑ i : Fin m, u t i • bsys.B i) =
              M t * NormedSpace.exp ((-t) • bsys.A) := by
          simp only [M, brockettKernel, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
            Matrix.smul_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          calc
            NormedSpace.exp ((-t) • bsys.A) * bsys.B i
                = NormedSpace.exp ((-t) • bsys.A) * bsys.B i *
                    (NormedSpace.exp (t • bsys.A) * NormedSpace.exp ((-t) • bsys.A)) := by
                      rw [exp_smul_mul_exp_neg_smul, mul_one]
            _ = _ := by noncomm_ring
        calc
          -(NormedSpace.exp ((-t) • bsys.A) * bsys.A) * Φ t +
              NormedSpace.exp ((-t) • bsys.A) *
                ((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t)
              = (NormedSpace.exp ((-t) • bsys.A) * (∑ i : Fin m, u t i • bsys.B i)) * Φ t := by
                  noncomm_ring
          _ = M t * (NormedSpace.exp ((-t) • bsys.A) * Φ t) := by rw [hstep, Matrix.mul_assoc]
      rw [h2_eq] at h2
      have h3 : HasDerivWithinAt (fun τ ↦ NormedSpace.exp (-H τ))
          ((-M t) * NormedSpace.exp (-H t)) (Icc 0 T) t :=
        hasDerivWithinAt_exp_of_commute (hH_deriv t ht).neg fun τ hτ ↦
          commute_of_mem_brockettSubspace hAb ((brockettSubspace bsys).neg_mem (hH_mem τ hτ))
            ((brockettSubspace bsys).neg_mem (hH_mem t ht))
      have hcomm_eq : M t * NormedSpace.exp (-H t) = NormedSpace.exp (-H t) * M t :=
        ((commute_of_mem_brockettSubspace hAb (hM_mem t)
          ((brockettSubspace bsys).neg_mem (hH_mem t ht))).exp_right).eq
      have hprod := h3.mul h2
      have hzero :
          (-M t) * NormedSpace.exp (-H t) * (NormedSpace.exp ((-t) • bsys.A) * Φ t) +
            NormedSpace.exp (-H t) * (M t * (NormedSpace.exp ((-t) • bsys.A) * Φ t)) = 0 := by
        calc
          (-M t) * NormedSpace.exp (-H t) * (NormedSpace.exp ((-t) • bsys.A) * Φ t) +
              NormedSpace.exp (-H t) * (M t * (NormedSpace.exp ((-t) • bsys.A) * Φ t))
              = -(M t * NormedSpace.exp (-H t)) * (NormedSpace.exp ((-t) • bsys.A) * Φ t) +
                  (NormedSpace.exp (-H t) * M t) * (NormedSpace.exp ((-t) • bsys.A) * Φ t) := by
                    noncomm_ring
          _ = 0 := by rw [hcomm_eq]; noncomm_ring
      exact hprod.congr_deriv hzero
    have hnorm0 : ‖Ψm T - Ψm 0‖ ≤ 0 := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hΨm_deriv
        (fun _ _ ↦ by simp) (convex_Icc (0 : ℝ) T) (left_mem_Icc.mpr hT.le)
        (right_mem_Icc.mpr hT.le)
      simpa using h
    have hEq : NormedSpace.exp (-H T) * (NormedSpace.exp ((-T) • bsys.A) * Φ T) = X₀ :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).trans
        (by simp [Ψm, H, hΦ0, NormedSpace.exp_zero])
    have hH_cancel : NormedSpace.exp (H T) * NormedSpace.exp (-H T) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl (H T)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    refine ⟨H T, hH_mem T (right_mem_Icc.mpr hT.le), ?_⟩
    rw [← hΦT, ← hEq]
    calc
      Φ T = (NormedSpace.exp (T • bsys.A) * NormedSpace.exp ((-T) • bsys.A)) * Φ T := by
            rw [exp_smul_mul_exp_neg_smul, one_mul]
      _ = NormedSpace.exp (T • bsys.A) *
            ((NormedSpace.exp (H T) * NormedSpace.exp (-H T)) *
              (NormedSpace.exp ((-T) • bsys.A) * Φ T)) := by
            rw [hH_cancel, one_mul, Matrix.mul_assoc]
      _ = _ := by noncomm_ring
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨u, hu_cont, hu_int⟩ := exists_control_integral_eq bsys hT hH
    have hfund :=
      exists_fundamentalMatrix_of_hasAbelianAdCondition bsys hAb (T := T) hu_cont.continuousOn
    let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun s ↦ ∑ i : Fin m, u s i • brockettKernel bsys i s
    let Hcurve : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, M s
    let Φ₀ : ℝ → Matrix (Fin r) (Fin r) ℝ :=
      fun t ↦ NormedSpace.exp (t • bsys.A) * NormedSpace.exp (Hcurve t)
    refine ⟨u, fun t ↦ Φ₀ t * X₀, hu_cont.continuousOn, ?_, ?_, fun t ht ↦ ?_⟩
    · simp [Φ₀, Hcurve, NormedSpace.exp_zero]
    · change Φ₀ T * X₀ = NormedSpace.exp (T • bsys.A) * NormedSpace.exp H * X₀
      simp only [Φ₀, Hcurve, M, hu_int]
    · simpa only [Φ₀, Hcurve, M, Matrix.mul_assoc] using (hfund.2.2 t ht).mul_const X₀

/-! ### 2. Reachable Sets, Closed Embeddings, and Counterexample (`thm:reachableset`) -/

/-- The reachable set $\mathcal{R}_T(x_0)$ of a control-affine system $\Sigma$ from $x_0$ at time
$T$ under continuous controls on $[0, T]$. -/
def reachableSet {n m : ℕ} (sys : ControlAffineSystem n m) (T : ℝ)
    (x₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {ξ | ∃ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
    ContinuousOn u (Icc 0 T) ∧ x 0 = x₀ ∧ x T = ξ ∧ sys.IsTrajectoryOn u x (Icc 0 T)}

theorem reachableSet_def {n m : ℕ} (sys : ControlAffineSystem n m) (T : ℝ)
    (x₀ : Fin n → ℝ) :
    reachableSet sys T x₀ =
      {ξ | ∃ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
        ContinuousOn u (Icc 0 T) ∧ x 0 = x₀ ∧ x T = ξ ∧ sys.IsTrajectoryOn u x (Icc 0 T)} :=
  rfl

private theorem bilinear_rhs_eq_mulVec {r m : ℕ} (bsys : BilinearSystem r m)
    (u : Fin m → ℝ) (z : Fin r → ℝ) :
    bsys.toControlAffine.rhs u z = (bsys.A + ∑ i : Fin m, u i • bsys.B i) *ᵥ z := by
  simp only [ControlAffineSystem.rhs_apply, BilinearSystem.toControlAffine_drift,
    BilinearSystem.toControlAffine_controls, BilinearSystem.drift_apply,
    BilinearSystem.controls_apply, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]

private noncomputable def mulVecCLM {r : ℕ} (z : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ →L[ℝ] (Fin r → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A *ᵥ z
      map_add' := fun A B ↦ Matrix.add_mulVec A B z
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A z }

private theorem isTrajectoryOn_mulVec_of_matrixODE {r m : ℕ} (bsys : BilinearSystem r m)
    {T : ℝ} {u : ℝ → Fin m → ℝ} {Φ : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hΦ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ
      ((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t) (Icc 0 T) t)
    (z₀ : Fin r → ℝ) :
    bsys.toControlAffine.IsTrajectoryOn u (fun t ↦ Φ t *ᵥ z₀) (Icc 0 T) := by
  intro t ht
  have hcomp := (mulVecCLM z₀).hasFDerivAt.comp_hasDerivWithinAt t (hΦ t ht)
  have hrhs :
      ((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t) *ᵥ z₀ =
        bsys.toControlAffine.rhs (u t) (Φ t *ᵥ z₀) := by
    rw [bilinear_rhs_eq_mulVec, Matrix.mulVec_mulVec]
  change HasDerivWithinAt (fun τ ↦ Φ τ *ᵥ z₀)
    (((bsys.A + ∑ i : Fin m, u t i • bsys.B i) * Φ t) *ᵥ z₀) (Icc 0 T) t at hcomp
  rwa [hrhs] at hcomp

private theorem bilinear_trajectory_unique_Icc {r m : ℕ} (bsys : BilinearSystem r m)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc a b))
    {z₁ z₂ : ℝ → Fin r → ℝ}
    (hz₁ : bsys.toControlAffine.IsTrajectoryOn u z₁ (Icc a b))
    (hz₂ : bsys.toControlAffine.IsTrajectoryOn u z₂ (Icc a b))
    (hinit : z₁ t₀ = z₂ t₀) :
    EqOn z₁ z₂ (Icc a b) := by
  let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun t ↦ bsys.A + ∑ i : Fin m, u t i • bsys.B i
  have hM_cont : ContinuousOn M (Icc a b) :=
    continuousOn_const.add
      (continuousOn_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp_continuousOn hu).smul continuousOn_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hLip : ∀ t ∈ Icc a b,
      LipschitzWith K (fun z : Fin r → ℝ ↦ bsys.toControlAffine.rhs (u t) z) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, bilinear_rhs_eq_mulVec, bilinear_rhs_eq_mulVec,
      ← Matrix.mulVec_sub]
    calc
      ‖M t *ᵥ (x - y)‖ ≤ ‖M t‖ * ‖x - y‖ := Matrix.linfty_opNorm_mulVec (M t) (x - y)
      _ ≤ (K : ℝ) * ‖x - y‖ := by gcongr; exact (hC t ht).trans (le_max_left C 0)
  have hcont₁ : ContinuousOn z₁ (Icc a b) := HasDerivWithinAt.continuousOn hz₁
  have hcont₂ : ContinuousOn z₂ (Icc a b) := HasDerivWithinAt.continuousOn hz₂
  have hright : EqOn z₁ z₂ (Icc t₀ b) := by
    have hnhds : ∀ t ∈ Ico t₀ b, Icc a b ∈ 𝓝[Ici t] t := fun t ht ↦
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2,
        fun τ ⟨h1, h2⟩ ↦ ⟨ht₀.1.trans (ht.1.trans h2), h1.le⟩⟩
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ Set.univ)
      (fun t ht ↦ (hLip t ⟨ht₀.1.trans ht.1, ht.2.le⟩).lipschitzOnWith)
      (hcont₁.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ (hz₁ t ⟨ht₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial)
      (hcont₂.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ (hz₂ t ⟨ht₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial) hinit
  have hleft : EqOn z₁ z₂ (Icc a t₀) := by
    have hnhds : ∀ t ∈ Ioc a t₀, Icc a b ∈ 𝓝[Iic t] t := fun t ht ↦
      mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, ht.1,
        fun τ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.trans (ht.2.trans ht₀.2)⟩⟩
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ Set.univ)
      (fun t ht ↦ (hLip t ⟨ht.1.le, ht.2.trans ht₀.2⟩).lipschitzOnWith)
      (hcont₁.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ (hz₁ t ⟨ht.1.le, ht.2.trans ht₀.2⟩).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial)
      (hcont₂.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ (hz₂ t ⟨ht.1.le, ht.2.trans ht₀.2⟩).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial) hinit
  intro t ht
  rcases le_total t t₀ with hle | hge
  · exact hleft ⟨ht.1, hle⟩
  · exact hright ⟨hge, ht.2⟩

/-- **Flow identity (Lemma 1 / `thm:reachableset`, Part 2)**: for any exact bilinearization pair
$(\Sigma, \Sigma_b)$ with left inverse $P$ of $\Psi$, any trajectory $x$ of $\Sigma$ and
corresponding trajectory $z$ of $\Sigma_b$ starting from $z(0) = \Psi(x(0))$ satisfy
$x(t) = P(z(t))$ for all $t \in [0, T]$. -/
theorem trajectory_eq_leftInverse_comp {n r m : ℕ} {sys : ControlAffineSystem n m}
    {bsys : BilinearSystem r m} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ)
    {P : (Fin r → ℝ) → (Fin n → ℝ)} (hP : ∀ x, P (Ψ x) = x)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc 0 T))
    {x : ℝ → Fin n → ℝ} {z : ℝ → Fin r → ℝ}
    (hx : sys.IsTrajectoryOn u x (Icc 0 T))
    (hz : bsys.toControlAffine.IsTrajectoryOn u z (Icc 0 T))
    (hz0 : z 0 = Ψ (x 0)) :
    ∀ t ∈ Icc 0 T, x t = P (z t) := by
  have heq := bilinear_trajectory_unique_Icc bsys (left_mem_Icc.mpr hT) hu
    (hpair.2 u x (Icc 0 T) hx) hz hz0.symm
  intro t ht
  rw [← hP (x t), ← heq ht]
  rfl

/-- **Lemma 1 (`thm:reachableset`, unconditional forward inclusion)**:
Every reachable state of $\Sigma$ at time $T > 0$ lies in the projected Brockett exponential
set $\bigl\{P(e^{AT} e^H \Psi(x_0)) : H \in \mathfrak{h}\bigr\}$. -/
theorem reachableSet_subset {n r m : ℕ} {sys : ControlAffineSystem n m}
    {bsys : BilinearSystem r m} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ)
    (hAb : HasAbelianAdCondition bsys) {T : ℝ} (hT : 0 < T)
    {P : (Fin r → ℝ) → (Fin n → ℝ)} (hP : ∀ x, P (Ψ x) = x)
    (x₀ : Fin n → ℝ) :
    reachableSet sys T x₀ ⊆
      {ξ | ∃ H ∈ brockettSubspace bsys,
        ξ = P ((NormedSpace.exp (T • bsys.A) * NormedSpace.exp H) *ᵥ Ψ x₀)} := by
  rintro ξ ⟨u, x, hu, hx0, hxT, hx⟩
  have hfund := exists_fundamentalMatrix_of_hasAbelianAdCondition bsys hAb hu
  let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun s ↦ ∑ i : Fin m, u s i • brockettKernel bsys i s
  let H : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, M s
  let Φ : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun t ↦ NormedSpace.exp (t • bsys.A) * NormedSpace.exp (H t)
  have hz := isTrajectoryOn_mulVec_of_matrixODE bsys hfund.2.2 (Ψ x₀)
  have hz0 : Φ 0 *ᵥ Ψ x₀ = Ψ (x 0) := by
    rw [hx0, show Φ 0 = 1 from hfund.2.1, Matrix.one_mulVec]
  have hflow := trajectory_eq_leftInverse_comp hpair hP hT.le hu hx hz hz0 T
    (right_mem_Icc.mpr hT.le)
  exact ⟨H T, hfund.1 T (right_mem_Icc.mpr hT.le), by rw [← hxT, hflow]⟩

/-- **Lemma 1 (`thm:reachableset`, exact equality under trajectory completeness)**:
If every continuous control on $[0, T]$ admits a global trajectory of $\Sigma$ starting at $x_0$,
then the reachable set equals $\bigl\{P(e^{AT} e^H \Psi(x_0)) : H \in \mathfrak{h}\bigr\}$. -/
theorem reachableSet_eq_of_complete {n r m : ℕ} {sys : ControlAffineSystem n m}
    {bsys : BilinearSystem r m} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ)
    (hAb : HasAbelianAdCondition bsys) {T : ℝ} (hT : 0 < T)
    {P : (Fin r → ℝ) → (Fin n → ℝ)} (hP : ∀ x, P (Ψ x) = x)
    (x₀ : Fin n → ℝ)
    (hcomplete : ∀ u : ℝ → Fin m → ℝ, ContinuousOn u (Icc 0 T) →
      ∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧ sys.IsTrajectoryOn u x (Icc 0 T)) :
    reachableSet sys T x₀ =
      {ξ | ∃ H ∈ brockettSubspace bsys,
        ξ = P ((NormedSpace.exp (T • bsys.A) * NormedSpace.exp H) *ᵥ Ψ x₀)} := by
  refine Subset.antisymm (reachableSet_subset hpair hAb hT hP x₀) ?_
  rintro ξ ⟨H, hH, rfl⟩
  obtain ⟨u, Φ, hu, hΦ0, hΦT, hΦ'⟩ :=
    (brockett_matrix_reachability bsys hAb hT 1
      (NormedSpace.exp (T • bsys.A) * NormedSpace.exp H)).mpr ⟨H, hH, by rw [mul_one]⟩
  obtain ⟨x, hx0, hx⟩ := hcomplete u hu
  have hz := isTrajectoryOn_mulVec_of_matrixODE bsys hΦ' (Ψ x₀)
  have hz0 : Φ 0 *ᵥ Ψ x₀ = Ψ (x 0) := by rw [hx0, hΦ0, Matrix.one_mulVec]
  have hflow := trajectory_eq_leftInverse_comp hpair hP hT.le hu hx hz hz0 T
    (right_mem_Icc.mpr hT.le)
  exact ⟨u, x, hu, hx0, by rw [hflow, hΦT], hx⟩

private theorem exists_bilinear_trajectory {r m : ℕ} (bsys : BilinearSystem r m)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc 0 T))
    (z₀ : Fin r → ℝ) :
    ∃ z : ℝ → Fin r → ℝ, z 0 = z₀ ∧ bsys.toControlAffine.IsTrajectoryOn u z (Icc 0 T) := by
  let M : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun t ↦ bsys.A + ∑ i : Fin m, u t i • bsys.B i
  have hM_cont : ContinuousOn M (Icc 0 T) :=
    continuousOn_const.add
      (continuousOn_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp_continuousOn hu).smul continuousOn_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hstep : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ δ → ∀ w : Fin r → ℝ,
      ∃ z : ℝ → Fin r → ℝ, z a = w ∧ bsys.toControlAffine.IsTrajectoryOn u z (Icc a b) := by
    intro a b ha hab hb hba w
    let rad : ℝ≥0 := ⟨‖w‖ + 1, by positivity⟩
    let L : ℝ≥0 := ⟨2 * ((K : ℝ) + 1) * (rad : ℝ), by positivity⟩
    have hPL : IsPicardLindelof (fun t z ↦ bsys.toControlAffine.rhs (u t) z)
        (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) w rad 0 L K :=
      { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
          rw [dist_eq_norm, dist_eq_norm, bilinear_rhs_eq_mulVec, bilinear_rhs_eq_mulVec,
            ← Matrix.mulVec_sub]
          calc
            ‖M t *ᵥ (x - y)‖ ≤ ‖M t‖ * ‖x - y‖ := Matrix.linfty_opNorm_mulVec (M t) (x - y)
            _ ≤ (K : ℝ) * ‖x - y‖ := by
              gcongr; exact (hC t ⟨ha.trans ht.1, ht.2.trans hb⟩).trans (le_max_left C 0)
        continuousOn := fun z _ ↦ by
          rw [show (fun t ↦ bsys.toControlAffine.rhs (u t) z) = fun t ↦ M t *ᵥ z from
            funext fun t ↦ bilinear_rhs_eq_mulVec bsys (u t) z]
          exact (mulVecCLM z).continuous.comp_continuousOn (hM_cont.mono (Icc_subset_Icc ha hb))
        norm_le := fun t ht z hz ↦ by
          rw [bilinear_rhs_eq_mulVec]
          have hz_le : ‖z‖ ≤ 2 * (rad : ℝ) := by
            have h1 : ‖z - w‖ ≤ (rad : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have h2 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
            have h3 : ‖w‖ ≤ (rad : ℝ) := by change ‖w‖ ≤ ‖w‖ + 1; linarith
            linarith
          have hMle : ‖M t‖ ≤ (K : ℝ) + 1 := by
            have h1 : ‖M t‖ ≤ (K : ℝ) :=
              (hC t ⟨ha.trans ht.1, ht.2.trans hb⟩).trans (le_max_left C 0)
            linarith
          calc
            ‖M t *ᵥ z‖ ≤ ‖M t‖ * ‖z‖ := Matrix.linfty_opNorm_mulVec (M t) z
            _ ≤ ((K : ℝ) + 1) * (2 * (rad : ℝ)) :=
              mul_le_mul hMle hz_le (norm_nonneg _) (by positivity)
            _ = (L : ℝ) := by
              change ((K : ℝ) + 1) * (2 * (rad : ℝ)) = 2 * ((K : ℝ) + 1) * (rad : ℝ); ring
        mul_max_le := by
          change (L : ℝ) * max (b - a) (a - a) ≤ (rad : ℝ) - 0
          rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
          calc
            (L : ℝ) * (b - a) ≤ (L : ℝ) * δ := by gcongr
            _ = (rad : ℝ) := by
              have hpos : (2 * ((K : ℝ) + 1)) ≠ 0 := by positivity
              change (2 * ((K : ℝ) + 1) * (rad : ℝ)) * (1 / (2 * ((K : ℝ) + 1))) = (rad : ℝ)
              field_simp [hpos] }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hglue : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ {z₁ z₂ : ℝ → Fin r → ℝ},
      z₁ a = z₂ a → bsys.toControlAffine.IsTrajectoryOn u z₁ (Icc 0 a) →
      bsys.toControlAffine.IsTrajectoryOn u z₂ (Icc a b) →
      ∃ z : ℝ → Fin r → ℝ, z 0 = z₁ 0 ∧ bsys.toControlAffine.IsTrajectoryOn u z (Icc 0 b) := by
    intro a b ha hab z₁ z₂ hmatch hz₁ hz₂
    let z : ℝ → Fin r → ℝ := fun t ↦ if t ≤ a then z₁ t else z₂ t
    refine ⟨z, by simp [z, ha], fun t ht ↦ ?_⟩
    rcases lt_trichotomy t a with hlt | rfl | hgt
    · have hmem : Icc 0 a ∈ 𝓝[Icc 0 b] t :=
        mem_nhdsWithin.mpr ⟨Iio a, isOpen_Iio, hlt, fun τ ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩
      have hz_at : z t = z₁ t := by simp [z, hlt.le]
      rw [hz_at]
      exact ((hz₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.mem_of_superset hmem fun τ hτ ↦ by simp [z, hτ.2]) hz_at
    · have h1 : HasDerivWithinAt z (bsys.toControlAffine.rhs (u t) (z t)) (Icc 0 t) t := by
        have hz_at : z t = z₁ t := by simp [z]
        rw [hz_at]; exact (hz₁ t ⟨ha, le_rfl⟩).congr (fun τ hτ ↦ by simp [z, hτ.2]) hz_at
      have h2 : HasDerivWithinAt z (bsys.toControlAffine.rhs (u t) (z t)) (Icc t b) t := by
        have hz_at : z t = z₂ t := by simp [z, hmatch]
        rw [hz_at]
        refine (hz₂ t ⟨le_rfl, hab⟩).congr (fun τ hτ ↦ ?_) hz_at
        by_cases hle : τ ≤ t
        · simp [z, le_antisymm hle hτ.1, hmatch]
        · simp [z, hle]
      rw [← Icc_union_Icc_eq_Icc ha hab]; exact h1.union h2
    · have hmem : Icc a b ∈ 𝓝[Icc 0 b] t :=
        mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hgt, fun τ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.2⟩⟩
      have hopen : Ioi a ∈ 𝓝[Icc 0 b] t :=
        mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hgt, fun _ hτ ↦ hτ.1⟩
      have hz_at : z t = z₂ t := by simp [z, not_le.mpr hgt]
      rw [hz_at]
      exact ((hz₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.mem_of_superset hopen fun τ hτ ↦ by simp [z, not_le.mpr hτ]) hz_at
  have hind : ∀ k : ℕ, ∃ z : ℝ → Fin r → ℝ,
      z 0 = z₀ ∧ bsys.toControlAffine.IsTrajectoryOn u z (Icc 0 (min T (k * δ))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ z₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT, Icc_self, mem_singleton_iff] at ht ⊢
      subst ht; simp [hasDerivWithinAt_iff_tendsto_slope]
    | succ k ih =>
      obtain ⟨z₁, hz₁0, hz₁⟩ := ih
      set a := min T ((k : ℝ) * δ); set b := min T (((k + 1 : ℕ) : ℝ) * δ)
      have ha0 : 0 ≤ a := le_min hT (by positivity)
      have hab : a ≤ b := min_le_min_left T (by push_cast; linarith)
      have hba : b - a ≤ δ := by
        dsimp only [a, b]
        rcases le_total T ((k : ℝ) * δ) with hTk | hkT
        · rw [min_eq_left hTk, min_eq_left (hTk.trans (by push_cast; linarith))]; linarith
        · have hb_le : min T (((k + 1 : ℕ) : ℝ) * δ) ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          rw [min_eq_right hkT]; push_cast at hb_le ⊢; linarith
      obtain ⟨z₂, hz₂a, hz₂⟩ := hstep a b ha0 hab (min_le_left _ _) hba (z₁ a)
      obtain ⟨z, hz0, hz⟩ := hglue ha0 hab hz₂a.symm hz₁ hz₂
      exact ⟨z, hz0.trans hz₁0, hz⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  obtain ⟨z, hz0, hz⟩ := hind N
  rw [min_eq_left ((div_lt_iff₀ hδ_pos).mp hN).le] at hz
  exact ⟨z, hz0, hz⟩

private theorem exists_local_controlAffine_trajectory {n m : ℕ} (sys : ControlAffineSystem n m)
    {T : ℝ} {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (y₀ : Fin n → ℝ) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ x : ℝ → Fin n → ℝ, x t₀ = y₀ ∧
      sys.IsTrajectoryOn u x (Icc (max 0 (t₀ - δ)) (min T (t₀ + δ))) := by
  have hcont_u : ∀ i : Fin m, ∃ Mu : ℝ, ∀ t ∈ Icc 0 T, |u t i| ≤ Mu := fun i ↦ by
    obtain ⟨Mu, hMu⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn ((continuous_apply i).comp_continuousOn hu)
    exact ⟨Mu, fun t ht ↦ by simpa [Real.norm_eq_abs] using hMu t ht⟩
  choose Mu hMu using hcont_u
  have hlip_of : ∀ {F : (Fin n → ℝ) → (Fin n → ℝ)}, ContDiff ℝ ∞ F →
      ∃ (K : ℝ≥0) (a : ℝ), 0 < a ∧ LipschitzOnWith K F (Metric.closedBall y₀ a) := fun hF ↦ by
    obtain ⟨K, s, hs, hL⟩ := ((hF.contDiffAt).of_le (by simp)).exists_lipschitzOnWith
    obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨K, a / 2, half_pos ha,
      hL.mono ((Metric.closedBall_subset_ball (half_lt_self ha)).trans hsub)⟩
  obtain ⟨Kd, ad, had_pos, hLip_d⟩ := hlip_of sys.contDiff_drift
  choose Kc ac hac_pos hLip_c using fun i ↦ hlip_of (sys.contDiff_controls i)
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun o : Option (Fin m) ↦ Option.elim o ad ac)
  have ha_pos : 0 < a := by
    dsimp only [a]; rw [Finset.lt_inf'_iff]; rintro (_ | i) _; exacts [had_pos, hac_pos i]
  have hLip_d_a : LipschitzOnWith Kd sys.drift (Metric.closedBall y₀ a) :=
    hLip_d.mono (Metric.closedBall_subset_closedBall (Finset.inf'_le _ (Finset.mem_univ none)))
  have hLip_c_a : ∀ i : Fin m, LipschitzOnWith (Kc i) (sys.controls i) (Metric.closedBall y₀ a) :=
    fun i ↦ (hLip_c i).mono
      (Metric.closedBall_subset_closedBall (Finset.inf'_le _ (Finset.mem_univ (some i))))
  obtain ⟨Bd, hBd⟩ := (isCompact_closedBall y₀ a).exists_bound_of_continuousOn
    sys.contDiff_drift.continuous.continuousOn
  choose Bc hBc using fun i ↦ (isCompact_closedBall y₀ a).exists_bound_of_continuousOn
    (sys.contDiff_controls i).continuous.continuousOn
  let Mnn : Fin m → ℝ≥0 := fun i ↦ ⟨max (Mu i) 0, le_max_right _ _⟩
  let Bnn_d : ℝ≥0 := ⟨max Bd 0, le_max_right _ _⟩
  let Bnn_c : Fin m → ℝ≥0 := fun i ↦ ⟨max (Bc i) 0, le_max_right _ _⟩
  let K : ℝ≥0 := Kd + ∑ i : Fin m, Mnn i * Kc i
  let L : ℝ≥0 := Bnn_d + ∑ i : Fin m, Mnn i * Bnn_c i
  let δ : ℝ := a / ((L : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos ha_pos (by positivity)
  set tmin := max 0 (t₀ - δ); set tmax := min T (t₀ + δ)
  have ht₀_mem : t₀ ∈ Icc tmin tmax := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub_Icc : Icc tmin tmax ⊆ Icc 0 T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hPL : IsPicardLindelof (fun t x ↦ sys.rhs (u t) x)
      (⟨t₀, ht₀_mem⟩ : Icc tmin tmax) y₀ ⟨a, ha_pos.le⟩ 0 L K :=
    { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        simp only [dist_eq_norm, ControlAffineSystem.rhs_apply]
        have hdiff :
            (sys.drift x + ∑ i : Fin m, u t i • sys.controls i x) -
              (sys.drift y + ∑ i : Fin m, u t i • sys.controls i y) =
            (sys.drift x - sys.drift y) +
              ∑ i : Fin m, u t i • (sys.controls i x - sys.controls i y) := by
          simp only [smul_sub, Finset.sum_sub_distrib]; abel
        rw [hdiff]
        calc
          ‖(sys.drift x - sys.drift y) +
              ∑ i : Fin m, u t i • (sys.controls i x - sys.controls i y)‖
              ≤ ‖sys.drift x - sys.drift y‖ +
                  ∑ i : Fin m, ‖u t i • (sys.controls i x - sys.controls i y)‖ :=
                (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
          _ ≤ (Kd : ℝ) * ‖x - y‖ +
                ∑ i : Fin m, (Mnn i : ℝ) * ((Kc i : ℝ) * ‖x - y‖) := by
              refine add_le_add (by simpa [dist_eq_norm] using hLip_d_a.dist_le_mul x hx y hy)
                (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul ((hMu i t (hsub_Icc ht)).trans (le_max_left _ _))
                (by simpa [dist_eq_norm] using (hLip_c_a i).dist_le_mul x hx y hy)
                (norm_nonneg _) (Mnn i).2
          _ = (K : ℝ) * ‖x - y‖ := by
              simp only [K, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, add_mul,
                Finset.sum_mul, mul_assoc]
      continuousOn := fun x _ ↦ by
        rw [show (fun t ↦ sys.rhs (u t) x) =
            fun t ↦ sys.drift x + ∑ i : Fin m, u t i • sys.controls i x from
          funext fun t ↦ sys.rhs_apply (u t) x]
        exact continuousOn_const.add
          (continuousOn_finsetSum _ fun i _ ↦
            ((continuous_apply i).comp_continuousOn (hu.mono hsub_Icc)).smul continuousOn_const)
      norm_le := fun t ht x hx ↦ by
        rw [ControlAffineSystem.rhs_apply]
        calc
          ‖sys.drift x + ∑ i : Fin m, u t i • sys.controls i x‖
              ≤ ‖sys.drift x‖ + ∑ i : Fin m, ‖u t i • sys.controls i x‖ :=
                (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
          _ ≤ (Bnn_d : ℝ) + ∑ i : Fin m, (Mnn i : ℝ) * (Bnn_c i : ℝ) :=
              add_le_add ((hBd x hx).trans (le_max_left _ _))
                (Finset.sum_le_sum fun i _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul ((hMu i t (hsub_Icc ht)).trans (le_max_left _ _))
                    ((hBc i x hx).trans (le_max_left _ _)) (norm_nonneg _) (Mnn i).2)
          _ = (L : ℝ) := by simp [L]
      mul_max_le := by
        change (L : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ a - 0
        rw [sub_zero]
        have hmax : max (tmax - t₀) (t₀ - tmin) ≤ δ :=
          max_le (by have := min_le_right T (t₀ + δ); linarith)
            (by have := le_max_right (0 : ℝ) (t₀ - δ); linarith)
        calc
          (L : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ (L : ℝ) * δ := by gcongr
          _ = ((L : ℝ) / ((L : ℝ) + 1)) * a := by simp only [δ]; ring
          _ ≤ 1 * a := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
          _ = a := one_mul a }
  obtain ⟨x, hx0, hx⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ, hδ_pos, x, hx0, hx⟩

/-- **Global trajectory existence for closed embeddings**: if $(\Sigma, \Sigma_b)$ is an exact
bilinearization pair under $\Psi$ and $\mathrm{range}\,\Psi$ is closed in $\mathbb{R}^r$, then
every continuous control $u$ on $[0, T]$ admits a global trajectory $x$ of $\Sigma$ on $[0, T]$
starting at $x_0$, and its image $\Psi \circ x$ agrees with the bilinear trajectory $z$. -/
theorem exists_trajectory_of_isClosed_range {n r m : ℕ} {sys : ControlAffineSystem n m}
    {bsys : BilinearSystem r m} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ)
    (hclosed : IsClosed (Set.range Ψ))
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Icc 0 T))
    (x₀ : Fin n → ℝ) :
    ∃ (x : ℝ → Fin n → ℝ) (z : ℝ → Fin r → ℝ),
      x 0 = x₀ ∧ sys.IsTrajectoryOn u x (Icc 0 T) ∧
      z 0 = Ψ x₀ ∧ bsys.toControlAffine.IsTrajectoryOn u z (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, Ψ (x t) = z t := by
  classical
  obtain ⟨z, hz0, hz⟩ := exists_bilinear_trajectory bsys hT hu (Ψ x₀)
  have hlocal : ∀ t₀ ∈ Icc 0 T, z t₀ ∈ Set.range Ψ →
      ∃ (δ : ℝ), 0 < δ ∧ ∃ x_loc : ℝ → Fin n → ℝ,
        sys.IsTrajectoryOn u x_loc (Icc (max 0 (t₀ - δ)) (min T (t₀ + δ))) ∧
        ∀ t ∈ Icc (max 0 (t₀ - δ)) (min T (t₀ + δ)), Ψ (x_loc t) = z t := by
    intro t₀ ht₀ ⟨y₀, hy₀⟩
    obtain ⟨δ, hδ, x_loc, hx_loc0, hx_loc⟩ :=
      exists_local_controlAffine_trajectory sys hu ht₀ y₀
    set tmin := max 0 (t₀ - δ); set tmax := min T (t₀ + δ)
    have hsub : Icc tmin tmax ⊆ Icc 0 T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have heq := bilinear_trajectory_unique_Icc bsys
      ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩ (hu.mono hsub)
      (hpair.2 u x_loc (Icc tmin tmax) hx_loc) (fun t ht ↦ (hz t (hsub ht)).mono hsub)
      (by simp [hx_loc0, hy₀])
    exact ⟨δ, hδ, x_loc, hx_loc, fun t ht ↦ heq ht⟩
  let E : Set (Icc (0 : ℝ) T) := {t | z t.1 ∈ Set.range Ψ}
  have hE_ne : E.Nonempty := ⟨⟨0, left_mem_Icc.mpr hT⟩, ⟨x₀, hz0.symm⟩⟩
  have hE_closed : IsClosed E :=
    hclosed.preimage (continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn hz))
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨δ, hδ, x_loc, _, hΨeq⟩ := hlocal t₀.1 t₀.2 ht₀
    refine Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩)
      fun t ht ↦ ⟨x_loc t.1, hΨeq t.1 ⟨max_le t.2.1 ht.1.le, le_min t.2.2 ht.2.le⟩⟩
  have : PreconnectedSpace (Icc (0 : ℝ) T) := Subtype.preconnectedSpace isPreconnected_Icc
  have hE_univ : E = Set.univ :=
    (isClopen_iff.mp ⟨hE_closed, hE_open⟩).resolve_left hE_ne.ne_empty
  have hall_range : ∀ t ∈ Icc 0 T, z t ∈ Set.range Ψ := fun t ht ↦ by
    have hmem : (⟨t, ht⟩ : Icc 0 T) ∈ E := by rw [hE_univ]; trivial
    exact hmem
  let x : ℝ → Fin n → ℝ := fun t ↦ if h : z t ∈ Set.range Ψ then h.choose else x₀
  have hΨx_eq : ∀ t ∈ Icc 0 T, Ψ (x t) = z t := fun t ht ↦ by
    have hmem := hall_range t ht
    simp only [x, dite_eq_left hmem]; exact hmem.choose_spec
  have hx0 : x 0 = x₀ :=
    hpair.1.isEmbedding.injective ((hΨx_eq 0 (left_mem_Icc.mpr hT)).trans hz0)
  have hx_traj : sys.IsTrajectoryOn u x (Icc 0 T) := by
    intro t₀ ht₀
    obtain ⟨δ, hδ, x_loc, hx_loc, hΨeq⟩ := hlocal t₀ ht₀ (hall_range t₀ ht₀)
    set tmin := max 0 (t₀ - δ); set tmax := min T (t₀ + δ)
    have hsub : Icc tmin tmax ⊆ Icc 0 T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have ht₀_mem : t₀ ∈ Icc tmin tmax := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
    have hEq_on : ∀ t ∈ Icc tmin tmax, x t = x_loc t := fun t ht ↦
      hpair.1.isEmbedding.injective ((hΨx_eq t (hsub ht)).trans (hΨeq t ht).symm)
    have hmem_nhds : Icc tmin tmax ∈ 𝓝[Icc 0 T] t₀ :=
      mem_nhdsWithin.mpr ⟨Ioo (t₀ - δ) (t₀ + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩,
        fun t ⟨h1, h2⟩ ↦ ⟨max_le h2.1 h1.1.le, le_min h2.2 h1.2.le⟩⟩
    have hx_at : x t₀ = x_loc t₀ := hEq_on t₀ ht₀_mem
    rw [hx_at]
    exact ((hx_loc t₀ ht₀_mem).mono_of_mem_nhdsWithin hmem_nhds).congr_of_eventuallyEq
      (Filter.mem_of_superset hmem_nhds hEq_on) hx_at
  exact ⟨x, z, hx0, hx_traj, hz0, hz, hΨx_eq⟩

/-- **Lemma 1 (`thm:reachableset`, exact equality for closed embeddings)**:
Whenever $\mathrm{range}\,\Psi$ is closed in $\mathbb{R}^r$, exact equality holds for the
reachable set without any separate completeness assumption on $\Sigma$. -/
theorem reachableSet_eq_of_isClosed_range {n r m : ℕ} {sys : ControlAffineSystem n m}
    {bsys : BilinearSystem r m} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ)
    (hclosed : IsClosed (Set.range Ψ))
    (hAb : HasAbelianAdCondition bsys) {T : ℝ} (hT : 0 < T)
    {P : (Fin r → ℝ) → (Fin n → ℝ)} (hP : ∀ x, P (Ψ x) = x)
    (x₀ : Fin n → ℝ) :
    reachableSet sys T x₀ =
      {ξ | ∃ H ∈ brockettSubspace bsys,
        ξ = P ((NormedSpace.exp (T • bsys.A) * NormedSpace.exp H) *ᵥ Ψ x₀)} := by
  refine reachableSet_eq_of_complete hpair hAb hT hP x₀ fun u hu ↦ ?_
  obtain ⟨x, _, hx0, hx, _, _, _⟩ :=
    exists_trajectory_of_isClosed_range hpair hclosed hT.le hu x₀
  exact ⟨x, hx0, hx⟩

/-- **Erratum counterexample for Lemma 1 (`thm:reachableset`)**:
Without assuming trajectory completeness of $\Sigma$ or closedness of $\Psi(\mathbb{R}^n)$,
there exists an exact bilinearization pair $(\Sigma, \Sigma_b)$ on $\mathbb{R}^1 \hookrightarrow
\mathbb{R}^2$ satisfying Brockett's abelian condition `HasAbelianAdCondition bsys`, an initial
state $x_0 = 0$, a time $T = 1 > 0$, and $H \in \mathfrak{h}$ such that
$e^{AT} e^H \Psi(x_0) \notin \mathrm{range}\,\Psi$. -/
theorem reachableset_counterexample :
    ∃ (sys : ControlAffineSystem 1 1) (bsys : BilinearSystem 2 1)
      (Ψ : (Fin 1 → ℝ) → (Fin 2 → ℝ)) (H : Matrix (Fin 2) (Fin 2) ℝ),
      IsExactBilinearizationPair sys bsys Ψ ∧
      HasAbelianAdCondition bsys ∧
      H ∈ brockettSubspace bsys ∧
      (NormedSpace.exp ((1 : ℝ) • bsys.A) * NormedSpace.exp H) *ᵥ Ψ 0 ∉ Set.range Ψ := by
  let sys : ControlAffineSystem 1 1 :=
    { drift := 0
      controls := fun _ x _ ↦ Real.exp (-x 0)
      contDiff_drift := contDiff_const
      contDiff_controls := fun _ ↦
        contDiff_pi.mpr fun _ ↦
          Real.contDiff_exp.comp (contDiff_neg.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)) }
  let B0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let bsys : BilinearSystem 2 1 := { A := 0, B := fun _ ↦ B0 }
  let Ψ : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![Real.exp (x 0), 1]
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
    · exact contDiff_const
  have hΨ_fderiv : ∀ x v : Fin 1 → ℝ, fderiv ℝ Ψ x v = ![Real.exp (x 0) * v 0, 0] := by
    intro x v
    let f' : Fin 2 → (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ![Real.exp (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0, 0]
    have hhas : HasFDerivAt Ψ (ContinuousLinearMap.pi f') x := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
      · exact hasFDerivAt_const (1 : ℝ) x
    rw [hhas.fderiv]
    ext i; fin_cases i <;> simp [f', smul_eq_mul]
  have hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Ψ := by
    refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun x ↦ ?_, ?_⟩
    · rw [hΨ_cd.contDiffOn.isImmersionAt_iff_injective_fderiv isOpen_univ (mem_univ x) (by simp)]
      intro v₁ v₂ hv
      have h0 : Real.exp (x 0) * v₁ 0 = Real.exp (x 0) * v₂ 0 := by
        simpa [hΨ_fderiv] using congrFun hv 0
      ext i; fin_cases i
      exact mul_left_cancel₀ (Real.exp_ne_zero (x 0)) h0
    · let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ Real.log (z 0)
      have hleft : Function.LeftInverse g Ψ := fun x ↦ by
        ext i; fin_cases i; simp [g, Ψ]
      have hcont_g : ContinuousOn g (Set.range Ψ) :=
        continuousOn_pi.mpr fun _ ↦
          ContinuousOn.log (continuous_apply 0).continuousOn fun _ ⟨x, hx⟩ ↦
            hx ▸ Real.exp_ne_zero (x 0)
      let e : (Fin 1 → ℝ) ≃ₜ Set.range Ψ :=
        { toFun := Set.rangeFactorization Ψ
          invFun := (Set.range Ψ).domRestrict g
          left_inv := hleft
          right_inv := fun ⟨_, x, hx⟩ ↦
            Subtype.ext (by simp [Set.rangeFactorization, ← hx, hleft x])
          continuous_toFun := hΨ_cd.continuous.subtype_mk _
          continuous_invFun := continuousOn_iff_continuous_domRestrict.mp hcont_g }
      exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hpair : IsExactBilinearizationPair sys bsys Ψ := by
    rw [isExactBilinearizationPair_iff_isPsiRelated]
    refine ⟨hEmb, fun x ↦ by simp [sys, bsys, hΨ_fderiv], fun i x ↦ ?_⟩
    rw [hΨ_fderiv]
    ext j
    fin_cases j
    · simp [sys, bsys, B0, Ψ, Matrix.mulVec, dotProduct, ← Real.exp_add]
    · simp [sys, bsys, B0, Ψ, Matrix.mulVec, dotProduct]
  have hAb : HasAbelianAdCondition bsys := fun i j k _ ↦ by
    cases k <;> simp [bsys]
  let H : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • B0
  have hH2 : H ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [H, B0, Matrix.mul_apply]
  have hexpH : NormedSpace.exp H = 1 + H := by
    have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) H
    have hsum2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • H ^ k) (1 + H) := by
      have hfin : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • H ^ k)
          (∑ k ∈ Finset.range 2, ((k.factorial : ℝ)⁻¹) • H ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hk))
          rw [pow_add, hH2, zero_mul, smul_zero]
      simpa [Finset.sum_range_succ, Nat.factorial] using hfin
    exact hsum.unique hsum2
  refine ⟨sys, bsys, Ψ, H, hpair, hAb,
    (brockettSubspace bsys).smul_mem (-2 : ℝ) (iteratedAd_mem_brockettSubspace bsys 0 0), ?_⟩
  rintro ⟨x, hx⟩
  have h0 := congrFun hx 0
  have heval :
      ((NormedSpace.exp ((1 : ℝ) • bsys.A) * NormedSpace.exp H) *ᵥ Ψ 0) 0 = -1 := by
    rw [show bsys.A = 0 from rfl, smul_zero, NormedSpace.exp_zero, one_mul, hexpH]
    simp [H, B0, Ψ, Matrix.mulVec, dotProduct]
    norm_num
  rw [heval] at h0
  have hpos : (0 : ℝ) < Real.exp (x 0) := Real.exp_pos (x 0)
  have hΨx0 : Ψ x 0 = Real.exp (x 0) := rfl
  linarith

end Papers.arxiv_2512_17036
