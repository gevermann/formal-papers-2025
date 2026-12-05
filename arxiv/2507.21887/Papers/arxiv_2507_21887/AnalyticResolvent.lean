module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.IsolatedSingularity
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Papers.arxiv_2507_21887.ResolventPoles
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Analytic Resolvent Laurent–Taylor Pole Theory and Simple-Zero Criterion

This module formalizes the complex-analytic Laurent–Taylor pole theory for matrix resolvents
$(\mathbf{I}_p - L(z))^{-1}$ around isolated characteristic roots $\lambda$ (Subsection 2.3 of
Kolesko, Meiners, and Tomic, `arXiv:2507.21887v1`, Equations (2.1)–(2.12), lines 538–635),
together with Jacobi's derivative identity for $\det(\mathbf{I}_p - L(z))$ and the simple-zero
pole-order criterion $\det'(\lambda) \ne 0 \implies \mathtt{k}_\lambda = 1$ used in Remark 2.2.

## Main declarations

* `Papers.«arxiv-2507.21887».analyticAt_matrix_det`,
  `Papers.«arxiv-2507.21887».analyticAt_matrix_adjugate`.
* `Papers.«arxiv-2507.21887».entryPoleOrder`,
  `Papers.«arxiv-2507.21887».resolventPoleOrder`,
  `Papers.«arxiv-2507.21887».resolventRegularPart`,
  `Papers.«arxiv-2507.21887».resolventPoleMatrices`.
* `Papers.«arxiv-2507.21887».resolvent_pole_fixed_point_of_analytic`,
  `Papers.«arxiv-2507.21887».resolvent_laurent_expansion_of_analytic`,
  `Papers.«arxiv-2507.21887».resolventPoleMatrices_im_eq_zero`.
* `Papers.«arxiv-2507.21887».deriv_det_one_sub_eq`,
  `Papers.«arxiv-2507.21887».resolventPoleOrder_eq_one_of_deriv_det_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator Real Topology

/-! ### 1. Analyticity of determinant and adjugate, and pole-order definitions -/

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (lam : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) lam) :
    AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) lam := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (lam : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) lam) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) lam := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hprod : (fun z ↦ ∏ i ∈ insert a s, f i z) = f a * fun z ↦ ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [hprod]
    exact h1.mul h2

/-- Analyticity of the matrix determinant `(M z).det` at `lam` when every entry is analytic. -/
theorem analyticAt_matrix_det {p : ℕ} {M : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hM : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ M z i j) lam) :
    AnalyticAt ℂ (fun z ↦ (M z).det) lam := by
  have hfn : (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin p, M z (σ i) i := by
    ext z
    rw [Matrix.det_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine analyticAt_finset_sum univ _ lam fun σ _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_finset_prod univ _ lam fun i _ ↦ hM (σ i) i)

/-- Analyticity of every entry of the adjugate matrix `(M z).adjugate` at `lam` when every entry
of `M` is analytic. -/
theorem analyticAt_matrix_adjugate {p : ℕ} {M : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hM : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ M z i j) lam) (i j : Fin p) :
    AnalyticAt ℂ (fun z ↦ (M z).adjugate i j) lam := by
  have hfn : (fun z ↦ (M z).adjugate i j) =
      fun z ↦ ((M z).updateRow j (Pi.single i (1 : ℂ))).det := by
    ext z; rw [Matrix.adjugate_apply]
  rw [hfn]
  refine analyticAt_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
    exact hM r c

/-- Entrywise pole order of `(1 - L z)⁻¹ i j` at `lam` (`0` if non-polar). -/
def entryPoleOrder {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) (i j : Fin p) : ℕ :=
  if meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam < 0 then
    (-(meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀).toNat
  else 0

theorem entryPoleOrder_def {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ)
    (i j : Fin p) :
    entryPoleOrder L lam i j =
      if meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam < 0 then
        (-(meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀).toNat
      else 0 := by rfl

/-- Maximal pole order $\mathtt{k}_\lambda$ across all entries of the resolvent
$(I_p - L(z))^{-1}$ at $z = \lambda$ (Subsection 2.3, line 546). -/
def resolventPoleOrder {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) : ℕ :=
  Finset.univ.sup fun ij : Fin p × Fin p ↦ entryPoleOrder L lam ij.1 ij.2

theorem resolventPoleOrder_def {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) :
    resolventPoleOrder L lam =
      Finset.univ.sup fun ij : Fin p × Fin p ↦ entryPoleOrder L lam ij.1 ij.2 := by rfl

/-- Holomorphic regularization $(z - \lambda)^{\mathtt{k}_\lambda} (I_p - L(z))^{-1}$
in normal form at $z = \lambda$. -/
def resolventRegularPart {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) (z : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦
    toMeromorphicNFAt (fun w ↦ (w - lam) ^ resolventPoleOrder L lam * (1 - L w)⁻¹ i j) lam z

theorem resolventRegularPart_def {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) (z : ℂ) :
    resolventRegularPart L lam z =
      Matrix.of fun i j ↦
        toMeromorphicNFAt (fun w ↦ (w - lam) ^ resolventPoleOrder L lam * (1 - L w)⁻¹ i j) lam z :=
  by rfl

@[simp, grind =]
theorem resolventRegularPart_apply {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam z : ℂ)
    (i j : Fin p) :
    resolventRegularPart L lam z i j =
      toMeromorphicNFAt (fun w ↦ (w - lam) ^ resolventPoleOrder L lam * (1 - L w)⁻¹ i j) lam z := by
  rw [resolventRegularPart_def, Matrix.of_apply]

/-- Laurent pole coefficient matrices $A_{\lambda, 1}, \dots, A_{\lambda, \mathtt{k}_\lambda}$
(indexed by `Fin (resolventPoleOrder L lam)` with `l` corresponding to $A_{\lambda, l+1}$)
extracted from the Taylor coefficients of `resolventRegularPart` at `lam` (Subsection 2.3,
lines 549–558). -/
def resolventPoleMatrices {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) :
    Fin (resolventPoleOrder L lam) → Matrix (Fin p) (Fin p) ℂ :=
  fun n ↦
    (((resolventPoleOrder L lam - 1 - (n : ℕ)).factorial : ℂ)⁻¹) •
      Matrix.of fun i j ↦
        iteratedDeriv (resolventPoleOrder L lam - 1 - (n : ℕ))
          (fun z ↦ resolventRegularPart L lam z i j) lam

theorem resolventPoleMatrices_def {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ)
    (n : Fin (resolventPoleOrder L lam)) :
    resolventPoleMatrices L lam n =
      (((resolventPoleOrder L lam - 1 - (n : ℕ)).factorial : ℂ)⁻¹) •
        Matrix.of fun i j ↦
          iteratedDeriv (resolventPoleOrder L lam - 1 - (n : ℕ))
            (fun z ↦ resolventRegularPart L lam z i j) lam := by rfl

theorem resolventPoleMatrices_apply {p : ℕ} (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ)
    (n : Fin (resolventPoleOrder L lam)) (i j : Fin p) :
    resolventPoleMatrices L lam n i j =
      (((resolventPoleOrder L lam - 1 - (n : ℕ)).factorial : ℂ)⁻¹) *
        iteratedDeriv (resolventPoleOrder L lam - 1 - (n : ℕ))
          (fun z ↦ resolventRegularPart L lam z i j) lam := by
  rw [resolventPoleMatrices_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]

/-! ### 2. Laurent–Taylor pole fixed-point theorem and Laurent expansion -/

private lemma meromorphicAt_resolvent_entry {p : ℕ} {L : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {lam : ℂ} (hL : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) lam)
    (hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0) (i j : Fin p) :
    MeromorphicAt (fun z ↦ (1 - L z)⁻¹ i j) lam := by
  have h1 : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ (1 - L z) a b) lam := fun a b ↦ by
    have hfn : (fun z ↦ (1 - L z) a b) =
        fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) a b - L z a b := by
      ext z; simp
    rw [hfn]
    exact analyticAt_const.sub (hL a b)
  have hd : MeromorphicAt (fun z ↦ (1 - L z).det) lam := (analyticAt_matrix_det h1).meromorphicAt
  have hadj : MeromorphicAt (fun z ↦ (1 - L z).adjugate i j) lam :=
    (analyticAt_matrix_adjugate h1 i j).meromorphicAt
  refine (hadj.div hd).congr ?_
  filter_upwards [hdet_ne] with z _
  have hinv := congrFun (congrFun (inv_one_sub_eq_det_inv_smul_adjugate (L z)) i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Pi.div_apply] at hinv ⊢
  rw [hinv, div_eq_inv_mul]

private lemma entryPoleOrder_le_resolventPoleOrder {p : ℕ}
    (L : ℂ → Matrix (Fin p) (Fin p) ℂ) (lam : ℂ) (i j : Fin p) :
    entryPoleOrder L lam i j ≤ resolventPoleOrder L lam := by
  rw [resolventPoleOrder_def]
  exact @Finset.le_sup ℕ (Fin p × Fin p) _ _ Finset.univ
    (fun ij : Fin p × Fin p ↦ entryPoleOrder L lam ij.1 ij.2) (i, j) (Finset.mem_univ _)

private lemma resolventPoleOrder_pos_of_det_eq_zero {p : ℕ} {L : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {lam : ℂ} (hL : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) lam)
    (hdet0 : (1 - L lam).det = 0)
    (hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0) :
    0 < resolventPoleOrder L lam ∧
      ∃ i₀ j₀ : Fin p, meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₀ j₀) lam < 0 := by
  have hex : ∃ i₀ j₀ : Fin p, meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₀ j₀) lam < 0 := by
    by_contra hnot
    push Not at hnot
    have hlim : ∀ i j : Fin p,
        ∃ Cij : ℂ, Tendsto (fun z ↦ (1 - L z)⁻¹ i j) (𝓝[≠] lam) (𝓝 Cij) := fun i j ↦
      tendsto_nhds_of_meromorphicOrderAt_nonneg
        (meromorphicAt_resolvent_entry hL hdet_ne i j) (hnot i j)
    choose C hC using hlim
    have hprod_lim : ∀ i j : Fin p,
        Tendsto (fun z ↦ ((1 - L z) * (1 - L z)⁻¹) i j) (𝓝[≠] lam)
          (𝓝 (((1 - L lam) * Matrix.of C) i j)) := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine tendsto_finsetSum univ fun m _ ↦ ?_
      have hLm : Tendsto (fun z ↦ (1 - L z) i m) (𝓝[≠] lam) (𝓝 ((1 - L lam) i m)) := by
        have hcont : ContinuousAt (fun z ↦ L z i m) lam := (hL i m).continuousAt
        have h1L : Tendsto (fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) i m - L z i m)
            (𝓝 lam) (𝓝 ((1 : Matrix (Fin p) (Fin p) ℂ) i m - L lam i m)) :=
          tendsto_const_nhds.sub hcont.tendsto
        exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h1L)
      exact hLm.mul (hC m j)
    have hprod_one : ∀ i j : Fin p,
        Tendsto (fun z ↦ ((1 - L z) * (1 - L z)⁻¹) i j) (𝓝[≠] lam)
          (𝓝 ((1 : Matrix (Fin p) (Fin p) ℂ) i j)) := by
      intro i j
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hdet_ne] with z hdz
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdz)]
    have heq : (1 - L lam) * Matrix.of C = 1 := by
      ext i j
      exact tendsto_nhds_unique (hprod_lim i j) (hprod_one i j)
    have hdet1 := congrArg Matrix.det heq
    rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  rcases hex with ⟨i₀, j₀, hord⟩
  have hlt0 : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₀ j₀) lam ≠ ⊤ := hord.ne_top
  have hval : (meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₀ j₀) lam).untop₀ < 0 := by
    have hcoe : ((meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₀ j₀) lam).untop₀ : WithTop ℤ) =
        meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₀ j₀) lam :=
      WithTop.coe_untop₀_of_ne_top hlt0
    rw [← hcoe] at hord
    exact WithTop.coe_lt_coe.mp hord
  have hpos_entry : 0 < entryPoleOrder L lam i₀ j₀ := by
    simp only [entryPoleOrder_def, hord, ↓reduceIte]
    omega
  have hle_sup : entryPoleOrder L lam i₀ j₀ ≤ resolventPoleOrder L lam :=
    entryPoleOrder_le_resolventPoleOrder L lam i₀ j₀
  exact ⟨lt_of_lt_of_le hpos_entry hle_sup, i₀, j₀, hord⟩

private lemma iteratedDeriv_sub_const_pow_of_lt {r k : ℕ} (hr : r < k) (lam : ℂ) :
    iteratedDeriv r (fun z : ℂ ↦ (z - lam) ^ k) lam = 0 := by
  rw [congrFun (iteratedDeriv_comp_sub_const r (fun w : ℂ ↦ w ^ k) lam) lam,
    sub_self, iteratedDeriv_fun_pow_zero]
  simp [hr.ne]

private lemma inv_factorial_mul_choose (r m : ℕ) (hm : m ≤ r) :
    ((r.factorial : ℂ)⁻¹) * (r.choose m : ℂ) =
      (m.factorial : ℂ)⁻¹ * ((r - m).factorial : ℂ)⁻¹ := by
  have hchoose : (r.choose m : ℂ) * (m.factorial : ℂ) * ((r - m).factorial : ℂ) =
      (r.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hrm0 : ((r - m).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - m))
  field_simp [hr0, hm0, hrm0]
  rw [hchoose]

private lemma eq_nhds_of_continuousAt_eq_nhdsNE {f g : ℂ → ℂ} {lam : ℂ}
    (hf : ContinuousAt f lam) (hg : ContinuousAt g lam) (hne : f =ᶠ[𝓝[≠] lam] g) :
    f =ᶠ[𝓝 lam] g := by
  have hlam : f lam = g lam :=
    tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hf.tendsto)
      ((tendsto_nhdsWithin_of_tendsto_nhds hg.tendsto).congr' hne.symm)
  rw [EventuallyEq, Filter.Eventually, mem_nhdsWithin] at hne
  rcases hne with ⟨U, hU_open, hU_mem, hU_eq⟩
  filter_upwards [hU_open.mem_nhds hU_mem] with z hzU
  by_cases hzx : z = lam
  · subst hzx; exact hlam
  · exact hU_eq ⟨hzU, hzx⟩

private lemma leibniz_matrix_mul_coeff_eq_zero {p k : ℕ}
    {F G : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hF : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ F z a b) lam)
    (hG : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ G z a b) lam)
    (hFG : ∀ a b : Fin p,
      (fun z ↦ (F z * G z) a b) =ᶠ[𝓝 lam]
        fun z ↦ (z - lam) ^ k * (1 : Matrix (Fin p) (Fin p) ℂ) a b)
    (j : Fin k) :
    let TF : ℕ → Matrix (Fin p) (Fin p) ℂ := fun m ↦
      (m.factorial : ℂ)⁻¹ • Matrix.of fun a b ↦ iteratedDeriv m (fun z ↦ F z a b) lam
    let TG : Fin k → Matrix (Fin p) (Fin p) ℂ := fun n ↦
      (((k - 1 - (n : ℕ)).factorial : ℂ)⁻¹) •
        Matrix.of fun a b ↦ iteratedDeriv (k - 1 - (n : ℕ)) (fun z ↦ G z a b) lam
    (∑ m : Fin k,
      if h : (j : ℕ) + (m : ℕ) < k then TF m * TG ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) = 0 := by
  intro TF TG
  let r : ℕ := k - 1 - (j : ℕ)
  have hj : (j : ℕ) < k := j.2
  have hr : r < k := by dsimp [r]; omega
  ext a b
  have hder0 : iteratedDeriv r (fun z ↦ (F z * G z) a b) lam = 0 := by
    have h1 := (hFG a b).iteratedDeriv_eq r
    rw [h1, iteratedDeriv_mul_const_field, iteratedDeriv_sub_const_pow_of_lt hr, zero_mul]
  have hder_sum :
      iteratedDeriv r (fun z ↦ (F z * G z) a b) lam =
        ∑ c : Fin p, iteratedDeriv r (fun z ↦ F z a c * G z c b) lam := by
    have hfn : (fun z ↦ (F z * G z) a b) = fun z ↦ ∑ c : Fin p, F z a c * G z c b := by
      ext z; simp [Matrix.mul_apply]
    rw [hfn]
    exact iteratedDeriv_fun_sum fun c _ ↦ ((hF a c).mul (hG c b)).contDiffAt
  rw [hder_sum] at hder0
  have hmul_zero : (r.factorial : ℂ)⁻¹ *
      (∑ c : Fin p, iteratedDeriv r (fun z ↦ F z a c * G z c b) lam) = 0 := by
    rw [hder0, mul_zero]
  have hexpand : (r.factorial : ℂ)⁻¹ *
      (∑ c : Fin p, iteratedDeriv r (fun z ↦ F z a c * G z c b) lam) =
      ∑ m ∈ range (r + 1),
        if h : (j : ℕ) + m < k then (TF m * TG ⟨(j : ℕ) + m, h⟩) a b else 0 := by
    have hterm : ∀ c : Fin p,
        iteratedDeriv r (fun z ↦ F z a c * G z c b) lam =
          ∑ m ∈ range (r + 1), (r.choose m : ℂ) *
            iteratedDeriv m (fun z ↦ F z a c) lam *
            iteratedDeriv (r - m) (fun z ↦ G z c b) lam := fun c ↦
      iteratedDeriv_mul (hF a c).contDiffAt (hG c b).contDiffAt
    simp_rw [hterm]
    rw [Finset.sum_comm, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hjk : (j : ℕ) + m < k := by dsimp [r] at hm_le; omega
    simp only [hjk, ↓reduceDIte]
    rw [Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    have hsub_eq : k - 1 - ((j : ℕ) + m) = r - m := by dsimp [r]; omega
    simp only [TF, TG, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hsub_eq]
    have hfac := inv_factorial_mul_choose r m hm_le
    calc
      (r.factorial : ℂ)⁻¹ *
          ((r.choose m : ℂ) * iteratedDeriv m (fun z ↦ F z a c) lam *
            iteratedDeriv (r - m) (fun z ↦ G z c b) lam)
        = ((r.factorial : ℂ)⁻¹ * (r.choose m : ℂ)) *
            iteratedDeriv m (fun z ↦ F z a c) lam *
            iteratedDeriv (r - m) (fun z ↦ G z c b) lam := by ring
      _ = ((m.factorial : ℂ)⁻¹ * ((r - m).factorial : ℂ)⁻¹) *
            iteratedDeriv m (fun z ↦ F z a c) lam *
            iteratedDeriv (r - m) (fun z ↦ G z c b) lam := by rw [hfac]
      _ = ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z ↦ F z a c) lam) *
            (((r - m).factorial : ℂ)⁻¹ *
              iteratedDeriv (r - m) (fun z ↦ G z c b) lam) := by ring
  rw [hexpand] at hmul_zero
  rw [Matrix.sum_apply, Matrix.zero_apply, ← hmul_zero]
  let S : Finset (Fin k) := univ.filter fun m : Fin k ↦ (j : ℕ) + (m : ℕ) < k
  have hfilt :
      (∑ m : Fin k,
        (if h : (j : ℕ) + (m : ℕ) < k then TF m * TG ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) a b) =
      ∑ m ∈ S,
        if h : (j : ℕ) + (m : ℕ) < k then (TF m * TG ⟨(j : ℕ) + (m : ℕ), h⟩) a b else 0 := by
    have huniv :
        (∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then TF m * TG ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) a b) =
        ∑ m ∈ (univ : Finset (Fin k)),
          if h : (j : ℕ) + (m : ℕ) < k then (TF m * TG ⟨(j : ℕ) + (m : ℕ), h⟩) a b else 0 := by
      refine sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> rfl
    rw [huniv]
    symm
    refine sum_subset (subset_univ S) fun m _ hm ↦ ?_
    simp only [S, mem_filter, mem_univ, true_and] at hm
    simp [hm]
  have hbij :
      (∑ m ∈ S,
        if h : (j : ℕ) + (m : ℕ) < k then (TF m * TG ⟨(j : ℕ) + (m : ℕ), h⟩) a b else 0) =
      ∑ m ∈ range (r + 1),
        if h : (j : ℕ) + m < k then (TF m * TG ⟨(j : ℕ) + m, h⟩) a b else 0 := by
    refine sum_bij'
      (fun m _ ↦ (m : ℕ))
      (fun m hm ↦ ⟨m, by have hm' := Nat.lt_succ_iff.mp (mem_range.mp hm); dsimp [r] at hm'; omega⟩)
      (fun m hm ↦ by
        simp only [S, mem_filter, mem_univ, true_and] at hm
        rw [mem_range]; dsimp [r]; omega)
      (fun m hm ↦ by
        have hm_le := Nat.lt_succ_iff.mp (mem_range.mp hm)
        simp only [S, mem_filter, mem_univ, true_and]
        dsimp [r] at hm_le; omega)
      (fun _ _ ↦ Fin.ext rfl)
      (fun _ _ ↦ rfl)
      (fun m hm ↦ by
        simp only [S, mem_filter, mem_univ, true_and] at hm
        simp [hm])
  rw [hfilt, hbij]

/-- **Analytic resolvent Laurent–Taylor pole theorem** (`arXiv:2507.21887v1`, Subsection 2.3,
Equations (2.1)–(2.12), lines 538–635):
given $L : \mathbb{C} \to \mathbb{C}^{p \times p}$ analytic at $\lambda$ such that
$\det(\mathbf{I}_p - L(\lambda)) = 0$ and $\det(\mathbf{I}_p - L(z)) \ne 0$ on a punctured
neighborhood of $\lambda$, let $k = \mathtt{k}_\lambda$ be `resolventPoleOrder L lam`,
$A = \mathrm{resolventPoleMatrices}\;L\;\lambda$, and $D_m = L^{(m)}(\lambda) / m!$. Then
$k \ge 1$, $p \ge 1$, $(z - \lambda)^k (\mathbf{I}_p - L(z))^{-1}$ is analytic at $\lambda$,
some entry has exact pole order $k$, $A_{\lambda, k} \ne 0$, and both the left block-Kronecker
fixed-point equation (2.8)/(2.12) and the symmetric right pole equations hold. -/
theorem resolvent_pole_fixed_point_of_analytic {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hL : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) lam)
    (hdet0 : (1 - L lam).det = 0)
    (hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0) :
    let k := resolventPoleOrder L lam
    let A := resolventPoleMatrices L lam
    let D : ℕ → Matrix (Fin p) (Fin p) ℂ := fun m ↦
      (m.factorial : ℂ)⁻¹ • Matrix.of fun i j ↦ iteratedDeriv m (fun z ↦ L z i j) lam
    0 < resolventPoleOrder L lam ∧
      0 < p ∧
      (∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z i j) lam) ∧
      (∀ i j : Fin p,
        0 ≤ meromorphicOrderAt (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i j) lam) ∧
      (∃ i j : Fin p, Complex.IsPoleOfOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam k) ∧
      (∀ i j : Fin p, Complex.IsPoleAt (fun z ↦ (1 - L z)⁻¹ i j) lam →
        ∃ m ≤ k, Complex.IsPoleOfOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam m) ∧
      (∀ hk : 0 < k, A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≠ 0) ∧
      blockLaplaceMatrix k D * stackPoleMatrices A = stackPoleMatrices A ∧
      ∀ j : Fin k, A j = ∑ m : Fin k,
        if h : (j : ℕ) + (m : ℕ) < k then A ⟨(j : ℕ) + (m : ℕ), h⟩ * D m else 0 := by
  intro k A D
  obtain ⟨hk_pos, i₀, j₀, _⟩ := resolventPoleOrder_pos_of_det_eq_zero hL hdet0 hdet_ne
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
  have hmR : ∀ i j : Fin p, MeromorphicAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
    meromorphicAt_resolvent_entry hL hdet_ne
  have hord_le : ∀ i j : Fin p, -(k : ℤ) ≤ meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam := by
    intro i j
    by_cases hneg : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam < 0
    · have hnt : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam ≠ ⊤ := hneg.ne_top
      have hcoe : ((meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ : WithTop ℤ) =
          meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
        WithTop.coe_untop₀_of_ne_top hnt
      have huntop_neg : (meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ < 0 := by
        rw [← hcoe] at hneg; exact WithTop.coe_lt_coe.mp hneg
      have hent : (entryPoleOrder L lam i j : ℤ) =
          -(meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ := by
        simp only [entryPoleOrder_def, hneg, ↓reduceIte]; omega
      have hle : entryPoleOrder L lam i j ≤ k :=
        entryPoleOrder_le_resolventPoleOrder L lam i j
      rw [← hcoe]; norm_cast; omega
    · exact le_trans (by norm_cast; omega) (not_lt.mp hneg)
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - lam) ^ k) lam :=
    (analyticAt_id.sub analyticAt_const).pow k
  have hpow_ord : meromorphicOrderAt (fun z : ℂ ↦ (z - lam) ^ k) lam = (k : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hpow_an.meromorphicAt).mpr
      ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by simp⟩
  have hmF : ∀ i j : Fin p,
      MeromorphicAt (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i j) lam := fun i j ↦
    hpow_an.meromorphicAt.mul (hmR i j)
  have hordF_nn : ∀ i j : Fin p,
      0 ≤ meromorphicOrderAt (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i j) lam := by
    intro i j
    have hmul : meromorphicOrderAt (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i j) lam =
        meromorphicOrderAt (fun z ↦ (z - lam) ^ k) lam +
          meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
      meromorphicOrderAt_mul hpow_an.meromorphicAt (hmR i j)
    rw [hmul, hpow_ord]
    have h := hord_le i j
    rcases eq_or_ne (meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam) ⊤ with htop | hnt
    · rw [htop]; simp
    · lift meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam to ℤ using hnt with m
      norm_cast at h ⊢; omega
  have hH_an : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z i j) lam := by
    intro i j
    have hfn : (fun z ↦ resolventRegularPart L lam z i j) =
        toMeromorphicNFAt (fun w ↦ (w - lam) ^ k * (1 - L w)⁻¹ i j) lam := by
      ext z; rw [resolventRegularPart_apply]
    rw [hfn]
    exact (hmF i j).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (hordF_nn i j)
  have hH_eq : ∀ i j : Fin p,
      (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam]
        (fun z ↦ resolventRegularPart L lam z i j) := by
    intro i j
    filter_upwards [(hmF i j).eq_nhdsNE_toMeromorphicNFAt] with z hz
    simpa [resolventRegularPart_apply] using hz
  obtain ⟨⟨i₁, j₁⟩, _, hsup_eq⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
    (fun ij : Fin p × Fin p ↦ entryPoleOrder L lam ij.1 ij.2)
  dsimp only at hsup_eq
  have hk_eq₁ : k = entryPoleOrder L lam i₁ j₁ := by
    change resolventPoleOrder L lam = entryPoleOrder L lam i₁ j₁
    rw [resolventPoleOrder_def]; exact hsup_eq
  have hneg₁ : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam < 0 := by
    by_contra hnot
    have h0 : entryPoleOrder L lam i₁ j₁ = 0 := by
      simp only [entryPoleOrder_def, hnot, ↓reduceIte]
    have heq0 : k = 0 := hk_eq₁.trans h0
    omega
  have hord₁ : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam = -(k : ℤ) := by
    have hnt := hneg₁.ne_top
    have hcoe : ((meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam).untop₀ : WithTop ℤ) =
        meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam :=
      WithTop.coe_untop₀_of_ne_top hnt
    have huntop_neg : (meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam).untop₀ < 0 := by
      rw [← hcoe] at hneg₁; exact WithTop.coe_lt_coe.mp hneg₁
    have hent : (entryPoleOrder L lam i₁ j₁ : ℤ) =
        -(meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam).untop₀ := by
      simp only [entryPoleOrder_def, hneg₁, ↓reduceIte]; omega
    rw [← hcoe, show (k : ℤ) = (entryPoleOrder L lam i₁ j₁ : ℤ) by exact_mod_cast hk_eq₁,
      hent]
    norm_cast; ring
  have hpole₁ : Complex.IsPoleOfOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam k :=
    (Complex.isPoleOfOrderAt_iff).mpr ⟨hk_pos, hmR i₁ j₁, hord₁⟩
  have hH_nz : resolventRegularPart L lam lam i₁ j₁ ≠ 0 := by
    have hordF₁ : meromorphicOrderAt (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i₁ j₁) lam = 0 := by
      have hmul : meromorphicOrderAt (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i₁ j₁) lam =
          meromorphicOrderAt (fun z ↦ (z - lam) ^ k) lam +
            meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i₁ j₁) lam :=
        meromorphicOrderAt_mul hpow_an.meromorphicAt (hmR i₁ j₁)
      rw [hmul, hpow_ord, hord₁]
      norm_cast; ring
    rw [resolventRegularPart_apply]
    exact (hmF i₁ j₁).meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.mp hordF₁
  have hAtop_nz : ∀ hk : 0 < k, A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≠ 0 := fun hk hzero ↦ by
    have he := congrFun (congrFun hzero i₁) j₁
    dsimp only [A] at he
    rw [resolventPoleMatrices_apply] at he
    have hsub0 : resolventPoleOrder L lam - 1 - (k - 1) = 0 := by
      change k - 1 - (k - 1) = 0; omega
    simp only [hsub0, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, Matrix.zero_apply] at he
    exact hH_nz he
  have h_all_poles : ∀ i j : Fin p, Complex.IsPoleAt (fun z ↦ (1 - L z)⁻¹ i j) lam →
      ∃ m ≤ k, Complex.IsPoleOfOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam m := by
    intro i j hpole
    have hneg : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam < 0 :=
      (Complex.isPoleAt_iff.mp hpole).2
    have hnt := hneg.ne_top
    have hcoe : ((meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ : WithTop ℤ) =
        meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
      WithTop.coe_untop₀_of_ne_top hnt
    have huntop_neg : (meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ < 0 := by
      rw [← hcoe] at hneg; exact WithTop.coe_lt_coe.mp hneg
    have hle_k : entryPoleOrder L lam i j ≤ k :=
      entryPoleOrder_le_resolventPoleOrder L lam i j
    refine ⟨entryPoleOrder L lam i j, hle_k, ?_⟩
    rw [Complex.isPoleOfOrderAt_iff]
    refine ⟨?_, hmR i j, ?_⟩
    · simp only [entryPoleOrder_def, hneg, ↓reduceIte]; omega
    · have hent : (entryPoleOrder L lam i j : ℤ) =
          -(meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ := by
        simp only [entryPoleOrder_def, hneg, ↓reduceIte]; omega
      rw [← hcoe, hent]; norm_cast; ring
  have h1L_an : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ (1 - L z) a b) lam := fun a b ↦ by
    have hfn : (fun z ↦ (1 - L z) a b) =
        fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) a b - L z a b := by
      ext z; simp
    rw [hfn]
    exact analyticAt_const.sub (hL a b)
  have h_left_prod : ∀ a b : Fin p,
      (fun z ↦ ((1 - L z) * resolventRegularPart L lam z) a b) =ᶠ[𝓝 lam]
        (fun z ↦ (z - lam) ^ k * (1 : Matrix (Fin p) (Fin p) ℂ) a b) := fun a b ↦ by
    refine eq_nhds_of_continuousAt_eq_nhdsNE ?_ ((hpow_an.continuousAt).mul continuousAt_const) ?_
    · have hcon : ContinuousAt
          (fun z ↦ ∑ c : Fin p, (1 - L z) a c * resolventRegularPart L lam z c b) lam :=
        (analyticAt_finset_sum univ (fun c z ↦ (1 - L z) a c * resolventRegularPart L lam z c b)
          lam fun c _ ↦ (h1L_an a c).mul (hH_an c b)).continuousAt
      simpa only [Matrix.mul_apply] using hcon
    · have hall : ∀ᶠ z in 𝓝[≠] lam,
          ∀ i j : Fin p, (z - lam) ^ k * (1 - L z)⁻¹ i j = resolventRegularPart L lam z i j :=
        eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hH_eq i j
      filter_upwards [hdet_ne, hall] with z hdz hHz
      have hmul : ((1 - L z) * resolventRegularPart L lam z) a b =
          ∑ c : Fin p, (1 - L z) a c * ((z - lam) ^ k * (1 - L z)⁻¹ c b) := by
        rw [Matrix.mul_apply]; exact sum_congr rfl fun c _ ↦ by rw [← hHz c b]
      have hfac : (∑ c : Fin p, (1 - L z) a c * ((z - lam) ^ k * (1 - L z)⁻¹ c b)) =
          (z - lam) ^ k * ((1 - L z) * (1 - L z)⁻¹) a b := by
        rw [Matrix.mul_apply, mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
      rw [hmul, hfac, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdz)]
  have h_right_prod : ∀ a b : Fin p,
      (fun z ↦ (resolventRegularPart L lam z * (1 - L z)) a b) =ᶠ[𝓝 lam]
        (fun z ↦ (z - lam) ^ k * (1 : Matrix (Fin p) (Fin p) ℂ) a b) := fun a b ↦ by
    refine eq_nhds_of_continuousAt_eq_nhdsNE ?_ ((hpow_an.continuousAt).mul continuousAt_const) ?_
    · have hcon : ContinuousAt
          (fun z ↦ ∑ c : Fin p, resolventRegularPart L lam z a c * (1 - L z) c b) lam :=
        (analyticAt_finset_sum univ (fun c z ↦ resolventRegularPart L lam z a c * (1 - L z) c b)
          lam fun c _ ↦ (hH_an a c).mul (h1L_an c b)).continuousAt
      simpa only [Matrix.mul_apply] using hcon
    · have hall : ∀ᶠ z in 𝓝[≠] lam,
          ∀ i j : Fin p, (z - lam) ^ k * (1 - L z)⁻¹ i j = resolventRegularPart L lam z i j :=
        eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hH_eq i j
      filter_upwards [hdet_ne, hall] with z hdz hHz
      have hmul : (resolventRegularPart L lam z * (1 - L z)) a b =
          ∑ c : Fin p, ((z - lam) ^ k * (1 - L z)⁻¹ a c) * (1 - L z) c b := by
        rw [Matrix.mul_apply]; exact sum_congr rfl fun c _ ↦ by rw [← hHz a c]
      have hfac : (∑ c : Fin p, ((z - lam) ^ k * (1 - L z)⁻¹ a c) * (1 - L z) c b) =
          (z - lam) ^ k * ((1 - L z)⁻¹ * (1 - L z)) a b := by
        rw [Matrix.mul_apply, mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
      rw [hmul, hfac, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdz)]
  let T : ℕ → Matrix (Fin p) (Fin p) ℂ := fun m ↦
    (m.factorial : ℂ)⁻¹ • Matrix.of fun i j ↦ iteratedDeriv m (fun z ↦ (1 - L z) i j) lam
  have hT_eq : ∀ m : ℕ,
      T m = (if m = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) - D m := by
    intro m
    ext i j
    cases m with
    | zero => simp [T, D]
    | succ m =>
      have hfn : (fun z ↦ (1 - L z) i j) =
          fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) i j - L z i j := by
        ext z; simp
      simp only [T, D, Nat.succ_ne_zero, ↓reduceIte, zero_sub, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hfn]
      rw [iteratedDeriv_const_sub (Nat.succ_pos m), iteratedDeriv_neg, mul_neg]
  have h_leibniz_left : ∀ j : Fin k,
      (∑ m : Fin k,
        if h : (j : ℕ) + (m : ℕ) < k then T m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) = 0 :=
    leibniz_matrix_mul_coeff_eq_zero h1L_an hH_an h_left_prod
  have h_leibniz_right : ∀ j : Fin k,
      (∑ m : Fin k,
        if h : (j : ℕ) + (m : ℕ) < k then A ⟨(j : ℕ) + (m : ℕ), h⟩ * T m else 0) = 0 := by
    intro j
    let Ft : ℂ → Matrix (Fin p) (Fin p) ℂ := fun z ↦ Matrix.of fun a b ↦ (1 - L z) b a
    let Ht : ℂ → Matrix (Fin p) (Fin p) ℂ :=
      fun z ↦ Matrix.of fun a b ↦ resolventRegularPart L lam z b a
    have h1L_t : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ Ft z a b) lam :=
      fun a b ↦ h1L_an b a
    have hH_t : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ Ht z a b) lam :=
      fun a b ↦ hH_an b a
    have hprod_t : ∀ a b : Fin p,
        (fun z ↦ (Ft z * Ht z) a b) =ᶠ[𝓝 lam]
          (fun z ↦ (z - lam) ^ k * (1 : Matrix (Fin p) (Fin p) ℂ) a b) := by
      intro a b
      have hmul_t : ∀ z, (Ft z * Ht z) a b =
          (resolventRegularPart L lam z * (1 - L z)) b a := by
        intro z
        simp only [Ft, Ht, Matrix.mul_apply, Matrix.of_apply]
        exact sum_congr rfl fun c _ ↦ mul_comm _ _
      simp_rw [hmul_t]
      simpa [Matrix.one_apply, eq_comm] using h_right_prod b a
    have ht := leibniz_matrix_mul_coeff_eq_zero h1L_t hH_t hprod_t j
    have htrans := congrArg Matrix.transpose ht
    rw [Matrix.transpose_zero, Matrix.transpose_sum] at htrans
    refine Eq.trans ?_ htrans
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases h : (j : ℕ) + (m : ℕ) < k
    · simp only [h, ↓reduceDIte, Matrix.transpose_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · ext a b
        dsimp [A, Ht]
        rw [resolventPoleMatrices_apply]
      · ext a b
        simp [T, Ft, Matrix.transpose_apply]
    · simp [h]
  have hfixL : ∀ j : Fin k, A j = ∑ m : Fin k,
      if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0 :=
    fun j ↦ (pole_coeff_fixed_point_iff D A j).mp (by
      have hj := h_leibniz_left j
      simpa only [hT_eq] using hj)
  have hfixR : ∀ j : Fin k, A j = ∑ m : Fin k,
      if h : (j : ℕ) + (m : ℕ) < k then A ⟨(j : ℕ) + (m : ℕ), h⟩ * D m else 0 := by
    intro j
    have hj := h_leibniz_right j
    simp_rw [hT_eq] at hj
    have hsplit : (∑ m : Fin k, if h : (j : ℕ) + (m : ℕ) < k then
          A ⟨(j : ℕ) + (m : ℕ), h⟩ *
            ((if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) - D m)
          else 0) =
        A j - ∑ m : Fin k, if h : (j : ℕ) + (m : ℕ) < k then
          A ⟨(j : ℕ) + (m : ℕ), h⟩ * D m else 0 := by
      have h1 : (∑ m : Fin k, if h : (j : ℕ) + (m : ℕ) < k then
            A ⟨(j : ℕ) + (m : ℕ), h⟩ *
              ((if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) - D m)
            else 0) =
          (∑ m : Fin k, if h : (j : ℕ) + (m : ℕ) < k then
            A ⟨(j : ℕ) + (m : ℕ), h⟩ *
              (if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) else 0) -
          ∑ m : Fin k, if h : (j : ℕ) + (m : ℕ) < k then
            A ⟨(j : ℕ) + (m : ℕ), h⟩ * D m else 0 := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun m _ ↦ ?_
        by_cases h : (j : ℕ) + (m : ℕ) < k
        · simp [h, Matrix.mul_sub]
        · simp [h]
      rw [h1]
      congr 1
      let z0 : Fin k := ⟨0, hk_pos⟩
      rw [sum_eq_single z0]
      · simp [z0]
      · intro m _ hm
        have hne : (m : ℕ) ≠ 0 := fun hv ↦ hm (Fin.ext hv)
        by_cases h : (j : ℕ) + (m : ℕ) < k <;> simp [h, hne]
      · intro hmem; exact (hmem (mem_univ z0)).elim
    rw [hsplit, sub_eq_zero] at hj
    exact hj
  exact ⟨hk_pos, hp_pos, hH_an, hordF_nn, ⟨i₁, j₁, hpole₁⟩, h_all_poles, hAtop_nz,
    (stackPoleMatrices_fixed_point_iff D A).mpr hfixL, hfixR⟩

/-- **Laurent series representation (2.3) (`\label{eq:(Ip-Lmu)^-1 Laurent}`)**:
around an isolated determinant zero $\lambda$,
$(\mathbf{I}_p - L(z))^{-1} = \sum_{n=1}^{\mathtt{k}_\lambda} A_{\lambda, n}
(z - \lambda)^{-n} + h_1(z)$ on a punctured neighborhood of $\lambda$, where $h_1$ has analytic
entries at $\lambda$. -/
theorem resolvent_laurent_expansion_of_analytic {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hL : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) lam)
    (hdet0 : (1 - L lam).det = 0)
    (hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0) :
    let k := resolventPoleOrder L lam
    let A := resolventPoleMatrices L lam
    ∃ Hrem : ℂ → Matrix (Fin p) (Fin p) ℂ,
      (∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ Hrem z i j) lam) ∧
      ∀ᶠ z in 𝓝[≠] lam,
        (1 - L z)⁻¹ =
          (∑ n : Fin k, (z - lam) ^ (-((n : ℕ) + 1 : ℤ)) • A n) + Hrem z := by
  intro k A
  have hspec := resolvent_pole_fixed_point_of_analytic hL hdet0 hdet_ne
  have hk_pos : 0 < k := hspec.1
  have hH_an : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z i j) lam :=
    hspec.2.2.1
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - lam) ^ k) lam :=
    (analyticAt_id.sub analyticAt_const).pow k
  have hmR : ∀ i j : Fin p, MeromorphicAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
    meromorphicAt_resolvent_entry hL hdet_ne
  have hmF : ∀ i j : Fin p,
      MeromorphicAt (fun w ↦ (w - lam) ^ k * (1 - L w)⁻¹ i j) lam := fun i j ↦
    hpow_an.meromorphicAt.mul (hmR i j)
  have hH_eq : ∀ i j : Fin p,
      (fun z ↦ (z - lam) ^ k * (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam]
        (fun z ↦ resolventRegularPart L lam z i j) := by
    intro i j
    filter_upwards [(hmF i j).eq_nhdsNE_toMeromorphicNFAt] with z hz
    simpa [resolventRegularPart_apply] using hz
  have hEntry : ∀ i j : Fin p, ∃ g : ℂ → ℂ, AnalyticAt ℂ g lam ∧
      ∀ᶠ z in 𝓝 lam,
        resolventRegularPart L lam z i j -
          (∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
            iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) *
            (z - lam) ^ m) = (z - lam) ^ k * g z := by
    intro i j
    let f : ℂ → ℂ := fun z ↦ resolventRegularPart L lam z i j
    let poly : ℂ → ℂ := fun z ↦
      ∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ * iteratedDeriv m f lam) * (z - lam) ^ m
    have hpoly_an : AnalyticAt ℂ poly lam := analyticAt_finset_sum _ _ lam fun m _ ↦
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow m)
    have hdiff_an : AnalyticAt ℂ (fun z ↦ f z - poly z) lam := (hH_an i j).sub hpoly_an
    have hder_zero : ∀ r < k, iteratedDeriv r (fun z ↦ f z - poly z) lam = 0 := by
      intro r hr
      rw [show (fun z ↦ f z - poly z) = f - poly by rfl,
        iteratedDeriv_sub (hH_an i j).contDiffAt hpoly_an.contDiffAt]
      have hpoly_der : iteratedDeriv r poly lam = iteratedDeriv r f lam := by
        have hfn : poly = fun z ↦ ∑ m ∈ range k,
            ((m.factorial : ℂ)⁻¹ * iteratedDeriv m f lam) * (z - lam) ^ m := rfl
        rw [hfn, iteratedDeriv_fun_sum fun m _ ↦
          (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow m)).contDiffAt]
        rw [sum_eq_single r]
        · rw [iteratedDeriv_const_mul_field,
            congrFun (iteratedDeriv_comp_sub_const r (fun w : ℂ ↦ w ^ r) lam) lam,
            sub_self, iteratedDeriv_fun_pow_zero]
          simp only [↓reduceIte]
          have hfac0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          field_simp [hfac0]
        · intro m _ hne
          rw [iteratedDeriv_const_mul_field,
            congrFun (iteratedDeriv_comp_sub_const r (fun w : ℂ ↦ w ^ m) lam) lam,
            sub_self, iteratedDeriv_fun_pow_zero]
          simp [hne.symm]
        · intro hmem; exact (hmem (mem_range.mpr hr)).elim
      rw [hpoly_der, sub_self]
    have hord : (k : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - poly z) lam :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdiff_an).mpr hder_zero
    obtain ⟨g, hg_an, hg_eq⟩ := (natCast_le_analyticOrderAt hdiff_an).mp hord
    exact ⟨g, hg_an, hg_eq.mono fun z hz ↦ by simpa only [f, poly, smul_eq_mul] using hz⟩
  choose G hG_an hG_eq using hEntry
  refine ⟨fun z ↦ Matrix.of fun i j ↦ G i j z, fun i j ↦ hG_an i j, ?_⟩
  have hH_all : ∀ᶠ z in 𝓝[≠] lam, ∀ i j : Fin p,
      (z - lam) ^ k * (1 - L z)⁻¹ i j = resolventRegularPart L lam z i j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hH_eq i j
  have hG_all : ∀ᶠ z in 𝓝[≠] lam, ∀ i j : Fin p,
      resolventRegularPart L lam z i j -
        (∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
          iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) * (z - lam) ^ m) =
        (z - lam) ^ k * G i j z :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      eventually_nhdsWithin_of_eventually_nhds (hG_eq i j)
  filter_upwards [self_mem_nhdsWithin, hH_all, hG_all] with z hzne hHz hGz
  have hsub0 : z - lam ≠ 0 := sub_ne_zero.mpr hzne
  have hpow0 : (z - lam) ^ k ≠ 0 := pow_ne_zero k hsub0
  ext i j
  have hpoly : resolventRegularPart L lam z i j =
      (∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
        iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) * (z - lam) ^ m) +
      (z - lam) ^ k * G i j z :=
    (eq_add_of_sub_eq (hGz i j)).trans (add_comm _ _)
  rw [← hHz i j] at hpoly
  have hdiv : (1 - L z)⁻¹ i j =
      (∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
        iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) *
        (z - lam) ^ ((m : ℤ) - k)) + G i j z := by
    calc
      (1 - L z)⁻¹ i j
        = ((z - lam) ^ k)⁻¹ * ((z - lam) ^ k * (1 - L z)⁻¹ i j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpow0, one_mul]
      _ = ((z - lam) ^ k)⁻¹ * ((∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
              iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) *
              (z - lam) ^ m) + (z - lam) ^ k * G i j z) := by rw [hpoly]
      _ = (∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
              iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) *
              ((z - lam) ^ m * ((z - lam) ^ k)⁻¹)) + G i j z := by
            rw [mul_add, mul_sum, ← mul_assoc, inv_mul_cancel₀ hpow0, one_mul]
            congr 1; refine sum_congr rfl fun m _ ↦ by ring
      _ = (∑ m ∈ range k, ((m.factorial : ℂ)⁻¹ *
              iteratedDeriv m (fun w ↦ resolventRegularPart L lam w i j) lam) *
              (z - lam) ^ ((m : ℤ) - k)) + G i j z := by
            congr 1; refine sum_congr rfl fun m _ ↦ ?_
            rw [zpow_sub₀ hsub0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [hdiv]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  congr 1
  refine sum_bij'
    (fun m _ ↦ ⟨k - 1 - m, by omega⟩)
    (fun n _ ↦ k - 1 - (n : ℕ))
    (fun m _ ↦ mem_univ _)
    (fun n _ ↦ mem_range.mpr (by have := n.2; omega))
    (fun m hm ↦ by rw [mem_range] at hm; dsimp; omega)
    (fun n _ ↦ Fin.ext (by have := n.2; dsimp; omega))
    (fun m hm ↦ by
      rw [mem_range] at hm
      have hsub : resolventPoleOrder L lam - 1 - (k - 1 - m) = m := by
        change k - 1 - (k - 1 - m) = m; omega
      have hexp : (-(((k - 1 - m : ℕ) + 1 : ℤ))) = (m : ℤ) - k := by omega
      dsimp only [A]
      rw [resolventPoleMatrices_apply, hsub, hexp]
      ring)

private lemma analyticAt_iteratedDeriv_im_eq_zero (m : ℕ) :
    ∀ (f : ℂ → ℂ) {a : ℝ}, AnalyticAt ℂ f (a : ℂ) →
      (∀ᶠ t : ℝ in 𝓝 a, (f (t : ℂ)).im = 0) →
      ∀ᶠ t : ℝ in 𝓝 a, (iteratedDeriv m f (t : ℂ)).im = 0 := by
  induction m with
  | zero => intro f a _ hreal; simpa using hreal
  | succ m ih =>
    intro f a hf hreal
    have hfan : ∀ᶠ t : ℝ in 𝓝 a, AnalyticAt ℂ f (t : ℂ) :=
      continuous_ofReal.continuousAt.tendsto.eventually hf.eventually_analyticAt
    have hreal_ev : ∀ᶠ t₀ : ℝ in 𝓝 a, ∀ᶠ t : ℝ in 𝓝 t₀, (f (t : ℂ)).im = 0 :=
      eventually_eventually_nhds.mpr hreal
    have hderiv_real : ∀ᶠ t₀ : ℝ in 𝓝 a, (deriv f (t₀ : ℂ)).im = 0 := by
      filter_upwards [hfan, hreal_ev] with t₀ ht₀_an ht₀_real
      have hd1 : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) ((deriv f (t₀ : ℂ)).im) t₀ :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀
          (ht₀_an.differentiableAt.hasDerivAt.comp_ofReal)
      have hd0 : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) 0 t₀ :=
        (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ht₀_real
      exact hd1.unique hd0
    have hstep := ih (deriv f) hf.deriv hderiv_real
    filter_upwards [hstep] with t ht
    simpa [iteratedDeriv_succ'] using ht

private lemma matrix_inv_im_eq_zero_of_im_eq_zero {p : ℕ}
    (M : Matrix (Fin p) (Fin p) ℂ) (_ : M.det ≠ 0)
    (hreal : ∀ i j : Fin p, (M i j).im = 0) (i j : Fin p) :
    (M⁻¹ i j).im = 0 := by
  let R : Matrix (Fin p) (Fin p) ℝ := M.map Complex.re
  have hMR : M = R.map Complex.ofReal := by
    ext a b; exact Complex.ext rfl (hreal a b)
  have hinv : M⁻¹ = R⁻¹.map Complex.ofReal := by
    rw [hMR, Matrix.inv_def, Matrix.inv_def]
    have hRhom : R.map Complex.ofReal = R.map Complex.ofRealHom := rfl
    have hdet_eq : (R.map Complex.ofReal).det = (R.det : ℂ) := by
      rw [hRhom, ← RingHom.mapMatrix_apply Complex.ofRealHom R,
        ← RingHom.map_det Complex.ofRealHom R]
      rfl
    have hadj_eq : (R.map Complex.ofReal).adjugate = R.adjugate.map Complex.ofReal := by
      rw [hRhom, ← RingHom.mapMatrix_apply Complex.ofRealHom R,
        ← RingHom.map_adjugate Complex.ofRealHom R, RingHom.mapMatrix_apply]
      rfl
    rw [hdet_eq, hadj_eq, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
    ext a b; simp [Matrix.map_apply]
  rw [hinv, Matrix.map_apply, Complex.ofReal_im]

/-- **Realness of pole coefficient matrices at a real pole** (used for $\lambda = \alpha \in
\mathbb{R}$ in Remark 2.2): if $\mathrm{Im}(\lambda) = 0$ and $L(s)$ has real entries for real
$s$ near $\lambda$, then every `resolventPoleMatrices L lam n` has real entries. -/
theorem resolventPoleMatrices_im_eq_zero {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hL : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) lam)
    (hdet0 : (1 - L lam).det = 0)
    (hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0)
    (hlam_im : lam.im = 0)
    (hL_real : ∀ᶠ s : ℝ in 𝓝[≠] lam.re, ∀ i j : Fin p, (L (s : ℂ) i j).im = 0)
    (n : Fin (resolventPoleOrder L lam)) (i j : Fin p) :
    (resolventPoleMatrices L lam n i j).im = 0 := by
  have hspec := resolvent_pole_fixed_point_of_analytic hL hdet0 hdet_ne
  have hH_an : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z a b) lam :=
    hspec.2.2.1
  have hmR : ∀ a b : Fin p, MeromorphicAt (fun z ↦ (1 - L z)⁻¹ a b) lam :=
    meromorphicAt_resolvent_entry hL hdet_ne
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - lam) ^ resolventPoleOrder L lam) lam :=
    (analyticAt_id.sub analyticAt_const).pow _
  have hmF : MeromorphicAt
      (fun w ↦ (w - lam) ^ resolventPoleOrder L lam * (1 - L w)⁻¹ i j) lam :=
    hpow_an.meromorphicAt.mul (hmR i j)
  have hH_eq : (fun z ↦ (z - lam) ^ resolventPoleOrder L lam * (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam]
      (fun z ↦ resolventRegularPart L lam z i j) := by
    filter_upwards [hmF.eq_nhdsNE_toMeromorphicNFAt] with z hz
    simpa [resolventRegularPart_apply] using hz
  have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl hlam_im
  have hcont_re : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] lam.re) (𝓝[≠] lam) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [hlam_eq]
      exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hlam_eq]
      exact fun h ↦ hs (Complex.ofReal_inj.mp h)
  have hdet_real : ∀ᶠ s : ℝ in 𝓝[≠] lam.re, (1 - L (s : ℂ)).det ≠ 0 :=
    hcont_re.eventually hdet_ne
  have hH_real_ne : ∀ᶠ s : ℝ in 𝓝[≠] lam.re, resolventRegularPart L lam (s : ℂ) i j =
      ((s : ℂ) - lam) ^ resolventPoleOrder L lam * (1 - L (s : ℂ))⁻¹ i j :=
    (hcont_re.eventually hH_eq).mono fun s hs ↦ hs.symm
  have him_ne : ∀ᶠ s : ℝ in 𝓝[≠] lam.re, (resolventRegularPart L lam (s : ℂ) i j).im = 0 := by
    filter_upwards [hL_real, hdet_real, hH_real_ne] with s hLs hds hHs
    rw [hHs]
    have hpow_im : (((s : ℂ) - lam) ^ resolventPoleOrder L lam).im = 0 := by
      rw [hlam_eq, ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_im]
    have hinv_im : ((1 - L (s : ℂ))⁻¹ i j).im = 0 :=
      matrix_inv_im_eq_zero_of_im_eq_zero (1 - L (s : ℂ)) hds
        (fun a b ↦ by
          simp only [Matrix.sub_apply, Matrix.one_apply, Complex.sub_im, hLs a b, sub_zero]
          split_ifs <;> simp) i j
    rw [Complex.mul_im, hpow_im, hinv_im, mul_zero, zero_mul, add_zero]
  have han_re : AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z i j) (lam.re : ℂ) :=
    (congrArg (AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z i j)) hlam_eq).mp (hH_an i j)
  have him_nhds : ∀ᶠ s : ℝ in 𝓝 lam.re, (resolventRegularPart L lam (s : ℂ) i j).im = 0 := by
    have hcont_s : ContinuousAt (fun s : ℝ ↦ (resolventRegularPart L lam (s : ℂ) i j).im) lam.re :=
      Complex.continuous_im.continuousAt.comp
        (han_re.continuousAt.comp continuous_ofReal.continuousAt)
    have hlam0 : (resolventRegularPart L lam (lam.re : ℂ) i j).im = 0 :=
      tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hcont_s.tendsto)
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≠] lam.re) (𝓝 0)).congr'
          (him_ne.mono fun s hs ↦ hs.symm))
    rw [Filter.Eventually, mem_nhdsWithin] at him_ne
    rcases him_ne with ⟨U, hU_open, hU_mem, hU_eq⟩
    filter_upwards [hU_open.mem_nhds hU_mem] with s hsU
    by_cases hsa : s = lam.re
    · subst hsa; exact hlam0
    · exact hU_eq ⟨hsU, hsa⟩
  let m : ℕ := resolventPoleOrder L lam - 1 - (n : ℕ)
  have hall_m := analyticAt_iteratedDeriv_im_eq_zero m
    (fun z ↦ resolventRegularPart L lam z i j) han_re him_nhds
  have hm_at : (iteratedDeriv m (fun z ↦ resolventRegularPart L lam z i j) lam).im = 0 := by
    have ht := hall_m.self_of_nhds
    exact (congrArg (fun w : ℂ ↦ (iteratedDeriv m (fun z ↦ resolventRegularPart L lam z i j) w).im)
      hlam_eq).symm ▸ ht
  rw [resolventPoleMatrices_apply]
  change (((m.factorial : ℂ)⁻¹) *
    iteratedDeriv m (fun z ↦ resolventRegularPart L lam z i j) lam).im = 0
  rw [Complex.mul_im, hm_at, mul_zero, zero_add]
  have hfac_im : ((m.factorial : ℂ)⁻¹).im = 0 := by
    have hcoe : ((m.factorial : ℂ)⁻¹) = ((((m.factorial : ℝ)⁻¹ : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcoe, Complex.ofReal_im]
  rw [hfac_im, zero_mul]

/-! ### 3. Jacobi's determinant derivative and simple-zero pole-order criterion -/

/-- **Jacobi's derivative identity for $\det(\mathbf{I}_p - L(z))$** (used in Remark 2.2):
if every entry $z \mapsto L(z)_{i, j}$ is differentiable at $\lambda$, then
$\frac{\mathrm{d}}{\mathrm{d}z} \det(\mathbf{I}_p - L(z))\big|_{z = \lambda} =
-\mathrm{tr}\!\big(\mathrm{adj}(\mathbf{I}_p - L(\lambda)) L'(\lambda)\big)$. -/
theorem deriv_det_one_sub_eq {p : ℕ} {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hL : ∀ i j : Fin p, DifferentiableAt ℂ (fun z ↦ L z i j) lam) :
    HasDerivAt (fun z ↦ (1 - L z).det)
      (-Matrix.trace ((1 - L lam).adjugate *
        Matrix.of fun i j ↦ deriv (fun z ↦ L z i j) lam)) lam := by
  let rowsToMatrix : (Fin p → Fin p → ℂ) →L[ℂ] Matrix (Fin p) (Fin p) ℂ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℂ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin p → Fin p → ℂ ↦ M)).matrixOf }
  have rowsToMatrix_apply (M : Fin p → Fin p → ℂ) : rowsToMatrix M = Matrix.of M := by
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
      congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℂ).toLinearMap _) M
  let d : Fin p → Fin p → ℂ := fun i j ↦ -deriv (fun z ↦ L z i j) lam
  let D : ℂ →L[ℂ] (Fin p → Fin p → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (d i j)
  have hpiF : HasFDerivAt (fun z (i j : Fin p) ↦ (1 - L z) i j) D lam := by
    rw [hasFDerivAt_pi]
    intro i
    rw [hasFDerivAt_pi]
    intro j
    have hfn : (fun z ↦ (1 - L z) i j) =
        fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) i j - L z i j := by
      ext z; simp
    rw [hfn]
    have hd := ((hasDerivAt_const lam ((1 : Matrix (Fin p) (Fin p) ℂ) i j)).sub
      (hL i j).hasDerivAt).congr_deriv (zero_sub _)
    exact hd.hasFDerivAt
  have hmatF := rowsToMatrix.hasFDerivAt.comp lam hpiF
  have hdetF := (Matrix.differentiable_det (𝕜 := ℂ) (1 - L lam)).hasFDerivAt.comp lam hmatF
  have hdet' : HasFDerivAt (fun z ↦ (1 - L z).det)
      ((fderiv ℂ Matrix.det (1 - L lam)).comp (rowsToMatrix.comp D)) lam := by
    refine hdetF.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp [Function.comp_def]
    rw [rowsToMatrix_apply]
    rfl
  have hder_eval : ((fderiv ℂ Matrix.det (1 - L lam)).comp (rowsToMatrix.comp D)) 1 =
      -Matrix.trace ((1 - L lam).adjugate *
        Matrix.of fun i j ↦ deriv (fun z ↦ L z i j) lam) := by
    have h1 : ((fderiv ℂ Matrix.det (1 - L lam)).comp (rowsToMatrix.comp D)) 1 =
        (fderiv ℂ Matrix.det (1 - L lam)) (rowsToMatrix (D 1)) := rfl
    have hD1 : rowsToMatrix (D 1) = Matrix.of d := by
      rw [rowsToMatrix_apply]; ext i j; simp [D]
    rw [h1, hD1, Matrix.fderiv_det_apply_adjugate]
    have hof : Matrix.of d = -(Matrix.of fun i j ↦ deriv (fun z ↦ L z i j) lam) := by
      ext i j; simp [d]
    rw [hof, Matrix.mul_neg, Matrix.trace_neg]
  exact hder_eval ▸ hdet'.hasDerivAt

/-- **Simple-zero pole-order criterion** (used in Remark 2.2, line 764):
if $L$ is analytic at $\lambda$ with $\det(\mathbf{I}_p - L(\lambda)) = 0$ and
$\frac{\mathrm{d}}{\mathrm{d}z} \det(\mathbf{I}_p - L(z))\big|_{z = \lambda} \ne 0$, then
$\det(\mathbf{I}_p - L(z)) \ne 0$ on a punctured neighborhood of $\lambda$ and the resolvent pole
order satisfies $\mathtt{k}_\lambda = 1$. -/
theorem resolventPoleOrder_eq_one_of_deriv_det_ne_zero {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hL : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) lam)
    (hdet0 : (1 - L lam).det = 0)
    (hderiv : deriv (fun z ↦ (1 - L z).det) lam ≠ 0) :
    (∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0) ∧ resolventPoleOrder L lam = 1 := by
  have h1L : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ (1 - L z) i j) lam := fun i j ↦ by
    have hfn : (fun z ↦ (1 - L z) i j) =
        fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) i j - L z i j := by
      ext z; simp
    rw [hfn]
    exact analyticAt_const.sub (hL i j)
  have hd_an : AnalyticAt ℂ (fun z ↦ (1 - L z).det) lam := analyticAt_matrix_det h1L
  have hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0 := by
    rcases hd_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · have h0 : deriv (fun z ↦ (1 - L z).det) lam = 0 :=
        ((hasDerivAt_const lam (0 : ℂ)).congr_of_eventuallyEq hzero).deriv
      exact absurd h0 hderiv
    · exact hne
  have hpos : 0 < resolventPoleOrder L lam :=
    (resolventPoleOrder_pos_of_det_eq_zero hL hdet0 hdet_ne).1
  have hord_le : (1 : ℕ∞) ≤ analyticOrderAt (fun z ↦ (1 - L z).det) lam := by
    rw [← Nat.cast_one, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd_an]
    intro r hr
    obtain rfl : r = 0 := by omega
    simpa using hdet0
  obtain ⟨q, hq_an, hq_eq⟩ := (natCast_le_analyticOrderAt hd_an).mp hord_le
  have hq_lam : q lam ≠ 0 := by
    have hderiv_q : HasDerivAt (fun z ↦ (z - lam) ^ 1 * q z) (1 * q lam) lam := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z - lam) 1 lam := (hasDerivAt_id lam).sub_const lam
      have h2 := h1.mul hq_an.differentiableAt.hasDerivAt
      rw [sub_self, zero_mul, add_zero] at h2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)
    have hderiv_d : HasDerivAt (fun z ↦ (1 - L z).det) (q lam) lam := by
      have h1 : (fun z ↦ (1 - L z).det) =ᶠ[𝓝 lam] fun z ↦ (z - lam) ^ 1 * q z := by
        filter_upwards [hq_eq] with z hz
        simpa [smul_eq_mul, pow_one] using hz
      rw [one_mul] at hderiv_q
      exact hderiv_q.congr_of_eventuallyEq h1
    rw [← hderiv_d.deriv]
    exact hderiv
  have hq_ne : ∀ᶠ z in 𝓝 lam, q z ≠ 0 :=
    hq_an.continuousAt.eventually_ne hq_lam
  have hmul_an : ∀ i j : Fin p,
      AnalyticAt ℂ (fun z ↦ (1 - L z).adjugate i j / q z) lam := fun i j ↦
    (analyticAt_matrix_adjugate h1L i j).div hq_an hq_lam
  have hmul_eq : ∀ i j : Fin p,
      (fun z ↦ (z - lam) * (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam]
        (fun z ↦ (1 - L z).adjugate i j / q z) := by
    intro i j
    filter_upwards [self_mem_nhdsWithin, hdet_ne,
      eventually_nhdsWithin_of_eventually_nhds hq_eq,
      eventually_nhdsWithin_of_eventually_nhds hq_ne] with z hzne _ hqd hqz
    have hinv := congrFun (congrFun (inv_one_sub_eq_det_inv_smul_adjugate (L z)) i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hinv
    have hdz' : (z - lam) * q z = (1 - L z).det := by
      simpa [smul_eq_mul, pow_one] using hqd.symm
    have hsub0 : z - lam ≠ 0 := sub_ne_zero.mpr hzne
    rw [hinv, ← hdz']
    field_simp [hsub0, hqz]
  have hentry_le : ∀ i j : Fin p, entryPoleOrder L lam i j ≤ 1 := by
    intro i j
    have hmR := meromorphicAt_resolvent_entry hL hdet_ne i j
    have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - lam) lam :=
      analyticAt_id.sub analyticAt_const
    have hprod_ord : 0 ≤ meromorphicOrderAt (fun z ↦ (z - lam) * (1 - L z)⁻¹ i j) lam := by
      have hcon : meromorphicOrderAt (fun z ↦ (z - lam) * (1 - L z)⁻¹ i j) lam =
          meromorphicOrderAt (fun z ↦ (1 - L z).adjugate i j / q z) lam :=
        meromorphicOrderAt_congr (hmul_eq i j)
      rw [hcon]
      exact (hmul_an i j).meromorphicOrderAt_nonneg
    have hpow_ord : meromorphicOrderAt (fun z : ℂ ↦ z - lam) lam = (1 : ℤ) :=
      (meromorphicOrderAt_eq_int_iff hlin_an.meromorphicAt).mpr
        ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by simp⟩
    have hmul_ord : meromorphicOrderAt (fun z ↦ (z - lam) * (1 - L z)⁻¹ i j) lam =
        meromorphicOrderAt (fun z : ℂ ↦ z - lam) lam +
          meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
      meromorphicOrderAt_mul hlin_an.meromorphicAt hmR
    rw [hmul_ord, hpow_ord] at hprod_ord
    by_cases hneg : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam < 0
    · have hnt : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam ≠ ⊤ := hneg.ne_top
      have hcoe : ((meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ : WithTop ℤ) =
          meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam :=
        WithTop.coe_untop₀_of_ne_top hnt
      rw [← hcoe] at hprod_ord hneg
      have huntop : -1 ≤ (meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam).untop₀ := by
        rw [← WithTop.coe_zero, ← WithTop.coe_add, WithTop.coe_le_coe] at hprod_ord
        omega
      have hneg' : meromorphicOrderAt (fun z ↦ (1 - L z)⁻¹ i j) lam < 0 := by
        rw [← hcoe]; exact hneg
      simp only [entryPoleOrder_def, hneg', ↓reduceIte]
      omega
    · simp only [entryPoleOrder_def, hneg, ↓reduceIte]; omega
  have hle1 : resolventPoleOrder L lam ≤ 1 := by
    rw [resolventPoleOrder_def]
    exact Finset.sup_le fun ij _ ↦ hentry_le ij.1 ij.2
  exact ⟨hdet_ne, le_antisymm hle1 hpos⟩

end Papers.arxiv_2507_21887
