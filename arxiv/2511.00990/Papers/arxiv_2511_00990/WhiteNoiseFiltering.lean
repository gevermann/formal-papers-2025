module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00990.SpectralParseval

/-!
# Countable-Multiplicity Optimal Filtering and White-Noise Corollaries

Countable-multiplicity (`ℓ₂(ℂ)`) canonical factorizations, frequency-domain Parseval identities,
Theorem 3.1, and non-vacuous positive-dispersion (`σ² > 0`) versions of
Corollaries 3.1 and 3.2 connected to `optimalMSE`, plus
positive-dispersion MA(1) witnesses (`σ² = 1`, MSE `11/16`) and a finite-multiplicity trace-class
specialization (`M = 1`, `σ² = 1`, MSE `3/4`) for Section 3 of Iryna Dubovets'ka and Mykhailo
Moklyachuk, *Filtering of periodically correlated processes* (`arXiv:2511.00990`).
-/

public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Countable-Multiplicity (`K = ℓ₂(ℂ)`) Operator Calculus -/

private lemma adjoint_id_seqL2 :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ SeqL2) =
      ContinuousLinearMap.id ℂ SeqL2 := by
  ext x : 1; refine ext_inner_left ℂ fun y ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]; simp

/-- Transpose `Tᵀ : ℓ₂(ℂ) →L[ℂ] ℓ₂(ℂ)` defined by `Tᵀ x = conjSeqL2 (T^* (conjSeqL2 x))`. -/
@[expose] noncomputable def seqOpTranspose (T : SeqL2 →L[ℂ] SeqL2) : SeqL2 →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ conjSeqL2 (ContinuousLinearMap.adjoint T (conjSeqL2 x))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    ‖T‖ fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjSeqL2]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp)
@[simp] lemma seqOpTranspose_apply (T : SeqL2 →L[ℂ] SeqL2) (x : SeqL2) :
    seqOpTranspose T x = conjSeqL2 (ContinuousLinearMap.adjoint T (conjSeqL2 x)) := rfl
lemma seqOpTranspose_norm_le (T : SeqL2 →L[ℂ] SeqL2) : ‖seqOpTranspose T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
    rw [seqOpTranspose_apply, norm_conjSeqL2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp)
@[simp] lemma seqOpTranspose_id :
    seqOpTranspose (ContinuousLinearMap.id ℂ SeqL2) = ContinuousLinearMap.id ℂ SeqL2 := by
  ext x : 1; simp [seqOpTranspose_apply, adjoint_id_seqL2]
@[simp] lemma seqOpTranspose_smul (c : ℂ) (T : SeqL2 →L[ℂ] SeqL2) :
    seqOpTranspose (c • T) = c • seqOpTranspose T := by
  ext x : 1; simp [seqOpTranspose_apply, ContinuousLinearMap.adjoint.map_smulₛₗ]
lemma seqOpTranspose_comp_seqOpTranspose (T B : SeqL2 →L[ℂ] SeqL2) :
    (seqOpTranspose T).comp (seqOpTranspose B) = seqOpTranspose (B.comp T) := by
  ext x : 1; simp [seqOpTranspose_apply, ContinuousLinearMap.adjoint_comp]

/-- Entrywise complex conjugate `conj(T) : ℓ₂(ℂ) →L[ℂ] ℓ₂(ℂ)` of `T : ℓ₂(ℂ) →L[ℂ] ℓ₂(ℂ)`. -/
@[expose] noncomputable def seqOpConj (T : SeqL2 →L[ℂ] SeqL2) : SeqL2 →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ conjSeqL2 (T (conjSeqL2 x))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    ‖T‖ fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjSeqL2]
      exact (ContinuousLinearMap.le_opNorm T _).trans_eq (by simp)
@[simp] lemma seqOpConj_apply (T : SeqL2 →L[ℂ] SeqL2) (x : SeqL2) :
    seqOpConj T x = conjSeqL2 (T (conjSeqL2 x)) := rfl
lemma norm_seqOpConj_apply (T : SeqL2 →L[ℂ] SeqL2) (x : SeqL2) : ‖seqOpConj T x‖ ≤ ‖T‖ * ‖x‖ := by
  rw [seqOpConj_apply, norm_conjSeqL2]
  exact (ContinuousLinearMap.le_opNorm T _).trans_eq (by rw [norm_conjSeqL2])
@[simp] lemma seqOpConj_id :
    seqOpConj (ContinuousLinearMap.id ℂ SeqL2) = ContinuousLinearMap.id ℂ SeqL2 := by
  ext x : 1; simp [seqOpConj_apply]
@[simp] lemma seqOpConj_smul (c : ℂ) (T : SeqL2 →L[ℂ] SeqL2) :
    seqOpConj (c • T) = star c • seqOpConj T := by
  ext x : 1; simp [seqOpConj_apply]
@[simp] lemma adjoint_seqOpTranspose (T : SeqL2 →L[ℂ] SeqL2) :
    ContinuousLinearMap.adjoint (seqOpTranspose T) = seqOpConj T := by
  ext y : 1; refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, seqOpTranspose_apply, seqOpConj_apply]
  conv_lhs => rw [← conjSeqL2_conjSeqL2 y]
  rw [inner_conjSeqL2, ContinuousLinearMap.adjoint_inner_left, ← inner_conjSeqL2,
    conjSeqL2_conjSeqL2]

/-- Countable-multiplicity canonical factorization `f(λ) = Φ(λ) Φ(λ)^*` with
`Φ(λ) = ∑_{u=0}^∞ φ(u) e^{-i u λ}` on `ℓ₂(ℂ)`. -/
structure AdmitsSeqCanonicalFactorization (f : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (PhiLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) : Prop where
  /-- Square-summability of the causal factor sequence `φ(u)`. -/
  summable_sq : Summable (fun u : ℕ ↦ ‖phi u‖ ^ 2)
  /-- Frequency-domain series representation `Φ(λ) = ∑_{u=0}^∞ φ(u) e^{-i u λ}`. -/
  hasSum_freq : ∀ lam : ℝ,
    HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi u) (PhiLam lam)
  /-- Operator factorization `f(λ) = Φ(λ) Φ(λ)^*` for every `λ ∈ ℝ`. -/
  factor_eq : ∀ lam : ℝ, f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam))

/-- Countable-multiplicity causal inverse filter `b(λ) = ∑_{u=0}^∞ b(u) e^{-i u λ}` satisfying
`b(λ) d(λ) = I` on `ℓ₂(ℂ)` (`Section 3`). -/
structure IsSeqInverseCausalFilter (b : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (BLam DLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) : Prop where
  /-- Square-summability of `b(u)`. -/
  summable_sq : Summable (fun u : ℕ ↦ ‖b u‖ ^ 2)
  /-- Frequency-domain series representation `b(λ) = ∑_{u=0}^∞ b(u) e^{-i u λ}`. -/
  hasSum_freq : ∀ lam : ℝ,
    HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b u) (BLam lam)
  /-- Left-inverse identity `b(λ) d(λ) = I`. -/
  left_inv_eq : ∀ lam : ℝ, (BLam lam).comp (DLam lam) = ContinuousLinearMap.id ℂ SeqL2

/-- Countable-multiplicity causal convolution `(Φ a)_q = ∑_{l=0}^q φ(q - l)ᵀ a_l` (`Section 3`). -/
@[expose] noncomputable def seqCausalConv (phi : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (a : ℕ → SeqL2) (q : ℕ) : SeqL2 :=
  ∑ l ∈ Finset.range (q + 1), seqOpTranspose (phi (q - l)) (a l)
lemma seqCausalConv_def (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (a : ℕ → SeqL2) :
    seqCausalConv phi a = fun q ↦ ∑ l ∈ Finset.range (q + 1), seqOpTranspose (phi (q - l)) (a l) :=
  rfl
@[simp] lemma seqCausalConv_apply (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (a : ℕ → SeqL2) (q : ℕ) :
    seqCausalConv phi a q = ∑ l ∈ Finset.range (q + 1), seqOpTranspose (phi (q - l)) (a l) := rfl
/-- Countable-multiplicity adjoint causal convolution `(Φ^* y)_j = ∑_{u=0}^∞ conj(φ(u)) y_{u+j}`. -/
@[expose] noncomputable def seqAdjCausalConv (phi : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (y : ℕ → SeqL2) (j : ℕ) : SeqL2 :=
  ∑' u : ℕ, seqOpConj (phi u) (y (u + j))
lemma seqAdjCausalConv_def (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (y : ℕ → SeqL2) :
    seqAdjCausalConv phi y = fun j ↦ ∑' u : ℕ, seqOpConj (phi u) (y (u + j)) := rfl
@[simp] lemma seqAdjCausalConv_apply (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (y : ℕ → SeqL2) (j : ℕ) :
    seqAdjCausalConv phi y j = ∑' u : ℕ, seqOpConj (phi u) (y (u + j)) := rfl
/-- Inverse-filter adjoint convolution `(B^* w)_l = ∑_{j=0}^∞ conj(b(j)) w_{l+j}` on `ℓ₂(ℂ)`. -/
@[expose] noncomputable def seqInvFilterAdjConv (b : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (w : ℕ → SeqL2) (l : ℕ) : SeqL2 :=
  ∑' j : ℕ, seqOpConj (b j) (w (l + j))
lemma seqInvFilterAdjConv_def (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (w : ℕ → SeqL2) :
    seqInvFilterAdjConv b w = fun l ↦ ∑' j : ℕ, seqOpConj (b j) (w (l + j)) := rfl
@[simp] lemma seqInvFilterAdjConv_apply (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (w : ℕ → SeqL2) (l : ℕ) :
    seqInvFilterAdjConv b w l = ∑' j : ℕ, seqOpConj (b j) (w (l + j)) := rfl
/-- Optimal spectral characteristic on `ℓ₂(ℂ)` from signal factorization `f = φ φ^*`. -/
@[expose] noncomputable def seqOptSpecCharSignal (a : ℕ → SeqL2)
    (b phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (j : ℕ) : SeqL2 :=
  ∑ l ∈ Finset.range (j + 1), seqOpTranspose (b (j - l))
    (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a)) l)
lemma seqOptSpecCharSignal_def (a : ℕ → SeqL2) (b phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) :
    seqOptSpecCharSignal a b phi = fun j ↦ ∑ l ∈ Finset.range (j + 1),
      seqOpTranspose (b (j - l))
        (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a)) l) := rfl
@[simp] lemma seqOptSpecCharSignal_apply (a : ℕ → SeqL2) (b phi : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (j : ℕ) : seqOptSpecCharSignal a b phi j = ∑ l ∈ Finset.range (j + 1),
      seqOpTranspose (b (j - l))
        (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a)) l) := rfl
/-- Optimal spectral characteristic on `ℓ₂(ℂ)` from noise factorization `g = ψ ψ^*`. -/
@[expose] noncomputable def seqOptSpecCharNoise (a : ℕ → SeqL2)
    (b psi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (j : ℕ) : SeqL2 :=
  a j - seqOptSpecCharSignal a b psi j
lemma seqOptSpecCharNoise_def (a : ℕ → SeqL2) (b psi : ℕ → (SeqL2 →L[ℂ] SeqL2)) :
    seqOptSpecCharNoise a b psi = fun j ↦ a j - seqOptSpecCharSignal a b psi j := rfl
@[simp] lemma seqOptSpecCharNoise_apply (a : ℕ → SeqL2) (b psi : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (j : ℕ) : seqOptSpecCharNoise a b psi j = a j - seqOptSpecCharSignal a b psi j := rfl
/-- Countable-multiplicity optimal mean-square error `‖Φ a‖² - ‖B^* Φ^* Φ a‖²`. -/
@[expose] noncomputable def seqOptMSESignal (a : ℕ → SeqL2)
    (b phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) : ℝ :=
  seqNormSq (seqCausalConv phi a) -
    seqNormSq (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a)))
lemma seqOptMSESignal_def (a : ℕ → SeqL2) (b phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) :
    seqOptMSESignal a b phi = seqNormSq (seqCausalConv phi a) -
      seqNormSq (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a))) := rfl
/-- Countable-multiplicity optimal mean-square error `‖Ψ a‖² - ‖B^* Ψ^* Ψ a‖²`. -/
@[expose] noncomputable def seqOptMSENoise (a : ℕ → SeqL2)
    (b psi : ℕ → (SeqL2 →L[ℂ] SeqL2)) : ℝ :=
  seqNormSq (seqCausalConv psi a) -
    seqNormSq (seqInvFilterAdjConv b (seqAdjCausalConv psi (seqCausalConv psi a)))
lemma seqOptMSENoise_def (a : ℕ → SeqL2) (b psi : ℕ → (SeqL2 →L[ℂ] SeqL2)) :
    seqOptMSENoise a b psi = seqNormSq (seqCausalConv psi a) -
      seqNormSq (seqInvFilterAdjConv b (seqAdjCausalConv psi (seqCausalConv psi a))) := rfl

/-! ### 2. Parseval on `ℓ₂(ℂ)` and Theorem 3.1 on `ℓ₂(ℂ)` -/

private lemma seqL2_norm_sq_eq_tsum (x : SeqL2) : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
private lemma seqL2_summable_sq (x : SeqL2) : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
  have hx : Memℓp (x : ℕ → ℂ) 2 := x.2; rw [memℓp_gen_iff (by norm_num)] at hx; simpa using hx
private lemma seqL2_clm_eq_of_matrix_eq {S T : SeqL2 →L[ℂ] SeqL2}
    (h : ∀ k n : ℕ,
      inner ℂ (seqBasis n) (S (seqBasis k)) = inner ℂ (seqBasis n) (T (seqBasis k))) :
    S = T := by
  let K : Submodule ℂ SeqL2 := (S - T).ker
  have hclosed : IsClosed (K : Set SeqL2) := isClosed_eq (S - T).continuous continuous_const
  have : CompleteSpace K := hclosed.completeSpace_coe
  have hK : K = ⊤ := (Submodule.orthogonal_eq_bot_iff (K := K)).mp <| by
    rw [Submodule.eq_bot_iff]; intro y hy; refine lp.ext (funext fun k ↦ ?_)
    have hk : seqBasis k ∈ K := by
      change (S - T) (seqBasis k) = 0
      rw [sub_apply, sub_eq_zero]
      exact lp.ext (funext fun n ↦ by simpa [inner_seqBasis_left] using h k n)
    simpa [inner_seqBasis_left] using (Submodule.mem_orthogonal K y).mp hy (seqBasis k) hk
  ext x : 1; exact sub_eq_zero.mp (show x ∈ K from hK.symm ▸ Submodule.mem_top)
private lemma opTranspose_rankOne_seqBasis (k : ℕ) (x : SeqL2) :
    opTranspose (rankOneOp (seqBasis k) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))) x =
      x k • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := by
  let e0 : InnovSpace 1 := EuclideanSpace.single 0 1
  have hconj_e0 : conjInnov e0 = e0 := by ext i; fin_cases i; simp [e0, conjInnov_apply]
  have hadj : ContinuousLinearMap.adjoint (rankOneOp (seqBasis k) e0) (conjSeqL2 x) =
      starRingEnd ℂ (x k) • e0 := by
    refine ext_inner_left ℂ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]
    simp [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  rw [opTranspose_apply, hadj, conjInnov_smul, hconj_e0]; simp [e0]
private lemma spectralQuadForm_seqFactor_eq_norm_sq
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} {PhiLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {lam : ℝ}
    (hfac : f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam))) (v : ℝ → SeqL2) :
    spectralQuadForm f v lam = ‖seqOpTranspose (PhiLam lam) (v lam)‖ ^ 2 := by
  rw [spectralQuadForm_def, hfac, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, seqOpTranspose_apply, norm_conjSeqL2,
    inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma parseval_seqCausalSpec_coord (w : ℕ → SeqL2)
    (hw : Summable (fun q : ℕ ↦ ‖w q‖)) (k : ℕ) :
    ((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi,
        ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) k‖ ^ 2 =
      ∑' q : ℕ, ‖w q k‖ ^ 2 := by
  let e0 : InnovSpace 1 := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let phi0 : InnovSpace 1 →L[ℂ] SeqL2 := rankOneOp (seqBasis k) e0
  let phi : ℕ → (InnovSpace 1 →L[ℂ] SeqL2) := fun u ↦ if u = 0 then phi0 else 0
  let g : ℝ → (SeqL2 →L[ℂ] SeqL2) := fun _ ↦ phi0.comp (ContinuousLinearMap.adjoint phi0)
  have hfac : AdmitsCanonicalFactorization g phi (fun _ ↦ phi0) :=
    ⟨(hasSum_single 0 fun _ hu ↦ by simp [phi, hu]).summable,
      fun lam ↦ by
        simpa [phi] using hasSum_single (f := fun u : ℕ ↦
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi u) 0 fun _ hu ↦ by
            ext x : 1; simp [phi, hu],
      fun _ ↦ rfl⟩
  have hp := parseval_causalConv hfac (hasCausalConvSpec_of_summable_norm hfac
    (hasSum_single 0 fun _ hu ↦ by simp [phi, hu]).summable hw)
  simp_rw [show ∀ lam : ℝ, spectralQuadForm g (causalSpecEval w) lam =
      ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) k‖ ^ 2 from fun lam ↦ by
    rw [spectralQuadForm_factor_eq_norm_sq (PhiLam := fun _ ↦ phi0) (hfac.factor_eq lam),
      causalSpecEval_def, opTranspose_rankOne_seqBasis, norm_smul, he0_norm, mul_one]] at hp
  refine hp.trans ?_
  rw [seqNormSq_def]
  refine tsum_congr fun q ↦ ?_
  have hc : causalConv phi w q = w q k • e0 := by
    rw [causalConv_apply, Finset.sum_eq_single q]
    · simp only [Nat.sub_self, phi, ↓reduceIte]; exact opTranspose_rankOne_seqBasis k (w q)
    · intro l hl hne
      simp [phi, show q - l ≠ 0 by have := Nat.le_of_lt_succ (Finset.mem_range.mp hl); omega,
        opTranspose_apply]
    · intro hq; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq
  rw [hc, norm_smul, he0_norm, mul_one]

/-- Frequency-domain Parseval identity for `ℓ₁`-summable `ℓ₂(ℂ)`-valued causal series
(`Section 3`). -/
theorem parseval_seqCausalSpec (w : ℕ → SeqL2) (hw : Summable (fun q : ℕ ↦ ‖w q‖)) :
    ((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi,
        ‖∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q‖ ^ 2 = seqNormSq w := by
  let F : ℝ → SeqL2 := fun lam ↦ ∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont_F : Continuous F := continuous_causalSpecEval hw
  have hcont_coord : ∀ k : ℕ, Continuous (fun lam : ℝ ↦ ‖F lam k‖ ^ 2) := fun k ↦ by
    have hc : Continuous (fun lam : ℝ ↦ F lam k) := by
      rw [show (fun lam : ℝ ↦ F lam k) = (innerSL ℂ (seqBasis k)) ∘ F by ext; simp]
      exact (innerSL ℂ (seqBasis k)).continuous.comp hcont_F
    exact (continuous_pow 2).comp hc.norm
  have hcont_sum : ∀ N : ℕ, Continuous (fun lam : ℝ ↦ ∑ k ∈ Finset.range N, ‖F lam k‖ ^ 2) :=
    fun N ↦ Nat.rec (by simpa using continuous_const)
      (fun m ih ↦ by simp_rw [Finset.sum_range_succ]; exact ih.add (hcont_coord m)) N
  have hint_sum : ∀ N : ℕ, (∫ lam, (∑ k ∈ Finset.range N, ‖F lam k‖ ^ 2) ∂μ) =
      ∑ k ∈ Finset.range N, ∫ lam, ‖F lam k‖ ^ 2 ∂μ := fun N ↦ Nat.rec (by simp) (fun m ih ↦ by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (hcont_sum m).integrableOn_Ioc (hcont_coord m).integrableOn_Ioc, ih]) N
  have hdom : Filter.Tendsto (fun N : ℕ ↦ ∫ lam, (∑ k ∈ Finset.range N, ‖F lam k‖ ^ 2) ∂μ)
      Filter.atTop (nhds (∫ lam, ‖F lam‖ ^ 2 ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun lam ↦ ‖F lam‖ ^ 2)
      (fun N ↦ (hcont_sum N).aestronglyMeasurable)
      ((continuous_pow 2).comp hcont_F.norm).integrableOn_Ioc
      (fun N ↦ Filter.Eventually.of_forall fun lam ↦ ?_)
      (Filter.Eventually.of_forall fun lam ↦ ?_)
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), seqL2_norm_sq_eq_tsum]
      exact (seqL2_summable_sq (F lam)).sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
    · rw [seqL2_norm_sq_eq_tsum]; exact (seqL2_summable_sq (F lam)).hasSum.tendsto_sum_nat
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∑' q : ℕ, ‖w q k‖ ^ 2)
      Filter.atTop (nhds (((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi, ‖F lam‖ ^ 2)) := by
    have hscaled := hdom.const_mul ((2 * Real.pi)⁻¹)
    rw [← intervalIntegral.integral_of_le hle_pi] at hscaled
    refine hscaled.congr fun N ↦ ?_
    rw [hint_sum N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← intervalIntegral.integral_of_le hle_pi]; exact parseval_seqCausalSpec_coord w hw k
  have hprod : Summable (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ ^ 2) := by
    classical
    refine summable_of_sum_le (c := seqNormSq w) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    let s1 : Finset ℕ := s.image Prod.fst; let s2 : Finset ℕ := s.image Prod.snd
    calc ∑ p ∈ s, ‖w p.1 p.2‖ ^ 2
        ≤ ∑ p ∈ s1 ×ˢ s2, ‖w p.1 p.2‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hp ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
            Finset.mem_image_of_mem _ hp⟩) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ q ∈ s1, ∑ k ∈ s2, ‖w q k‖ ^ 2 := Finset.sum_product _ _ _
      _ ≤ ∑ q ∈ s1, ‖w q‖ ^ 2 := Finset.sum_le_sum fun q _ ↦ by
          rw [seqL2_norm_sq_eq_tsum]
          exact (seqL2_summable_sq (w q)).sum_le_tsum s2 (fun _ _ ↦ sq_nonneg _)
      _ ≤ seqNormSq w := by
          rw [seqNormSq_def]; exact (summable_sq_norm hw).sum_le_tsum s1 (fun _ _ ↦ sq_nonneg _)
  have hprod_swap : Summable (fun p : ℕ × ℕ ↦ ‖w p.2 p.1‖ ^ 2) := hprod.prod_symm
  have htsum_eq : (∑' k : ℕ, ∑' q : ℕ, ‖w q k‖ ^ 2) = seqNormSq w := by
    rw [← hprod_swap.tsum_prod,
      show (∑' p : ℕ × ℕ, ‖w p.2 p.1‖ ^ 2) = ∑' p : ℕ × ℕ, ‖w p.1 p.2‖ ^ 2 from
        (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ ‖w p.1 p.2‖ ^ 2),
      hprod.tsum_prod, seqNormSq_def]
    exact tsum_congr fun q ↦ (seqL2_norm_sq_eq_tsum (w q)).symm
  exact tendsto_nhds_unique hlim1 (htsum_eq ▸ hprod_swap.prod.hasSum.tendsto_sum_nat)

private lemma parseval_seqCausalSpec_inner (w₁ w₂ : ℕ → SeqL2)
    (hw₁ : Summable (fun q : ℕ ↦ ‖w₁ q‖)) (hw₂ : Summable (fun q : ℕ ↦ ‖w₂ q‖)) :
    ((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi,
        (inner ℂ (causalSpecEval w₂ lam) (causalSpecEval w₁ lam)).re = (seqInner w₁ w₂).re := by
  have hw_add : Summable (fun q : ℕ ↦ ‖w₁ q + w₂ q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _) (hw₁.add hw₂)
  have hw_sub : Summable (fun q : ℕ ↦ ‖w₁ q - w₂ q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _) (hw₁.add hw₂)
  have hp1 := parseval_seqCausalSpec (fun q ↦ w₁ q + w₂ q) hw_add
  have hp2 := parseval_seqCausalSpec (fun q ↦ w₁ q - w₂ q) hw_sub
  simp_rw [show ∀ lam : ℝ,
      (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • (w₁ q + w₂ q)) =
        causalSpecEval w₁ lam + causalSpecEval w₂ lam from fun lam ↦ by
      simp_rw [smul_add, causalSpecEval_def]
      exact (summable_exp_neg_I_smul hw₁ lam).tsum_add (summable_exp_neg_I_smul hw₂ lam)] at hp1
  simp_rw [show ∀ lam : ℝ,
      (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • (w₁ q - w₂ q)) =
        causalSpecEval w₁ lam - causalSpecEval w₂ lam from fun lam ↦ by
      simp_rw [smul_sub, causalSpecEval_def]
      exact (summable_exp_neg_I_smul hw₁ lam).tsum_sub (summable_exp_neg_I_smul hw₂ lam)] at hp2
  have hc1 : Continuous (causalSpecEval w₁) := continuous_causalSpecEval hw₁
  have hc2 : Continuous (causalSpecEval w₂) := continuous_causalSpecEval hw₂
  have hint1 : IntervalIntegrable (fun lam ↦ ‖causalSpecEval w₁ lam + causalSpecEval w₂ lam‖ ^ 2)
      volume (-Real.pi) Real.pi := ((hc1.add hc2).norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun lam ↦ ‖causalSpecEval w₁ lam - causalSpecEval w₂ lam‖ ^ 2)
      volume (-Real.pi) Real.pi := ((hc1.sub hc2).norm.pow 2).intervalIntegrable _ _
  have hdiff := congrArg₂ (· - ·) hp1 hp2
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2] at hdiff
  have hpol : ∀ u v : SeqL2, ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * (inner ℂ v u).re := fun u v ↦ by
    rw [norm_add_sq (𝕜 := ℂ) u v, norm_sub_sq (𝕜 := ℂ) u v]
    simp only [RCLike.re_to_complex]; rw [← inner_conj_symm v u, Complex.conj_re]; ring
  simp_rw [hpol] at hdiff; rw [intervalIntegral.integral_const_mul] at hdiff
  have hinner_sum : Summable (fun q : ℕ ↦ inner ℂ (w₂ q) (w₁ q)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_inner_le_norm _ _)
      (summable_mul_ptwise (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hw₂ hw₁))
  have hseq_sub : seqNormSq (fun q ↦ w₁ q + w₂ q) - seqNormSq (fun q ↦ w₁ q - w₂ q) =
      4 * (seqInner w₁ w₂).re := by
    rw [seqNormSq_def, seqNormSq_def,
      ← (summable_sq_norm hw_add).tsum_sub (summable_sq_norm hw_sub)]
    simp_rw [hpol]; rw [tsum_mul_left, seqInner_def, Complex.re_tsum hinner_sum]
  rw [hseq_sub] at hdiff; linarith

private def HasSeqCausalConvSpec (phi : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (PhiLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) (v : ℕ → SeqL2) : Prop :=
  (∀ lam : ℝ,
    HasSum (fun q : ℕ ↦ Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • seqCausalConv phi v q)
      (seqOpTranspose (PhiLam lam) (causalSpecEval v lam))) ∧
  Summable (fun q : ℕ ↦ ‖seqCausalConv phi v q‖)

private lemma hasSeqCausalConvSpec_of_hasSum
    {psi : ℕ → (SeqL2 →L[ℂ] SeqL2)} {PsiLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hpsi_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • psi u) (PsiLam lam))
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    {v : ℕ → SeqL2} (hv_l1 : Summable (fun j : ℕ ↦ ‖v j‖)) :
    HasSeqCausalConvSpec psi PsiLam v := by
  let opT : (SeqL2 →L[ℂ] SeqL2) →L[ℂ] (SeqL2 →L[ℂ] SeqL2) :=
    LinearMap.mkContinuous
      { toFun := seqOpTranspose
        map_add' := fun _ _ ↦ by ext x : 1; simp [seqOpTranspose_apply]
        map_smul' := seqOpTranspose_smul }
      1 fun T ↦ by simpa using seqOpTranspose_norm_le T
  refine ⟨fun lam ↦ ?_, ?_⟩
  · have hsum_psi : HasSum
        (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • seqOpTranspose (psi u))
        (seqOpTranspose (PsiLam lam)) := by
      change HasSum _ (opT (PsiLam lam))
      exact (opT.hasSum (hpsi_sum lam)).congr_fun fun u ↦ by simp [opT]
    have hnorm_psi : Summable (fun u : ℕ ↦
        ‖Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • seqOpTranspose (psi u)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ by rw [norm_exp_neg_I_smul]; exact seqOpTranspose_norm_le _) hpsi_l1
    have hv_sum : HasSum (fun l : ℕ ↦ Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • v l)
        (causalSpecEval v lam) := by
      rw [causalSpecEval_def]; exact (summable_exp_neg_I_smul hv_l1 lam).hasSum
    refine (hasSum_antidiagonal_clm (ContinuousLinearMap.apply ℂ SeqL2).flip hsum_psi hv_sum
      hnorm_psi (by simpa only [norm_exp_neg_I_smul] using hv_l1)).congr_fun fun q ↦ ?_
    rw [← Finset.Nat.sum_antidiagonal_swap]; simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l u ↦ ((ContinuousLinearMap.apply ℂ SeqL2).flip
        (Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • seqOpTranspose (psi u)))
        (Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • v l)) q,
      seqCausalConv_apply psi v q, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
      smul_apply, map_smul, smul_smul]
    have hql : ((q - l : ℕ) : ℂ) + (l : ℂ) = (q : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    have hexp : Complex.exp (-Complex.I * ((q - l : ℕ) : ℂ) * (lam : ℂ)) *
        Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) =
        Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; linear_combination -Complex.I * (lam : ℂ) * hql
    rw [mul_comm (Complex.exp _), hexp]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hpsi_l1 hv_l1)
    rw [seqCausalConv_apply, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l u : ℕ ↦ (‖psi u‖ * ‖v l‖ : ℝ)) q]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (seqOpTranspose_norm_le _) (norm_nonneg _)))

private lemma seq_mse_factorized_signal
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d phi : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PhiLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsSeqCanonicalFactorization f phi PhiLam) {a h : ℕ → SeqL2}
    (ha : HasSeqCausalConvSpec phi PhiLam a) (hh_phi : HasSeqCausalConvSpec phi PhiLam h)
    (hh_d : HasSeqCausalConvSpec d DLam h) :
    meanSquareError f g a h =
      seqNormSq (seqCausalConv phi a) + seqNormSq (seqCausalConv d h) -
        2 * (seqInner (seqCausalConv phi h) (seqCausalConv phi a)).re := by
  have heval : ∀ {p : ℕ → (SeqL2 →L[ℂ] SeqL2)} {PL : ℝ → (SeqL2 →L[ℂ] SeqL2)} {v : ℕ → SeqL2},
      HasSeqCausalConvSpec p PL v → ∀ lam : ℝ,
        seqOpTranspose (PL lam) (causalSpecEval v lam) = causalSpecEval (seqCausalConv p v) lam :=
    fun hv lam ↦ (hv.1 lam).tsum_eq.symm
  have hparse : ∀ {k : ℝ → (SeqL2 →L[ℂ] SeqL2)} {p : ℕ → (SeqL2 →L[ℂ] SeqL2)}
      {PL : ℝ → (SeqL2 →L[ℂ] SeqL2)} (hf' : AdmitsSeqCanonicalFactorization k p PL)
      {v : ℕ → SeqL2} (hv : HasSeqCausalConvSpec p PL v),
      (((2 * Real.pi)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm k (causalSpecEval v) lam =
        seqNormSq (seqCausalConv p v)) ∧
      IntervalIntegrable (fun lam : ℝ ↦ spectralQuadForm k (causalSpecEval v) lam)
        volume (-Real.pi) Real.pi := by
    intro k p PL hf' v hv
    simp_rw [show ∀ lam : ℝ, spectralQuadForm k (causalSpecEval v) lam =
        ‖causalSpecEval (seqCausalConv p v) lam‖ ^ 2 from fun lam ↦ by
      rw [spectralQuadForm_seqFactor_eq_norm_sq (hf'.factor_eq lam), heval hv lam]]
    exact ⟨parseval_seqCausalSpec _ hv.2,
      ((continuous_causalSpecEval hv.2).norm.pow 2).intervalIntegrable _ _⟩
  rcases hparse hfg hh_d with ⟨hp_d, hint_fg⟩
  rcases hparse hf ha with ⟨hp_a, hint_fa⟩
  rcases hparse hf hh_phi with ⟨_, hint_fh⟩
  have hp_inner :=
    parseval_seqCausalSpec_inner (seqCausalConv phi h) (seqCausalConv phi a) hh_phi.2 ha.2
  have hpoint : ∀ lam : ℝ,
      spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam +
          spectralQuadForm g (causalSpecEval h) lam =
        spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam +
          spectralQuadForm f (causalSpecEval a) lam -
          2 * (inner ℂ (causalSpecEval (seqCausalConv phi a) lam)
            (causalSpecEval (seqCausalConv phi h) lam)).re := fun lam ↦ by
    have hadd := spectralQuadForm_add_right f g (causalSpecEval h) lam
    have hf_ah := spectralQuadForm_seqFactor_eq_norm_sq (hf.factor_eq lam)
      (fun l ↦ causalSpecEval a l - causalSpecEval h l)
    have hf_h := spectralQuadForm_seqFactor_eq_norm_sq (hf.factor_eq lam) (causalSpecEval h)
    have hf_a := spectralQuadForm_seqFactor_eq_norm_sq (hf.factor_eq lam) (causalSpecEval a)
    rw [hf_ah, map_sub, norm_sub_sq (𝕜 := ℂ), ← hf_a, ← hf_h, heval ha lam, heval hh_phi lam]
    simp only [RCLike.re_to_complex]; linarith
  have hint_g : IntervalIntegrable (fun lam : ℝ ↦ spectralQuadForm g (causalSpecEval h) lam)
      volume (-Real.pi) Real.pi := by
    rw [show (fun lam : ℝ ↦ spectralQuadForm g (causalSpecEval h) lam) = fun lam ↦
        spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam -
          spectralQuadForm f (causalSpecEval h) lam from
      funext fun lam ↦ by linarith [spectralQuadForm_add_right f g (causalSpecEval h) lam]]
    exact hint_fg.sub hint_fh
  have hca : Continuous (causalSpecEval (seqCausalConv phi a)) := continuous_causalSpecEval ha.2
  have hch : Continuous (causalSpecEval (seqCausalConv phi h)) := continuous_causalSpecEval hh_phi.2
  have hint_f : IntervalIntegrable
      (fun lam : ℝ ↦ spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam)
      volume (-Real.pi) Real.pi := by
    simp_rw [show ∀ lam : ℝ,
        spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam =
          ‖causalSpecEval (seqCausalConv phi a) lam -
            causalSpecEval (seqCausalConv phi h) lam‖ ^ 2 from fun lam ↦ by
      rw [spectralQuadForm_seqFactor_eq_norm_sq (hf.factor_eq lam), map_sub,
        heval ha lam, heval hh_phi lam]]
    exact ((hca.sub hch).norm.pow 2).intervalIntegrable _ _
  have hint_in : IntervalIntegrable (fun lam : ℝ ↦
      (inner ℂ (causalSpecEval (seqCausalConv phi a) lam)
        (causalSpecEval (seqCausalConv phi h) lam)).re) volume (-Real.pi) Real.pi :=
    (Complex.continuous_re.comp (hca.inner hch)).intervalIntegrable _ _
  rw [meanSquareError_eq_sum_integrals f g a h,
    ← intervalIntegral.integral_add hint_f hint_g]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub (hint_fg.add hint_fa) (hint_in.const_mul 2),
    intervalIntegral.integral_add hint_fg hint_fa, intervalIntegral.integral_const_mul]
  linarith

private lemma meanSquareError_swap (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    {a h : ℕ → SeqL2} (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖))
    (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    meanSquareError f g a h = meanSquareError g f a (fun j ↦ a j - h j) := by
  have hsub : causalSpecEval (fun j ↦ a j - h j) =
      fun l ↦ causalSpecEval a l - causalSpecEval h l := by
    funext lam; rw [causalSpecEval_def, causalSpecEval_def, causalSpecEval_def]; simp_rw [smul_sub]
    exact (summable_exp_neg_I_smul ha_l1 lam).tsum_sub (summable_exp_neg_I_smul hh_l1 lam)
  rw [meanSquareError_def, meanSquareError_def, add_comm, hsub]; congr 1; congr 1
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  rw [spectralQuadForm_def, spectralQuadForm_def]; simp only [sub_sub_cancel]

private noncomputable def seqOpCauchyProd (A B : ℕ → (SeqL2 →L[ℂ] SeqL2)) (q : ℕ) :
    SeqL2 →L[ℂ] SeqL2 :=
  ∑ p ∈ Finset.antidiagonal q, (A p.1).comp (B p.2)

private lemma seqOpCauchyProd_l1 {A B : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    (hA : Summable (fun u : ℕ ↦ ‖A u‖)) (hB : Summable (fun u : ℕ ↦ ‖B u‖)) :
    Summable (fun q : ℕ ↦ ‖seqOpCauchyProd A B q‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun q ↦ by
      dsimp only [seqOpCauchyProd]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ ContinuousLinearMap.opNorm_comp_le _ _))
    (summable_antidiagonal_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hA hB)

private lemma seqOpCauchyProd_hasSum {A B : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {ALam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hA_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • A u) (ALam lam))
    (hB_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • B u) (BLam lam))
    (hA_l1 : Summable (fun u : ℕ ↦ ‖A u‖)) (hB_l1 : Summable (fun u : ℕ ↦ ‖B u‖)) (lam : ℝ) :
    HasSum (fun q : ℕ ↦ Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • seqOpCauchyProd A B q)
      ((ALam lam).comp (BLam lam)) := by
  refine (hasSum_antidiagonal_clm (ContinuousLinearMap.compL ℂ SeqL2 SeqL2 SeqL2)
    (hA_sum lam) (hB_sum lam) (by simpa only [norm_exp_neg_I_smul] using hA_l1)
    (by simpa only [norm_exp_neg_I_smul] using hB_l1)).congr_fun fun q ↦ ?_
  dsimp only [seqOpCauchyProd]; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_smul]
  have hp_eq : (p.1 : ℂ) + (p.2 : ℂ) = (q : ℂ) := by
    exact_mod_cast Finset.mem_antidiagonal.mp hp_mem
  have hexp : Complex.exp (-Complex.I * (p.2 : ℂ) * (lam : ℂ)) *
      Complex.exp (-Complex.I * (p.1 : ℂ) * (lam : ℂ)) =
      Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; linear_combination -Complex.I * (lam : ℂ) * hp_eq
  rw [hexp]

private lemma clm_causal_coeff_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A B : ℕ → E} (hA : Summable (fun r : ℕ ↦ ‖A r‖))
    (hB : Summable (fun r : ℕ ↦ ‖B r‖))
    (heq : ∀ lam : ℝ,
      (∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • A r) =
        ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • B r)
    (φ : E →L[ℂ] ℂ) (q : ℕ) : φ (A q) = φ (B q) := by
  have h1 : Summable (fun r : ℕ ↦ ‖φ (A r)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ φ.le_opNorm (A r)) (hA.mul_left ‖φ‖)
  have h2 : Summable (fun r : ℕ ↦ ‖φ (B r)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ φ.le_opNorm (B r)) (hB.mul_left ‖φ‖)
  refine congrFun (scalar_causal_fourier_coeff_unique h1 h2 fun lam ↦ ?_) q
  have hs1 := φ.map_tsum (summable_exp_neg_I_smul hA lam)
  have hs2 := φ.map_tsum (summable_exp_neg_I_smul hB lam)
  rw [heq lam] at hs1
  have hc : ∀ C : ℕ → E,
      (∑' r : ℕ, φ (Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • C r)) =
        ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) * φ (C r) :=
    fun _ ↦ tsum_congr fun _ ↦ by simp [smul_eq_mul]
  rw [← hc A, ← hc B]; exact hs1.symm.trans hs2

private lemma seqCausalConv_comp_inv
    {b d : ℕ → (SeqL2 →L[ℂ] SeqL2)} {BLam DLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hd_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • d u) (DLam lam))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    {z : ℕ → SeqL2} (hz_l1 : Summable (fun q : ℕ ↦ ‖z q‖)) :
    seqCausalConv d (seqCausalConv b z) = z := by
  have hbz := hasSeqCausalConvSpec_of_hasSum hb.hasSum_freq hb_l1 hz_l1
  have hdbz := hasSeqCausalConvSpec_of_hasSum hd_sum hd_l1 hbz.2
  funext q; refine lp.ext (funext fun k ↦ ?_)
  have hfreq : ∀ lam : ℝ,
      (∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) •
        seqCausalConv d (seqCausalConv b z) r) =
      ∑' r : ℕ, Complex.exp (-Complex.I * (r : ℂ) * (lam : ℂ)) • z r := fun lam ↦ by
    rw [(hdbz.1 lam).tsum_eq, causalSpecEval_def]; dsimp only
    rw [(hbz.1 lam).tsum_eq, ← ContinuousLinearMap.comp_apply (seqOpTranspose (DLam lam)),
      seqOpTranspose_comp_seqOpTranspose, hb.left_inv_eq lam, seqOpTranspose_id,
      ContinuousLinearMap.id_apply, causalSpecEval_def]
  simpa only [innerSL_apply_apply, inner_seqBasis_left] using
    clm_causal_coeff_unique hdbz.2 hz_l1 hfreq (innerSL ℂ (seqBasis k)) q

private lemma seqInner_seqCausalConv_left (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (x y : ℕ → SeqL2)
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hx_l1 : Summable (fun l : ℕ ↦ ‖x l‖)) (hy_l1 : Summable (fun q : ℕ ↦ ‖y q‖)) :
    seqInner (seqCausalConv phi x) y = seqInner x (seqAdjCausalConv phi y) := by
  let Cy : ℝ := ∑' q : ℕ, ‖y q‖
  have hCy : ∀ q : ℕ, ‖y q‖ ≤ Cy := fun q ↦ hy_l1.le_tsum q fun _ _ ↦ norm_nonneg _
  have hprod_summable :
      Summable (fun p : ℕ × ℕ ↦ inner ℂ (seqOpConj (phi p.2) (y (p.2 + p.1))) (x p.1)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right
        ((norm_seqOpConj_apply _ _).trans (mul_le_mul_of_nonneg_left (hCy _) (norm_nonneg _)))
        (norm_nonneg _)).trans_eq (by ring))
      (hx_l1.mul_of_nonneg (hphi_l1.mul_right Cy) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))))
  let e : (Σ q : ℕ, Finset.range (q + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.2 + p.1, ⟨p.1, Finset.mem_range.mpr (by omega)⟩⟩
      left_inv := by
        rintro ⟨q, ⟨l, hl⟩⟩; have hlq : l ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        exact Sigma.ext (by dsimp; omega)
          ((Subtype.heq_iff_coe_eq (fun z ↦ by simp only [Finset.mem_range]; omega)).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; omega) }
  have hsig : Summable (fun s : Σ q : ℕ, Finset.range (q + 1) ↦
      inner ℂ (seqOpConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1)) := by
    rw [show (fun s : Σ q : ℕ, Finset.range (q + 1) ↦
        inner ℂ (seqOpConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1)) =
        (fun p : ℕ × ℕ ↦ inner ℂ (seqOpConj (phi p.2) (y (p.2 + p.1))) (x p.1)) ∘ e from
      funext fun s ↦ by
        simp only [Function.comp_apply, Equiv.coe_fn_mk, e,
          Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp s.2.2))]]
    exact e.summable_iff.mpr hprod_summable
  rw [seqInner_def, seqInner_def]
  have h1 : (∑' q : ℕ, inner ℂ (y q) (seqCausalConv phi x q)) =
      ∑' p : ℕ × ℕ, inner ℂ (seqOpConj (phi p.2) (y (p.2 + p.1))) (x p.1) := by
    have h1a : (∑' q : ℕ, inner ℂ (y q) (seqCausalConv phi x q)) =
        ∑' s : Σ q : ℕ, Finset.range (q + 1),
          inner ℂ (seqOpConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1) := by
      rw [hsig.tsum_sigma]; refine tsum_congr fun q ↦ ?_
      refine Eq.trans ?_ (Finset.tsum_subtype' (Finset.range (q + 1))
        (fun l ↦ inner ℂ (seqOpConj (phi (q - l)) (y q)) (x l))).symm
      rw [seqCausalConv_apply, inner_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← adjoint_seqOpTranspose, ContinuousLinearMap.adjoint_inner_left]
    rw [h1a, ← e.tsum_eq]; refine tsum_congr fun s ↦ ?_
    have hsub := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp s.2.2))
    change inner ℂ (seqOpConj (phi (s.1 - s.2.1)) (y s.1)) (x s.2.1) =
      inner ℂ (seqOpConj (phi (s.1 - s.2.1)) (y ((s.1 - s.2.1) + s.2.1))) (x s.2.1)
    rw [hsub]
  rw [h1, hprod_summable.tsum_prod]; refine tsum_congr fun l ↦ ?_; rw [seqAdjCausalConv_apply]
  have hinner_sum : Summable (fun u : ℕ ↦ seqOpConj (phi u) (y (u + l))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ (norm_seqOpConj_apply _ _).trans
        (mul_le_mul_of_nonneg_left (hCy _) (norm_nonneg _))) (hphi_l1.mul_right Cy))
  have hm := (innerSL ℂ (x l)).map_tsum hinner_sum
  simp only [innerSL_apply_apply] at hm
  rw [← inner_conj_symm, hm, Complex.conj_tsum]
  exact tsum_congr fun _ ↦ by rw [inner_conj_symm]

private lemma conjSeqL2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SeqL2) :
    conjSeqL2 (∑ i ∈ s, f i) = ∑ i ∈ s, conjSeqL2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjSeqL2_add, ih]

private lemma seqAdjCausalConv_comp {A B : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    (hA_l1 : Summable (fun u : ℕ ↦ ‖A u‖)) (hB_l1 : Summable (fun u : ℕ ↦ ‖B u‖))
    {w : ℕ → SeqL2} (hw_l1 : Summable (fun q : ℕ ↦ ‖w q‖)) (k : ℕ) :
    seqAdjCausalConv A (seqAdjCausalConv B w) k = seqAdjCausalConv (seqOpCauchyProd A B) w k := by
  let Cw : ℝ := ∑' n : ℕ, ‖w n‖
  have hCw : ∀ n : ℕ, ‖w n‖ ≤ Cw := fun n ↦ hw_l1.le_tsum n fun _ _ ↦ norm_nonneg _
  let term : ℕ × ℕ → SeqL2 := fun p ↦ seqOpConj (A p.1) (seqOpConj (B p.2) (w (p.1 + p.2 + k)))
  have hterm_sum : Summable term :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ (norm_seqOpConj_apply _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_seqOpConj_apply _ _).trans (mul_le_mul_of_nonneg_left (hCw _) (norm_nonneg _)))
        (norm_nonneg _)))
      (hA_l1.mul_of_nonneg (hB_l1.mul_right Cw) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))))
  have hdouble : seqAdjCausalConv A (seqAdjCausalConv B w) k = ∑' p : ℕ × ℕ, term p := by
    rw [hterm_sum.tsum_prod, seqAdjCausalConv_apply]; refine tsum_congr fun r ↦ ?_
    rw [seqAdjCausalConv_apply]
    have hB_u : Summable (fun j : ℕ ↦ seqOpConj (B j) (w (j + (r + k)))) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ (norm_seqOpConj_apply _ _).trans
          (mul_le_mul_of_nonneg_left (hCw _) (norm_nonneg _))) (hB_l1.mul_right Cw))
    rw [(seqOpConj (A r)).map_tsum hB_u]
    exact tsum_congr fun j ↦ by simp only [term, show j + (r + k) = r + j + k by omega]
  let e : (Σ m : ℕ, Finset.antidiagonal m) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := by rintro ⟨m, ⟨p, hp⟩⟩; rw [Finset.mem_antidiagonal] at hp; subst hp; rfl
      right_inv := fun _ ↦ rfl }
  have hfib : Summable (fun s : Σ m : ℕ, Finset.antidiagonal m ↦ term (e s)) :=
    e.summable_iff.mpr hterm_sum
  rw [hdouble, ← e.tsum_eq, hfib.tsum_sigma, seqAdjCausalConv_apply]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype]
  change ∑ b : Finset.antidiagonal m, term b.1 = _
  rw [Finset.sum_coe_sort (Finset.antidiagonal m) term]
  dsimp only [seqOpCauchyProd, term]; rw [seqOpConj_apply, sum_apply, conjSeqL2_finset_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; simp [seqOpConj_apply, hp]

private lemma seqAdjCausalConv_seqInvFilterAdjConv_of_dom
    {d phi b : ℕ → (SeqL2 →L[ℂ] SeqL2)} {DLam PhiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hd_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • d u) (DLam lam))
    (hb_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b u) (BLam lam))
    (hphi_sum : ∀ lam : ℝ,
      HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi u) (PhiLam lam))
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (w : ℕ → SeqL2) (hw_l1 : Summable (fun q : ℕ ↦ ‖w q‖)) (k : ℕ) :
    seqAdjCausalConv d (seqInvFilterAdjConv b (seqAdjCausalConv phi w)) k =
      seqAdjCausalConv phi w k := by
  have hbp_l1 := seqOpCauchyProd_l1 hb_l1 hphi_l1
  have hdbp_l1 := seqOpCauchyProd_l1 hd_l1 hbp_l1
  have hdbp_sum := seqOpCauchyProd_hasSum hd_sum
    (seqOpCauchyProd_hasSum hb_sum hphi_sum hb_l1 hphi_l1) hd_l1 hbp_l1
  have hcoeff : seqOpCauchyProd d (seqOpCauchyProd b phi) = phi := funext fun q ↦
    seqL2_clm_eq_of_matrix_eq fun i n ↦ clm_causal_coeff_unique hdbp_l1 hphi_l1
      (fun lam ↦ by rw [(hdbp_sum lam).tsum_eq, hdom lam, (hphi_sum lam).tsum_eq])
      ((innerSL ℂ (seqBasis n)).comp (ContinuousLinearMap.apply ℂ SeqL2 (seqBasis i))) q
  have hinv_eq : seqInvFilterAdjConv b (seqAdjCausalConv phi w) =
      seqAdjCausalConv b (seqAdjCausalConv phi w) := by
    ext l; simp only [seqInvFilterAdjConv_apply, seqAdjCausalConv_apply, add_comm]
  rw [hinv_eq, funext (seqAdjCausalConv_comp hb_l1 hphi_l1 hw_l1),
    seqAdjCausalConv_comp hd_l1 hbp_l1 hw_l1, hcoeff]

private lemma summable_norm_seqAdjCausalConv (phi : ℕ → (SeqL2 →L[ℂ] SeqL2)) (y : ℕ → SeqL2)
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖)) (hy_l1 : Summable (fun q : ℕ ↦ ‖y q‖)) :
    Summable (fun j : ℕ ↦ ‖seqAdjCausalConv phi y j‖) := by
  have hshift : Summable (fun j : ℕ ↦ ∑' u : ℕ, ‖phi u‖ * ‖y (u + j)‖) := by
    have hprod := hphi_l1.mul_of_nonneg hy_l1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2)) := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; injection h with h1 h2; exact Prod.ext h1 (by omega)
    exact ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr (hprod.comp_injective hinj).prod_symm).sigma
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hshift
  rw [seqAdjCausalConv_apply]
  have hsum_u : Summable (fun u : ℕ ↦ ‖phi u‖ * ‖y (u + j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ ↦ mul_le_mul_of_nonneg_left (hy_l1.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      (hphi_l1.mul_right (∑' q : ℕ, ‖y q‖))
  have hsum_op : Summable (fun u : ℕ ↦ ‖seqOpConj (phi u) (y (u + j))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_seqOpConj_apply _ _) hsum_u
  exact (norm_tsum_le_tsum_norm hsum_op).trans
    (hsum_op.tsum_le_tsum (fun _ ↦ norm_seqOpConj_apply _ _) hsum_u)

private lemma summable_norm_seqInvFilterAdjConv (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (w : ℕ → SeqL2)
    (hb_l1 : Summable (fun j : ℕ ↦ ‖b j‖)) (hw_l1 : Summable (fun k : ℕ ↦ ‖w k‖)) :
    Summable (fun l : ℕ ↦ ‖seqInvFilterAdjConv b w l‖) := by
  have heq : seqInvFilterAdjConv b w = seqAdjCausalConv b w := by
    ext l; simp only [seqInvFilterAdjConv_apply, seqAdjCausalConv_apply, add_comm]
  rw [heq]; exact summable_norm_seqAdjCausalConv b w hb_l1 hw_l1

private lemma seqNormSq_sub_eq_seq (w z : ℕ → SeqL2)
    (hw : Summable (fun q : ℕ ↦ ‖w q‖)) (hz : Summable (fun q : ℕ ↦ ‖z q‖)) :
    seqNormSq (fun q ↦ w q - z q) = seqNormSq w - 2 * (seqInner w z).re + seqNormSq z := by
  have hinner_sum : Summable (fun q : ℕ ↦ inner ℂ (z q) (w q)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_inner_le_norm _ _)
      (summable_mul_ptwise (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hz hw))
  exact (((summable_sq_norm hw).hasSum.sub
      ((Complex.reCLM.hasSum hinner_sum.hasSum).mul_left 2)).add
      (summable_sq_norm hz).hasSum).congr_fun (fun q ↦ by
    have hnsq := norm_sub_sq (𝕜 := ℂ) (w q) (z q)
    rw [RCLike.re_to_complex, ← inner_conj_symm (w q) (z q), Complex.conj_re] at hnsq
    exact hnsq) |>.tsum_eq

/-- Countable-multiplicity completing-the-square MSE decomposition under signal factorization
`f = φ φ^*` and total factorization `f + g = d d^*` (`Section 3`). -/
theorem seq_mse_complete_square_signal
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d phi b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PhiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsSeqCanonicalFactorization f phi PhiLam) (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) {a h : ℕ → SeqL2}
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖)) (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    meanSquareError f g a h = seqOptMSESignal a b phi + seqNormSq (fun q ↦
      seqCausalConv d h q -
        seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a)) q) := by
  have ha_spec := hasSeqCausalConvSpec_of_hasSum hf.hasSum_freq hphi_l1 ha_l1
  have hh_phi_spec := hasSeqCausalConvSpec_of_hasSum hf.hasSum_freq hphi_l1 hh_l1
  have hh_d_spec := hasSeqCausalConvSpec_of_hasSum hfg.hasSum_freq hd_l1 hh_l1
  rw [seq_mse_factorized_signal hfg hf ha_spec hh_phi_spec hh_d_spec, seqOptMSESignal_def]
  have hz_l1 := summable_norm_seqInvFilterAdjConv b _ hb_l1
    (summable_norm_seqAdjCausalConv phi _ hphi_l1 ha_spec.2)
  have hinner_eq : seqInner (seqCausalConv phi h) (seqCausalConv phi a) =
      seqInner (seqCausalConv d h)
        (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a))) := by
    rw [seqInner_seqCausalConv_left phi h _ hphi_l1 hh_l1 ha_spec.2,
      seqInner_seqCausalConv_left d h _ hd_l1 hh_l1 hz_l1]
    congr 1; exact (funext fun k ↦ seqAdjCausalConv_seqInvFilterAdjConv_of_dom hfg.hasSum_freq
      hb.hasSum_freq hf.hasSum_freq hd_l1 hb_l1 hphi_l1 hdom _ ha_spec.2 k).symm
  rw [hinner_eq, seqNormSq_sub_eq_seq _ _ hh_d_spec.2 hz_l1]; ring

private lemma summable_norm_sub {u v : ℕ → SeqL2} (hu : Summable (fun j : ℕ ↦ ‖u j‖))
    (hv : Summable (fun j : ℕ ↦ ‖v j‖)) : Summable (fun j : ℕ ↦ ‖u j - v j‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _) (hu.add hv)

/-- Countable-multiplicity completing-the-square MSE decomposition under noise factorization
`g = ψ ψ^*` and total factorization `f + g = d d^*` (`Section 3`). -/
theorem seq_mse_complete_square_noise
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d psi b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PsiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsSeqCanonicalFactorization g psi PsiLam) (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) {a h : ℕ → SeqL2}
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖)) (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    meanSquareError f g a h = seqOptMSENoise a b psi + seqNormSq (fun q ↦
      seqCausalConv d (fun j ↦ a j - h j) q -
        seqInvFilterAdjConv b (seqAdjCausalConv psi (seqCausalConv psi a)) q) := by
  have hgf : AdmitsSeqCanonicalFactorization (fun lam ↦ g lam + f lam) d DLam := by
    simpa only [add_comm] using hfg
  rw [meanSquareError_swap f g ha_l1 hh_l1]
  exact seq_mse_complete_square_signal hgf hg hb hdom hd_l1 hpsi_l1 hb_l1 ha_l1
    (summable_norm_sub ha_l1 hh_l1)

/-- **Theorem 3.1 (Countable-multiplicity signal-factorized form,
`\label{eq15}`–`\label{eq16}`)**: `seqOptSpecCharSignal a b phi` achieves `seqOptMSESignal a b phi`
uniquely up to `seqCausalConv d`. -/
theorem theorem_3_1_seq_signal
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d phi b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PhiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsSeqCanonicalFactorization f phi PhiLam) (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      seqOptMSESignal a b phi ≤ meanSquareError f g a h) ∧
    meanSquareError f g a (seqOptSpecCharSignal a b phi) = seqOptMSESignal a b phi ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError f g a h = seqOptMSESignal a b phi ↔
        seqCausalConv d h = seqCausalConv d (seqOptSpecCharSignal a b phi))) := by
  let z := seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a))
  have hz_l1 : Summable (fun l : ℕ ↦ ‖z l‖) := summable_norm_seqInvFilterAdjConv b _ hb_l1
    (summable_norm_seqAdjCausalConv phi _ hphi_l1
      (hasSeqCausalConvSpec_of_hasSum hf.hasSum_freq hphi_l1 ha.1).2)
  have hopt_l1 : Summable (fun j : ℕ ↦ ‖seqOptSpecCharSignal a b phi j‖) :=
    (hasSeqCausalConvSpec_of_hasSum hb.hasSum_freq hb_l1 hz_l1).2
  have hopt_eq : seqCausalConv d (seqOptSpecCharSignal a b phi) = z :=
    seqCausalConv_comp_inv hb hfg.hasSum_freq hb_l1 hd_l1 hz_l1
  refine ⟨fun h hh ↦ ?_, ?_, fun h hh ↦ ?_⟩
  · rw [seq_mse_complete_square_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha.1 hh]
    linarith [show 0 ≤ seqNormSq (fun q ↦ seqCausalConv d h q - z q) from
      tsum_nonneg fun _ ↦ sq_nonneg _]
  · rw [seq_mse_complete_square_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha.1 hopt_l1, hopt_eq]
    change seqOptMSESignal a b phi + seqNormSq (fun q ↦ z q - z q) = _; simp [seqNormSq_def]
  · rw [seq_mse_complete_square_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha.1 hh,
      add_eq_left, seqNormSq_def]
    have h12 := summable_norm_sub (hasSeqCausalConvSpec_of_hasSum hfg.hasSum_freq hd_l1 hh).2 hz_l1
    have hiff : (∑' q : ℕ, ‖seqCausalConv d h q - z q‖ ^ 2) = 0 ↔
        ∀ q : ℕ, seqCausalConv d h q - z q = 0 := by
      refine ⟨fun h0 q ↦ ?_, fun hall ↦ by simp_rw [hall]; simp⟩
      have hle := (summable_sq_norm h12).le_tsum q fun _ _ ↦ sq_nonneg _
      rw [h0] at hle; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [hiff, hopt_eq, funext_iff]; simp [sub_eq_zero]

/-- **Theorem 3.1 (Countable-multiplicity noise-factorized form,
`\label{eq12}`–`\label{eq13}`)**: `seqOptSpecCharNoise a b psi` achieves `seqOptMSENoise a b psi`
uniquely up to `seqCausalConv d`. -/
theorem theorem_3_1_seq_noise
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d psi b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PsiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsSeqCanonicalFactorization g psi PsiLam) (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      seqOptMSENoise a b psi ≤ meanSquareError f g a h) ∧
    meanSquareError f g a (seqOptSpecCharNoise a b psi) = seqOptMSENoise a b psi ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError f g a h = seqOptMSENoise a b psi ↔
        seqCausalConv d h = seqCausalConv d (seqOptSpecCharNoise a b psi))) := by
  have hgf : AdmitsSeqCanonicalFactorization (fun lam ↦ g lam + f lam) d DLam := by
    simpa only [add_comm] using hfg
  have ht := theorem_3_1_seq_signal hgf hg hb hdom hd_l1 hpsi_l1 hb_l1 ha
  have hz_l1 := summable_norm_seqInvFilterAdjConv b _ hb_l1
    (summable_norm_seqAdjCausalConv psi _ hpsi_l1
      (hasSeqCausalConvSpec_of_hasSum hg.hasSum_freq hpsi_l1 ha.1).2)
  have hopt_l1 : Summable (fun j : ℕ ↦ ‖seqOptSpecCharNoise a b psi j‖) :=
    summable_norm_sub ha.1 (hasSeqCausalConvSpec_of_hasSum hb.hasSum_freq hb_l1 hz_l1).2
  have hsub_opt : (fun j ↦ a j - seqOptSpecCharNoise a b psi j) = seqOptSpecCharSignal a b psi :=
    funext fun j ↦ by simp [seqOptSpecCharNoise_apply]
  refine ⟨fun h hh ↦ ?_, ?_, fun h hh ↦ ?_⟩
  · rw [meanSquareError_swap f g ha.1 hh]; exact ht.1 _ (summable_norm_sub ha.1 hh)
  · rw [meanSquareError_swap f g ha.1 hopt_l1, hsub_opt]; exact ht.2.1
  · rw [meanSquareError_swap f g ha.1 hh,
      show seqOptMSENoise a b psi = seqOptMSESignal a b psi from rfl,
      ht.2.2 _ (summable_norm_sub ha.1 hh), ← hsub_opt]
    have hlin : ∀ u : ℕ → SeqL2, ∀ q : ℕ,
        seqCausalConv d (fun j ↦ a j - u j) q = seqCausalConv d a q - seqCausalConv d u q :=
      fun _ _ ↦ by simp [seqCausalConv_apply, map_sub, Finset.sum_sub_distrib]
    simp only [funext_iff, hlin]
    exact ⟨fun heq q ↦ sub_right_inj.mp (heq q), fun heq q ↦ by rw [heq q]⟩

private lemma isCausalAdmissible_of_seqFac {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d : ℕ → (SeqL2 →L[ℂ] SeqL2)} {DLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) {h : ℕ → SeqL2} (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    IsCausalAdmissible (fun lam ↦ f lam + g lam) h := by
  have hc := hasSeqCausalConvSpec_of_hasSum hfg.hasSum_freq hd_l1 hh
  have heq : (fun lam : ℝ ↦ spectralQuadForm (fun lam ↦ f lam + g lam) (causalSpecEval h) lam) =
      fun lam : ℝ ↦ ‖causalSpecEval (seqCausalConv d h) lam‖ ^ 2 := funext fun lam ↦ by
    rw [spectralQuadForm_seqFactor_eq_norm_sq (hfg.factor_eq lam), ← (hc.1 lam).tsum_eq,
      causalSpecEval_def]
  exact ⟨hh, heq ▸ ((continuous_causalSpecEval hc.2).norm.pow 2).intervalIntegrable _ _⟩

/-- Exact evaluation `optimalMSE f g a = seqOptMSESignal a b phi`. -/
theorem optimalMSE_eq_seqOptMSESignal
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d phi b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PhiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsSeqCanonicalFactorization f phi PhiLam) (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    optimalMSE f g a = seqOptMSESignal a b phi := by
  have ht := theorem_3_1_seq_signal hfg hf hb hdom hd_l1 hphi_l1 hb_l1 ha
  have hz_l1 := summable_norm_seqInvFilterAdjConv b _ hb_l1
    (summable_norm_seqAdjCausalConv phi _ hphi_l1
      (hasSeqCausalConvSpec_of_hasSum hf.hasSum_freq hphi_l1 ha.1).2)
  rw [optimalMSE_def]
  refine IsLeast.csInf_eq ⟨⟨seqOptSpecCharSignal a b phi, isCausalAdmissible_of_seqFac hfg hd_l1
    (hasSeqCausalConvSpec_of_hasSum hb.hasSum_freq hb_l1 hz_l1).2, ht.2.1⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; exact ht.1 h hh.1

/-- Exact evaluation `optimalMSE f g a = seqOptMSENoise a b psi`. -/
theorem optimalMSE_eq_seqOptMSENoise
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d psi b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam PsiLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsSeqCanonicalFactorization g psi PsiLam) (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖)) {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    optimalMSE f g a = seqOptMSENoise a b psi := by
  have hgf : AdmitsSeqCanonicalFactorization (fun lam ↦ g lam + f lam) d DLam := by
    simpa only [add_comm] using hfg
  have hset : {meanSquareError f g a h |
        (h : ℕ → SeqL2) (_ : IsCausalAdmissible (fun lam ↦ f lam + g lam) h)} =
      {meanSquareError g f a h |
        (h : ℕ → SeqL2) (_ : IsCausalAdmissible (fun lam ↦ g lam + f lam) h)} := by
    ext r; constructor <;> rintro ⟨h, hh, rfl⟩
    · exact ⟨fun j ↦ a j - h j, isCausalAdmissible_of_seqFac hgf hd_l1
        (summable_norm_sub ha.1 hh.1), (meanSquareError_swap _ _ ha.1 hh.1).symm⟩
    · exact ⟨fun j ↦ a j - h j, isCausalAdmissible_of_seqFac hfg hd_l1
        (summable_norm_sub ha.1 hh.1), (meanSquareError_swap _ _ ha.1 hh.1).symm⟩
  rw [optimalMSE_def, hset, ← optimalMSE_def]
  exact optimalMSE_eq_seqOptMSESignal hgf hg hb hdom hd_l1 hpsi_l1 hb_l1 ha

/-! ### 3. White-Noise Spectral Density and Non-Vacuous Corollaries 3.1 & 3.2 -/

/-- Constant isotropic white-noise spectral density `f(λ) = σ² I` on `ℓ₂(ℂ)`. -/
@[expose] noncomputable def whiteNoiseDensity (σSq : ℝ) : ℝ → (SeqL2 →L[ℂ] SeqL2) :=
  fun _ ↦ (σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2
lemma whiteNoiseDensity_def (σSq : ℝ) :
    whiteNoiseDensity σSq = fun _ ↦ (σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 := rfl
@[simp] lemma whiteNoiseDensity_apply (σSq : ℝ) (lam : ℝ) :
    whiteNoiseDensity σSq lam = (σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 := rfl

/-- Canonical factorization of the isotropic white-noise density `σ² I` on `ℓ₂(ℂ)`. -/
theorem admitsSeqCanonicalFactorization_whiteNoise {σSq : ℝ} (hσ : 0 ≤ σSq) :
    AdmitsSeqCanonicalFactorization (whiteNoiseDensity σSq)
      (fun u ↦ if u = 0 then (Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 else 0)
      (fun _ ↦ (Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2) where
  summable_sq := (hasSum_single 0 fun _ hu ↦ by simp [hu]).summable
  hasSum_freq := fun lam ↦ by
    simpa using hasSum_single (f := fun u : ℕ ↦
      Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) •
        (if u = 0 then (Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 else 0)) 0
      fun _ hu ↦ by ext x : 1; simp [hu]
  factor_eq := fun _ ↦ by
    ext x : 1
    simp only [whiteNoiseDensity_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint.map_smulₛₗ, adjoint_id_seqL2,
      Complex.conj_ofReal, smul_smul]
    congr 1; exact_mod_cast (Real.mul_self_sqrt hσ).symm

/-- Optimal spectral characteristic in the white-noise signal case. -/
@[expose] noncomputable def optSpecCharWhiteSignal (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (σSq : ℝ) (j : ℕ) : SeqL2 :=
  ∑ l ∈ Finset.range (j + 1), seqOpTranspose (b (j - l)) ((σSq : ℂ) • seqInvFilterAdjConv b a l)
lemma optSpecCharWhiteSignal_def (a : ℕ → SeqL2) (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (σSq : ℝ) :
    optSpecCharWhiteSignal a b σSq = fun j ↦ ∑ l ∈ Finset.range (j + 1),
      seqOpTranspose (b (j - l)) ((σSq : ℂ) • seqInvFilterAdjConv b a l) := rfl
@[simp] lemma optSpecCharWhiteSignal_apply (a : ℕ → SeqL2) (b : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (σSq : ℝ) (j : ℕ) : optSpecCharWhiteSignal a b σSq j = ∑ l ∈ Finset.range (j + 1),
      seqOpTranspose (b (j - l)) ((σSq : ℂ) • seqInvFilterAdjConv b a l) := rfl

/-- Optimal spectral characteristic in the white-noise noise case. -/
@[expose] noncomputable def optSpecCharWhiteNoise (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (σSq : ℝ) (j : ℕ) : SeqL2 :=
  a j - optSpecCharWhiteSignal a b σSq j
lemma optSpecCharWhiteNoise_def (a : ℕ → SeqL2) (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (σSq : ℝ) :
    optSpecCharWhiteNoise a b σSq = fun j ↦ a j - optSpecCharWhiteSignal a b σSq j := rfl
@[simp] lemma optSpecCharWhiteNoise_apply (a : ℕ → SeqL2) (b : ℕ → (SeqL2 →L[ℂ] SeqL2))
    (σSq : ℝ) (j : ℕ) :
    optSpecCharWhiteNoise a b σSq j = a j - optSpecCharWhiteSignal a b σSq j := rfl

private lemma whiteNoise_hdom {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} (σSq : ℝ)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2) (lam : ℝ) :
    (DLam lam).comp ((BLam lam).comp ((Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2)) =
      (Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 := by
  ext x : 1
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using congrArg
    ((Real.sqrt σSq : ℂ) • ·) (congrArg (fun T : SeqL2 →L[ℂ] SeqL2 ↦ T x) (hdom lam))

private lemma whiteNoise_seq_reduction {σSq : ℝ} (hσ : 0 ≤ σSq) (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖)) :
    let phi : ℕ → (SeqL2 →L[ℂ] SeqL2) :=
      fun u ↦ if u = 0 then (Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 else 0
    seqOptSpecCharSignal a b phi = optSpecCharWhiteSignal a b σSq ∧
    seqOptSpecCharNoise a b phi = optSpecCharWhiteNoise a b σSq ∧
    seqOptMSESignal a b phi = σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    seqOptMSENoise a b phi = σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) := by
  intro phi
  have hconv : ∀ q : ℕ, seqCausalConv phi a q = (Real.sqrt σSq : ℂ) • a q := fun q ↦ by
    rw [seqCausalConv_apply, Finset.sum_eq_single q]
    · simp only [Nat.sub_self, phi, ↓reduceIte, seqOpTranspose_smul, seqOpTranspose_id,
        smul_apply, ContinuousLinearMap.id_apply]
    · intro l hl hne
      simp [phi, show q - l ≠ 0 by have := Nat.le_of_lt_succ (Finset.mem_range.mp hl); omega,
        seqOpTranspose_apply]
    · intro hq; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq
  have hadj : ∀ j : ℕ, seqAdjCausalConv phi (seqCausalConv phi a) j = (σSq : ℂ) • a j := fun j ↦ by
    rw [seqAdjCausalConv_apply, tsum_eq_single 0]
    · rw [zero_add, hconv j]
      simp only [phi, ↓reduceIte, seqOpConj_smul, seqOpConj_id, Complex.star_def,
        Complex.conj_ofReal, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      congr 1; exact_mod_cast Real.mul_self_sqrt hσ
    · intro _ hu; simp [phi, hu, seqOpConj_apply]
  have hinv : ∀ l : ℕ, seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a)) l =
      (σSq : ℂ) • seqInvFilterAdjConv b a l := fun l ↦ by
    rw [seqInvFilterAdjConv_apply, seqInvFilterAdjConv_apply]; simp_rw [hadj, map_smul]
    exact (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ (norm_seqOpConj_apply _ _).trans (mul_le_mul_of_nonneg_left
        (ha_l1.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _)))
      (hb_l1.mul_right (∑' n : ℕ, ‖a n‖)))).tsum_const_smul (σSq : ℂ)
  have hsig_eq : seqOptSpecCharSignal a b phi = optSpecCharWhiteSignal a b σSq :=
    funext fun j ↦ by simp only [seqOptSpecCharSignal_apply, optSpecCharWhiteSignal_apply, hinv]
  have hnoi_eq : seqOptSpecCharNoise a b phi = optSpecCharWhiteNoise a b σSq :=
    funext fun j ↦ by simp only [seqOptSpecCharNoise_apply, optSpecCharWhiteNoise_apply, hsig_eq]
  have hmse : seqNormSq (seqCausalConv phi a) -
        seqNormSq (seqInvFilterAdjConv b (seqAdjCausalConv phi (seqCausalConv phi a))) =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) := by
    rw [seqNormSq_def, seqNormSq_def, seqNormSq_def, seqNormSq_def, ← tsum_mul_left,
      ← tsum_mul_left]
    congr 1
    · exact tsum_congr fun q ↦ by
        rw [hconv q, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hσ]
    · exact tsum_congr fun l ↦ by
        rw [hinv l, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ, mul_pow]
  exact ⟨hsig_eq, hnoi_eq, hmse, hmse⟩

private lemma whiteNoise_factor_l1 (σSq : ℝ) : Summable (fun u : ℕ ↦
    ‖if u = 0 then (Real.sqrt σSq : ℂ) • ContinuousLinearMap.id ℂ SeqL2 else 0‖) :=
  (hasSum_single 0 fun _ hu ↦ by simp [hu]).summable

/-- **Corollary 3.1 (White-noise signal case)**:
When the signal `{ζ_j}` is white noise on `ℓ₂(ℂ)` with dispersion `σ² ≥ 0`,
`optSpecCharWhiteSignal a b σSq` achieves `optimalMSE = σ² ‖a‖² - σ⁴ ‖B^* a‖²` uniquely up to
`seqCausalConv d`. -/
theorem corollary_3_1_signal_full
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity σSq lam + g lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ≤
        meanSquareError (whiteNoiseDensity σSq) g a h) ∧
    meanSquareError (whiteNoiseDensity σSq) g a (optSpecCharWhiteSignal a b σSq) =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    optimalMSE (whiteNoiseDensity σSq) g a =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError (whiteNoiseDensity σSq) g a h = optimalMSE (whiteNoiseDensity σSq) g a ↔
        seqCausalConv d h = seqCausalConv d (optSpecCharWhiteSignal a b σSq))) := by
  have hf := admitsSeqCanonicalFactorization_whiteNoise hσ
  have ht := theorem_3_1_seq_signal hfg hf hb (whiteNoise_hdom σSq hdom)
    hd_l1 (whiteNoise_factor_l1 σSq) hb_l1 ha
  have hopt := optimalMSE_eq_seqOptMSESignal hfg hf hb (whiteNoise_hdom σSq hdom)
    hd_l1 (whiteNoise_factor_l1 σSq) hb_l1 ha
  rcases whiteNoise_seq_reduction hσ a b hb_l1 ha.1 with ⟨hsig, _, hmse, _⟩
  exact ⟨fun h hh ↦ by simpa only [hmse] using ht.1 h hh, by simpa only [hsig, hmse] using ht.2.1,
    by rw [hopt, hmse], fun h hh ↦ by rw [hopt, ← hsig]; exact ht.2.2 h hh⟩

/-- **Corollary 3.1 (White-noise noise case)**:
When the noise `{θ_j}` is white noise on `ℓ₂(ℂ)` with dispersion `σ² ≥ 0`,
`optSpecCharWhiteNoise a b σSq` achieves `optimalMSE = σ² ‖a‖² - σ⁴ ‖B^* a‖²` uniquely up to
`seqCausalConv d`. -/
theorem corollary_3_1_noise_full
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + whiteNoiseDensity σSq lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a) :
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ≤
        meanSquareError f (whiteNoiseDensity σSq) a h) ∧
    meanSquareError f (whiteNoiseDensity σSq) a (optSpecCharWhiteNoise a b σSq) =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    optimalMSE f (whiteNoiseDensity σSq) a =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b a) ∧
    (∀ h : ℕ → SeqL2, Summable (fun j : ℕ ↦ ‖h j‖) →
      (meanSquareError f (whiteNoiseDensity σSq) a h = optimalMSE f (whiteNoiseDensity σSq) a ↔
        seqCausalConv d h = seqCausalConv d (optSpecCharWhiteNoise a b σSq))) := by
  have hg := admitsSeqCanonicalFactorization_whiteNoise hσ
  have ht := theorem_3_1_seq_noise hfg hg hb (whiteNoise_hdom σSq hdom)
    hd_l1 (whiteNoise_factor_l1 σSq) hb_l1 ha
  have hopt := optimalMSE_eq_seqOptMSENoise hfg hg hb (whiteNoise_hdom σSq hdom)
    hd_l1 (whiteNoise_factor_l1 σSq) hb_l1 ha
  rcases whiteNoise_seq_reduction hσ a b hb_l1 ha.1 with ⟨_, hnoi, _, hmse⟩
  exact ⟨fun h hh ↦ by simpa only [hmse] using ht.1 h hh, by simpa only [hnoi, hmse] using ht.2.1,
    by rw [hopt, hmse], fun h hh ↦ by rw [hopt, ← hnoi]; exact ht.2.2 h hh⟩

/-- **Corollary 3.2 (Single-lag white-noise algebraic identity on `ℓ₂(ℂ)`)**:
For `a = Pi.single N aN`,
`σ² ‖a‖² - σ⁴ ‖B^* a‖² = σ² ‖a_N‖² - σ⁴ ∑_{q=0}^N ‖conj(b(q)) a_N‖²`. -/
theorem corollary_3_2_seq (N : ℕ) (aN : SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] SeqL2)) (σSq : ℝ) :
    σSq * seqNormSq (Pi.single N aN) -
        σSq ^ 2 * seqNormSq (seqInvFilterAdjConv b (Pi.single N aN)) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 := by
  have hnorm_a : seqNormSq (Pi.single N aN) = ‖aN‖ ^ 2 := by
    rw [seqNormSq_def, tsum_eq_single N] <;> simp_all
  have hinv_l : ∀ l : ℕ, seqInvFilterAdjConv b (Pi.single N aN) l =
      if l ≤ N then seqOpConj (b (N - l)) aN else 0 := fun l ↦ by
    rw [seqInvFilterAdjConv_apply]; by_cases hl : l ≤ N
    · simp only [hl, ↓reduceIte]
      refine (tsum_eq_single (N - l) fun j hj ↦ ?_).trans (by simp [Nat.add_sub_cancel' hl])
      simp [Pi.single_eq_of_ne (show l + j ≠ N by omega)]
    · simp only [hl, ↓reduceIte]
      refine (tsum_eq_single 0 fun j _ ↦ ?_).trans
        (by rw [Pi.single_eq_of_ne (show l + 0 ≠ N by omega)]; simp)
      simp [Pi.single_eq_of_ne (show l + j ≠ N by omega)]
  have hnorm_inv : seqNormSq (seqInvFilterAdjConv b (Pi.single N aN)) =
      ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 := by
    rw [seqNormSq_def, tsum_eq_sum (s := Finset.range (N + 1))]
    · exact (Finset.sum_congr (g := fun l ↦ ‖seqOpConj (b (N - l)) aN‖ ^ 2) rfl fun l hl ↦ by
        rw [hinv_l l]; simp [Nat.le_of_lt_succ (Finset.mem_range.mp hl)]).trans
        (by simpa using Finset.sum_range_reflect (fun q : ℕ ↦ ‖seqOpConj (b q) aN‖ ^ 2) (N + 1))
    · intro l hl; rw [hinv_l l]
      simp [show ¬ l ≤ N from fun hle ↦ hl (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]
  rw [hnorm_a, hnorm_inv]

private lemma coeffDecayCond_single_seq (N : ℕ) (aN : SeqL2) : CoeffDecayCond (Pi.single N aN) :=
  ⟨(hasSum_single N fun _ hj ↦ by simp [hj]).summable,
    (hasSum_single N fun _ hj ↦ by simp [hj]).summable⟩

/-- **Corollary 3.2 (Single-lag white-noise signal case)**:
For `a = Pi.single N aN` when `{ζ_j}` is white noise with dispersion `σ² ≥ 0`, both `optimalMSE`
and `meanSquareError` at `optSpecCharWhiteSignal` equal
`σ² ‖a_N‖² - σ⁴ ∑_{q=0}^N ‖conj(b(q)) a_N‖²`. -/
theorem corollary_3_2_signal_full
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity σSq lam + g lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (N : ℕ) (aN : SeqL2) :
    optimalMSE (whiteNoiseDensity σSq) g (Pi.single N aN) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 ∧
    meanSquareError (whiteNoiseDensity σSq) g (Pi.single N aN)
        (optSpecCharWhiteSignal (Pi.single N aN) b σSq) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 := by
  have h1 := corollary_3_1_signal_full hσ hfg hb hdom hd_l1 hb_l1 (coeffDecayCond_single_seq N aN)
  have h2 := corollary_3_2_seq N aN b σSq; exact ⟨h1.2.2.1.trans h2, h1.2.1.trans h2⟩

/-- **Corollary 3.2 (Single-lag white-noise noise case)**:
For `a = Pi.single N aN` when `{θ_j}` is white noise with dispersion `σ² ≥ 0`, both `optimalMSE`
and `meanSquareError` at `optSpecCharWhiteNoise` equal
`σ² ‖a_N‖² - σ⁴ ∑_{q=0}^N ‖conj(b(q)) a_N‖²`. -/
theorem corollary_3_2_noise_full
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} {d b : ℕ → (SeqL2 →L[ℂ] SeqL2)}
    {DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hfg : AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + whiteNoiseDensity σSq lam) d DLam)
    (hb : IsSeqInverseCausalFilter b BLam DLam)
    (hdom : ∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖)) (hb_l1 : Summable (fun u : ℕ ↦ ‖b u‖))
    (N : ℕ) (aN : SeqL2) :
    optimalMSE f (whiteNoiseDensity σSq) (Pi.single N aN) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 ∧
    meanSquareError f (whiteNoiseDensity σSq) (Pi.single N aN)
        (optSpecCharWhiteNoise (Pi.single N aN) b σSq) =
      σSq * ‖aN‖ ^ 2 - σSq ^ 2 * ∑ q ∈ Finset.range (N + 1), ‖seqOpConj (b q) aN‖ ^ 2 := by
  have h1 := corollary_3_1_noise_full hσ hfg hb hdom hd_l1 hb_l1 (coeffDecayCond_single_seq N aN)
  have h2 := corollary_3_2_seq N aN b σSq; exact ⟨h1.2.2.1.trans h2, h1.2.1.trans h2⟩

/-! ### 4. Strictly Positive-Dispersion (`σ² = 1 > 0`) MA(1) Non-Vacuity Witnesses -/

private noncomputable def ma1OtherDensity : ℝ → (SeqL2 →L[ℂ] SeqL2) :=
  fun lam ↦ (((4 + 4 * Real.cos lam : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ SeqL2
private noncomputable def ma1FactorSeq : ℕ → (SeqL2 →L[ℂ] SeqL2)
  | 0 => (2 : ℂ) • ContinuousLinearMap.id ℂ SeqL2
  | 1 => ContinuousLinearMap.id ℂ SeqL2
  | _ + 2 => 0
private noncomputable def ma1FactorLam : ℝ → (SeqL2 →L[ℂ] SeqL2) :=
  fun lam ↦ (2 + Complex.exp (-Complex.I * (lam : ℂ))) • ContinuousLinearMap.id ℂ SeqL2
private noncomputable def ma1InvSeq : ℕ → (SeqL2 →L[ℂ] SeqL2) :=
  fun u ↦ ((-(1 / 2 : ℂ)) ^ u * (1 / 2 : ℂ)) • ContinuousLinearMap.id ℂ SeqL2
private noncomputable def ma1InvLam : ℝ → (SeqL2 →L[ℂ] SeqL2) :=
  fun lam ↦ (2 + Complex.exp (-Complex.I * (lam : ℂ)))⁻¹ • ContinuousLinearMap.id ℂ SeqL2

private lemma ma1_denom_ne_zero (lam : ℝ) : (2 : ℂ) + Complex.exp (-Complex.I * (lam : ℂ)) ≠ 0 := by
  intro h
  have hnorm : ‖Complex.exp (-Complex.I * (lam : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (-Complex.I * (lam : ℂ)).re = 0 by simp [Complex.mul_re],
      Real.exp_zero]
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_ofNat] at hnorm; norm_num at hnorm
private lemma ma1InvSeq_norm (u : ℕ) : ‖ma1InvSeq u‖ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ u := by
  have : Nontrivial SeqL2 := ⟨⟨seqBasis 0, 0, fun h ↦ by have := congrArg norm h; simp at this⟩⟩
  rw [ma1InvSeq, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul, norm_pow, norm_neg,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; ring
private lemma ma1FactorSeq_eq_zero {u : ℕ} (hu : u ∉ ({0, 1} : Finset ℕ)) : ma1FactorSeq u = 0 := by
  match u with | 0 => simp at hu | 1 => simp at hu | _ + 2 => rfl
private lemma ma1_factor_admits :
    AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity 1 lam + ma1OtherDensity lam)
      ma1FactorSeq ma1FactorLam := by
  refine ⟨summable_of_ne_finset_zero (s := {0, 1}) fun _ hu ↦ by simp [ma1FactorSeq_eq_zero hu],
    fun lam ↦ ?_, fun lam ↦ ?_⟩
  · have hfin : HasSum
        (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • ma1FactorSeq u)
        (∑ u ∈ ({0, 1} : Finset ℕ),
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • ma1FactorSeq u) :=
      hasSum_sum_of_ne_finset_zero fun _ hu ↦ by ext x : 1; simp [ma1FactorSeq_eq_zero hu]
    exact (show (∑ u ∈ ({0, 1} : Finset ℕ),
        Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • ma1FactorSeq u) = ma1FactorLam lam by
      ext x : 1; simp [ma1FactorSeq, ma1FactorLam, add_smul]) ▸ hfin
  · ext x : 1
    simp only [whiteNoiseDensity_apply, ma1OtherDensity, ma1FactorLam,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint.map_smulₛₗ, adjoint_id_seqL2, smul_smul, ← add_smul]
    congr 1
    have hconj : (starRingEnd ℂ) (2 + Complex.exp (-Complex.I * (lam : ℂ))) =
        2 + Complex.exp (Complex.I * (lam : ℂ)) := by
      rw [map_add, map_ofNat, ← Complex.exp_conj]; simp
    have hcos : Complex.exp (Complex.I * (lam : ℂ)) + Complex.exp (-Complex.I * (lam : ℂ)) =
        2 * (Real.cos lam : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos,
        show (lam : ℂ) * Complex.I = Complex.I * (lam : ℂ) by ring,
        show -(lam : ℂ) * Complex.I = -Complex.I * (lam : ℂ) by ring]; ring
    have hexp : Complex.exp (-Complex.I * (lam : ℂ)) * Complex.exp (Complex.I * (lam : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hconj, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    linear_combination -2 * hcos - hexp
private lemma ma1_inv_filter : IsSeqInverseCausalFilter ma1InvSeq ma1InvLam ma1FactorLam := by
  refine ⟨?_, ?_, fun lam ↦ by
      ext x : 1
      simp only [ma1InvLam, ma1FactorLam, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ (ma1_denom_ne_zero lam), one_smul]⟩
  · simp_rw [ma1InvSeq_norm, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ 2)
  · intro lam
    let r : ℂ := -(1 / 2 : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))
    have hr_norm : ‖r‖ < 1 := by
      dsimp only [r]
      rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_exp,
        show (-Complex.I * (lam : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero, mul_one]
      norm_num
    have hgeom : HasSum (fun u : ℕ ↦ r ^ u * (1 / 2 : ℂ))
        ((2 + Complex.exp (-Complex.I * (lam : ℂ)))⁻¹) := by
      have h1 := (hasSum_geometric_of_norm_lt_one hr_norm).mul_right (1 / 2 : ℂ)
      have h1r : (1 - r) * 2 = 2 + Complex.exp (-Complex.I * (lam : ℂ)) := by dsimp only [r]; ring
      exact (show (1 - r)⁻¹ * (1 / 2 : ℂ) = (2 + Complex.exp (-Complex.I * (lam : ℂ)))⁻¹ by
        rw [one_div, ← mul_inv, h1r]) ▸ h1
    let smulId : ℂ →L[ℂ] (SeqL2 →L[ℂ] SeqL2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ SeqL2)
    refine (smulId.hasSum hgeom).congr_fun fun u ↦ ?_
    simp only [smulId, ma1InvSeq, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    congr 1; dsimp only [r]; rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
private lemma ma1_dom :
    ∀ lam : ℝ, (ma1FactorLam lam).comp (ma1InvLam lam) = ContinuousLinearMap.id ℂ SeqL2 :=
  fun lam ↦ by
    ext x : 1
    simp only [ma1InvLam, ma1FactorLam, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ (ma1_denom_ne_zero lam), one_smul]
private lemma ma1_d_l1 : Summable (fun u : ℕ ↦ ‖ma1FactorSeq u‖) :=
  summable_of_ne_finset_zero (s := {0, 1}) fun _ hu ↦ by simp [ma1FactorSeq_eq_zero hu]
private lemma ma1_b_l1 : Summable (fun u : ℕ ↦ ‖ma1InvSeq u‖) := by
  simp_rw [ma1InvSeq_norm]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
private lemma ma1_single_value :
    (1 : ℝ) * ‖seqBasis 0‖ ^ 2 -
        (1 : ℝ) ^ 2 * ∑ q ∈ Finset.range 2, ‖seqOpConj (ma1InvSeq q) (seqBasis 0)‖ ^ 2 =
      11 / 16 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ‖seqOpConj (ma1InvSeq 0) (seqBasis 0)‖ = 1 / 2 := by simp [ma1InvSeq, norm_smul]
  have h1 : ‖seqOpConj (ma1InvSeq 1) (seqBasis 0)‖ = 1 / 4 := by
    rw [ma1InvSeq]
    simp only [seqOpConj_smul, seqOpConj_id, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, norm_seqBasis, mul_one, pow_one]; norm_num
  rw [h0, h1, norm_seqBasis]; norm_num

/-- Non-vacuity witness for `corollary_3_2_signal_full` (`σ² = 1 > 0`, `N = 1`, `a₁ = e₀`). -/
theorem corollary_3_2_signal_witness_pos :
    ∃ (σSq : ℝ) (g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (d b : ℕ → (SeqL2 →L[ℂ] SeqL2))
      (DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) (N : ℕ) (aN : SeqL2),
      0 < σSq ∧
      AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity σSq lam + g lam) d DLam ∧
      IsSeqInverseCausalFilter b BLam DLam ∧
      (∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2) ∧
      Summable (fun u : ℕ ↦ ‖d u‖) ∧ Summable (fun u : ℕ ↦ ‖b u‖) ∧
      optimalMSE (whiteNoiseDensity σSq) g (Pi.single N aN) = 11 / 16 :=
  ⟨1, ma1OtherDensity, ma1FactorSeq, ma1InvSeq, ma1FactorLam, ma1InvLam, 1, seqBasis 0,
    by norm_num, ma1_factor_admits, ma1_inv_filter, ma1_dom, ma1_d_l1, ma1_b_l1,
    (corollary_3_2_signal_full (by norm_num : (0 : ℝ) ≤ 1)
      ma1_factor_admits ma1_inv_filter ma1_dom ma1_d_l1 ma1_b_l1 1 (seqBasis 0)).1.trans
      ma1_single_value⟩

/-- Non-vacuity witness for `corollary_3_2_noise_full` (`σ² = 1 > 0`, `N = 1`, `a₁ = e₀`). -/
theorem corollary_3_2_noise_witness_pos :
    ∃ (σSq : ℝ) (f : ℝ → (SeqL2 →L[ℂ] SeqL2)) (d b : ℕ → (SeqL2 →L[ℂ] SeqL2))
      (DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) (N : ℕ) (aN : SeqL2),
      0 < σSq ∧
      AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + whiteNoiseDensity σSq lam) d DLam ∧
      IsSeqInverseCausalFilter b BLam DLam ∧
      (∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2) ∧
      Summable (fun u : ℕ ↦ ‖d u‖) ∧ Summable (fun u : ℕ ↦ ‖b u‖) ∧
      optimalMSE f (whiteNoiseDensity σSq) (Pi.single N aN) = 11 / 16 := by
  have hfg : AdmitsSeqCanonicalFactorization
      (fun lam ↦ ma1OtherDensity lam + whiteNoiseDensity 1 lam) ma1FactorSeq ma1FactorLam := by
    simpa only [add_comm] using ma1_factor_admits
  exact ⟨1, ma1OtherDensity, ma1FactorSeq, ma1InvSeq, ma1FactorLam, ma1InvLam, 1, seqBasis 0,
    by norm_num, hfg, ma1_inv_filter, ma1_dom, ma1_d_l1, ma1_b_l1,
    (corollary_3_2_noise_full (by norm_num : (0 : ℝ) ≤ 1)
      hfg ma1_inv_filter ma1_dom ma1_d_l1 ma1_b_l1 1 (seqBasis 0)).1.trans ma1_single_value⟩

/-- Non-vacuity witness for `corollary_3_1_signal_full` (`σ² = 1 > 0`, MSE `11 / 16`). -/
theorem corollary_3_1_signal_witness_pos :
    ∃ (σSq : ℝ) (g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (d b : ℕ → (SeqL2 →L[ℂ] SeqL2))
      (DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) (a : ℕ → SeqL2),
      0 < σSq ∧
      AdmitsSeqCanonicalFactorization (fun lam ↦ whiteNoiseDensity σSq lam + g lam) d DLam ∧
      IsSeqInverseCausalFilter b BLam DLam ∧
      (∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2) ∧
      Summable (fun u : ℕ ↦ ‖d u‖) ∧ Summable (fun u : ℕ ↦ ‖b u‖) ∧
      CoeffDecayCond a ∧ optimalMSE (whiteNoiseDensity σSq) g a = 11 / 16 := by
  rcases corollary_3_2_signal_witness_pos with
    ⟨σSq, g, d, b, DLam, BLam, N, aN, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨σSq, g, d, b, DLam, BLam, Pi.single N aN, h1, h2, h3, h4, h5, h6,
    coeffDecayCond_single_seq N aN, h7⟩

/-- Non-vacuity witness for `corollary_3_1_noise_full` (`σ² = 1 > 0`, MSE `11 / 16`). -/
theorem corollary_3_1_noise_witness_pos :
    ∃ (σSq : ℝ) (f : ℝ → (SeqL2 →L[ℂ] SeqL2)) (d b : ℕ → (SeqL2 →L[ℂ] SeqL2))
      (DLam BLam : ℝ → (SeqL2 →L[ℂ] SeqL2)) (a : ℕ → SeqL2),
      0 < σSq ∧
      AdmitsSeqCanonicalFactorization (fun lam ↦ f lam + whiteNoiseDensity σSq lam) d DLam ∧
      IsSeqInverseCausalFilter b BLam DLam ∧
      (∀ lam : ℝ, (DLam lam).comp (BLam lam) = ContinuousLinearMap.id ℂ SeqL2) ∧
      Summable (fun u : ℕ ↦ ‖d u‖) ∧ Summable (fun u : ℕ ↦ ‖b u‖) ∧
      CoeffDecayCond a ∧ optimalMSE f (whiteNoiseDensity σSq) a = 11 / 16 := by
  rcases corollary_3_2_noise_witness_pos with
    ⟨σSq, f, d, b, DLam, BLam, N, aN, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨σSq, f, d, b, DLam, BLam, Pi.single N aN, h1, h2, h3, h4, h5, h6,
    coeffDecayCond_single_seq N aN, h7⟩

/-! ### 5. Finite-Multiplicity Trace-Class White-Noise Specialization -/

private lemma finiteRank_whiteNoise_optMSE_formula {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)) (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (h0 : ∀ j : ℕ, ‖opTranspose (phi 0) (a j)‖ = Real.sqrt σSq * ‖a j‖ ∧
      opConj (phi 0) (opTranspose (phi 0) (a j)) = (σSq : ℂ) • a j)
    (hpos : ∀ u : ℕ, phi (u + 1) = 0)
    (hb_sq : Summable (fun u : ℕ ↦ ‖b u‖ ^ 2)) (ha_sq : Summable (fun j : ℕ ↦ ‖a j‖ ^ 2)) :
    seqNormSq (causalConv phi a) -
        seqNormSq (invFilterAdjConv b (adjCausalConv phi (causalConv phi a))) =
      σSq * seqNormSq a - σSq ^ 2 * seqNormSq (invFilterAdjConv b a) := by
  have hconv : ∀ q : ℕ, causalConv phi a q = opTranspose (phi 0) (a q) := fun q ↦ by
    rw [causalConv_apply, Finset.sum_eq_single q]
    · simp
    · intro l hl hne
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hne))
      ext; simp [hu, hpos u, opTranspose_apply]
    · intro hq; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq
  have hadj : ∀ j : ℕ, adjCausalConv phi (causalConv phi a) j = (σSq : ℂ) • a j := fun j ↦ by
    rw [adjCausalConv_apply, tsum_eq_single 0]
    · rw [zero_add, hconv j]; exact (h0 j).2
    · intro u hu; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu
      ext; simp [hpos k, opConj_apply]
  have hinv : ∀ l : ℕ, invFilterAdjConv b (adjCausalConv phi (causalConv phi a)) l =
      (σSq : ℂ) • invFilterAdjConv b a l := fun l ↦ by
    rw [invFilterAdjConv_apply, invFilterAdjConv_apply]; simp_rw [hadj, map_smul]
    exact (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (norm_invOpConj_apply _ _).trans (by
        dsimp only [Function.comp_def]; linarith [two_mul_le_add_sq ‖b j‖ ‖a (l + j)‖]))
      ((hb_sq.add (ha_sq.comp_injective (add_right_injective l))).div_const 2))).tsum_const_smul
      (σSq : ℂ)
  rw [seqNormSq_def, seqNormSq_def, seqNormSq_def, seqNormSq_def, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · exact tsum_congr fun q ↦ by rw [hconv q, (h0 q).1, mul_pow, Real.sq_sqrt hσ]
  · exact tsum_congr fun l ↦ by
      rw [hinv l, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ, mul_pow]

/-- **Corollary 3.1 (Finite-multiplicity trace-class signal specialization)**:
On `InnovSpace M`, when `φ(u + 1) = 0` and `φ(0)` is a `√σ²`-scaled isometry on `{a_j}`,
`optMSESignal a b phi = σ² ‖a‖² - σ⁴ ‖B^* a‖²`. -/
theorem corollary_3_1_signal_finiteRank {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)) (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (h0 : ∀ j : ℕ, ‖opTranspose (phi 0) (a j)‖ = Real.sqrt σSq * ‖a j‖ ∧
      opConj (phi 0) (opTranspose (phi 0) (a j)) = (σSq : ℂ) • a j)
    (hpos : ∀ u : ℕ, phi (u + 1) = 0)
    (hb_sq : Summable (fun u : ℕ ↦ ‖b u‖ ^ 2)) (ha_sq : Summable (fun j : ℕ ↦ ‖a j‖ ^ 2)) :
    optMSESignal a b phi = σSq * seqNormSq a - σSq ^ 2 * seqNormSq (invFilterAdjConv b a) :=
  finiteRank_whiteNoise_optMSE_formula a b phi hσ h0 hpos hb_sq ha_sq

/-- **Corollary 3.1 (Finite-multiplicity trace-class noise specialization)**:
On `InnovSpace M`, when `ψ(u + 1) = 0` and `ψ(0)` is a `√σ²`-scaled isometry on `{a_j}`,
`optMSENoise a b psi = σ² ‖a‖² - σ⁴ ‖B^* a‖²`. -/
theorem corollary_3_1_noise_finiteRank {M : ℕ} (a : ℕ → SeqL2)
    (b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)) (psi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (h0 : ∀ j : ℕ, ‖opTranspose (psi 0) (a j)‖ = Real.sqrt σSq * ‖a j‖ ∧
      opConj (psi 0) (opTranspose (psi 0) (a j)) = (σSq : ℂ) • a j)
    (hpos : ∀ u : ℕ, psi (u + 1) = 0)
    (hb_sq : Summable (fun u : ℕ ↦ ‖b u‖ ^ 2)) (ha_sq : Summable (fun j : ℕ ↦ ‖a j‖ ^ 2)) :
    optMSENoise a b psi = σSq * seqNormSq a - σSq ^ 2 * seqNormSq (invFilterAdjConv b a) :=
  finiteRank_whiteNoise_optMSE_formula a b psi hσ h0 hpos hb_sq ha_sq

/-- Positive-dispersion non-vacuity witness for `corollary_3_1_signal_finiteRank` and
`corollary_3_1_noise_finiteRank` (`M = 1`, `σ² = 1 > 0`, `a = Pi.single 0 (seqBasis 0)`). -/
theorem corollary_3_1_finiteRank_witness_pos :
    let a : ℕ → SeqL2 := Pi.single 0 (seqBasis 0)
    ∃ (b : ℕ → (SeqL2 →L[ℂ] InnovSpace 1)) (phi : ℕ → (InnovSpace 1 →L[ℂ] SeqL2)),
      (∀ j : ℕ, ‖opTranspose (phi 0) (a j)‖ = Real.sqrt 1 * ‖a j‖ ∧
        opConj (phi 0) (opTranspose (phi 0) (a j)) = (1 : ℂ) • a j) ∧
      (∀ u : ℕ, phi (u + 1) = 0) ∧
      Summable (fun u : ℕ ↦ ‖b u‖ ^ 2) ∧ Summable (fun j : ℕ ↦ ‖a j‖ ^ 2) ∧
      optMSESignal a b phi = 3 / 4 ∧ optMSENoise a b phi = 3 / 4 := by
  intro a
  let e0 : InnovSpace 1 := EuclideanSpace.single 0 1
  let phi0 : InnovSpace 1 →L[ℂ] SeqL2 := rankOneOp (seqBasis 0) e0
  let phi : ℕ → (InnovSpace 1 →L[ℂ] SeqL2) := fun u ↦ if u = 0 then phi0 else 0
  let b : ℕ → (SeqL2 →L[ℂ] InnovSpace 1) :=
    fun u ↦ if u = 0 then (1 / 2 : ℂ) • opTranspose phi0 else 0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hconj_e0 : conjInnov e0 = e0 := by ext i; fin_cases i; simp [e0, conjInnov_apply]
  have hconj_s0 : conjSeqL2 (seqBasis 0) = seqBasis 0 := by ext k; by_cases hk : k = 0 <;> simp [hk]
  have htr_s0 : opTranspose phi0 (seqBasis 0) = e0 := by
    simpa [phi0, e0] using opTranspose_rankOne_seqBasis 0 (seqBasis 0)
  have hcj_e0 : opConj phi0 e0 = seqBasis 0 := by
    rw [opConj_apply, hconj_e0]; simp [phi0, inner_self_eq_norm_sq_to_K, he0_norm, hconj_s0]
  have h0 : ∀ j : ℕ, ‖opTranspose (phi 0) (a j)‖ = Real.sqrt 1 * ‖a j‖ ∧
      opConj (phi 0) (opTranspose (phi 0) (a j)) = (1 : ℂ) • a j := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [a, phi, htr_s0, hcj_e0, he0_norm]
    · simp [a, phi, Pi.single_eq_of_ne hj]
  have hpos : ∀ u : ℕ, phi (u + 1) = 0 := fun _ ↦ by simp [phi]
  have hb_sq : Summable (fun u ↦ ‖b u‖ ^ 2) := (hasSum_single 0 fun _ hu ↦ by simp [b, hu]).summable
  have ha_sq : Summable (fun j ↦ ‖a j‖ ^ 2) := (hasSum_single 0 fun _ hj ↦ by simp [a, hj]).summable
  have hnorm_a : seqNormSq a = 1 := by rw [seqNormSq_def, tsum_eq_single 0] <;> simp_all [a]
  have hnorm_inv : seqNormSq (invFilterAdjConv b a) = 1 / 4 := by
    rw [seqNormSq_def, tsum_eq_single 0]
    · have h0' : invFilterAdjConv b a 0 = (1 / 2 : ℂ) • e0 := by
        rw [invFilterAdjConv_apply, tsum_eq_single 0]
        · simp only [a, add_zero, Pi.single_eq_same, b, ↓reduceIte, invOpConj_apply,
            smul_apply, hconj_s0, htr_s0, conjInnov_smul, hconj_e0]; norm_num
        · intro _ hj; simp [b, hj, invOpConj_apply]
      rw [h0', norm_smul, he0_norm, mul_one]; norm_num
    · intro l hl; rw [invFilterAdjConv_apply, tsum_eq_single 0]
      · simp [a, Pi.single_eq_of_ne hl]
      · intro _ hj; simp [b, hj, invOpConj_apply]
  have hsig := corollary_3_1_signal_finiteRank a b phi (by norm_num) h0 hpos hb_sq ha_sq
  have hnoi := corollary_3_1_noise_finiteRank a b phi (by norm_num) h0 hpos hb_sq ha_sq
  rw [hnorm_a, hnorm_inv] at hsig hnoi; exact ⟨b, phi, h0, hpos, hb_sq, ha_sq, by linarith,
    by linarith⟩

end Papers.arxiv_2511_00990
