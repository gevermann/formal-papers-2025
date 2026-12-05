module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe,
   Ali Ghrayeb, "On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated
   Sensing and Communication Network", arXiv:2504.20912 (v1), https://arxiv.org/abs/2504.20912.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20912.Optimization

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# RIS Phase-Shift SDP Lifting, Alternating Optimization Subproblems, and Intended-Domain Non-Vacuity

Formalizes Section III-B.3 (cascaded channel refactorization in terms of the RIS phase vector
$\mathbf{q}$, semidefinite lifting $\mathbf{Q}$ of unit-modulus RIS reflection coefficients,
problem $P_5$, iterative inner SDP subproblem $P_6^{(g)}$, rank-one principal-eigenvector
approximation, Gaussian randomization, and Algorithm 1) together with a concrete multi-antenna
intended-domain joint feasibility witness of Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, and
Ali Ghrayeb, *On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing
and Communication Network* (`arXiv:2504.20912v1`).

## Main declarations

- `Papers.«arxiv-2504.20912».dlBarChannel`, `Papers.«arxiv-2504.20912».ulBarChannel`,
  `Papers.«arxiv-2504.20912».dlCascadedChannel_eq_vecMul_dlBarChannel`,
  `Papers.«arxiv-2504.20912».ulCascadedChannel_eq_mulVec_ulBarChannel`:
  cascaded channel refactorizations $\mathbf{h}_{BZ} = \mathbf{q}\overline{\mathbf{H}}_{BZ}$
  (`\label{hxy}`, `\label{hbrzbar}`) and $\mathbf{h}_{V_k B} = \overline{\mathbf{H}}_{V_k B}
  \mathbf{q}^T$ (`\label{hvkbeq}`).
- `Papers.«arxiv-2504.20912».risGramMatrix`,
  `Papers.«arxiv-2504.20912».exists_unitModulusPhase_iff_posSemidef_diag_one_rank_one`:
  exact equivalence between unit-modulus RIS phase vectors (`IsUnitModulusPhase q`) and
  positive-semidefinite rank-one matrices $\mathbf{Q}$ with unit diagonal $Q_{n,n} = 1$
  (`\label{C6e}`, `\label{C7e}`).
- `Papers.«arxiv-2504.20912».risUlCovMatrix`, `Papers.«arxiv-2504.20912».posDef_risUlCovMatrix`,
  `Papers.«arxiv-2504.20912».risUlCovMatrix_eq_ulInterferenceCov_of_subsingleton`,
  `Papers.«arxiv-2504.20912».IsFeasibleP5`,
  `Papers.«arxiv-2504.20912».isFeasibleP5_iff_isFeasibleP3_of_subsingleton`,
  `Papers.«arxiv-2504.20912».IsFeasibleP6`, `Papers.«arxiv-2504.20912».convex_feasibleSetP6`,
  `Papers.«arxiv-2504.20912».isFeasibleP6_fixedPoint_imp_isFeasibleP5`:
  RIS-lifted uplink interference matrix $\mathbf{E}_k(\mathbf{Q})$ (`\label{EQ}`), exact
  single-target equivalence with $\mathbf{D}_k$ (`\label{Dh}`) and $P_3$ (`\label{P3}`),
  non-convex lifted problem $P_5$ (`\label{P5}`), fixed-point inner SDP subproblem $P_6^{(g)}$
  (`\label{P6m}`), and convexity of the feasible set of $P_6^{(g)}$.
- `Papers.«arxiv-2504.20912».rankOnePrincipalApprox`,
  `Papers.«arxiv-2504.20912».rankOnePrincipalApprox_eq_self_of_rank_le_one`,
  `Papers.«arxiv-2504.20912».gaussianRandomizationSample`,
  `Papers.«arxiv-2504.20912».gaussianRandomizationSample_covariance`,
  `Papers.«arxiv-2504.20912».unitPhaseProj`, `Papers.«arxiv-2504.20912».aoOuterStep`:
  principal-eigenvector rank-one beamforming extraction (lines 1154–1163), spectral randomization
  map $\mathbf{U}\mathbf{\Sigma}^{1/2} e^{i\mathbf{d}}$ and second-moment covariance recovery
  (lines 1349–1354), unit-circle projection, and Algorithm 1 outer step (`\label{algg}`).
- `Papers.«arxiv-2504.20912».exists_multiAntenna_joint_feasible_P1_P2`:
  non-degenerate multi-antenna ($N_t = N_r = 2$, $N = 2$ RIS elements) joint feasibility witness
  simultaneously inhabiting `IsFeasibleP2` and `IsFeasibleP1` with strictly positive secrecy
  capacities and strictly positive target sensing power, while the direct-link collinear benchmark
  gives zero secrecy rate.

## Source correspondence

- `Paper_VF.tex` `\label{hxy}`–`\label{hvkzeq}` (lines 1180–1228): `dlBarChannel`, `ulBarChannel`,
  `dlCascadedChannel_eq_vecMul_dlBarChannel`, `ulCascadedChannel_eq_mulVec_ulBarChannel`.
- `Paper_VF.tex` `\label{P5}`–`\label{P6m}` (lines 1234–1357): `risGramMatrix`,
  `exists_unitModulusPhase_iff_posSemidef_diag_one_rank_one`, `risUlCovMatrix`,
  `posDef_risUlCovMatrix`, `risUlCovMatrix_eq_ulInterferenceCov_of_subsingleton`,
  `IsFeasibleP5`, `isFeasibleP5_iff_isFeasibleP3_of_subsingleton`, `IsFeasibleP6`,
  `convex_feasibleSetP6`, `isFeasibleP6_fixedPoint_imp_isFeasibleP5`.
- `Paper_VF.tex` lines 1147–1163, lines 1346–1355, and Algorithm 1 `\label{algg}`
  (lines 1359–1419): `rankOnePrincipalApprox`, `rankOnePrincipalApprox_eq_self_of_rank_le_one`,
  `gaussianRandomizationSample`, `gaussianRandomizationSample_covariance`, `unitPhaseProj`,
  `zeroForcingBeamformer`, `aoInitialPhase`, `aoOuterStep`.
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2504_20912

/-! ### Cascaded Channel Refactorizations (Equations `\label{hxy}`–`\label{hvkzeq}`) -/

/-- Stacked BS-RIS-node cascaded channel matrix $\overline{\mathbf{H}}_{BZ} \in
\mathbb{C}^{N \times N_t}$ with $(n, m)$-th entry $\sqrt{\mathcal{L}_{BRZ}} h_{RZ, n}
[\mathbf{H}_{BR}]_{n, m}$ (equations `\label{hxy}` and `\label{hbrzbar}`). -/
noncomputable def dlBarChannel {ιR ιT : Type*}
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) : Matrix ιR ιT ℂ :=
  Matrix.of fun n m ↦ (Real.sqrt LBRZ : ℂ) * hRZ n * HBR n m

lemma dlBarChannel_def {ιR ιT : Type*}
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) :
    dlBarChannel LBRZ hRZ HBR =
      Matrix.of fun n m ↦ (Real.sqrt LBRZ : ℂ) * hRZ n * HBR n m := by
  rfl

@[simp]
lemma dlBarChannel_apply {ιR ιT : Type*}
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) (n : ιR) (m : ιT) :
    dlBarChannel LBRZ hRZ HBR n m = (Real.sqrt LBRZ : ℂ) * hRZ n * HBR n m := by
  rfl

/-- Exact algebraic identity $\mathbf{h}_{BZ} = \mathbf{q}\overline{\mathbf{H}}_{BZ}$
(equation `\label{hxy}`). -/
theorem dlCascadedChannel_eq_vecMul_dlBarChannel {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) :
    dlCascadedChannel LBRZ hRZ q HBR = Matrix.vecMul q (dlBarChannel LBRZ hRZ HBR) := by
  ext m
  simp only [dlCascadedChannel_apply, Matrix.vecMul, dotProduct, dlBarChannel_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Stacked uplink user-RIS-BS cascaded channel matrix $\overline{\mathbf{H}}_{V_k B} \in
\mathbb{C}^{N_r \times N}$ with $(r, n)$-th entry
$\sqrt{\mathcal{L}_{V_k RB}} [\mathbf{H}_{RB}]_{r,n} h_{V_k R, n}$ (equation `\label{hvkbeq}`). -/
noncomputable def ulBarChannel {ιR ιRx : Type*}
    (LVkRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (hVkR : ιR → ℂ) : Matrix ιRx ιR ℂ :=
  Matrix.of fun r n ↦ (Real.sqrt LVkRB : ℂ) * HRB r n * hVkR n

@[simp]
lemma ulBarChannel_apply {ιR ιRx : Type*}
    (LVkRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (hVkR : ιR → ℂ) (r : ιRx) (n : ιR) :
    ulBarChannel LVkRB HRB hVkR r n = (Real.sqrt LVkRB : ℂ) * HRB r n * hVkR n := by
  rfl

/-- Exact algebraic identity $\mathbf{h}_{V_k B} = \overline{\mathbf{H}}_{V_k B} \mathbf{q}^T$
(equation `\label{hvkbeq}`). -/
theorem ulCascadedChannel_eq_mulVec_ulBarChannel {ιR ιRx : Type*} [Fintype ιR] [DecidableEq ιR]
    (LVkRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ) (hVkR : ιR → ℂ) :
    ulCascadedChannel LVkRB HRB q hVkR = Matrix.mulVec (ulBarChannel LVkRB HRB hVkR) q := by
  ext r
  simp only [ulCascadedChannel_apply, Matrix.mulVec, dotProduct, ulBarChannel_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### SDP Lifting of RIS Phase Shifts (`\label{P5}`–`\label{P6m}`) -/

/-- Hermitian rank-one Gram matrix $\mathbf{Q} = \mathbf{q}^H \mathbf{q} \in
\mathbb{C}^{N \times N}$ associated with a row RIS phase vector $\mathbf{q}$, satisfying
$(\mathbf{q}\overline{\mathbf{H}})\mathbf{W}(\mathbf{q}\overline{\mathbf{H}})^H =
\mathrm{Tr}[\mathbf{Q}(\overline{\mathbf{H}}\mathbf{W}\overline{\mathbf{H}}^H)]$. -/
def risGramMatrix {ιR : Type*} (q : ιR → ℂ) : Matrix ιR ιR ℂ :=
  outerRow q

lemma risGramMatrix_def {ιR : Type*} (q : ιR → ℂ) : risGramMatrix q = outerRow q := by
  rfl

/-- Trace lifting identity for cascaded downlink and sensing quadratic forms:
$\mathrm{Tr}[(\mathbf{h}_{BZ}^H \mathbf{h}_{BZ}) \mathbf{M}] =
\mathrm{Tr}[\mathbf{Q} (\overline{\mathbf{H}}_{BZ} \mathbf{M} \overline{\mathbf{H}}_{BZ}^H)]$. -/
theorem hermTraceInner_dlCascaded_eq_risGramMatrix {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT]
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) (M : Matrix ιT ιT ℂ) :
    Matrix.hermTraceInner (outerRow (dlCascadedChannel LBRZ hRZ q HBR)) M =
      Matrix.hermTraceInner (risGramMatrix q)
        (dlBarChannel LBRZ hRZ HBR * M * (dlBarChannel LBRZ hRZ HBR)ᴴ) := by
  rw [dlCascadedChannel_eq_vecMul_dlBarChannel, risGramMatrix_def, outerRow_def, outerRow_def,
    hermTraceInner_outerCol_left, hermTraceInner_outerCol_left, hermQuadForm_mul_conjTranspose]
  set Hbar := dlBarChannel LBRZ hRZ HBR
  have hst : star (q ᵥ* Hbar) = Hbarᴴ *ᵥ star q := by
    ext t
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [hst]

/-- Trace lifting identity for cross-link scalar channels
$h_{V_k Z} = \mathbf{q}\overline{\mathbf{h}}$:
$|h_{V_k Z}|^2 = \mathrm{Tr}[\mathbf{Q} (\overline{\mathbf{h}}\overline{\mathbf{h}}^H)]$. -/
theorem norm_dotProduct_sq_eq_hermTraceInner_risGramMatrix {ιR : Type*} [Fintype ιR]
    (q hbar : ιR → ℂ) :
    ‖dotProduct q hbar‖ ^ 2 = Matrix.hermTraceInner (risGramMatrix q) (outerCol hbar) := by
  rw [risGramMatrix_def, outerRow_def, Matrix.hermTraceInner_comm, hermTraceInner_outerCol_left,
    hermQuadForm_outerCol]
  have hst : star (dotProduct (star hbar) (star q)) = dotProduct q hbar := by
    simp [dotProduct, mul_comm]
  rw [← hst, norm_star]

/-- Counterexample showing why $\mathbf{Q} = \mathbf{q}^H \mathbf{q}$ (`outerRow q`) rather than
$\mathbf{q}^T \mathbf{q}^*$ (`outerCol q`) is required in `\label{P5}`: for $N = 2$ with
$\mathbf{q} = [1, i]$ and $\overline{\mathbf{h}} = [1, i]^T$, $|\mathbf{q}\overline{\mathbf{h}}|^2
= |1 - 1|^2 = 0 = \mathrm{Tr}[(\mathbf{q}^H\mathbf{q})
(\overline{\mathbf{h}}\overline{\mathbf{h}}^H)]$, whereas
$\mathrm{Tr}[(\mathbf{q}^T\mathbf{q}^*)(\overline{\mathbf{h}}\overline{\mathbf{h}}^H)] = 4$. -/
theorem row_gram_conjugation_counterexample :
    let q : Fin 2 → ℂ := ![1, Complex.I]
    let hbar : Fin 2 → ℂ := ![1, Complex.I]
    IsUnitModulusPhase q ∧
      ‖dotProduct q hbar‖ ^ 2 = 0 ∧
      Matrix.hermTraceInner (risGramMatrix q) (outerCol hbar) = 0 ∧
      Matrix.hermTraceInner (outerCol q) (outerCol hbar) = 4 := by
  dsimp only
  have hq : IsUnitModulusPhase (![(1 : ℂ), Complex.I]) := by
    rw [isUnitModulusPhase_iff]
    intro n
    fin_cases n <;> simp
  have hdot : ‖dotProduct (![(1 : ℂ), Complex.I]) (![(1 : ℂ), Complex.I])‖ ^ 2 = 0 := by
    simp [Fin.sum_univ_two, dotProduct]
  have hgram : Matrix.hermTraceInner (risGramMatrix (![(1 : ℂ), Complex.I]))
      (outerCol (![(1 : ℂ), Complex.I])) = 0 := by
    rw [← norm_dotProduct_sq_eq_hermTraceInner_risGramMatrix, hdot]
  have hcol : Matrix.hermTraceInner (outerCol (![(1 : ℂ), Complex.I]))
      (outerCol (![(1 : ℂ), Complex.I])) = 4 := by
    rw [hermTraceInner_outerCol_left, hermQuadForm_outerCol]
    simp [Fin.sum_univ_two, dotProduct]
    norm_num
  exact ⟨hq, hdot, hgram, hcol⟩

/-- Exact SDP characterization of unit-modulus RIS phase vectors (`\label{C6e}` and `\label{C7e}`):
on a nonempty RIS index set $\iota_R$, a matrix $\mathbf{Q} \in \mathbb{C}^{N \times N}$ equals
`risGramMatrix q` for some unit-modulus phase vector $q$ (`IsUnitModulusPhase q`) if and only if
$\mathbf{Q} \succeq 0$, $\mathbf{Q}_{n,n} = 1$ for all $n$, and $\mathrm{rank}(\mathbf{Q}) = 1$. -/
theorem exists_unitModulusPhase_iff_posSemidef_diag_one_rank_one
    {ιR : Type*} [Fintype ιR] [Nonempty ιR] (Q : Matrix ιR ιR ℂ) :
    (∃ q : ιR → ℂ, IsUnitModulusPhase q ∧ Q = risGramMatrix q) ↔
      Q.PosSemidef ∧ (∀ n : ιR, Q n n = 1) ∧ Q.rank = 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [isUnitModulusPhase_iff] at hq
    refine ⟨posSemidef_outerRow q, fun n ↦ ?_, ?_⟩
    · rw [risGramMatrix_def, outerRow_apply, RCLike.star_def, Complex.conj_mul', hq n]
      norm_num
    · rw [risGramMatrix_def, outerRow_def]
      apply rank_outerCol_eq_one
      intro h0
      let n₀ : ιR := Classical.arbitrary ιR
      have hn : ‖(star q) n₀‖ = 0 := by rw [h0]; simp
      rw [Pi.star_apply, norm_star, hq n₀] at hn
      norm_num at hn
  · rintro ⟨hQpsd, hdiag, hrank⟩
    classical
    let n₀ : ιR := Classical.arbitrary ιR
    let v : ιR → ℂ := fun i ↦ Q i n₀
    have hvn₀ : v n₀ = 1 := hdiag n₀
    have hrange_dim : Module.finrank ℂ (LinearMap.range Q.mulVecLin) = 1 := hrank
    have hv_mem : v ∈ LinearMap.range Q.mulVecLin := by
      refine ⟨Pi.single n₀ 1, ?_⟩
      change Matrix.mulVec Q (Pi.single n₀ 1) = v
      rw [Matrix.mulVec_single_one]
      rfl
    have hv_ne : v ≠ 0 := by
      intro h0
      have h10 : v n₀ = 0 := congrFun h0 n₀
      rw [hvn₀] at h10
      exact one_ne_zero h10
    have hspan : Submodule.span ℂ ({v} : Set (ιR → ℂ)) = LinearMap.range Q.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hv_mem
      · rw [finrank_span_singleton hv_ne, hrange_dim]
    have hcol : ∀ j : ιR, ∃ c : ℂ, (fun i ↦ Q i j) = c • v := by
      intro j
      have hj : (fun i ↦ Q i j) ∈ Submodule.span ℂ ({v} : Set (ιR → ℂ)) := by
        rw [hspan]
        refine ⟨Pi.single j 1, ?_⟩
        change Matrix.mulVec Q (Pi.single j 1) = _
        rw [Matrix.mulVec_single_one]
        rfl
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj
      exact ⟨c, hc.symm⟩
    have hQ_eq : Q = outerCol v := by
      ext i j
      obtain ⟨c, hc⟩ := hcol j
      have hcj : Q n₀ j = c := by
        have h1 := congrFun hc n₀
        simp only [Pi.smul_apply, hvn₀, smul_eq_mul, mul_one] at h1
        exact h1
      have hsym : Q n₀ j = star (v j) := by
        have hH := hQpsd.isHermitian
        have h2 : Qᴴ n₀ j = Q n₀ j := congrFun (congrFun hH n₀) j
        simpa [Matrix.conjTranspose_apply, v] using h2.symm
      have hij := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, ← hcj, hsym, outerCol_apply] at hij ⊢
      rw [hij, mul_comm]
    refine ⟨star v, ?_, ?_⟩
    · rw [isUnitModulusPhase_iff]
      intro n
      have hdn := hdiag n
      rw [hQ_eq, outerCol_apply, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq] at hdn
      have hreal : ‖v n‖ ^ 2 = 1 := by exact_mod_cast hdn
      have hn_nonneg : 0 ≤ ‖v n‖ := norm_nonneg _
      have hvn1 : ‖v n‖ = 1 := by nlinarith
      simpa using hvn1
    · rw [risGramMatrix_def, outerRow_def, star_star, hQ_eq]

/-- RIS-lifted BS uplink interference covariance matrix $\mathbf{E}_k(\mathbf{Q})$ (equation
`\label{EQ}`, incorporating $\rho_l^2$ and conjugate transpose matching `risGramMatrix q`):
$$\mathbf{E}_k(\mathbf{Q}) = \sum_{k' \neq k} p_{k'} \overline{\mathbf{H}}_{V_{k'} B} \mathbf{Q}^*
\overline{\mathbf{H}}_{V_{k'} B}^H +
\sum_{l=1}^L \rho_l^2 \mathrm{Tr}[\mathbf{Q} \overline{\mathbf{H}}_{BE_l}\mathbf{C}_s
\overline{\mathbf{H}}_{BE_l}^H] \overline{\mathbf{H}}_{E_l B} \mathbf{Q}^*
\overline{\mathbf{H}}_{E_l B}^H +
\xi_{\mathrm{SI}} \mathbf{H}_{BB} \mathbf{C}_s \mathbf{H}_{BB}^H + \mathbf{R}_c +
\sigma_{n,B}^2 \mathbf{I}_{N_r}.$$ -/
noncomputable def risUlCovMatrix {ιR ιRx ιT ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιRx] [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL] [Fintype ιE]
    (HbarVB : ιUL → Matrix ιRx ιR ℂ) (ρ : ιE → ℝ)
    (HbarBE : ιE → Matrix ιR ιT ℂ) (HbarEB : ιE → Matrix ιRx ιR ℂ)
    (HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ)
    (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ) (k : ιUL) (Q : Matrix ιR ιR ℂ) :
    Matrix ιRx ιRx ℂ :=
  (∑ k' ∈ Finset.univ.erase k, p k' • (HbarVB k' * Qᵀ * (HbarVB k')ᴴ)) +
    (∑ l : ιE,
      (ρ l ^ 2 * Matrix.hermTraceInner Q (HbarBE l * Cs * (HbarBE l)ᴴ)) •
        (HbarEB l * Qᵀ * (HbarEB l)ᴴ)) +
    ξSI • (HBB * Cs * HBBᴴ) + Rc + σBSq • (1 : Matrix ιRx ιRx ℂ)

lemma risUlCovMatrix_def {ιR ιRx ιT ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιRx] [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL] [Fintype ιE]
    (HbarVB : ιUL → Matrix ιRx ιR ℂ) (ρ : ιE → ℝ)
    (HbarBE : ιE → Matrix ιR ιT ℂ) (HbarEB : ιE → Matrix ιRx ιR ℂ)
    (HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ)
    (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ) (k : ιUL) (Q : Matrix ιR ιR ℂ) :
    risUlCovMatrix HbarVB ρ HbarBE HbarEB HBB ξSI Rc σBSq p Cs k Q =
      (∑ k' ∈ Finset.univ.erase k, p k' • (HbarVB k' * Qᵀ * (HbarVB k')ᴴ)) +
        (∑ l : ιE,
          (ρ l ^ 2 * Matrix.hermTraceInner Q (HbarBE l * Cs * (HbarBE l)ᴴ)) •
            (HbarEB l * Qᵀ * (HbarEB l)ᴴ)) +
        ξSI • (HBB * Cs * HBBᴴ) + Rc + σBSq • (1 : Matrix ιRx ιRx ℂ) := by
  rfl

/-- Positive definiteness of $\mathbf{E}_k(\mathbf{Q})$ whenever $\mathbf{Q} \succeq 0$,
$\mathbf{C}_s \succeq 0$, $p_{k'} \ge 0$, $\xi_{\mathrm{SI}} \ge 0$, $\mathbf{R}_c \succeq 0$, and
$\sigma_{n,B}^2 > 0$. -/
theorem posDef_risUlCovMatrix {ιR ιRx ιT ιUL ιE : Type*}
    [Fintype ιR] [Finite ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [DecidableEq ιUL] [Fintype ιE]
    (HbarVB : ιUL → Matrix ιRx ιR ℂ) (ρ : ιE → ℝ)
    (HbarBE : ιE → Matrix ιR ιT ℂ) (HbarEB : ιE → Matrix ιRx ιR ℂ)
    (HBB : Matrix ιRx ιT ℂ) {ξSI : ℝ} (hξ : 0 ≤ ξSI)
    {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef) {σBSq : ℝ} (hσ : 0 < σBSq)
    {p : ιUL → ℝ} (hp : ∀ k', 0 ≤ p k') {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef)
    (k : ιUL) {Q : Matrix ιR ιR ℂ} (hQ : Q.PosSemidef) :
    (risUlCovMatrix HbarVB ρ HbarBE HbarEB HBB ξSI Rc σBSq p Cs k Q).PosDef := by
  rw [risUlCovMatrix_def]
  have hQT : Qᵀ.PosSemidef := hQ.transpose
  have h1 : (∑ k' ∈ Finset.univ.erase k, p k' • (HbarVB k' * Qᵀ * (HbarVB k')ᴴ)).PosSemidef :=
    Matrix.posSemidef_sum _ fun k' _ ↦ (posSemidef_mul_conjTranspose (HbarVB k') hQT).smul (hp k')
  have h2 : (∑ l : ιE,
      (ρ l ^ 2 * Matrix.hermTraceInner Q (HbarBE l * Cs * (HbarBE l)ᴴ)) •
        (HbarEB l * Qᵀ * (HbarEB l)ᴴ)).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun l _ ↦ ?_
    have htr : 0 ≤ Matrix.hermTraceInner Q (HbarBE l * Cs * (HbarBE l)ᴴ) :=
      hQ.hermTraceInner_nonneg (posSemidef_mul_conjTranspose (HbarBE l) hCs)
    exact (posSemidef_mul_conjTranspose (HbarEB l) hQT).smul (mul_nonneg (sq_nonneg _) htr)
  have h3 : (ξSI • (HBB * Cs * HBBᴴ)).PosSemidef :=
    (posSemidef_mul_conjTranspose HBB hCs).smul hξ
  exact (Matrix.PosDef.one.smul hσ).posSemidef_add (((h1.add h2).add h3).add hRc)

/-- Feasibility predicate for RIS SDP-lifted problem $P_5$ (`\label{P5}`). -/
def IsFeasibleP5 {ιR ιRx ιDL ιUL ιE : Type*}
    [Fintype ιR] [Fintype ιRx] [DecidableEq ιRx]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (GBU : ιDL → ιDL → Matrix ιR ιR ℂ) (RBU : ιDL → Matrix ιR ιR ℂ)
    (HbarVU : ιUL → ιDL → Matrix ιR ιR ℂ)
    (GBE : ιE → ιDL → Matrix ιR ιR ℂ) (RBE : ιE → Matrix ιR ιR ℂ)
    (HbarVE : ιUL → ιE → Matrix ιR ιR ℂ)
    (SBE : ιE → Matrix ιR ιR ℂ)
    (HbarVB : ιUL → Matrix ιRx ιR ℂ)
    (Ek : ιUL → Matrix ιR ιR ℂ → Matrix ιRx ιRx ℂ)
    (p : ιUL → ℝ) (σUSq σESq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax : ℝ)
    (Q : Matrix ιR ιR ℂ) (α : ℝ) : Prop :=
  Q.PosSemidef ∧
    (∀ j, 0 ≤ Matrix.hermTraceInner Q (GBU j j) -
      γUDLmin * ((∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner Q (GBU j j')) +
        Matrix.hermTraceInner Q (RBU j) +
        (∑ k : ιUL, p k * Matrix.hermTraceInner Q (HbarVU k j)) + σUSq)) ∧
    (∀ j l, Matrix.hermTraceInner Q (GBE l j) -
      γEDLmax * ((∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner Q (GBE l j')) +
        Matrix.hermTraceInner Q (RBE l) +
        (∑ k : ιUL, p k * Matrix.hermTraceInner Q (HbarVE k l)) + σESq) ≤ 0) ∧
    (∀ k, γBmin ≤ p k * Matrix.hermTraceInner Qᵀ
      ((HbarVB k)ᴴ * (Ek k Q)⁻¹ * HbarVB k)) ∧
    (∀ k l, p k * Matrix.hermTraceInner Q (HbarVE k l) -
      γEULmax * ((∑ k' ∈ Finset.univ.erase k, p k' * Matrix.hermTraceInner Q (HbarVE k' l)) +
        Matrix.hermTraceInner Q (SBE l) + σESq) ≤ 0) ∧
    (∀ l, α ≤ Matrix.hermTraceInner Q (SBE l)) ∧
    (∀ n : ιR, Q n n = 1) ∧
    Q.rank = 1

/-- Feasibility predicate for the rank-relaxed fixed-point inner SDP subproblem $P_6^{(g)}$
(`\label{P6m}`), where $\mathbf{E}_k(\mathbf{Q}^{(g-1)})$ is held fixed from the previous inner
iteration and the rank-one constraint on $\mathbf{Q}$ is relaxed. -/
def IsFeasibleP6 {ιR ιRx ιDL ιUL ιE : Type*}
    [Fintype ιR] [Fintype ιRx] [DecidableEq ιRx]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (GBU : ιDL → ιDL → Matrix ιR ιR ℂ) (RBU : ιDL → Matrix ιR ιR ℂ)
    (HbarVU : ιUL → ιDL → Matrix ιR ιR ℂ)
    (GBE : ιE → ιDL → Matrix ιR ιR ℂ) (RBE : ιE → Matrix ιR ιR ℂ)
    (HbarVE : ιUL → ιE → Matrix ιR ιR ℂ)
    (SBE : ιE → Matrix ιR ιR ℂ)
    (HbarVB : ιUL → Matrix ιRx ιR ℂ)
    (EkPrev : ιUL → Matrix ιRx ιRx ℂ)
    (p : ιUL → ℝ) (σUSq σESq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax : ℝ)
    (Q : Matrix ιR ιR ℂ) (α : ℝ) : Prop :=
  Q.PosSemidef ∧
    (∀ k, γBmin ≤ p k * Matrix.hermTraceInner Qᵀ
      ((HbarVB k)ᴴ * (EkPrev k)⁻¹ * HbarVB k)) ∧
    (∀ j, 0 ≤ Matrix.hermTraceInner Q (GBU j j) -
      γUDLmin * ((∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner Q (GBU j j')) +
        Matrix.hermTraceInner Q (RBU j) +
        (∑ k : ιUL, p k * Matrix.hermTraceInner Q (HbarVU k j)) + σUSq)) ∧
    (∀ j l, Matrix.hermTraceInner Q (GBE l j) -
      γEDLmax * ((∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner Q (GBE l j')) +
        Matrix.hermTraceInner Q (RBE l) +
        (∑ k : ιUL, p k * Matrix.hermTraceInner Q (HbarVE k l)) + σESq) ≤ 0) ∧
    (∀ k l, p k * Matrix.hermTraceInner Q (HbarVE k l) -
      γEULmax * ((∑ k' ∈ Finset.univ.erase k, p k' * Matrix.hermTraceInner Q (HbarVE k' l)) +
        Matrix.hermTraceInner Q (SBE l) + σESq) ≤ 0) ∧
    (∀ l, α ≤ Matrix.hermTraceInner Q (SBE l)) ∧
    (∀ n : ιR, Q n n = 1)

/-- Convexity of the feasible set of the inner SDP subproblem $P_6^{(g)}$ (`\label{P6m}`):
the set of pairs $(\mathbf{Q}, \alpha)$ satisfying `IsFeasibleP6` is a convex subset of
$\mathbb{C}^{N \times N} \times \mathbb{R}$. -/
theorem convex_feasibleSetP6 {ιR ιRx ιDL ιUL ιE : Type*}
    [Fintype ιR] [Fintype ιRx] [DecidableEq ιRx]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (GBU : ιDL → ιDL → Matrix ιR ιR ℂ) (RBU : ιDL → Matrix ιR ιR ℂ)
    (HbarVU : ιUL → ιDL → Matrix ιR ιR ℂ)
    (GBE : ιE → ιDL → Matrix ιR ιR ℂ) (RBE : ιE → Matrix ιR ιR ℂ)
    (HbarVE : ιUL → ιE → Matrix ιR ιR ℂ)
    (SBE : ιE → Matrix ιR ιR ℂ)
    (HbarVB : ιUL → Matrix ιRx ιR ℂ)
    (EkPrev : ιUL → Matrix ιRx ιRx ℂ)
    (p : ιUL → ℝ) (σUSq σESq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax : ℝ) :
    Convex ℝ {x : Matrix ιR ιR ℂ × ℝ |
      IsFeasibleP6 GBU RBU HbarVU GBE RBE HbarVE SBE HbarVB EkPrev p σUSq σESq
        γUDLmin γEDLmax γBmin γEULmax x.1 x.2} := by
  rintro ⟨Q₁, α₁⟩ h₁ ⟨Q₂, α₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hQ₁, hU₁, hC1₁, hC2₁, hC4₁, hC5₁, hdiag₁⟩
  rcases h₂ with ⟨hQ₂, hU₂, hC1₂, hC2₂, hC4₂, hC5₂, hdiag₂⟩
  change IsFeasibleP6 GBU RBU HbarVU GBE RBE HbarVE SBE HbarVB EkPrev p σUSq σESq
    γUDLmin γEDLmax γBmin γEULmax (a • Q₁ + b • Q₂) (a * α₁ + b * α₂)
  have htr : ∀ M : Matrix ιR ιR ℂ,
      Matrix.hermTraceInner (a • Q₁ + b • Q₂) M =
        a * Matrix.hermTraceInner Q₁ M + b * Matrix.hermTraceInner Q₂ M := fun M ↦ by
    simp
  have htrT : ∀ M : Matrix ιR ιR ℂ,
      Matrix.hermTraceInner (a • Q₁ + b • Q₂)ᵀ M =
        a * Matrix.hermTraceInner Q₁ᵀ M + b * Matrix.hermTraceInner Q₂ᵀ M := fun M ↦ by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]
    simp
  refine ⟨(hQ₁.smul ha).add (hQ₂.smul hb), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [htrT]
    have h1 := mul_le_mul_of_nonneg_left (hU₁ k) ha
    have h2 := mul_le_mul_of_nonneg_left (hU₂ k) hb
    linarith [show a * γBmin + b * γBmin = (a + b) * γBmin by ring,
      show (a + b) * γBmin = γBmin by rw [hab, one_mul]]
  · intro j
    simp only [htr]
    have h1 := mul_le_mul_of_nonneg_left (hC1₁ j) ha
    have h2 := mul_le_mul_of_nonneg_left (hC1₂ j) hb
    have hsum1 : ∑ i ∈ Finset.univ.erase j,
        (a * Matrix.hermTraceInner Q₁ (GBU j i) + b * Matrix.hermTraceInner Q₂ (GBU j i)) =
        a * ∑ i ∈ Finset.univ.erase j, Matrix.hermTraceInner Q₁ (GBU j i) +
        b * ∑ i ∈ Finset.univ.erase j, Matrix.hermTraceInner Q₂ (GBU j i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum2 : ∑ x : ιUL, p x * (a * Matrix.hermTraceInner Q₁ (HbarVU x j) +
        b * Matrix.hermTraceInner Q₂ (HbarVU x j)) =
        a * ∑ x : ιUL, p x * Matrix.hermTraceInner Q₁ (HbarVU x j) +
        b * ∑ x : ιUL, p x * Matrix.hermTraceInner Q₂ (HbarVU x j) := by
      simp_rw [mul_add, ← mul_assoc, mul_comm _ a, mul_comm _ b, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum1, hsum2]
    have hσ : γUDLmin * σUSq = a * (γUDLmin * σUSq) + b * (γUDLmin * σUSq) := by
      calc γUDLmin * σUSq = (a + b) * (γUDLmin * σUSq) := by rw [hab, one_mul]
        _ = _ := by ring
    linarith
  · intro j l
    simp only [htr]
    have h1 := mul_le_mul_of_nonneg_left (hC2₁ j l) ha
    have h2 := mul_le_mul_of_nonneg_left (hC2₂ j l) hb
    have hsum1 : ∑ i ∈ Finset.univ.erase j,
        (a * Matrix.hermTraceInner Q₁ (GBE l i) + b * Matrix.hermTraceInner Q₂ (GBE l i)) =
        a * ∑ i ∈ Finset.univ.erase j, Matrix.hermTraceInner Q₁ (GBE l i) +
        b * ∑ i ∈ Finset.univ.erase j, Matrix.hermTraceInner Q₂ (GBE l i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum2 : ∑ x : ιUL, p x * (a * Matrix.hermTraceInner Q₁ (HbarVE x l) +
        b * Matrix.hermTraceInner Q₂ (HbarVE x l)) =
        a * ∑ x : ιUL, p x * Matrix.hermTraceInner Q₁ (HbarVE x l) +
        b * ∑ x : ιUL, p x * Matrix.hermTraceInner Q₂ (HbarVE x l) := by
      simp_rw [mul_add, ← mul_assoc, mul_comm _ a, mul_comm _ b, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum1, hsum2]
    have hσ : γEDLmax * σESq = a * (γEDLmax * σESq) + b * (γEDLmax * σESq) := by
      calc γEDLmax * σESq = (a + b) * (γEDLmax * σESq) := by rw [hab, one_mul]
        _ = _ := by ring
    linarith
  · intro k l
    simp only [htr]
    have h1 := mul_le_mul_of_nonneg_left (hC4₁ k l) ha
    have h2 := mul_le_mul_of_nonneg_left (hC4₂ k l) hb
    have hsum1 : ∑ x ∈ Finset.univ.erase k, p x * (a * Matrix.hermTraceInner Q₁ (HbarVE x l) +
        b * Matrix.hermTraceInner Q₂ (HbarVE x l)) =
        a * ∑ x ∈ Finset.univ.erase k, p x * Matrix.hermTraceInner Q₁ (HbarVE x l) +
        b * ∑ x ∈ Finset.univ.erase k, p x * Matrix.hermTraceInner Q₂ (HbarVE x l) := by
      simp_rw [mul_add, ← mul_assoc, mul_comm _ a, mul_comm _ b, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum1]
    have hσ : γEULmax * σESq = a * (γEULmax * σESq) + b * (γEULmax * σESq) := by
      calc γEULmax * σESq = (a + b) * (γEULmax * σESq) := by rw [hab, one_mul]
        _ = _ := by ring
    linarith
  · intro l
    rw [htr]
    have h1 := mul_le_mul_of_nonneg_left (hC5₁ l) ha
    have h2 := mul_le_mul_of_nonneg_left (hC5₂ l) hb
    linarith
  · intro n
    have hd1 : Q₁ n n = 1 := hdiag₁ n
    have hd2 : Q₂ n n = 1 := hdiag₂ n
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hd1, hd2, mul_one]
    exact_mod_cast hab

/-- Fixed-point consistency between $P_6^{(g)}$ and $P_5$: any unit-rank fixed point
$\mathbf{Q}^{(g)} = \mathbf{Q}^{(g-1)}$ of $P_6^{(g)}$ is feasible for the exact RIS subproblem
$P_5$. -/
theorem isFeasibleP6_fixedPoint_imp_isFeasibleP5 {ιR ιRx ιDL ιUL ιE : Type*}
    [Fintype ιR] [Fintype ιRx] [DecidableEq ιRx]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (GBU : ιDL → ιDL → Matrix ιR ιR ℂ) (RBU : ιDL → Matrix ιR ιR ℂ)
    (HbarVU : ιUL → ιDL → Matrix ιR ιR ℂ)
    (GBE : ιE → ιDL → Matrix ιR ιR ℂ) (RBE : ιE → Matrix ιR ιR ℂ)
    (HbarVE : ιUL → ιE → Matrix ιR ιR ℂ)
    (SBE : ιE → Matrix ιR ιR ℂ)
    (HbarVB : ιUL → Matrix ιRx ιR ℂ)
    (Ek : ιUL → Matrix ιR ιR ℂ → Matrix ιRx ιRx ℂ)
    (p : ιUL → ℝ) (σUSq σESq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax : ℝ)
    {Q : Matrix ιR ιR ℂ} {α : ℝ}
    (hf : IsFeasibleP6 GBU RBU HbarVU GBE RBE HbarVE SBE HbarVB (fun k ↦ Ek k Q)
      p σUSq σESq γUDLmin γEDLmax γBmin γEULmax Q α)
    (hrank : Q.rank = 1) :
    IsFeasibleP5 GBU RBU HbarVU GBE RBE HbarVE SBE HbarVB Ek
      p σUSq σESq γUDLmin γEDLmax γBmin γEULmax Q α := by
  rcases hf with ⟨hQ, hC3, hC1, hC2, hC4, hC5, hC6⟩
  exact ⟨hQ, hC1, hC2, hC3, hC4, hC5, hC6, hrank⟩

private lemma mul_risGramMatrix_transpose_mul_conjTranspose {ιR ιRx : Type*} [Fintype ιR]
    (M : Matrix ιRx ιR ℂ) (q : ιR → ℂ) :
    M * (risGramMatrix q)ᵀ * Mᴴ = outerCol (Matrix.mulVec M q) := by
  ext r₁ r₂
  simp only [risGramMatrix_def, outerRow_def, Matrix.mul_apply, Matrix.transpose_apply,
    outerCol_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Pi.star_apply, Complex.star_def, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  ring

/-- Exact covariance identity for RIS phase-lifted uplink interference (`\label{EQ}` vs
`\label{Dh}`): for a single sensing target (`[Subsingleton ιE]`), positive-semidefinite transmit
covariance $\mathbf{C}_s \succeq 0$, and RIS phase vector $q$ with $\mathbf{Q} = \mathbf{q}^H
\mathbf{q}$, the lifted matrix $\mathbf{E}_k(\mathbf{Q})$ equals the exact BS uplink
interference-plus-noise covariance $\mathbf{D}_k(\mathbf{p}, \mathbf{C}_s)$. -/
theorem risUlCovMatrix_eq_ulInterferenceCov_of_subsingleton
    {ιR ιRx ιT ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [DecidableEq ιUL] [Fintype ιE] [Subsingleton ιE]
    (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (hRE : ιE → ιR → ℂ) (HBR : Matrix ιR ιT ℂ)
    (ρ : ιE → ℝ) (HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ)
    (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ)
    (p : ιUL → ℝ) {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) (k : ιUL) (q : ιR → ℂ) :
    let HbarVB : ιUL → Matrix ιRx ιR ℂ := fun k' ↦ ulBarChannel (LVB k') HRB (hVR k')
    let HbarBE : ιE → Matrix ιR ιT ℂ := fun l ↦ dlBarChannel 1 (hRE l) HBR
    let HbarEB : ιE → Matrix ιRx ιR ℂ := fun l ↦ ulBarChannel 1 HRB (hER l)
    let hVB : ιUL → ιRx → ℂ := fun k' ↦ ulCascadedChannel (LVB k') HRB q (hVR k')
    let FEB : Matrix ιRx ιE ℂ := Matrix.of fun rx l ↦ normUlTargetChannel HRB q (hER l) rx
    let FBE : Matrix ιE ιT ℂ := Matrix.of fun l t ↦ normDlTargetChannel (hRE l) q HBR t
    let HBEB : Matrix ιRx ιT ℂ := totalEchoChannel FEB ρ FBE
    risUlCovMatrix HbarVB ρ HbarBE HbarEB HBB ξSI Rc σBSq p Cs k (risGramMatrix q) =
      ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k := by
  intro HbarVB HbarBE HbarEB hVB FEB FBE HBEB
  rw [risUlCovMatrix_def, ulInterferenceCov_def]
  have h1 : (∑ k' ∈ Finset.univ.erase k, p k' • (HbarVB k' * (risGramMatrix q)ᵀ * (HbarVB k')ᴴ)) =
      ∑ k' ∈ Finset.univ.erase k, p k' • outerCol (hVB k') := by
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [mul_risGramMatrix_transpose_mul_conjTranspose,
      ← ulCascadedChannel_eq_mulVec_ulBarChannel]
  have h2 : (∑ l : ιE,
      (ρ l ^ 2 * Matrix.hermTraceInner (risGramMatrix q) (HbarBE l * Cs * (HbarBE l)ᴴ)) •
        (HbarEB l * (risGramMatrix q)ᵀ * (HbarEB l)ᴴ)) =
      HBEB * Cs * HBEBᴴ := by
    by_cases hE : Nonempty ιE
    · obtain ⟨l₀⟩ := hE
      have huniv : (Finset.univ : Finset ιE) = {l₀} := by
        ext x
        simp [Subsingleton.elim x l₀]
      rw [huniv, Finset.sum_singleton]
      set hElB : ιRx → ℂ := ulCascadedChannel 1 HRB q (hER l₀)
      set hBEl : ιT → ℂ := dlCascadedChannel 1 (hRE l₀) q HBR
      have hHBEB_eq : HBEB = targetEchoChannel (ρ l₀) hElB hBEl := by
        ext rx t
        simp only [HBEB, totalEchoChannel_def, FEB, FBE, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.of_apply, huniv, Finset.sum_singleton, normUlTargetChannel_def,
          normDlTargetChannel_def, hElB, hBEl, dlCascadedChannel_def, ulCascadedChannel_def,
          targetEchoChannel_apply, Real.sqrt_one, Complex.ofReal_one, one_smul, ↓reduceIte]
        ring
      have htr : Matrix.hermTraceInner (risGramMatrix q) (HbarBE l₀ * Cs * (HbarBE l₀)ᴴ) =
          Matrix.hermTraceInner (outerRow hBEl) Cs := by
        rw [hermTraceInner_dlCascaded_eq_risGramMatrix]
      have htr_re : ((Matrix.hermTraceInner (outerRow hBEl) Cs : ℝ) : ℂ) =
          dotProduct hBEl (Matrix.mulVec Cs (star hBEl)) := by
        rw [hermTraceInner_outerRow_left]
        have hconj : star (dotProduct hBEl (Matrix.mulVec Cs (star hBEl))) =
            dotProduct hBEl (Matrix.mulVec Cs (star hBEl)) := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply,
            Complex.star_def, Complex.conj_conj, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
          have hcs : starRingEnd ℂ (Cs t₂ t₁) = Cs t₁ t₂ := by
            have hHcs : Csᴴ t₁ t₂ = Cs t₁ t₂ := congrFun (congrFun hCs.isHermitian t₁) t₂
            simpa [Matrix.conjTranspose_apply] using hHcs
          rw [hcs]
          ring
        have him : (dotProduct hBEl (Matrix.mulVec Cs (star hBEl))).im = 0 := by
          have h1 := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at h1
          linarith
        apply Complex.ext
        · simp
        · simp [him]
      have hEB_eq : HbarEB l₀ * (risGramMatrix q)ᵀ * (HbarEB l₀)ᴴ = outerCol hElB := by
        rw [mul_risGramMatrix_transpose_mul_conjTranspose,
          ← ulCascadedChannel_eq_mulVec_ulBarChannel]
      rw [htr, hEB_eq, hHBEB_eq]
      ext r₁ r₂
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
        htr_re, outerCol_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        targetEchoChannel_apply, dotProduct, Matrix.mulVec, Pi.star_apply, star_mul',
        RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
      ring
    · rw [not_nonempty_iff] at hE
      have huniv0 : (Finset.univ : Finset ιE) = ∅ := Finset.univ_eq_empty_iff.mpr hE
      have hHBEB0 : HBEB = 0 := by
        ext rx t
        simp [HBEB, totalEchoChannel_def, Matrix.mul_apply]
      simp [hHBEB0]
  rw [h1, h2]

/-- Multi-target cross-echo counterexample (`\label{EQ}` vs `\label{Dh}`): when $L = 2$ sensing
targets are present (`ιE = Fin 2`), the true BS echo interference covariance
$\mathbf{H}_{BEB}\mathbf{C}_s\mathbf{H}_{BEB}^H = (\sum_{l=1}^L \mathbf{H}_{BE_l B})
\mathbf{C}_s(\sum_{l=1}^L \mathbf{H}_{BE_l B})^H$ includes cross-target echo interference terms
$\mathbf{H}_{BE_1 B}\mathbf{C}_s\mathbf{H}_{BE_2 B}^H + \mathbf{H}_{BE_2 B}\mathbf{C}_s
\mathbf{H}_{BE_1 B}^H$ that are omitted from the diagonal target sum in `\label{EQ}`
(`risUlCovMatrix`). -/
theorem risUlCovMatrix_multiTarget_crossEcho_counterexample :
    let LVB : Fin 1 → ℝ := fun _ ↦ 0
    let HRB : Matrix (Fin 1) (Fin 1) ℂ := 1
    let hVR : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 0
    let hER : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1
    let hRE : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1
    let HBR : Matrix (Fin 1) (Fin 1) ℂ := 1
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let HBB : Matrix (Fin 1) (Fin 1) ℂ := 0
    let Rc : Matrix (Fin 1) (Fin 1) ℂ := 0
    let p : Fin 1 → ℝ := fun _ ↦ 0
    let Cs : Matrix (Fin 1) (Fin 1) ℂ := 1
    let q : Fin 1 → ℂ := fun _ ↦ 1
    let HbarVB : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun k' ↦ ulBarChannel (LVB k') HRB (hVR k')
    let HbarBE : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun l ↦ dlBarChannel 1 (hRE l) HBR
    let HbarEB : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun l ↦ ulBarChannel 1 HRB (hER l)
    let hVB : Fin 1 → Fin 1 → ℂ := fun k' ↦ ulCascadedChannel (LVB k') HRB q (hVR k')
    let FEB : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun rx l ↦ normUlTargetChannel HRB q (hER l) rx
    let FBE : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun l t ↦ normDlTargetChannel (hRE l) q HBR t
    let HBEB : Matrix (Fin 1) (Fin 1) ℂ := totalEchoChannel FEB ρ FBE
    ulInterferenceCov hVB HBEB HBB 0 Rc 1 p Cs 0 0 0 = 5 ∧
      risUlCovMatrix HbarVB ρ HbarBE HbarEB HBB 0 Rc 1 p Cs 0 (risGramMatrix q) 0 0 = 3 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [ulInterferenceCov_def, totalEchoChannel_def, normUlTargetChannel_def,
      normDlTargetChannel_def, ulCascadedChannel_def, risPhaseMatrix_def,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    norm_num
  · simp [risUlCovMatrix_def, risGramMatrix_def, outerRow_def, hermTraceInner_outerCol_left,
      hermQuadForm_def, ulBarChannel_apply, dlBarChannel_def, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.ofNat_apply]
    norm_num

/-- Exact equivalence between the SDP-lifted RIS subproblem $P_5$ (`\label{P5}`) evaluated at
$\mathbf{Q} = \mathbf{q}^H\mathbf{q}$ (`risGramMatrix q`) and the RIS-dependent constraints of
beamforming-and-power problem $P_3$ (`\label{P3}`) for a single sensing target (`[Subsingleton ιE]`)
and unit-modulus RIS phases $q$ (`IsUnitModulusPhase q`). -/
theorem isFeasibleP5_iff_isFeasibleP3_of_subsingleton
    {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Nonempty ιR]
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    [Fintype ιE] [Subsingleton ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax : ℝ)
    (p : ιUL → ℝ) {W : ιDL → Matrix ιT ιT ℂ} {Cz : Matrix ιT ιT ℂ}
    (hW : ∀ j, (W j).PosSemidef) (hCz : Cz.PosSemidef)
    {q : ιR → ℂ} (hq : IsUnitModulusPhase q) (α : ℝ) :
    let Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
    let HbarBU : ιDL → Matrix ιR ιT ℂ := fun j ↦ dlBarChannel (LBRU j) (hRU j) HBR
    let HbarBEs : ιE → Matrix ιR ιT ℂ := fun l ↦ dlBarChannel (LBRE l) (hRE l) HBR
    let GBU : ιDL → ιDL → Matrix ιR ιR ℂ := fun j' j ↦ HbarBU j' * W j * (HbarBU j')ᴴ
    let RBU : ιDL → Matrix ιR ιR ℂ := fun j ↦ HbarBU j * Cz * (HbarBU j)ᴴ
    let HbarVU : ιUL → ιDL → Matrix ιR ιR ℂ := fun k j ↦ outerCol (fun n ↦ hVU k n j)
    let GBE : ιE → ιDL → Matrix ιR ιR ℂ := fun l j ↦ HbarBEs l * W j * (HbarBEs l)ᴴ
    let RBE : ιE → Matrix ιR ιR ℂ := fun l ↦ HbarBEs l * Cz * (HbarBEs l)ᴴ
    let HbarVE : ιUL → ιE → Matrix ιR ιR ℂ := fun k l ↦ outerCol (fun n ↦ hVE k n l)
    let SBE : ιE → Matrix ιR ιR ℂ := fun l ↦ HbarBEs l * Cs * (HbarBEs l)ᴴ
    let HbarVB : ιUL → Matrix ιRx ιR ℂ := fun k ↦ ulBarChannel (LVB k) HRB (hVR k)
    let HbarBE1 : ιE → Matrix ιR ιT ℂ := fun l ↦ dlBarChannel 1 (hRE l) HBR
    let HbarEB1 : ιE → Matrix ιRx ιR ℂ := fun l ↦ ulBarChannel 1 HRB (hER l)
    let HBB : Matrix ιRx ιT ℂ := siChannel HBBDL LBRB HRB q HBR
    let Ek : ιUL → Matrix ιR ιR ℂ → Matrix ιRx ιRx ℂ :=
      risUlCovMatrix HbarVB ρ HbarBE1 HbarEB1 HBB ξSI Rc σBSq p Cs
    let HBU : ιDL → Matrix ιT ιT ℂ :=
      fun j ↦ outerRow (dlCascadedChannel (LBRU j) (hRU j) q HBR)
    let HBE : ιE → Matrix ιT ιT ℂ :=
      fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
    let hVB : ιUL → ιRx → ℂ :=
      fun k ↦ ulCascadedChannel (LVB k) HRB q (hVR k)
    let FEB : Matrix ιRx ιE ℂ := Matrix.of fun rx l ↦ normUlTargetChannel HRB q (hER l) rx
    let FBE : Matrix ιE ιT ℂ := Matrix.of fun l t ↦ normDlTargetChannel (hRE l) q HBR t
    let HBEB : Matrix ιRx ιT ℂ := totalEchoChannel FEB ρ FBE
    let hVUq : ιUL → ιDL → ℂ := fun k j ↦ dotProduct q (fun n ↦ hVU k n j)
    let hVEq : ιUL → ιE → ℂ := fun k l ↦ dotProduct q (fun n ↦ hVE k n l)
    IsFeasibleP5 GBU RBU HbarVU GBE RBE HbarVE SBE HbarVB Ek
        p σUSq σESq γUDLmin γEDLmax γBmin γEULmax (risGramMatrix q) α ↔
      ((∀ j, 0 ≤ Matrix.hermTraceInner (HBU j) (W j) -
          γUDLmin * dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j) ∧
        (∀ j l, Matrix.hermTraceInner (HBE l) (W j) -
          γEDLmax * dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j ≤ 0) ∧
        (∀ k, γBmin ≤ optUlBsSINR (p k)
          (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) (hVB k)) ∧
        (∀ k l, p k * ‖hVEq k l‖ ^ 2 -
          γEULmax * ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k ≤ 0) ∧
        (∀ l, α ≤ targetSensingPower HBE Cs l)) := by
  intro Cs HbarBU HbarBEs GBU RBU HbarVU GBE RBE HbarVE SBE HbarVB HbarBE1 HbarEB1 HBB Ek
    HBU HBE hVB FEB FBE HBEB hVUq hVEq
  have hCs : Cs.PosSemidef := posSemidef_txSignalCov hW hCz
  have hQprops : (risGramMatrix q).PosSemidef ∧ (∀ n : ιR, (risGramMatrix q) n n = 1) ∧
      (risGramMatrix q).rank = 1 :=
    (exists_unitModulusPhase_iff_posSemidef_diag_one_rank_one (risGramMatrix q)).mp ⟨q, hq, rfl⟩
  have htrBU : ∀ j' j, Matrix.hermTraceInner (risGramMatrix q) (GBU j' j) =
      Matrix.hermTraceInner (HBU j') (W j) := fun j' j ↦
    (hermTraceInner_dlCascaded_eq_risGramMatrix (LBRU j') (hRU j') q HBR (W j)).symm
  have htrRBU : ∀ j, Matrix.hermTraceInner (risGramMatrix q) (RBU j) =
      Matrix.hermTraceInner (HBU j) Cz := fun j ↦
    (hermTraceInner_dlCascaded_eq_risGramMatrix (LBRU j) (hRU j) q HBR Cz).symm
  have htrBE : ∀ l j, Matrix.hermTraceInner (risGramMatrix q) (GBE l j) =
      Matrix.hermTraceInner (HBE l) (W j) := fun l j ↦
    (hermTraceInner_dlCascaded_eq_risGramMatrix (LBRE l) (hRE l) q HBR (W j)).symm
  have htrRBE : ∀ l, Matrix.hermTraceInner (risGramMatrix q) (RBE l) =
      Matrix.hermTraceInner (HBE l) Cz := fun l ↦
    (hermTraceInner_dlCascaded_eq_risGramMatrix (LBRE l) (hRE l) q HBR Cz).symm
  have htrSBE : ∀ l, Matrix.hermTraceInner (risGramMatrix q) (SBE l) =
      targetSensingPower HBE Cs l := fun l ↦ by
    rw [targetSensingPower_def]
    exact (hermTraceInner_dlCascaded_eq_risGramMatrix (LBRE l) (hRE l) q HBR Cs).symm
  have htrVU : ∀ k j, Matrix.hermTraceInner (risGramMatrix q) (HbarVU k j) =
      ‖hVUq k j‖ ^ 2 := fun k j ↦
    (norm_dotProduct_sq_eq_hermTraceInner_risGramMatrix q (fun n ↦ hVU k n j)).symm
  have htrVE : ∀ k l, Matrix.hermTraceInner (risGramMatrix q) (HbarVE k l) =
      ‖hVEq k l‖ ^ 2 := fun k l ↦
    (norm_dotProduct_sq_eq_hermTraceInner_risGramMatrix q (fun n ↦ hVE k n l)).symm
  have hEk_eq : ∀ k, Ek k (risGramMatrix q) =
      ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k := fun k ↦
    risUlCovMatrix_eq_ulInterferenceCov_of_subsingleton LVB HRB hVR hER hRE HBR ρ HBB ξSI Rc
      σBSq p hCs k q
  have hopt_eq : ∀ k,
      p k * Matrix.hermTraceInner (risGramMatrix q)ᵀ
        ((HbarVB k)ᴴ * (Ek k (risGramMatrix q))⁻¹ * HbarVB k) =
      optUlBsSINR (p k) (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) (hVB k) := by
    intro k
    rw [hEk_eq k, optUlBsSINR_def]
    congr 1
    have hQT : (risGramMatrix q)ᵀ = outerCol q := by
      ext a b
      simp [risGramMatrix_def, outerRow_apply, outerCol_apply, mul_comm]
    rw [hQT, hermTraceInner_outerCol_left]
    have hv : hVB k = Matrix.mulVec (HbarVB k) q :=
      ulCascadedChannel_eq_mulVec_ulBarChannel (LVB k) HRB q (hVR k)
    rw [hv]
    have hconj : ((HbarVB k)ᴴ)ᴴ = HbarVB k := Matrix.conjTranspose_conjTranspose _
    simpa [hconj] using
      (hermQuadForm_mul_conjTranspose ((HbarVB k)ᴴ)
        (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k)⁻¹ q)
  simp only [IsFeasibleP5, dlInterferencePlusNoise_def, ulEveInterferencePlusNoise_def,
    targetSensingPower_def, htrBU, htrRBU, htrBE, htrRBE, htrSBE, htrVU, htrVE, hopt_eq]
  exact ⟨fun ⟨_, h1, h2, h3, h4, h5, _, _⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨hQprops.1, h1, h2, h3, h4, h5, hQprops.2.1, hQprops.2.2⟩⟩

/-! ### Spectral Rank-One Approximation, Gaussian Randomization, and Algorithm 1 Helpers -/

/-- Principal-eigenvector rank-one beamforming approximation
$\widetilde{\mathbf{w}}\widetilde{\mathbf{w}}^H$ with
$\widetilde{\mathbf{w}} = \sqrt{\varrho_{\max}}\,\mathbf{e}_{\max}$ for a positive-semidefinite
matrix $\mathbf{W} \in \mathbb{C}^{N_t \times N_t}$ (lines 1154–1163 and Algorithm 1 lines
1392–1396). -/
noncomputable def rankOnePrincipalApprox {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : Matrix n n ℂ :=
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let idx : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i₀
  let ρmax : ℝ := hW.isHermitian.eigenvalues₀ i₀
  let emax : n → ℂ := fun m ↦ (hW.isHermitian.eigenvectorBasis idx).ofLp m
  outerCol (Real.sqrt ρmax • emax)

/-- Positive semidefiniteness of `rankOnePrincipalApprox`. -/
theorem posSemidef_rankOnePrincipalApprox {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    (rankOnePrincipalApprox hW).PosSemidef :=
  posSemidef_outerCol _

/-- `rankOnePrincipalApprox` always has matrix rank at most $1$. -/
theorem rank_rankOnePrincipalApprox_le_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    (rankOnePrincipalApprox hW).rank ≤ 1 :=
  rank_outerCol_le_one _

/-- Exactness of `rankOnePrincipalApprox` when $\mathbf{W}$ already has rank at most $1$
(lines 1150–1163): all sub-leading eigenvalues vanish, so $\widetilde{\mathbf{w}}
\widetilde{\mathbf{w}}^H = \mathbf{W}$. -/
theorem rankOnePrincipalApprox_eq_self_of_rank_le_one
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    rankOnePrincipalApprox hW = W := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let idx : n := e i₀
  let ρmax : ℝ := hW.isHermitian.eigenvalues₀ i₀
  let U : Matrix n n ℂ := (hW.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hspec := hW.isHermitian.spectral_theorem
  have heig_zero : ∀ j : n, j ≠ idx → hW.isHermitian.eigenvalues j = 0 := by
    intro j hj
    have hk_ne : e.symm j ≠ i₀ := fun h ↦ hj (by simpa [idx] using congrArg e h)
    have hk_ge : 1 ≤ (e.symm j : ℕ) :=
      Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hk_ne (Fin.ext h0))
    have h0 := hW.eigenvalues₀_eq_zero_of_rank_le hrank (e.symm j) hk_ge
    have happ := hW.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j)
    simpa [e] using happ.trans h0
  have heig_idx : hW.isHermitian.eigenvalues idx = ρmax :=
    hW.isHermitian.eigenvalues_apply_equivOfCardEq i₀
  have hρ_nonneg : 0 ≤ ρmax := hW.eigenvalues₀_nonneg i₀
  ext a b
  have hspec_ab := congrFun (congrFun hspec a) b
  rw [Unitary.conjStarAlgAut_apply] at hspec_ab
  rw [hspec_ab]
  simp only [rankOnePrincipalApprox, outerCol_apply, Pi.smul_apply, Complex.real_smul,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.star_def, star_mul',
    Complex.conj_ofReal]
  rw [Finset.sum_eq_single idx]
  · rw [Finset.sum_eq_single idx]
    · simp only [↓reduceIte, Function.comp_apply]
      have hU_a : U a idx = (hW.isHermitian.eigenvectorBasis idx).ofLp a := by
        simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
      have hU_b : U b idx = (hW.isHermitian.eigenvectorBasis idx).ofLp b := by
        simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
      change (↑√ρmax * (hW.isHermitian.eigenvectorBasis idx).ofLp a) *
          (↑√ρmax * (starRingEnd ℂ) ((hW.isHermitian.eigenvectorBasis idx).ofLp b)) =
        U a idx * (RCLike.ofReal (hW.isHermitian.eigenvalues idx)) * starRingEnd ℂ (U b idx)
      rw [hU_a, hU_b, heig_idx, RCLike.ofReal_eq_complex_ofReal]
      have hsq : ((ρmax : ℝ) : ℂ) = (Real.sqrt ρmax : ℂ) * (Real.sqrt ρmax : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hρ_nonneg]
      rw [hsq]
      ring
    · intro x _ hx
      simp [hx]
    · intro hnot
      exact absurd (Finset.mem_univ idx) hnot
  · intro j _ hj
    simp [heig_zero j hj]
  · intro hnot
    exact absurd (Finset.mem_univ idx) hnot

/-- Trace of `rankOnePrincipalApprox hW` equals the largest eigenvalue $\varrho_{\max}$ of
$\mathbf{W}$. -/
theorem trace_rankOnePrincipalApprox {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    ((rankOnePrincipalApprox hW).trace).re =
      hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  dsimp [rankOnePrincipalApprox]
  set i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  set idx : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i₀
  set ρmax : ℝ := hW.isHermitian.eigenvalues₀ i₀
  set emax : EuclideanSpace ℂ n := hW.isHermitian.eigenvectorBasis idx
  have hρ_nonneg : 0 ≤ ρmax := hW.eigenvalues₀_nonneg i₀
  have hnorm : ‖emax‖ = 1 := hW.isHermitian.eigenvectorBasis.orthonormal.1 idx
  have hsum : ∑ m : n, ‖emax.ofLp m‖ ^ 2 = 1 := by
    have hnsq : ‖emax‖ ^ 2 = ∑ m : n, ‖emax.ofLp m‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hnorm, one_pow] at hnsq
    exact hnsq.symm
  have htr : ((outerCol (Real.sqrt ρmax • fun m ↦ emax.ofLp m)).trace).re =
      (Real.sqrt ρmax) ^ 2 * ∑ m : n, ‖emax.ofLp m‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, outerCol_apply, Pi.smul_apply,
      Complex.real_smul, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (↑√ρmax * emax.ofLp m * (↑√ρmax * (starRingEnd ℂ) (emax.ofLp m))).re =
        √ρmax ^ 2 * ‖emax.ofLp m‖ ^ 2 := by
      have hc : (↑√ρmax : ℂ) * emax.ofLp m * (↑√ρmax * (starRingEnd ℂ) (emax.ofLp m)) =
          ((√ρmax ^ 2 * ‖emax.ofLp m‖ ^ 2 : ℝ) : ℂ) := by
        have hsq : emax.ofLp m * (starRingEnd ℂ) (emax.ofLp m) = (‖emax.ofLp m‖ ^ 2 : ℝ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hr : ((√ρmax ^ 2 * ‖emax.ofLp m‖ ^ 2 : ℝ) : ℂ) =
            ((√ρmax : ℂ) * (√ρmax : ℂ)) * (‖emax.ofLp m‖ ^ 2 : ℝ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_pow, sq]
        rw [hr, ← hsq]
        ring
      rw [hc, Complex.ofReal_re]
    exact hmul
  change ((outerCol (√ρmax • fun m ↦ emax.ofLp m)).trace).re = ρmax
  rw [htr, hsum, mul_one, Real.sq_sqrt hρ_nonneg]

/-- Gaussian/uniform phase randomization candidate vector
$\mathbf{q}_s = \mathbf{U}\mathbf{\Sigma}^{1/2} e^{i\mathbf{d}}$ (lines 1349–1354 and Algorithm 1
line 1406) associated with an eigendecomposition factor $\mathbf{U}\mathbf{\Sigma}^{1/2}$ and phase
draw $\mathbf{d} \in [-\pi, \pi]^N$. -/
noncomputable def gaussianRandomizationSample {ιR : Type*} [Fintype ιR]
    (U : Matrix ιR ιR ℂ) (eigvals : ιR → ℝ) (d : ιR → ℝ) : ιR → ℂ :=
  Matrix.mulVec U (fun n ↦ (Real.sqrt (eigvals n) : ℂ) * unitPhase (d n))

/-- Entrywise unit-circle phase projection $[\mathbf{q}]_n = q_n / |q_n|$ (defaulting to $1$ if
$q_n = 0$), restoring unit-modulus RIS reflection coefficients after Gaussian randomization
(lines 1349–1354 and Algorithm 1 line 1406). -/
noncomputable def unitPhaseProj {ιR : Type*} (q : ιR → ℂ) : ιR → ℂ :=
  fun n ↦ if q n = 0 then 1 else q n / (‖q n‖ : ℂ)

/-- `unitPhaseProj` always produces a valid unit-modulus RIS phase vector. -/
theorem isUnitModulusPhase_unitPhaseProj {ιR : Type*} (q : ιR → ℂ) :
    IsUnitModulusPhase (unitPhaseProj q) := by
  rw [isUnitModulusPhase_iff]
  intro n
  dsimp [unitPhaseProj]
  split_ifs with h0
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]

/-- Exact second-moment covariance identity for phase randomization: averaging the rank-one outer
products $\mathbf{q}_s \mathbf{q}_s^H$ over the $2^N$ independent Rademacher phase choices
$d_n \in \{0, \pi\}$ recovers $\mathbf{U}\mathbf{\Sigma}\mathbf{U}^H = \mathbf{Q}$ whenever
$\Sigma_{n,n} \ge 0$. -/
theorem gaussianRandomizationSample_covariance {ιR : Type*} [Fintype ιR] [DecidableEq ιR]
    (U : Matrix ιR ιR ℂ) {eigvals : ιR → ℝ} (heig : ∀ n, 0 ≤ eigvals n) :
    ((1 / (2 ^ Fintype.card ιR : ℝ)) •
      ∑ s : ιR → Bool,
        outerCol (gaussianRandomizationSample U eigvals (fun n ↦ if s n then 0 else Real.pi))) =
      U * Matrix.diagonal (fun n ↦ (eigvals n : ℂ)) * Uᴴ := by
  have hphase : ∀ (b : Bool), unitPhase (if b then 0 else Real.pi) = if b then 1 else -1 := by
    intro b
    cases b <;> simp [unitPhase_def]
  have horth : ∀ a b : ιR,
      (∑ s : ιR → Bool,
        unitPhase (if s a then 0 else Real.pi) *
          star (unitPhase (if s b then 0 else Real.pi))) =
      if a = b then (2 ^ Fintype.card ιR : ℂ) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hterm : ∀ s : ιR → Bool,
          unitPhase (if s a then 0 else Real.pi) *
            star (unitPhase (if s a then 0 else Real.pi)) = 1 := fun s ↦ by
        rw [hphase]; cases s a <;> simp
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      let flip : (ιR → Bool) → (ιR → Bool) := fun s ↦ Function.update s a (!s a)
      have hflip_inv : Function.Involutive flip := fun s ↦ by
        ext x
        by_cases hx : x = a <;> simp [flip, hx]
      have hflip_neg : ∀ s : ιR → Bool,
          unitPhase (if flip s a then 0 else Real.pi) *
            star (unitPhase (if flip s b then 0 else Real.pi)) =
          -(unitPhase (if s a then 0 else Real.pi) *
            star (unitPhase (if s b then 0 else Real.pi))) := fun s ↦ by
        have hfb : flip s b = s b := Function.update_of_ne (Ne.symm hab) _ s
        have hfa : flip s a = !s a := Function.update_self a (!s a) s
        rw [hfa, hfb, hphase, hphase, hphase]
        cases s a <;> cases s b <;> norm_num
      have hsum_eq :
          (∑ s : ιR → Bool,
            unitPhase (if flip s a then 0 else Real.pi) *
              star (unitPhase (if flip s b then 0 else Real.pi))) =
          ∑ s : ιR → Bool,
            unitPhase (if s a then 0 else Real.pi) *
              star (unitPhase (if s b then 0 else Real.pi)) :=
        Equiv.sum_comp hflip_inv.toPerm
          (fun s : ιR → Bool ↦
            unitPhase (if s a then 0 else Real.pi) *
              star (unitPhase (if s b then 0 else Real.pi)))
      simp_rw [hflip_neg] at hsum_eq
      rw [Finset.sum_neg_distrib] at hsum_eq
      have htwice : (2 : ℂ) * ∑ s : ιR → Bool,
          unitPhase (if s a then 0 else Real.pi) *
            star (unitPhase (if s b then 0 else Real.pi)) = 0 := by
        linear_combination -hsum_eq
      exact (mul_eq_zero.mp htwice).resolve_left (by norm_num)
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Matrix.sum_apply, outerCol_apply,
    gaussianRandomizationSample, Matrix.mulVec, dotProduct, star_sum, star_mul',
    RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ a : ιR,
      (∑ s : ιR → Bool, ∑ b : ιR,
        U i a * ↑√(eigvals a) * unitPhase (if s a then 0 else Real.pi) *
          (starRingEnd ℂ (U j b) * ↑√(eigvals b) *
            starRingEnd ℂ (unitPhase (if s b then 0 else Real.pi)))) =
      (2 ^ Fintype.card ιR : ℂ) * (U i a * (eigvals a : ℂ) * starRingEnd ℂ (U j a)) := by
    intro a
    rw [Finset.sum_comm]
    have hb : ∀ b : ιR,
        (∑ s : ιR → Bool,
          U i a * ↑√(eigvals a) * unitPhase (if s a then 0 else Real.pi) *
            (starRingEnd ℂ (U j b) * ↑√(eigvals b) *
              starRingEnd ℂ (unitPhase (if s b then 0 else Real.pi)))) =
        if a = b then (2 ^ Fintype.card ιR : ℂ) * (U i a * (eigvals a : ℂ) * starRingEnd ℂ (U j a))
        else 0 := by
      intro b
      have hfac : ∀ s : ιR → Bool,
          U i a * ↑√(eigvals a) * unitPhase (if s a then 0 else Real.pi) *
            (starRingEnd ℂ (U j b) * ↑√(eigvals b) *
              starRingEnd ℂ (unitPhase (if s b then 0 else Real.pi))) =
          (U i a * ↑√(eigvals a) * starRingEnd ℂ (U j b) * ↑√(eigvals b)) *
            (unitPhase (if s a then 0 else Real.pi) *
              star (unitPhase (if s b then 0 else Real.pi))) := fun s ↦ by
        rw [RCLike.star_def]; ring
      simp_rw [hfac, ← Finset.mul_sum, horth a b]
      split_ifs with hab
      · subst hab
        have hsq : (Real.sqrt (eigvals a) : ℂ) * (Real.sqrt (eigvals a) : ℂ) = (eigvals a : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig a)]
        calc (U i a * ↑√(eigvals a) * starRingEnd ℂ (U j a) * ↑√(eigvals a)) *
              (2 ^ Fintype.card ιR : ℂ)
            = (2 ^ Fintype.card ιR : ℂ) *
                (U i a * ((Real.sqrt (eigvals a) : ℂ) * (Real.sqrt (eigvals a) : ℂ)) *
                  starRingEnd ℂ (U j a)) := by ring
          _ = (2 ^ Fintype.card ιR : ℂ) * (U i a * (eigvals a : ℂ) * starRingEnd ℂ (U j a)) := by
                rw [hsq]
      · simp
    simp_rw [hb, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]
  have hfactor :
      (∑ x : ιR → Bool, ∑ y : ιR, ∑ a : ιR,
        1 / (2 ^ Fintype.card ιR : ℂ) *
          (U i a * (↑√(eigvals a) * unitPhase (if x a = true then 0 else Real.pi)) *
            ((starRingEnd ℂ) (U j y) *
              (↑√(eigvals y) *
                (starRingEnd ℂ) (unitPhase (if x y = true then 0 else Real.pi)))))) =
      (1 / (2 ^ Fintype.card ιR : ℂ)) *
        ∑ a : ιR, ∑ x : ιR → Bool, ∑ y : ιR,
          U i a * ↑√(eigvals a) * unitPhase (if x a = true then 0 else Real.pi) *
            ((starRingEnd ℂ) (U j y) * ↑√(eigvals y) *
              (starRingEnd ℂ) (unitPhase (if x y = true then 0 else Real.pi))) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hfactor]
  simp_rw [hinner, ← Finset.mul_sum]
  have hrhs :
      (∑ x : ιR, ∑ i_1 : ιR,
        (U i i_1 * if i_1 = x then (eigvals i_1 : ℂ) else 0) * starRingEnd ℂ (U j x)) =
      ∑ a : ιR, U i a * (eigvals a : ℂ) * starRingEnd ℂ (U j a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hrhs]
  have h2ne : (2 ^ Fintype.card ιR : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_assoc]
  field_simp [h2ne]

/-- Counterexample showing why unit-circle projection (`unitPhaseProj`) is required after
Gaussian randomization (`\label{algg}` line 1406) whenever $\mathrm{rank}(\mathbf{Q}) > 1$: for
$N = 2$, $\mathbf{Q} = \mathbf{I}_2$ with unitary eigenvector matrix $\mathbf{U} =
\frac{1}{\sqrt{2}}\begin{pmatrix}1 & 1\\1 & -1\end{pmatrix}$ and $\mathbf{d} = [0, 0]^T$, the raw
candidate $\mathbf{q}_s = \mathbf{U}\mathbf{\Sigma}^{1/2}e^{i\mathbf{d}} = [\sqrt{2}, 0]^T$
violates `IsUnitModulusPhase` ($|\sqrt{2}| \neq 1$, $|0| \neq 1$), whereas `unitPhaseProj` restores
unit modulus. -/
theorem gaussianRandomizationSample_not_unitModulus_counterexample :
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]
    let eigvals : Fin 2 → ℝ := ![1, 1]
    let d : Fin 2 → ℝ := ![0, 0]
    let qs := gaussianRandomizationSample U eigvals d
    ¬ IsUnitModulusPhase qs ∧ IsUnitModulusPhase (unitPhaseProj qs) := by
  dsimp only
  refine ⟨?_, isUnitModulusPhase_unitPhaseProj _⟩
  rw [isUnitModulusPhase_iff]
  intro hall
  have h1 := hall 1
  have hqs1 : gaussianRandomizationSample
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]) ![1, 1] ![0, 0] 1 = 0 := by
    simp [gaussianRandomizationSample, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      unitPhase_def]
  rw [hqs1, norm_zero] at h1
  norm_num at h1

/-- Zero-forcing downlink beamformer matrix $\mathbf{W}_{\mathrm{ZF}} = \mathbf{H}_{BU}^H
(\mathbf{H}_{BU} \mathbf{H}_{BU}^H)^{-1}$ used to initialize Algorithm 1 (line 1367). -/
noncomputable def zeroForcingBeamformer {ιDL ιT : Type*} [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιT] (HBUmat : Matrix ιDL ιT ℂ) : Matrix ιT ιDL ℂ :=
  HBUmatᴴ * (HBUmat * HBUmatᴴ)⁻¹

/-- Right-inverse zero-forcing property $\mathbf{H}_{BU} \mathbf{W}_{\mathrm{ZF}} = \mathbf{I}_J$
whenever $\mathbf{H}_{BU}\mathbf{H}_{BU}^H$ is invertible. -/
theorem mul_zeroForcingBeamformer {ιDL ιT : Type*} [Fintype ιDL] [DecidableEq ιDL] [Fintype ιT]
    (HBUmat : Matrix ιDL ιT ℂ) (hdet : IsUnit (HBUmat * HBUmatᴴ).det) :
    HBUmat * zeroForcingBeamformer HBUmat = 1 := by
  rw [zeroForcingBeamformer, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

/-- Initial RIS phase-alignment vector $\mathbf{q}^{(0)}_n = \exp(-i \arg([\mathbf{a}_R]_n))$ in
Algorithm 1 (line 1369), represented canonically for unit-modulus steering entries by the complex
conjugate $\overline{a_{R, n}}$. -/
def aoInitialPhase {ιR : Type*} (aR : ιR → ℂ) : ιR → ℂ :=
  star aR

/-- When the reference LoS steering vector has unit-modulus entries, `aoInitialPhase` satisfies
`IsUnitModulusPhase` and achieves coherent phase alignment $\sum_n q^{(0)}_n a_{R, n} = |N|$. -/
theorem isUnitModulusPhase_aoInitialPhase {ιR : Type*} [Fintype ιR]
    {aR : ιR → ℂ} (ha : ∀ n, ‖aR n‖ = 1) :
    IsUnitModulusPhase (aoInitialPhase aR) ∧
      dotProduct (aoInitialPhase aR) aR = (Fintype.card ιR : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [isUnitModulusPhase_iff]
    intro n
    simp [aoInitialPhase, ha n]
  · simp only [aoInitialPhase, dotProduct, Pi.star_apply]
    have hterm : ∀ n : ιR, starRingEnd ℂ (aR n) * aR n = 1 := fun n ↦ by
      rw [← RCLike.star_def, RCLike.star_def, Complex.conj_mul', ha n]
      norm_num
    simp [hterm]

/-- One alternating-optimization outer iteration of Algorithm 1 (`\label{algg}`, lines 1359–1419),
combining MMSE receive combining (`optReceiveCombiner`), principal-eigenvector rank-one beamforming
extraction (`rankOnePrincipalApprox`), and unit-circle projected Gaussian randomization
(`unitPhaseProj ∘ gaussianRandomizationSample`). -/
noncomputable def aoOuterStep {ιR ιRx ιT ιDL ιUL : Type*}
    [Fintype ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [DecidableEq ιT] [Nonempty ιT]
    [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ)
    (pPrev : ιUL → ℝ) (CsPrev : Matrix ιT ιT ℂ)
    {WRaw : ιDL → Matrix ιT ιT ℂ} (hWRaw : ∀ j, (WRaw j).PosSemidef)
    (U : Matrix ιR ιR ℂ) (eigvals : ιR → ℝ) (d : ιR → ℝ) :
    (ιUL → ιRx → ℂ) × (ιDL → Matrix ιT ιT ℂ) × (ιR → ℂ) :=
  let rNext : ιUL → ιRx → ℂ :=
    fun k ↦ optReceiveCombiner (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq pPrev CsPrev k) (hVB k)
  let WNext : ιDL → Matrix ιT ιT ℂ := fun j ↦ rankOnePrincipalApprox (hWRaw j)
  let qNext : ιR → ℂ := unitPhaseProj (gaussianRandomizationSample U eigvals d)
  (rNext, WNext, qNext)

/-- Structural well-formedness of `aoOuterStep`: every updated beamforming matrix $\mathbf{W}_j$ is
positive semidefinite of rank at most $1$, and the updated RIS phase vector $\mathbf{q}$ satisfies
`IsUnitModulusPhase`. -/
theorem aoOuterStep_wellFormed {ιR ιRx ιT ιDL ιUL : Type*}
    [Fintype ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [DecidableEq ιT] [Nonempty ιT]
    [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ)
    (pPrev : ιUL → ℝ) (CsPrev : Matrix ιT ιT ℂ)
    {WRaw : ιDL → Matrix ιT ιT ℂ} (hWRaw : ∀ j, (WRaw j).PosSemidef)
    (U : Matrix ιR ιR ℂ) (eigvals : ιR → ℝ) (d : ιR → ℝ) :
    let step := aoOuterStep hVB HBEB HBB ξSI Rc σBSq pPrev CsPrev hWRaw U eigvals d
    (∀ j, (step.2.1 j).PosSemidef ∧ (step.2.1 j).rank ≤ 1) ∧
      IsUnitModulusPhase step.2.2 := by
  dsimp only [aoOuterStep]
  exact ⟨fun j ↦ ⟨posSemidef_rankOnePrincipalApprox (hWRaw j),
      rank_rankOnePrincipalApprox_le_one (hWRaw j)⟩,
    isUnitModulusPhase_unitPhaseProj _⟩

/-! ### Multi-Antenna Intended-Domain Joint Feasibility & RIS Advantage Witness -/

/-- Intended-domain non-vacuity and RIS-advantage theorem: on a genuine multi-antenna full-duplex
ISAC network ($N_t = N_r = 2$ BS antennas, $N = 2$ RIS elements, $J = K = L = 1$), there exist
concrete channels, positive noise variances, positive SINR thresholds with strictly positive
downlink and uplink secrecy-capacity requirements ($C_{\mathrm{DL}}^{(\min)} > 0$ and
$C_{\mathrm{UL}}^{(\min)} > 0$), unit-modulus RIS phases, rank-one beamforming covariance
$\mathbf{W}_1$, positive-semidefinite artificial noise covariance $\mathbf{C}_z \neq 0$, MMSE
receive combiner $\mathbf{r}_1$, and strictly positive sensing power $\alpha > 0$ jointly
satisfying both `IsFeasibleP2` and `IsFeasibleP1`. -/
theorem exists_multiAntenna_joint_feasible_P1_P2 :
    ∃ (LBRU : Fin 1 → ℝ) (hRU : Fin 1 → Fin 2 → ℂ)
      (LBRE : Fin 1 → ℝ) (hRE : Fin 1 → Fin 2 → ℂ)
      (HBR : Matrix (Fin 2) (Fin 2) ℂ) (LVB : Fin 1 → ℝ)
      (HRB : Matrix (Fin 2) (Fin 2) ℂ) (hVR : Fin 1 → Fin 2 → ℂ)
      (hER : Fin 1 → Fin 2 → ℂ) (ρ : Fin 1 → ℝ)
      (HBBDL : Matrix (Fin 2) (Fin 2) ℂ) (LBRB : ℝ)
      (hVU : Fin 1 → Fin 2 → Fin 1 → ℂ) (hVE : Fin 1 → Fin 2 → Fin 1 → ℂ)
      (ξSI : ℝ) (Rc : Matrix (Fin 2) (Fin 2) ℂ) (σUSq σESq σBSq : ℝ)
      (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
      (r : Fin 1 → Fin 2 → ℂ) (p : Fin 1 → ℝ)
      (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (Cz : Matrix (Fin 2) (Fin 2) ℂ)
      (q : Fin 2 → ℂ) (α : ℝ),
      0 < σUSq ∧ 0 < σESq ∧ 0 < σBSq ∧
      0 < shannonCap γUDLmin - shannonCap γEDLmax ∧
      0 < shannonCap γBmin - shannonCap γEULmax ∧
      0 < α ∧ Cz ≠ 0 ∧
      IsFeasibleP2 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
        ξSI Rc σUSq σESq σBSq γUDLmin γEDLmax γBmin γEULmax Pmax r p W Cz q α ∧
      IsFeasibleP1 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
        ξSI Rc σUSq σESq σBSq
        (shannonCap γUDLmin - shannonCap γEDLmax)
        (shannonCap γBmin - shannonCap γEULmax) Pmax r p W Cz q := by
  let LBRU : Fin 1 → ℝ := fun _ ↦ 1
  let hRU : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
  let LBRE : Fin 1 → ℝ := fun _ ↦ 1
  let hRE : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![0, 1]
  let HBR : Matrix (Fin 2) (Fin 2) ℂ := 1
  let LVB : Fin 1 → ℝ := fun _ ↦ 1
  let HRB : Matrix (Fin 2) (Fin 2) ℂ := 1
  let hVR : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
  let hER : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![0, 1]
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let HBBDL : Matrix (Fin 2) (Fin 2) ℂ := 0
  let LBRB : ℝ := 0
  let hVU : Fin 1 → Fin 2 → Fin 1 → ℂ := fun _ _ _ ↦ 0
  let hVE : Fin 1 → Fin 2 → Fin 1 → ℂ := fun _ _ _ ↦ 0
  let ξSI : ℝ := 1
  let Rc : Matrix (Fin 2) (Fin 2) ℂ := 0
  let σUSq : ℝ := 1
  let σESq : ℝ := 1
  let σBSq : ℝ := 1
  let γUDLmin : ℝ := 2
  let γEDLmax : ℝ := 1 / 2
  let γBmin : ℝ := 1
  let γEULmax : ℝ := 1 / 2
  let Pmax : ℝ := 12
  let r : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
  let p : Fin 1 → ℝ := fun _ ↦ 2
  let wVec : Fin 2 → ℂ := ![2, 0]
  let zVec : Fin 2 → ℂ := ![0, 2]
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ outerCol wVec
  let Cz : Matrix (Fin 2) (Fin 2) ℂ := outerCol zVec
  let q : Fin 2 → ℂ := fun _ ↦ 1
  let α : ℝ := 3
  have hcapDL : 0 < shannonCap γUDLmin - shannonCap γEDLmax := by
    have hlt : shannonCap (1 / 2 : ℝ) < shannonCap 2 := by
      rw [shannonCap_def, shannonCap_def]
      exact Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hcapUL : 0 < shannonCap γBmin - shannonCap γEULmax := by
    have hlt : shannonCap (1 / 2 : ℝ) < shannonCap 1 := by
      rw [shannonCap_def, shannonCap_def]
      exact Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hCz_ne : Cz ≠ 0 := by
    intro h0
    have h11 : Cz 1 1 = 0 := by rw [h0]; rfl
    simp [Cz, zVec, outerCol_apply] at h11
  have hP2 : IsFeasibleP2 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
      ξSI Rc σUSq σESq σBSq γUDLmin γEDLmax γBmin γEULmax Pmax r p W Cz q α := by
    rw [isFeasibleP2_def]
    dsimp only [LBRU, hRU, LBRE, hRE, HBR, LVB, HRB, hVR, hER, ρ, HBBDL, LBRB,
      hVU, hVE, ξSI, Rc, σUSq, σESq, σBSq, γUDLmin, γEDLmax, γBmin, γEULmax, Pmax, r, p,
      W, Cz, q, α]
    have hPhi : risPhaseMatrix (fun _ : Fin 2 ↦ (1 : ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdlU : dlCascadedChannel 1 (![(1 : ℂ), 0]) (fun _ : Fin 2 ↦ 1) 1 = ![(1 : ℂ), 0] := by
      ext m; fin_cases m <;> simp
    have hdlE : dlCascadedChannel 1 (![(0 : ℂ), 1]) (fun _ : Fin 2 ↦ 1) 1 = ![(0 : ℂ), 1] := by
      ext m; fin_cases m <;> simp
    have hulV : ulCascadedChannel 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 2 ↦ 1)
        ![(1 : ℂ), 0] = ![(1 : ℂ), 0] := by
      ext m; fin_cases m <;> simp
    have htrUU : Matrix.hermTraceInner (outerRow ![(1 : ℂ), 0]) (outerCol wVec) = 4 := by
      rw [hermTraceInner_outerRow_left]
      simp [wVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have htrUZ : Matrix.hermTraceInner (outerRow ![(1 : ℂ), 0]) (outerCol zVec) = 0 := by
      rw [hermTraceInner_outerRow_left]
      simp [zVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htrEU : Matrix.hermTraceInner (outerRow ![(0 : ℂ), 1]) (outerCol wVec) = 0 := by
      rw [hermTraceInner_outerRow_left]
      simp [wVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htrEZ : Matrix.hermTraceInner (outerRow ![(0 : ℂ), 1]) (outerCol zVec) = 4 := by
      rw [hermTraceInner_outerRow_left]
      simp [zVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j
      simp [dlUserSINR_def, dlInterferencePlusNoise_def, hdlU, htrUU, htrUZ, dotProduct]
      norm_num
    · intro j l; fin_cases j; fin_cases l
      simp [dlEveSINR_def, dlInterferencePlusNoise_def, hdlE, htrEU, htrEZ, dotProduct]
    · intro k; fin_cases k
      change 1 ≤ ulBsSINR _ _ _ _ _ _ _ _ _ 0
      rw [ulBsSINR_def, hulV]
      have hnum : hermQuadForm (outerCol ![(1 : ℂ), 0]) ![(1 : ℂ), 0] = 1 := by
        rw [hermQuadForm_outerCol]
        simp [dotProduct, Fin.sum_univ_two]
      have hHBB : siChannel (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 (fun _ : Fin 2 ↦ 1) 1 = 0 := by
        simp [siChannel_def]
      have hHBEB_r : Matrix.mulVec
          (assembledEchoChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 1 ↦ ![(0 : ℂ), 1])
            (fun _ : Fin 1 ↦ ![(0 : ℂ), 1]) (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ ↦ 1)
            (fun _ : Fin 2 ↦ 1))ᴴ ![(1 : ℂ), 0] = 0 := by
        ext t
        fin_cases t <;>
          simp [assembledEchoChannel_def, totalEchoChannel_def, normUlTargetChannel_def,
            normDlTargetChannel_def, hPhi, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two]
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
        ext i; fin_cases i; simp
      have hden : hermQuadForm (ulInterferenceCov
          (fun _ : Fin 1 ↦ ![(1 : ℂ), 0])
          (assembledEchoChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 1 ↦ ![(0 : ℂ), 1])
            (fun _ : Fin 1 ↦ ![(0 : ℂ), 1]) (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ ↦ 1)
            (fun _ : Fin 2 ↦ 1))
          (siChannel (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 (fun _ : Fin 2 ↦ 1) 1) 1 0 1
          (fun _ ↦ 2)
          (txSignalCov (fun _ : Fin 1 ↦ outerCol wVec) (outerCol zVec)) 0) ![(1 : ℂ), 0] = 1 := by
        rw [ulInterferenceCov_def, hHBB, herase]
        simp only [Finset.sum_empty, zero_add, Matrix.zero_mul, smul_zero, add_zero, one_smul,
          hermQuadForm_add_left]
        rw [hermQuadForm_mul_conjTranspose, hHBEB_r, hermQuadForm_zero_right, zero_add]
        simp [hermQuadForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hnum, hden]
      norm_num
    · intro k l; fin_cases k; fin_cases l
      simp [ulEveSINR_def, ulEveInterferencePlusNoise_def, txSignalCov_def, hdlE, htrEU, htrEZ,
        dotProduct]
    · intro l; fin_cases l
      simp [targetSensingPower_def, txSignalCov_def, hdlE, htrEU, htrEZ]
      norm_num
    · simp [txSignalCov_def, Matrix.trace, Fin.sum_univ_two, wVec, zVec, outerCol_apply]
      norm_num
    · intro k; fin_cases k; norm_num
    · intro j; fin_cases j; exact posSemidef_outerCol wVec
    · exact posSemidef_outerCol zVec
    · intro j; fin_cases j
      apply rank_outerCol_eq_one
      intro h0
      have h00 : wVec 0 = 0 := congrFun h0 0
      simp [wVec] at h00
    · rw [isUnitModulusPhase_iff]
      intro n
      simp
  have hP1 := (isFeasibleP2_imp_isFeasibleP1 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB
    hVU hVE ξSI Rc (by norm_num : 0 < σESq) (by norm_num : 0 ≤ γUDLmin)
    (by norm_num : 0 ≤ γBmin) hP2).1
  exact ⟨LBRU, hRU, LBRE, hRE, HBR, LVB, HRB, hVR, hER, ρ, HBBDL, LBRB, hVU, hVE,
    ξSI, Rc, σUSq, σESq, σBSq, γUDLmin, γEDLmax, γBmin, γEULmax, Pmax, r, p, W, Cz, q, α,
    zero_lt_one, zero_lt_one, zero_lt_one, hcapDL, hcapUL, by norm_num, hCz_ne, hP2, hP1⟩

end Papers.arxiv_2504_20912
