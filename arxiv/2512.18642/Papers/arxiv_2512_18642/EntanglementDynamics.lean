module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi, "A
   Hidden Quantum Markov model framework for Entanglement and Topological Order in the AKLT
   Chain", arXiv:2512.18642 (v1), https://arxiv.org/abs/2512.18642. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18642.TransitionChannels

/-!
# Entanglement Dynamics, Choi State, and Bell Subspace of the AKLT Encoding Channel

Formalizes the Choi–Jamiołkowski representation, the two-dimensional Bell subspace
$\mathcal{S} = \mathrm{span}\{\lvert \Psi^- \rangle, \lvert \Psi^+ \rangle\}$, the pure-state
and maximal entanglement entropy theorem (Theorem 4.1, $S(\rho_R) = S(\rho_B) = 1$ ebit), and the
isometric encoding/decoding and Bell-subspace projection properties (Remark 4.2), all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18642.bellMaxEntangled`: the two-qubit maximally entangled reference-input
  state $\lvert \Omega \rangle = \frac{1}{\sqrt{2}}(\lvert \uparrow\uparrow \rangle +
  \lvert \downarrow\downarrow \rangle)$.
* `Papers.arxiv_2512_18642.choiState`: Choi–Jamiołkowski matrix
  $J(\Lambda) = (\mathrm{id}_{\mathrm{in}} \otimes \Lambda)(\lvert \Omega \rangle\langle \Omega
  \rvert)$ of a linear map $\Lambda : M_{d_{\mathrm{in}}}(\mathbb{C}) \to
  M_{d_{\mathrm{out}}}(\mathbb{C})$, with `isDensityMatrix_choiState` for quantum channels.
* `Papers.arxiv_2512_18642.vonNeumannEntropyBits`: base-$2$ von Neumann entropy
  $S(\rho) / \ln 2$ (ebits), together with pure-state vanishing and qubit saturation bounds.
* `Papers.arxiv_2512_18642.bellSubspace`: two-dimensional Bell subspace
  $\mathcal{S} = \mathrm{span}\{\lvert \Psi^- \rangle, \lvert \Psi^+ \rangle\}$, with
  orthonormality, `finrank_bellSubspace`, and `range_mulVecLin_virtualIsometry`.
* `Papers.arxiv_2512_18642.choiPureVector`, `choiState_akltEncodingChannel`,
  `choiReducedRef_eq`, `choiReducedOut_eq_bell`, `choiReducedOut_eq_compBasis`, `thm_entropy`:
  Theorem 4.1.
* `Papers.arxiv_2512_18642.vonNeumannEntropy_akltEncodingChannel`,
  `vonNeumannEntropyBits_akltEncodingChannel`, `coherentInfo_choiState_akltEncodingChannel`,
  `akltEncodingChannel_akltHiddenExpectation_eq_self_iff`: Remark 4.2.

## Source correspondence

Formalizes Section 4 (`\label{Sect_HiddenEntang}`, and Remark 4.2,
lines 649–761) of `arXiv:2512.18642v1` (`HQMM_associated_with_AKLT.tex`).

## Formalization Notes

None for Section 4. Note that while Remark 4.2 refers informally to
both $\mathcal{E}_H^*$ and $\mathcal{E}_H$ having entanglement capacity quantified by their Choi
states, $\mathcal{E}_H$ (`akltHiddenExpectation`) is unital rather than trace-preserving on the
full two-qubit algebra ($\mathrm{Tr}(\mathcal{E}_H(I_4)) = 2 \neq 4$); we prove both that
$\mathcal{E}_H$ preserves trace and entropy on operators supported in `bellSubspace` and that the
normalized Choi state $2 J(\mathcal{E}_H)$ is a pure maximally entangled projector with reduced
entropy $1$ ebit.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18642

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix

/-! ### Part 1: Choi–Jamiołkowski State, Entropy in Ebits, and Bell Subspace -/

section ChoiAndBits

private lemma sqrt2_sq_c' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt2_inv_mul_sqrt2_inv :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  rw [← sq, inv_pow, sqrt2_sq_c']

/-- Maximally entangled reference-input state
$\lvert \Omega \rangle = \frac{1}{\sqrt{2}}(\lvert \uparrow\uparrow \rangle +
\lvert \downarrow\downarrow \rangle)$ on $\mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}$. -/
def bellMaxEntangled : Fin 2 × Fin 2 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp ketUp + tensorKet ketDown ketDown)

/-- Definitional expansion of `bellMaxEntangled`. -/
theorem bellMaxEntangled_def :
    bellMaxEntangled =
      ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp ketUp + tensorKet ketDown ketDown) := by rfl

/-- Entrywise evaluation of `bellMaxEntangled`. -/
@[simp, grind =]
theorem bellMaxEntangled_apply (p : Fin 2 × Fin 2) :
    bellMaxEntangled p = if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [bellMaxEntangled_def]

/-- `bellMaxEntangled` is a unit vector: $\langle \Omega \mid \Omega \rangle = 1$. -/
theorem dotProduct_star_bellMaxEntangled :
    star bellMaxEntangled ⬝ᵥ bellMaxEntangled = 1 := by
  simp only [dotProduct, Pi.star_apply, bellMaxEntangled_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- The Choi–Jamiołkowski operator $J(\Phi) = \frac{1}{d_{\mathrm{in}}} \sum_{i,j}
\lvert i \rangle\langle j \rvert \otimes \Phi(\lvert i \rangle\langle j \rvert)$ of a linear map
$\Phi : M_{d_{\mathrm{in}}}(\mathbb{C}) \to M_{d_{\mathrm{out}}}(\mathbb{C})$. -/
def choiState {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn]
    (Φ : Matrix dIn dIn ℂ →ₗ[ℂ] Matrix dOut dOut ℂ) :
    Matrix (dIn × dOut) (dIn × dOut) ℂ :=
  (Fintype.card dIn : ℂ)⁻¹ • Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Definitional expansion of `choiState`. -/
theorem choiState_def {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn]
    (Φ : Matrix dIn dIn ℂ →ₗ[ℂ] Matrix dOut dOut ℂ) :
    choiState Φ =
      (Fintype.card dIn : ℂ)⁻¹ • Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by
  rfl

/-- Entrywise evaluation of `choiState`. -/
@[simp, grind =]
theorem choiState_apply {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn]
    (Φ : Matrix dIn dIn ℂ →ₗ[ℂ] Matrix dOut dOut ℂ) (p q : dIn × dOut) :
    choiState Φ p q = (Fintype.card dIn : ℂ)⁻¹ * Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by
  rfl

/-- General Choi–Jamiołkowski identity $J(\Phi) = (\mathrm{id}_{\mathrm{in}} \otimes \Phi)
(\lvert \Omega_{d_{\mathrm{in}}} \rangle\langle \Omega_{d_{\mathrm{in}}} \rvert)$. -/
theorem choiState_eq_idTensorMap {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn]
    (Φ : Matrix dIn dIn ℂ →ₗ[ℂ] Matrix dOut dOut ℂ) :
    let ω : dIn × dIn → ℂ :=
      fun p ↦ if p.1 = p.2 then (Real.sqrt (Fintype.card dIn) : ℂ)⁻¹ else 0
    choiState Φ = Matrix.idTensorMap dIn Φ (ketBra ω ω) := by
  intro ω
  ext ⟨i, a⟩ ⟨j, b⟩
  have hsub : (ketBra ω ω).submatrix (i, ·) (j, ·) =
      (Fintype.card dIn : ℂ)⁻¹ • Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [Matrix.submatrix_apply, ketBra_apply, ω, Matrix.smul_apply, Matrix.single,
      smul_eq_mul]
    by_cases hri : i = r <;> by_cases hsj : j = s
    · subst hri; subst hsj
      have hsq : ((Real.sqrt (Fintype.card dIn) : ℂ)⁻¹) *
          ((Real.sqrt (Fintype.card dIn) : ℂ)⁻¹) = (Fintype.card dIn : ℂ)⁻¹ := by
        rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      simp [hsq]
    · simp [hri, hsj]
    · simp [hri, hsj]
    · simp [hri, hsj]
  rw [choiState_apply, Matrix.idTensorMap_apply, hsub, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- For a qubit-input map $\Phi$, `choiState Φ` equals
`Matrix.idTensorMap (Fin 2) Φ (ketBra bellMaxEntangled bellMaxEntangled)`. -/
theorem choiState_fin_two_eq_idTensorMap {dOut : Type*}
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix dOut dOut ℂ) :
    choiState Φ = Matrix.idTensorMap (Fin 2) Φ (ketBra bellMaxEntangled bellMaxEntangled) := by
  have hω : (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (Real.sqrt (Fintype.card (Fin 2)) : ℂ)⁻¹
      else 0) = bellMaxEntangled := by
    ext p
    simp [bellMaxEntangled_apply]
  simpa only [hω] using choiState_eq_idTensorMap Φ

/-- Tensor amplification `Matrix.idTensorMap K Φ` of a quantum channel is a quantum channel. -/
theorem isQuantumChannel_idTensorMap {K dIn dOut : Type*} [Fintype K] [Fintype dIn]
    [Fintype dOut] {Φ : Matrix dIn dIn ℂ →ₗ[ℂ] Matrix dOut dOut ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    Matrix.IsQuantumChannel (Matrix.idTensorMap K Φ) :=
  ⟨IsCompletelyPositiveMap.idTensorMap K hΦ.isCompletelyPositiveMap,
    hΦ.isTracePreservingMap.idTensorMap⟩

/-- Any unit vector `v : m → ℂ` induces a pure, idempotent density matrix `ketBra v v`. -/
theorem isDensityMatrix_ketBra_of_dotProduct_eq_one {m : Type*} [Fintype m]
    {v : m → ℂ} (hv : star v ⬝ᵥ v = 1) : (ketBra v v).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · simpa only [ketBra_def] using Matrix.posSemidef_vecMulVec_self_star v
  · simpa only [Matrix.trace, Matrix.diag_apply, ketBra_apply, dotProduct, Pi.star_apply,
      mul_comm (v _)] using hv

/-- Outer product `ketBra v v` of a unit vector is idempotent (`(ketBra v v)^2 = ketBra v v`). -/
theorem ketBra_mul_ketBra_self_of_dotProduct_eq_one {m : Type*} [Fintype m]
    {v : m → ℂ} (hv : star v ⬝ᵥ v = 1) : ketBra v v * ketBra v v = ketBra v v := by
  ext i j
  calc (ketBra v v * ketBra v v) i j
      = ∑ k : m, (v i * star (v k)) * (v k * star (v j)) := by
          simp only [Matrix.mul_apply, ketBra_apply]
    _ = v i * (∑ k : m, star (v k) * v k) * star (v j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    _ = v i * star (v j) := by
          have h : (∑ k : m, star (v k) * v k) = 1 := by simpa [dotProduct] using hv
          rw [h, mul_one]
    _ = ketBra v v i j := (ketBra_apply v v i j).symm

/-- The Choi state of any quantum channel on a nonempty input space is a density matrix. -/
theorem isDensityMatrix_choiState {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn]
    [Nonempty dIn] [Fintype dOut] {Φ : Matrix dIn dIn ℂ →ₗ[ℂ] Matrix dOut dOut ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) : (choiState Φ).IsDensityMatrix := by
  let ω : dIn × dIn → ℂ :=
    fun p ↦ if p.1 = p.2 then (Real.sqrt (Fintype.card dIn) : ℂ)⁻¹ else 0
  have hω_norm : star ω ⬝ᵥ ω = 1 := by
    have hcard : (Fintype.card dIn : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsq : ((Real.sqrt (Fintype.card dIn) : ℂ)⁻¹) *
        ((Real.sqrt (Fintype.card dIn) : ℂ)⁻¹) = (Fintype.card dIn : ℂ)⁻¹ := by
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, ω]
    calc (∑ i : dIn, ∑ j : dIn,
            star (if i = j then (Real.sqrt (Fintype.card dIn) : ℂ)⁻¹ else 0) *
              (if i = j then (Real.sqrt (Fintype.card dIn) : ℂ)⁻¹ else 0))
        = ∑ i : dIn, (Fintype.card dIn : ℂ)⁻¹ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [hsq]
            · intro j _ hij; simp [hij.symm]
            · simp
      _ = (Fintype.card dIn : ℂ) * (Fintype.card dIn : ℂ)⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hcard
  have hdmω : (ketBra ω ω).IsDensityMatrix := isDensityMatrix_ketBra_of_dotProduct_eq_one hω_norm
  rw [choiState_eq_idTensorMap Φ]
  exact (isQuantumChannel_idTensorMap hΦ).isDensityMatrix hdmω

/-- Base-$2$ von Neumann entropy $S(\rho) / \ln 2$ measured in ebits. -/
def vonNeumannEntropyBits {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) : ℝ :=
  ρ.vonNeumannEntropy / Real.log 2

/-- Definitional expansion of `vonNeumannEntropyBits`. -/
theorem vonNeumannEntropyBits_def {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) :
    vonNeumannEntropyBits ρ = ρ.vonNeumannEntropy / Real.log 2 := by rfl

/-- The zero matrix has zero bit-entropy. -/
@[simp]
theorem vonNeumannEntropyBits_zero {m : Type*} [Fintype m] [DecidableEq m] :
    vonNeumannEntropyBits (0 : Matrix m m ℂ) = 0 := by
  simp [vonNeumannEntropyBits_def, Matrix.vonNeumannEntropy_zero]

/-- The identity matrix has zero bit-entropy. -/
@[simp]
theorem vonNeumannEntropyBits_one {m : Type*} [Fintype m] [DecidableEq m] :
    vonNeumannEntropyBits (1 : Matrix m m ℂ) = 0 := by
  simp [vonNeumannEntropyBits_def, Matrix.vonNeumannEntropy_one]

/-- The maximally mixed state `(card m)⁻¹ • 1` has bit-entropy `log (card m) / log 2`. -/
theorem vonNeumannEntropyBits_inv_card_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] :
    vonNeumannEntropyBits ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)) =
      Real.log (Fintype.card m) / Real.log 2 := by
  rw [vonNeumannEntropyBits_def, Matrix.vonNeumannEntropy_inv_card_smul_one]

/-- The maximally mixed qubit state `(2⁻¹ : ℝ) • 1` has bit-entropy `1` ebit. -/
@[simp]
theorem vonNeumannEntropyBits_inv_card_smul_one_fin_two :
    vonNeumannEntropyBits ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcard : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp
  rw [hcard, vonNeumannEntropyBits_inv_card_smul_one, Fintype.card_fin]
  norm_num [div_self hlog2]

/-- Bit-entropy is invariant under conjugation by an isometry $W$ ($W^\dagger W = I$). -/
theorem vonNeumannEntropyBits_conj_of_conjTranspose_mul_self {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    (ρ : Matrix m m ℂ) :
    vonNeumannEntropyBits (W * ρ * Wᴴ) = vonNeumannEntropyBits ρ := by
  rw [vonNeumannEntropyBits_def, vonNeumannEntropyBits_def,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW ρ]

/-- A pure density matrix `ketBra v v` (`star v ⬝ᵥ v = 1`) has zero von Neumann entropy. -/
theorem vonNeumannEntropy_ketBra_of_dotProduct_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {v : m → ℂ} (hv : star v ⬝ᵥ v = 1) : (ketBra v v).vonNeumannEntropy = 0 := by
  let U : Matrix m Unit ℂ := Matrix.of fun i _ ↦ v i
  have hU : Uᴴ * U = 1 := by
    ext _ _
    simpa only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_unique, Matrix.one_apply_eq, dotProduct, Pi.star_apply, Finset.univ_unique,
      Finset.sum_singleton] using hv
  have hconj : ketBra v v = U * (1 : Matrix Unit Unit ℂ) * Uᴴ := by
    ext i j
    simp [U, ketBra_apply, Matrix.mul_apply]
  rw [hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hU,
    Matrix.vonNeumannEntropy_one]

/-- A pure density matrix `ketBra v v` (`star v ⬝ᵥ v = 1`) has zero bit-entropy. -/
theorem vonNeumannEntropyBits_ketBra_of_dotProduct_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {v : m → ℂ} (hv : star v ⬝ᵥ v = 1) : vonNeumannEntropyBits (ketBra v v) = 0 := by
  rw [vonNeumannEntropyBits_def, vonNeumannEntropy_ketBra_of_dotProduct_eq_one hv, zero_div]

/-- The bit-entropy of any density matrix is nonnegative. -/
theorem vonNeumannEntropyBits_nonneg_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : 0 ≤ vonNeumannEntropyBits ρ := by
  rw [vonNeumannEntropyBits_def]
  exact div_nonneg hρ.vonNeumannEntropy_nonneg (Real.log_pos (by norm_num)).le

/-- The bit-entropy of any density matrix is at most $\log_2(\dim)$. -/
theorem vonNeumannEntropyBits_le_log_two_card {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    vonNeumannEntropyBits ρ ≤ Real.log (Fintype.card m) / Real.log 2 := by
  rw [vonNeumannEntropyBits_def]
  exact div_le_div_of_nonneg_right hρ.vonNeumannEntropy_le_log_card
    (Real.log_pos (by norm_num)).le

/-- The bit-entropy of any single-qubit density matrix is at most $1$ ebit. -/
theorem vonNeumannEntropyBits_le_one_of_isDensityMatrix {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : σ.IsDensityMatrix) : vonNeumannEntropyBits σ ≤ 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hle := vonNeumannEntropyBits_le_log_two_card hσ
  rw [Fintype.card_fin, Nat.cast_ofNat, div_self hlog2] at hle
  exact hle

end ChoiAndBits

section BellSubspace

/-- The two-dimensional Bell subspace $\mathcal{S} = \mathrm{span}\{\lvert \Psi^- \rangle,
\lvert \Psi^+ \rangle\} \subset \mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}$. -/
def bellSubspace : Submodule ℂ (Fin 2 × Fin 2 → ℂ) :=
  Submodule.span ℂ {bellSinglet, bellTripletZero}

/-- Definitional expansion of `bellSubspace`. -/
theorem bellSubspace_def :
    bellSubspace = Submodule.span ℂ {bellSinglet, bellTripletZero} := by rfl

/-- Normalization of the singlet vector: $\langle \Psi^- \mid \Psi^- \rangle = 1$. -/
theorem dotProduct_star_bellSinglet_self : star bellSinglet ⬝ᵥ bellSinglet = 1 := by
  simp only [dotProduct, Pi.star_apply, bellSinglet_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Normalization of the $m = 0$ Bell triplet vector: $\langle \Psi^+ \mid \Psi^+ \rangle = 1$. -/
theorem dotProduct_star_bellTripletZero_self : star bellTripletZero ⬝ᵥ bellTripletZero = 1 := by
  simp only [dotProduct, Pi.star_apply, bellTripletZero_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Orthogonality of the Bell states: $\langle \Psi^- \mid \Psi^+ \rangle = 0$. -/
theorem dotProduct_star_bellSinglet_bellTripletZero :
    star bellSinglet ⬝ᵥ bellTripletZero = 0 := by
  simp only [dotProduct, Pi.star_apply, bellSinglet_apply, bellTripletZero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Orthogonality of the Bell states: $\langle \Psi^+ \mid \Psi^- \rangle = 0$. -/
theorem dotProduct_star_bellTripletZero_bellSinglet :
    star bellTripletZero ⬝ᵥ bellSinglet = 0 := by
  simp only [dotProduct, Pi.star_apply, bellSinglet_apply, bellTripletZero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Action of the virtual isometry $V$ on any qubit vector $\xi$:
$V \xi = \xi_0 \lvert \Psi^- \rangle + \xi_1 \lvert \Psi^+ \rangle$. -/
theorem virtualIsometry_mulVec (ξ : Fin 2 → ℂ) :
    virtualIsometry *ᵥ ξ = ξ 0 • bellSinglet + ξ 1 • bellTripletZero := by
  rw [virtualIsometry_def]
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ketBra_apply] <;> ring

/-- $V \lvert \uparrow \rangle = \lvert \Psi^- \rangle$. -/
@[simp]
theorem virtualIsometry_mulVec_ketUp : virtualIsometry *ᵥ ketUp = bellSinglet := by
  simp [virtualIsometry_mulVec]

/-- $V \lvert \downarrow \rangle = \lvert \Psi^+ \rangle$. -/
@[simp]
theorem virtualIsometry_mulVec_ketDown : virtualIsometry *ᵥ ketDown = bellTripletZero := by
  simp [virtualIsometry_mulVec]

/-- $V$ preserves the standard Hermitian inner product:
$\langle V\xi \mid V\eta \rangle = \langle \xi \mid \eta \rangle$. -/
theorem virtualIsometry_preserves_dotProduct (ξ η : Fin 2 → ℂ) :
    star (virtualIsometry *ᵥ ξ) ⬝ᵥ (virtualIsometry *ᵥ η) = star ξ ⬝ᵥ η := by
  calc star (virtualIsometry *ᵥ ξ) ⬝ᵥ (virtualIsometry *ᵥ η)
      = (star ξ ᵥ* virtualIsometryᴴ) ⬝ᵥ (virtualIsometry *ᵥ η) := by
          rw [Matrix.star_mulVec]
    _ = star ξ ⬝ᵥ (virtualIsometryᴴ *ᵥ (virtualIsometry *ᵥ η)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = star ξ ⬝ᵥ ((virtualIsometryᴴ * virtualIsometry) *ᵥ η) := by
          rw [Matrix.mulVec_mulVec]
    _ = star ξ ⬝ᵥ η := by
          rw [virtualIsometry_conjTranspose_mul_self, Matrix.one_mulVec]

/-- For every $\xi : \mathrm{Fin}\,2 \to \mathbb{C}$, $V\xi \in \mathcal{S}$. -/
theorem virtualIsometry_mulVec_mem_bellSubspace (ξ : Fin 2 → ℂ) :
    virtualIsometry *ᵥ ξ ∈ bellSubspace := by
  rw [virtualIsometry_mulVec, bellSubspace_def]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Computational-basis membership characterization of the Bell subspace $\mathcal{S}$:
$\psi \in \mathcal{S} \iff \psi(0, 0) = 0 \land \psi(1, 1) = 0$. -/
@[simp, grind =]
theorem mem_bellSubspace_iff (ψ : Fin 2 × Fin 2 → ℂ) :
    ψ ∈ bellSubspace ↔ ψ (0, 0) = 0 ∧ ψ (1, 1) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h00, h11⟩ ↦ ?_⟩
  · rw [bellSubspace_def] at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ hx hy => exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
    | smul c _ _ hx => exact ⟨by simp [hx.1], by simp [hx.2]⟩
  · have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
    let ξ : Fin 2 → ℂ := fun i ↦ if i = 0 then (Real.sqrt 2 : ℂ) * 2⁻¹ * (ψ (0, 1) - ψ (1, 0))
      else (Real.sqrt 2 : ℂ) * 2⁻¹ * (ψ (0, 1) + ψ (1, 0))
    have hV : virtualIsometry *ᵥ ξ = ψ := by
      rw [virtualIsometry_mulVec]
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · simp [h00]
      · simp [ξ]; field_simp [hsqrt2]; ring
      · simp [ξ]; field_simp [hsqrt2]; ring
      · simp [h11]
    rw [← hV]
    exact virtualIsometry_mulVec_mem_bellSubspace ξ

/-- Every vector in $\mathcal{S}$ is in the image of $V$. -/
theorem exists_virtualIsometry_mulVec_eq_of_mem_bellSubspace {ψ : Fin 2 × Fin 2 → ℂ}
    (hψ : ψ ∈ bellSubspace) : ∃ ξ : Fin 2 → ℂ, virtualIsometry *ᵥ ξ = ψ := by
  rw [mem_bellSubspace_iff] at hψ
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  refine ⟨fun i ↦ if i = 0 then (Real.sqrt 2 : ℂ) * 2⁻¹ * (ψ (0, 1) - ψ (1, 0))
    else (Real.sqrt 2 : ℂ) * 2⁻¹ * (ψ (0, 1) + ψ (1, 0)), ?_⟩
  rw [virtualIsometry_mulVec]
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · simp [hψ.1]
  · simp; field_simp [hsqrt2]; ring
  · simp; field_simp [hsqrt2]; ring
  · simp [hψ.2]

/-- The image of $V$ is precisely the Bell subspace $\mathcal{S}$. -/
theorem range_mulVecLin_virtualIsometry :
    LinearMap.range virtualIsometry.mulVecLin = bellSubspace := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    exact virtualIsometry_mulVec_mem_bellSubspace ξ
  · intro ψ hψ
    exact exists_virtualIsometry_mulVec_eq_of_mem_bellSubspace hψ

/-- `{bellSinglet, bellTripletZero}` is linearly independent over `ℂ`. -/
theorem linearIndependent_bellPair :
    LinearIndependent ℂ (![bellSinglet, bellTripletZero] : Fin 2 → (Fin 2 × Fin 2 → ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h01 := congrFun hc (0, 1)
  have h10 := congrFun hc (1, 0)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, bellSinglet_apply, bellTripletZero_apply, Pi.zero_apply,
    Prod.mk.injEq, Fin.isValue] at h01 h10
  norm_num at h01 h10
  have hsqrt2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by norm_cast; positivity)
  have hc0 : c 0 = 0 := by
    have hdiff : c 0 * (Real.sqrt 2 : ℂ)⁻¹ - c 0 * -(Real.sqrt 2 : ℂ)⁻¹ = 0 := by
      linear_combination h01 - h10
    have hmul : (2 * c 0) * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by linear_combination hdiff
    rcases mul_eq_zero.mp hmul with h2 | hzero
    · linear_combination (2⁻¹ : ℂ) * h2
    · exact absurd hzero hsqrt2
  have hc1 : c 1 = 0 := by
    have hsum : c 1 * (Real.sqrt 2 : ℂ)⁻¹ + c 1 * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
      linear_combination h01 + h10
    have hmul : (2 * c 1) * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by linear_combination hsum
    rcases mul_eq_zero.mp hmul with h2 | hzero
    · linear_combination (2⁻¹ : ℂ) * h2
    · exact absurd hzero hsqrt2
  fin_cases i
  · exact hc0
  · exact hc1

/-- The Bell subspace $\mathcal{S}$ has complex dimension $2$. -/
theorem finrank_bellSubspace : Module.finrank ℂ bellSubspace = 2 := by
  have hspan : Submodule.span ℂ (Set.range
      (![bellSinglet, bellTripletZero] : Fin 2 → (Fin 2 × Fin 2 → ℂ))) = bellSubspace := by
    rw [bellSubspace_def]
    congr 1
    ext ψ
    simp [or_comm]
  rw [← hspan, finrank_span_eq_card linearIndependent_bellPair, Fintype.card_fin]

/-- $V V^\dagger$ is the orthogonal projector onto `bellSubspace`. -/
theorem virtualIsometry_mul_conjTranspose_mulVec_eq_self_iff (ψ : Fin 2 × Fin 2 → ℂ) :
    (virtualIsometry * virtualIsometryᴴ) *ᵥ ψ = ψ ↔ ψ ∈ bellSubspace := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← Matrix.mulVec_mulVec]
    exact virtualIsometry_mulVec_mem_bellSubspace (virtualIsometryᴴ *ᵥ ψ)
  · obtain ⟨ξ, rfl⟩ := exists_virtualIsometry_mulVec_eq_of_mem_bellSubspace h
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, virtualIsometry_conjTranspose_mul_self,
      Matrix.mul_one]

end BellSubspace

/-! ### Part 2: Theorem 4.1 -/

section Theorem41

/-- Pure Choi vector $\lvert \Psi_{\mathrm{Choi}} \rangle = \frac{1}{\sqrt{2}}
(\lvert \uparrow \rangle_R \otimes \lvert \Psi^- \rangle_B +
\lvert \downarrow \rangle_R \otimes \lvert \Psi^+ \rangle_B)$ of the encoding channel. -/
def choiPureVector : Fin 2 × (Fin 2 × Fin 2) → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp bellSinglet + tensorKet ketDown bellTripletZero)

/-- Definitional expansion of `choiPureVector`. -/
theorem choiPureVector_def :
    choiPureVector =
      ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp bellSinglet + tensorKet ketDown bellTripletZero) :=
  by rfl

/-- Entrywise evaluation of `choiPureVector`. -/
@[simp, grind =]
theorem choiPureVector_apply (p : Fin 2 × (Fin 2 × Fin 2)) :
    choiPureVector p =
      (Real.sqrt 2 : ℂ)⁻¹ *
        (ketUp p.1 * bellSinglet p.2 + ketDown p.1 * bellTripletZero p.2) := by
  rw [choiPureVector_def, Pi.smul_apply, Pi.add_apply, tensorKet_def, tensorKet_def, smul_eq_mul]

/-- Normalization of `choiPureVector`: $\langle \Psi_{\mathrm{Choi}} \mid \Psi_{\mathrm{Choi}}
\rangle = 1$. -/
theorem dotProduct_star_choiPureVector : star choiPureVector ⬝ᵥ choiPureVector = 1 := by
  simp only [dotProduct, Pi.star_apply, choiPureVector_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, ketUp_apply, ketDown_apply, bellSinglet_apply, bellTripletZero_apply]
  norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Explicit Kronecker expansion of $J(\mathcal{E}_H^*)$. -/
theorem choiState_akltEncodingChannel_kronecker :
    choiState akltEncodingChannel =
      (2⁻¹ : ℂ) •
        ((ketBra ketUp ketUp) ⊗ₖ (ketBra bellSinglet bellSinglet) +
          (ketBra ketUp ketDown) ⊗ₖ (ketBra bellSinglet bellTripletZero) +
          (ketBra ketDown ketUp) ⊗ₖ (ketBra bellTripletZero bellSinglet) +
          (ketBra ketDown ketDown) ⊗ₖ (ketBra bellTripletZero bellTripletZero)) := by
  ext ⟨i, ⟨a, b⟩⟩ ⟨j, ⟨c, d⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [choiState_apply, akltEncodingChannel_apply, virtualIsometry_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]

/-- Pure-state Choi representation of the AKLT encoding channel:
$J(\mathcal{E}_H^*) = \lvert \Psi_{\mathrm{Choi}} \rangle\langle \Psi_{\mathrm{Choi}} \rvert$. -/
theorem choiState_akltEncodingChannel :
    choiState akltEncodingChannel = ketBra choiPureVector choiPureVector := by
  rw [choiState_akltEncodingChannel_kronecker]
  ext ⟨i, ⟨a, b⟩⟩ ⟨j, ⟨c, d⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ketBra_apply, choiPureVector_apply] <;>
    norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- $J(\mathcal{E}_H^*)$ is a density matrix. -/
theorem isDensityMatrix_choiState_akltEncodingChannel :
    (choiState akltEncodingChannel).IsDensityMatrix :=
  isDensityMatrix_choiState isQuantumChannel_akltEncodingChannel

/-- $J(\mathcal{E}_H^*)$ is a rank-$1$ projector ($J(\mathcal{E}_H^*)^2 = J(\mathcal{E}_H^*)$),
hence a pure state. -/
theorem choiState_akltEncodingChannel_mul_self :
    choiState akltEncodingChannel * choiState akltEncodingChannel =
      choiState akltEncodingChannel := by
  rw [choiState_akltEncodingChannel]
  exact ketBra_mul_ketBra_self_of_dotProduct_eq_one dotProduct_star_choiPureVector

/-- $J(\mathcal{E}_H^*)$ has zero von Neumann entropy (pure bipartite state). -/
theorem vonNeumannEntropy_choiState_akltEncodingChannel :
    (choiState akltEncodingChannel).vonNeumannEntropy = 0 := by
  rw [choiState_akltEncodingChannel]
  exact vonNeumannEntropy_ketBra_of_dotProduct_eq_one dotProduct_star_choiPureVector

/-- $J(\mathcal{E}_H^*)$ has zero bit-entropy. -/
theorem vonNeumannEntropyBits_choiState_akltEncodingChannel :
    vonNeumannEntropyBits (choiState akltEncodingChannel) = 0 := by
  rw [vonNeumannEntropyBits_def, vonNeumannEntropy_choiState_akltEncodingChannel, zero_div]

/-- Reference reduced state $\rho_R = \mathrm{Tr}_B J(\mathcal{E}_H^*) = \frac{1}{2} I_2$. -/
theorem choiReducedRef_eq :
    Matrix.partialTraceRight (choiState akltEncodingChannel) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [Matrix.partialTraceRight_apply, choiState_akltEncodingChannel]
  fin_cases i <;> fin_cases j <;>
    simp [ketBra_apply, choiPureVector_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Spectral ket-bra form of $\rho_R$:
$\rho_R = \frac{1}{2}(\lvert \uparrow \rangle\langle \uparrow \rvert +
\lvert \downarrow \rangle\langle \downarrow \rvert)$. -/
theorem choiReducedRef_eq_ketBra :
    Matrix.partialTraceRight (choiState akltEncodingChannel) =
      (2⁻¹ : ℂ) • (ketBra ketUp ketUp + ketBra ketDown ketDown) := by
  rw [choiReducedRef_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ketBra_apply]

/-- $\rho_R$ is a density matrix. -/
theorem isDensityMatrix_choiReducedRef :
    (Matrix.partialTraceRight (choiState akltEncodingChannel)).IsDensityMatrix := by
  rw [choiReducedRef_eq]
  have hcard : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hcard]
  exact Matrix.isDensityMatrix_inv_card_smul_one

/-- $\rho_R$ has von Neumann entropy $\ln 2$. -/
theorem vonNeumannEntropy_choiReducedRef :
    (Matrix.partialTraceRight (choiState akltEncodingChannel)).vonNeumannEntropy =
      Real.log 2 := by
  rw [choiReducedRef_eq]
  have hcard : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hcard, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin, Nat.cast_ofNat]

/-- Reference reduced-state entropy: $S(\rho_R) = 1$ ebit. -/
theorem vonNeumannEntropyBits_choiReducedRef :
    vonNeumannEntropyBits (Matrix.partialTraceRight (choiState akltEncodingChannel)) = 1 := by
  rw [choiReducedRef_eq, vonNeumannEntropyBits_inv_card_smul_one_fin_two]

/-- Output reduced state $\rho_B = \mathrm{Tr}_R J(\mathcal{E}_H^*)$ in the Bell basis:
$\rho_B = \frac{1}{2}(\lvert \Psi^- \rangle\langle \Psi^- \rvert +
\lvert \Psi^+ \rangle\langle \Psi^+ \rvert)$. -/
theorem choiReducedOut_eq_bell :
    Matrix.partialTraceLeft (choiState akltEncodingChannel) =
      (2⁻¹ : ℂ) • (ketBra bellSinglet bellSinglet + ketBra bellTripletZero bellTripletZero) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.partialTraceLeft_apply, choiState_akltEncodingChannel]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ketBra_apply, choiPureVector_apply, Fin.sum_univ_two] <;>
    norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Output reduced state $\rho_B$ in the computational basis:
$\rho_B = \frac{1}{2}(\lvert \uparrow\downarrow \rangle\langle \uparrow\downarrow \rvert +
\lvert \downarrow\uparrow \rangle\langle \downarrow\uparrow \rvert)$. -/
theorem choiReducedOut_eq_compBasis :
    Matrix.partialTraceLeft (choiState akltEncodingChannel) =
      (2⁻¹ : ℂ) •
        (ketBra (tensorKet ketUp ketDown) (tensorKet ketUp ketDown) +
          ketBra (tensorKet ketDown ketUp) (tensorKet ketDown ketUp)) := by
  rw [choiReducedOut_eq_bell]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ketBra_apply, bellSinglet_apply, bellTripletZero_apply] <;>
    norm_num [sqrt2_inv_mul_sqrt2_inv]

/-- Output reduced state $\rho_B$ as the image of the maximally mixed qubit state:
$\rho_B = \mathcal{E}_H^*(\tfrac{1}{2} I_2) = V (\tfrac{1}{2} I_2) V^\dagger$. -/
theorem choiReducedOut_eq_akltEncodingChannel :
    Matrix.partialTraceLeft (choiState akltEncodingChannel) =
      akltEncodingChannel ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [choiReducedOut_eq_bell, akltEncodingChannel_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, virtualIsometry_mul_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

/-- Explicit diagonal matrix representation of $\rho_B$ in the computational basis. -/
theorem choiReducedOut_eq_diagonal :
    Matrix.partialTraceLeft (choiState akltEncodingChannel) =
      Matrix.diagonal
        (fun p : Fin 2 × Fin 2 ↦ if p = (0, 1) ∨ p = (1, 0) then (2⁻¹ : ℂ) else 0) := by
  rw [choiReducedOut_eq_compBasis]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ketBra_apply]

/-- $\rho_B$ is a density matrix. -/
theorem isDensityMatrix_choiReducedOut :
    (Matrix.partialTraceLeft (choiState akltEncodingChannel)).IsDensityMatrix := by
  rw [choiReducedOut_eq_akltEncodingChannel]
  have hdm : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    have hcard : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
    rw [hcard]
    exact Matrix.isDensityMatrix_inv_card_smul_one
  exact isQuantumChannel_akltEncodingChannel.isDensityMatrix hdm

/-- $\rho_B$ has von Neumann entropy $\ln 2$. -/
theorem vonNeumannEntropy_choiReducedOut :
    (Matrix.partialTraceLeft (choiState akltEncodingChannel)).vonNeumannEntropy = Real.log 2 := by
  rw [choiReducedOut_eq_akltEncodingChannel, akltEncodingChannel_apply,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
      virtualIsometry_conjTranspose_mul_self]
  have hcard : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hcard, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin, Nat.cast_ofNat]

/-- Output reduced-state entropy: $S(\rho_B) = 1$ ebit. -/
theorem vonNeumannEntropyBits_choiReducedOut :
    vonNeumannEntropyBits (Matrix.partialTraceLeft (choiState akltEncodingChannel)) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [vonNeumannEntropyBits_def, vonNeumannEntropy_choiReducedOut, div_self hlog2]

/-- Any bipartite density matrix with a single-qubit reference subsystem has reference
entanglement entropy at most $1$ ebit. -/
theorem vonNeumannEntropyBits_partialTraceRight_le_one {dOut : Type*} [Fintype dOut]
    {Γ : Matrix (Fin 2 × dOut) (Fin 2 × dOut) ℂ} (hΓ : Γ.IsDensityMatrix) :
    vonNeumannEntropyBits (Matrix.partialTraceRight Γ) ≤ 1 := by
  have hred : (Matrix.partialTraceRight Γ).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨hΓ.posSemidef.partialTraceRight, (Matrix.trace_partialTraceRight Γ).trans hΓ.trace⟩
  exact vonNeumannEntropyBits_le_one_of_isDensityMatrix hred

/-- Any two-qubit density matrix supported on the Bell subspace $\mathcal{S}$ has bit-entropy at
most $1$ ebit. -/
theorem vonNeumannEntropyBits_le_one_of_supported_bellSubspace
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.IsDensityMatrix)
    (hsupp : (virtualIsometry * virtualIsometryᴴ) * σ *
      (virtualIsometry * virtualIsometryᴴ) = σ) :
    vonNeumannEntropyBits σ ≤ 1 := by
  let τ : Matrix (Fin 2) (Fin 2) ℂ := virtualIsometryᴴ * σ * virtualIsometry
  have hVτ : virtualIsometry * τ * virtualIsometryᴴ = σ := by
    calc virtualIsometry * τ * virtualIsometryᴴ
        = (virtualIsometry * virtualIsometryᴴ) * σ * (virtualIsometry * virtualIsometryᴴ) := by
            simp only [τ, Matrix.mul_assoc]
      _ = σ := hsupp
  have hτ : τ.IsDensityMatrix := by
    rw [← Matrix.isDensityMatrix_conj_iff_of_conjTranspose_mul_self
      virtualIsometry_conjTranspose_mul_self, hVτ]
    exact hσ
  rw [← hVτ, vonNeumannEntropyBits_conj_of_conjTranspose_mul_self
    virtualIsometry_conjTranspose_mul_self]
  exact vonNeumannEntropyBits_le_one_of_isDensityMatrix hτ

/-- Summary of the Choi state purity, reduced-state densities, and maximal entanglement entropy
$S(\rho_R) = S(\rho_B) = 1$ ebit. -/
theorem thm_entropy :
    choiState akltEncodingChannel = ketBra choiPureVector choiPureVector ∧
      (choiState akltEncodingChannel).IsDensityMatrix ∧
      choiState akltEncodingChannel * choiState akltEncodingChannel =
        choiState akltEncodingChannel ∧
      Matrix.partialTraceRight (choiState akltEncodingChannel) =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.partialTraceLeft (choiState akltEncodingChannel) =
        (2⁻¹ : ℂ) •
          (ketBra (tensorKet ketUp ketDown) (tensorKet ketUp ketDown) +
            ketBra (tensorKet ketDown ketUp) (tensorKet ketDown ketUp)) ∧
      vonNeumannEntropyBits (Matrix.partialTraceRight (choiState akltEncodingChannel)) = 1 ∧
      vonNeumannEntropyBits (Matrix.partialTraceLeft (choiState akltEncodingChannel)) = 1 :=
  ⟨choiState_akltEncodingChannel, isDensityMatrix_choiState_akltEncodingChannel,
    choiState_akltEncodingChannel_mul_self, choiReducedRef_eq, choiReducedOut_eq_compBasis,
    vonNeumannEntropyBits_choiReducedRef, vonNeumannEntropyBits_choiReducedOut⟩

end Theorem41

/-! ### Part 3: Remark 4.2 — Isometric Encoding, Coherent Information, and Decoding Reversal -/

section Remark42

/-- Isometric entropy preservation: $S(\mathcal{E}_H^*(\rho)) = S(\rho)$ for every qubit matrix
$\rho$. -/
theorem vonNeumannEntropy_akltEncodingChannel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (akltEncodingChannel ρ).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [akltEncodingChannel_apply]
  exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
    virtualIsometry_conjTranspose_mul_self ρ

/-- Isometric bit-entropy preservation: $S(\mathcal{E}_H^*(\rho)) = S(\rho)$ in ebits for every
qubit matrix $\rho$. -/
theorem vonNeumannEntropyBits_akltEncodingChannel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vonNeumannEntropyBits (akltEncodingChannel ρ) = vonNeumannEntropyBits ρ := by
  rw [vonNeumannEntropyBits_def, vonNeumannEntropyBits_def,
    vonNeumannEntropy_akltEncodingChannel]

/-- `akltEncodingChannel` preserves and reflects density matrices. -/
theorem isDensityMatrix_akltEncodingChannel_iff (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (akltEncodingChannel ρ).IsDensityMatrix ↔ ρ.IsDensityMatrix := by
  rw [akltEncodingChannel_apply]
  exact Matrix.isDensityMatrix_conj_iff_of_conjTranspose_mul_self
    virtualIsometry_conjTranspose_mul_self

/-- Every encoded operator $\mathcal{E}_H^*(\rho)$ maps vectors into `bellSubspace`. -/
theorem akltEncodingChannel_mulVec_mem_bellSubspace (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 × Fin 2 → ℂ) :
    (akltEncodingChannel ρ) *ᵥ v ∈ bellSubspace := by
  rw [akltEncodingChannel_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact virtualIsometry_mulVec_mem_bellSubspace _

/-- Coherent information of the Choi state of $\mathcal{E}_H^*$ equals $1$ ebit:
$S(\rho_B) - S(J(\mathcal{E}_H^*)) = 1$. -/
theorem coherentInfo_choiState_akltEncodingChannel :
    vonNeumannEntropyBits (Matrix.partialTraceLeft (choiState akltEncodingChannel)) -
      vonNeumannEntropyBits (choiState akltEncodingChannel) = 1 := by
  rw [vonNeumannEntropyBits_choiReducedOut, vonNeumannEntropyBits_choiState_akltEncodingChannel,
    sub_zero]

/-- Exact reversal on `bellSubspace`: $\mathcal{E}_H^*(\mathcal{E}_H(M)) = M$ if and only if
$M$ is supported on the Bell subspace projection $V V^\dagger$. -/
theorem akltEncodingChannel_akltHiddenExpectation_eq_self_iff
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    akltEncodingChannel (akltHiddenExpectation M) = M ↔
      (virtualIsometry * virtualIsometryᴴ) * M * (virtualIsometry * virtualIsometryᴴ) = M := by
  rw [akltEncodingChannel_comp_akltHiddenExpectation]

/-- $\mathcal{E}_H^* \circ \mathcal{E}_H$ acts as the identity on all encoded operators
$\mathcal{E}_H^*(\rho)$. -/
theorem akltEncodingChannel_akltHiddenExpectation_akltEncodingChannel
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEncodingChannel (akltHiddenExpectation (akltEncodingChannel ρ)) =
      akltEncodingChannel ρ := by
  rw [akltHiddenExpectation_akltEncodingChannel]

/-- On operators supported in `bellSubspace`, the decoding map $\mathcal{E}_H$ preserves trace and
von Neumann entropy (in both nats and bits). -/
theorem trace_and_vonNeumannEntropyBits_akltHiddenExpectation_of_supported
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hsupp : (virtualIsometry * virtualIsometryᴴ) * M *
      (virtualIsometry * virtualIsometryᴴ) = M) :
    (akltHiddenExpectation M).trace = M.trace ∧
      (akltHiddenExpectation M).vonNeumannEntropy = M.vonNeumannEntropy ∧
      vonNeumannEntropyBits (akltHiddenExpectation M) = vonNeumannEntropyBits M := by
  have hrev : akltEncodingChannel (akltHiddenExpectation M) = M :=
    (akltEncodingChannel_akltHiddenExpectation_eq_self_iff M).mpr hsupp
  have htr : (akltHiddenExpectation M).trace = M.trace := by
    calc (akltHiddenExpectation M).trace
        = (akltEncodingChannel (akltHiddenExpectation M)).trace :=
            (isQuantumChannel_akltEncodingChannel.isTracePreservingMap _).symm
      _ = M.trace := by rw [hrev]
  have hent : (akltHiddenExpectation M).vonNeumannEntropy = M.vonNeumannEntropy := by
    calc (akltHiddenExpectation M).vonNeumannEntropy
        = (akltEncodingChannel (akltHiddenExpectation M)).vonNeumannEntropy :=
            (vonNeumannEntropy_akltEncodingChannel _).symm
      _ = M.vonNeumannEntropy := by rw [hrev]
  exact ⟨htr, hent, by rw [vonNeumannEntropyBits_def, vonNeumannEntropyBits_def, hent]⟩

/-- Normalized Choi operator of the decoding transition expectation $\mathcal{E}_H$:
$(2 : \mathbb{C}) \cdot J(\mathcal{E}_H)$ is a pure Bell-entangled state with reduced bit-entropy
$1$ ebit on both subsystems (while $(J(\mathcal{E}_H)).\mathrm{trace} = 2^{-1}$ because
$\mathcal{E}_H$ is unital rather than trace-preserving on the full four-dimensional space). -/
theorem choiState_akltHiddenExpectation_normalized :
    let ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ :=
      ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet bellSinglet ketUp + tensorKet bellTripletZero ketDown)
    (choiState akltHiddenExpectation).trace = (2⁻¹ : ℂ) ∧
      (2 : ℂ) • choiState akltHiddenExpectation = ketBra ψ ψ ∧
      vonNeumannEntropyBits
          (Matrix.partialTraceLeft ((2 : ℂ) • choiState akltHiddenExpectation)) = 1 := by
  intro ψ
  have hchoi : (2 : ℂ) • choiState akltHiddenExpectation = ketBra ψ ψ := by
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases c <;> fin_cases d <;>
      fin_cases j <;>
      simp [ψ, choiState_apply, akltHiddenExpectation_apply, virtualIsometry_def,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.single,
        ketBra_apply] <;>
      norm_num [sqrt2_inv_mul_sqrt2_inv]
  have htr : (choiState akltHiddenExpectation).trace = (2⁻¹ : ℂ) := by
    have htr2 : ((2 : ℂ) • choiState akltHiddenExpectation).trace = 1 := by
      rw [hchoi, Matrix.trace]
      simp only [Matrix.diag_apply, ketBra_apply, ψ, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.smul_apply, Pi.add_apply, tensorKet_apply, smul_eq_mul, bellSinglet_apply,
        bellTripletZero_apply, ketUp_apply, ketDown_apply]
      norm_num [sqrt2_inv_mul_sqrt2_inv]
    rw [Matrix.trace_smul, smul_eq_mul] at htr2
    linear_combination (2⁻¹ : ℂ) * htr2
  have hleft : Matrix.partialTraceLeft ((2 : ℂ) • choiState akltHiddenExpectation) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hchoi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.partialTraceLeft_apply, ketBra_apply, ψ, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;>
      norm_num [sqrt2_inv_mul_sqrt2_inv]
  refine ⟨htr, hchoi, ?_⟩
  rw [hleft, vonNeumannEntropyBits_inv_card_smul_one_fin_two]

end Remark42

end Papers.arxiv_2512_18642
