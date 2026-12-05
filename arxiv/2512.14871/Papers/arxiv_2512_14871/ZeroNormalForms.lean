module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14871.SylvesterBlocks
public import Papers.arxiv_2512_14871.TransitionAndGeneric
public import Papers.arxiv_2512_14871.UnipotentGenerators

/-!
# Zero/±1 Eigenvalue Normal Forms `𝒦₀, 𝒪₀` and Sylvester Transition `Ψ`

Builds the zero-eigenvalue skew-symmetric normal form `skewZeroForm` (`𝒦₀`), the `±1`-eigenvalue
orthogonal normal form `orthZeroForm` (`𝒪₀ = ε exp(𝒦₀)`), the alternating-form block family
`stabw2B₀` (`B_r`), and the composite Sylvester transition matrix `stabw2Psi` (`Ψ = Ωᵀ S`),
proving the conjugation identities for `𝒦₀`, `𝒪₀`, the Gram matrix `(Ψ⁻¹)ᵀ Ψ⁻¹`, the quadratic
orthogonality transfer `uReindex0_conj_form`, and the tangent transfer `uReindex0_conj_tangent`
from Section 4.4 (`(4.32)–(4.42)`) of `arXiv:2512.14871v1` under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Multiplicity doubling `μ̃`, zero-eigenvalue normal forms `𝒦₀, 𝒪₀`, and form `B_r` -/

/-- Effective multiplicity `μ̃_r = 2 m_r` for even `α_r` and `m_r` for odd `α_r` (Theorem 2.5). -/
def tildeMu {N : ℕ} (α μ : Fin N → ℕ) (r : Fin N) : ℕ :=
  if Even (α r) then 2 * μ r else μ r

@[simp]
theorem tildeMu_of_even {N : ℕ} (α μ : Fin N → ℕ) {r : Fin N} (h : Even (α r)) :
    tildeMu α μ r = 2 * μ r := ite_eq_left h

@[simp]
theorem tildeMu_of_not_even {N : ℕ} (α μ : Fin N → ℕ) {r : Fin N} (h : ¬ Even (α r)) :
    tildeMu α μ r = μ r := ite_eq_right h

/-- Block dimension of `K̃_r`: `2 α_r` for even `α_r` (`K_{α_r}(0)`) and `α_r` for odd `α_r`
(`L_{α_r}`). -/
def zeroBlockDim (αr : ℕ) : ℕ :=
  if Even αr then 2 * αr else αr

@[simp]
theorem zeroBlockDim_of_even (αr : ℕ) (h : Even αr) : zeroBlockDim αr = 2 * αr := ite_eq_left h

@[simp]
theorem zeroBlockDim_of_not_even (αr : ℕ) (h : ¬ Even αr) : zeroBlockDim αr = αr := ite_eq_right h

/-- Intermediate dimension identity `∑ r, μ r * zeroBlockDim (α r) = ∑ r, tildeMu α μ r * α r`. -/
theorem zeroFormDim_mid_eq {N : ℕ} (α μ : Fin N → ℕ) :
    (sumDims fun r => μ r * zeroBlockDim (α r)) = sumDims fun r => tildeMu α μ r * α r := by
  simp only [sumDims_def]; refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : Even (α r) <;> simp [h]; ring

/-- Ambient dimension identity `∑ r, μ r * zeroBlockDim (α r) = ∑ r, α r * tildeMu α μ r`. -/
theorem zeroFormDim_eq {N : ℕ} (α μ : Fin N → ℕ) :
    (sumDims fun r => μ r * zeroBlockDim (α r)) = sumDims fun r => α r * tildeMu α μ r := by
  rw [zeroFormDim_mid_eq]; simp only [sumDims_def]
  exact Finset.sum_congr rfl fun r _ => Nat.mul_comm _ _

/-- Canonical nilpotent skew-symmetric block `K̃_r`: `K_{α_r}(0)` (`Even α_r`) or `L_{α_r}` (`Odd
α_r`). -/
noncomputable def skewZeroBlock (αr : ℕ) :
    Matrix (Fin (zeroBlockDim αr)) (Fin (zeroBlockDim αr)) ℂ :=
  if h : Even αr then
    (skewCanonicalPair αr 0).submatrix (finCongr (zeroBlockDim_of_even αr h))
      (finCongr (zeroBlockDim_of_even αr h))
  else
    (skewOddBlock αr).submatrix (finCongr (zeroBlockDim_of_not_even αr h))
      (finCongr (zeroBlockDim_of_not_even αr h))

theorem skewZeroBlock_def (αr : ℕ) :
    skewZeroBlock αr =
      if h : Even αr then
        (skewCanonicalPair αr 0).submatrix (finCongr (zeroBlockDim_of_even αr h))
          (finCongr (zeroBlockDim_of_even αr h))
      else
        (skewOddBlock αr).submatrix (finCongr (zeroBlockDim_of_not_even αr h))
          (finCongr (zeroBlockDim_of_not_even αr h)) := by rfl

theorem skewZeroBlock_even {αr : ℕ} (h : Even αr) :
    skewZeroBlock αr = (skewCanonicalPair αr 0).submatrix (finCongr (zeroBlockDim_of_even αr h))
      (finCongr (zeroBlockDim_of_even αr h)) := dite_eq_left h

theorem skewZeroBlock_odd {αr : ℕ} (h : ¬ Even αr) :
    skewZeroBlock αr = (skewOddBlock αr).submatrix (finCongr (zeroBlockDim_of_not_even αr h))
      (finCongr (zeroBlockDim_of_not_even αr h)) := dite_eq_right h

/-- Each `skewZeroBlock αr` is complex skew-symmetric. -/
theorem isSkewSymm_skewZeroBlock (αr : ℕ) : IsSkewSymm (skewZeroBlock αr) := by
  rw [isSkewSymm_iff]; by_cases h : Even αr
  · rw [skewZeroBlock_even h, Matrix.transpose_submatrix,
      (isSkewSymm_iff _).mp (isSkewSymm_skewCanonicalPair αr 0)]; ext; simp
  · rw [skewZeroBlock_odd h, Matrix.transpose_submatrix,
      (isSkewSymm_iff _).mp (isSkewSymm_skewOddBlock αr)]; ext; simp

/-- Canonical zero-eigenvalue skew-symmetric normal form `𝒦₀ = ⨁_r ⨁_{j=1}^{m_r} K̃_r`. -/
noncomputable def skewZeroForm {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
    if j = k then skewZeroBlock (α r) else 0

theorem skewZeroForm_def {N : ℕ} (α μ : Fin N → ℕ) :
    skewZeroForm α μ = blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
      if j = k then skewZeroBlock (α r) else 0 := by rfl

/-- Canonical `±1`-eigenvalue orthogonal normal form `𝒪₀ = ε exp(𝒦₀)` (`ε ∈ {-1, 1}`). -/
noncomputable def orthZeroForm {N : ℕ} (α μ : Fin N → ℕ) (ε : ℂ) :
    Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ :=
  ε • NormedSpace.exp (skewZeroForm α μ)

theorem orthZeroForm_def {N : ℕ} (α μ : Fin N → ℕ) (ε : ℂ) :
    orthZeroForm α μ ε = ε • NormedSpace.exp (skewZeroForm α μ) := by rfl

private abbrev ZDMat {N : ℕ} (μ d : Fin N → ℕ) :=
  Matrix (Fin (sumDims fun r => μ r * d r)) (Fin (sumDims fun r => μ r * d r)) ℂ

private def zdd {N : ℕ} (μ d : Fin N → ℕ) (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    ZDMat μ d :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) => if j = k then F r else 0

private theorem zdd_mul {N : ℕ} {μ d : Fin N → ℕ}
    (F G : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    zdd μ d F * zdd μ d G = zdd μ d (fun r => F r * G r) := by
  simp only [zdd, blockDiagFin_mul]; congr 1; funext r; rw [hBlockMatrix_mul]
  congr 1; funext j k; rw [Finset.sum_eq_single j] <;>
    [(by_cases h : j = k <;> simp [h]); (intro _ _ h; simp [h.symm]); simp]

private theorem zdd_T {N : ℕ} {μ d : Fin N → ℕ} (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    (zdd μ d F)ᵀ = zdd μ d (fun r => (F r)ᵀ) := by
  simp only [zdd, blockDiagFin_transpose]; congr 1; funext r; rw [hBlockMatrix_transpose]
  ext p q; obtain ⟨⟨j, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
  obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q
  by_cases h : j = k <;> [subst h; skip] <;> simp [*, Ne.symm]

private theorem zdd_one {N : ℕ} (μ d : Fin N → ℕ) : zdd μ d (fun _ => 1) = 1 := by
  simp only [zdd, hBlockMatrix_one, blockDiagFin_one]

private theorem zdd_smul {N : ℕ} (μ d : Fin N → ℕ) (c : ℂ)
    (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) : zdd μ d (fun r => c • F r) = c • zdd μ d F := by
  rw [zdd, zdd, blockDiagFin_smul]; congr 1; funext r; ext p q
  obtain ⟨⟨j, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
  obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q; by_cases h : j = k <;> simp [h]

private theorem zdd_neg {N : ℕ} (μ d : Fin N → ℕ) (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    -zdd μ d F = zdd μ d (fun r => -F r) := by
  rw [← neg_one_smul ℂ, ← zdd_smul]; exact congrArg (zdd μ d) (funext fun _ => neg_one_smul _ _)

private theorem exp_sub_eq0 {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix n n ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have hpow : ∀ k : ℕ, (A.submatrix e e) ^ k = (A ^ k).submatrix e e := fun k => by
    induction k with | zero => simp [Matrix.submatrix_one_equiv] | succ k ih =>
      rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]
  have hts : ∀ f : ℕ → Matrix n n ℂ, (∑' k, f k).submatrix e e = ∑' k, (f k).submatrix e e :=
    fun f => Function.LeftInverse.map_tsum f (g := Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm)
      (continuous_id.matrix_reindex e.symm e.symm) (g' := Matrix.reindexLinearEquiv ℂ ℂ e e)
      (continuous_id.matrix_reindex e e) (fun _ => by ext; simp)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]; dsimp only; rw [hts]
  exact tsum_congr fun k => by ext; simp [hpow]

/-- `skewZeroForm α μ` is complex skew-symmetric. -/
theorem isSkewSymm_skewZeroForm {N : ℕ} (α μ : Fin N → ℕ) : IsSkewSymm (skewZeroForm α μ) := by
  rw [isSkewSymm_iff]
  change (zdd μ (fun r => zeroBlockDim (α r)) _)ᵀ = -zdd μ (fun r => zeroBlockDim (α r)) _
  rw [zdd_T, zdd_neg]
  exact congrArg (zdd μ _) (funext fun r => (isSkewSymm_iff _).mp (isSkewSymm_skewZeroBlock (α r)))

/-- `orthZeroForm α μ ε` lies in `O_n(ℂ)` for `ε = 1` or `ε = -1`. -/
theorem orthZeroForm_mem_orthogonalGroup {N : ℕ} (α μ : Fin N → ℕ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    orthZeroForm α μ ε ∈
      Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ := by
  have hexp := exp_mem_orthogonalGroup_of_isSkewSymm (isSkewSymm_skewZeroForm α μ)
  rcases hε with rfl | rfl
  · simpa [orthZeroForm_def] using hexp
  · simpa [orthZeroForm_def, neg_one_smul] using
      neg_exp_mem_orthogonalGroup_of_isSkewSymm (isSkewSymm_skewZeroForm α μ)

/-- Elementary `2 × 2` symplectic block `[[0, -1], [1, 0]]` in `B_r` for even `α_r`. -/
def stabw2J2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -1
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1
    else 0

@[simp]
theorem stabw2J2_apply (i j : Fin 2) :
    stabw2J2 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1
      else 0 := by rfl

private theorem stabw2J2_transpose : stabw2J2ᵀ = -stabw2J2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem stabw2J2_mul_self : stabw2J2 * stabw2J2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal alternating-form coefficient `B_r` in Theorem 2.5(2): `⊕_{j=1}^{m_r} [[0,-1],[1,0]]`
when `α_r` is even, and `(-1)^{(α_r - 1)/2} I_{m_r}` when `α_r` is odd. -/
def stabw2B₀ {N : ℕ} (α μ : Fin N → ℕ) (r : Fin N) :
    Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ :=
  if h : Even (α r) then
    (hBlockMatrix fun (j k : Fin (μ r)) => if j = k then stabw2J2 else 0).submatrix
      (finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm]))
      (finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm]))
  else
    ((-1 : ℂ) ^ ((α r - 1) / 2)) • (1 : Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ)

theorem stabw2B₀_even {N : ℕ} (α μ : Fin N → ℕ) {r : Fin N} (h : Even (α r)) :
    stabw2B₀ α μ r =
      (hBlockMatrix fun (j k : Fin (μ r)) => if j = k then stabw2J2 else 0).submatrix
        (finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm]))
        (finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm])) := dite_eq_left h

theorem stabw2B₀_odd {N : ℕ} (α μ : Fin N → ℕ) {r : Fin N} (h : ¬ Even (α r)) :
    stabw2B₀ α μ r =
      ((-1 : ℂ) ^ ((α r - 1) / 2)) •
        (1 : Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ) := dite_eq_right h

/-- `stabw2B₀ α μ r` has unit determinant for every `r`. -/
theorem isUnit_det_stabw2B₀ {N : ℕ} (α μ : Fin N → ℕ) (r : Fin N) :
    IsUnit (stabw2B₀ α μ r).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp; apply isUnit_iff_exists_inv.mpr
  by_cases h : Even (α r)
  · rw [stabw2B₀_even α μ h]
    let e := finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm] : tildeMu α μ r = μ r * 2)
    refine ⟨(hBlockMatrix fun (j k : Fin (μ r)) => if j = k then -stabw2J2 else 0).submatrix e e,
      ?_⟩
    rw [Matrix.submatrix_mul_equiv, hBlockMatrix_mul,
      show (fun a c : Fin (μ r) => ∑ b : Fin (μ r),
        (if a = b then stabw2J2 else 0) * (if b = c then -stabw2J2 else 0)) =
        fun a c : Fin (μ r) => if a = c then 1 else 0 from by
          funext a c; rw [Finset.sum_eq_single a] <;>
            [(by_cases hac : a = c <;> simp [hac, stabw2J2_mul_self]);
             (intro _ _ hb; simp [hb.symm]); simp],
      hBlockMatrix_one, Matrix.submatrix_one_equiv]
  · rw [stabw2B₀_odd α μ h]
    refine ⟨((-1 : ℂ) ^ ((α r - 1) / 2)) •
      (1 : Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-- Parity transpose symmetry `(stabw2B₀ α μ r)ᵀ = (-1)^{α_r - 1} stabw2B₀ α μ r` (`0 < α_r`). -/
theorem stabw2B₀_transpose {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r) (r : Fin N) :
    (stabw2B₀ α μ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • stabw2B₀ α μ r := by
  have hr0 := hα0 r; by_cases h : Even (α r)
  · have hk1 : (-1 : ℂ) ^ (α r - 1) = -1 := by
      obtain ⟨k, hk⟩ := h
      have : α r - 1 = 2 * (k - 1) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    rw [stabw2B₀_even α μ h, hk1, neg_one_smul, Matrix.transpose_submatrix]
    have hneg : ∀ (A : Matrix (Fin (μ r * 2)) (Fin (μ r * 2)) ℂ)
        (e : Fin (tildeMu α μ r) ≃ Fin (μ r * 2)),
        -(A.submatrix e e) = (-A).submatrix e e := fun _ _ => rfl
    rw [hneg]; congr 1; rw [hBlockMatrix_transpose]; ext p q
    obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv (μ r) 2).surjective p
    obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv (μ r) 2).surjective q
    rw [Matrix.neg_apply, hBlockMatrix_apply, hBlockMatrix_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, stabw2J2_transpose, Matrix.neg_apply]
    · simp [hab, Ne.symm hab]
  · have hk1 : (-1 : ℂ) ^ (α r - 1) = 1 := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
      have : α r - 1 = 2 * k := by omega
      rw [this, pow_mul]; norm_num
    rw [stabw2B₀_odd α μ h, hk1, one_smul, Matrix.transpose_smul, Matrix.transpose_one]

/-- `constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)` satisfies `AltFormCoeffs`. -/
theorem altFormCoeffs_stabw2B₀ {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r) :
    AltFormCoeffs α (tildeMu α μ) (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  altFormCoeffs_constAltFormCoeffs hα0 (isUnit_det_stabw2B₀ α μ) (stabw2B₀_transpose α μ hα0)

/-! ### 2. Sylvester transition matrix `Ψ = Ωᵀ S` and block conjugation identities -/

/-- Block-diagonal transition piece `S̃_r`: `S_{2 α_r}` (`Even α_r`) or `S_{α_r}` (`Odd α_r`). -/
noncomputable def stabw2SBlock (αr : ℕ) :
    Matrix (Fin (zeroBlockDim αr)) (Fin (zeroBlockDim αr)) ℂ :=
  if h : Even αr then
    (sylvesterS (2 * αr)).submatrix (finCongr (zeroBlockDim_of_even αr h))
      (finCongr (zeroBlockDim_of_even αr h))
  else
    (sylvesterS αr).submatrix (finCongr (zeroBlockDim_of_not_even αr h))
      (finCongr (zeroBlockDim_of_not_even αr h))

private theorem stabw2SBlock_even {αr : ℕ} (h : Even αr) :
    stabw2SBlock αr = (sylvesterS (2 * αr)).submatrix (finCongr (zeroBlockDim_of_even αr h))
      (finCongr (zeroBlockDim_of_even αr h)) := dite_eq_left h

private theorem stabw2SBlock_odd {αr : ℕ} (h : ¬ Even αr) :
    stabw2SBlock αr = (sylvesterS αr).submatrix (finCongr (zeroBlockDim_of_not_even αr h))
      (finCongr (zeroBlockDim_of_not_even αr h)) := dite_eq_right h

private noncomputable def stabw2SBlockInv (αr : ℕ) :
    Matrix (Fin (zeroBlockDim αr)) (Fin (zeroBlockDim αr)) ℂ :=
  if h : Even αr then
    (sylvesterS (2 * αr))⁻¹.submatrix (finCongr (zeroBlockDim_of_even αr h))
      (finCongr (zeroBlockDim_of_even αr h))
  else
    (sylvesterS αr)⁻¹.submatrix (finCongr (zeroBlockDim_of_not_even αr h))
      (finCongr (zeroBlockDim_of_not_even αr h))

private theorem stabw2SBlock_mul_inv (αr : ℕ) : stabw2SBlock αr * stabw2SBlockInv αr = 1 := by
  by_cases h : Even αr
  · rw [stabw2SBlock_even h, show stabw2SBlockInv αr = _ from dite_eq_left h,
      Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _),
      Matrix.submatrix_one_equiv]
  · rw [stabw2SBlock_odd h, show stabw2SBlockInv αr = _ from dite_eq_right h,
      Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _),
      Matrix.submatrix_one_equiv]

/-- Block-diagonal Sylvester transition matrix `S = ⨁_r ⨁_{j=1}^{m_r} S̃_r` in `(4.33)`. -/
noncomputable def stabw2S {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
    if j = k then stabw2SBlock (α r) else 0

private noncomputable def stabw2SInv {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
    if j = k then stabw2SBlockInv (α r) else 0

/-- Composite invertible transition matrix `Ψ = Ωᵀ S` of Theorem 2.5(2) (`(4.42)`, Remark 2.6(i)),
with `permOmegaDirectSum α (tildeMu α μ) ℂ` reindexed to match `S`. -/
noncomputable def stabw2Psi {N : ℕ} (α μ : Fin N → ℕ) :
    GL (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ :=
  let e1 := finCongr (zeroFormDim_eq α μ)
  let e2 := finCongr (zeroFormDim_mid_eq α μ)
  let Ω := permOmegaDirectSum α (tildeMu α μ) ℂ
  have hS : stabw2S α μ * stabw2SInv α μ = 1 := by
    change zdd μ (fun r => zeroBlockDim (α r)) _ * zdd μ (fun r => zeroBlockDim (α r)) _ = 1
    rw [zdd_mul, ← zdd_one μ _]; exact congrArg (zdd μ _) (funext fun r => stabw2SBlock_mul_inv _)
  have hO : (Ωᵀ.submatrix e1 e2) * (Ω.submatrix e2 e1) = 1 := by
    rw [Matrix.submatrix_mul_equiv, permOmegaDirectSum_transpose_mul_self,
      Matrix.submatrix_one_equiv]
  have hvi : (Ωᵀ.submatrix e1 e2 * stabw2S α μ) * (stabw2SInv α μ * Ω.submatrix e2 e1) = 1 := by
    rw [Matrix.mul_assoc (Ωᵀ.submatrix e1 e2), ← Matrix.mul_assoc (stabw2S α μ), hS, Matrix.one_mul,
      hO]
  ⟨Ωᵀ.submatrix e1 e2 * stabw2S α μ, stabw2SInv α μ * Ω.submatrix e2 e1, hvi,
    mul_eq_one_comm.mp hvi⟩

/-- Explicit matrix formula `(4.42)` for `(stabw2Psi α μ : Matrix _ _ ℂ)`. -/
theorem coe_stabw2Psi {N : ℕ} (α μ : Fin N → ℕ) :
    (stabw2Psi α μ : Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
        (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ) =
      (permOmegaDirectSum α (tildeMu α μ) ℂ)ᵀ.submatrix
          (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_mid_eq α μ)) *
        stabw2S α μ := by rfl

private theorem midBlkDim_eq {N : ℕ} (α μ : Fin N → ℕ) (r : Fin N) :
    μ r * zeroBlockDim (α r) = tildeMu α μ r * α r := by
  by_cases h : Even (α r) <;> simp [h]; ring

private theorem finCongr_blockFinEquiv {N : ℕ} {d₁ d₂ : Fin N → ℕ} (h : ∀ r, d₁ r = d₂ r)
    (r : Fin N) (a : Fin (d₁ r)) :
    finCongr (by simp only [sumDims_def]; exact Finset.sum_congr rfl fun u _ => h u)
        (blockFinEquiv d₁ ⟨r, a⟩) =
      blockFinEquiv d₂ ⟨r, finCongr (h r) a⟩ := by
  ext; simp only [finCongr_apply, Fin.val_cast]
  change (finSigmaFinEquiv ⟨r, a⟩ : ℕ) = (finSigmaFinEquiv ⟨r, finCongr (h r) a⟩ : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  dsimp only; rw [finCongr_apply, Fin.val_cast]; congr 1
  exact Finset.sum_congr rfl fun u _ => h _

private theorem finCongr_symm_blockFinEquiv {N : ℕ} {d₁ d₂ : Fin N → ℕ} (h : ∀ r, d₁ r = d₂ r)
    (r : Fin N) (b : Fin (d₂ r)) :
    (finCongr (by simp only [sumDims_def]; exact Finset.sum_congr rfl fun u _ => h u)).symm
        (blockFinEquiv d₂ ⟨r, b⟩) =
      blockFinEquiv d₁ ⟨r, (finCongr (h r)).symm b⟩ := by
  rw [Equiv.symm_apply_eq, finCongr_blockFinEquiv h r]; simp

private theorem zdd_submatrix_mid {N : ℕ} (α μ : Fin N → ℕ)
    (F : ∀ r, Matrix (Fin (zeroBlockDim (α r))) (Fin (zeroBlockDim (α r))) ℂ) :
    (zdd μ (fun r => zeroBlockDim (α r)) F).submatrix
        (finCongr (zeroFormDim_mid_eq α μ)).symm (finCongr (zeroFormDim_mid_eq α μ)).symm =
      blockDiagFin fun r =>
        (hBlockMatrix fun (j k : Fin (μ r)) => if j = k then F r else 0).submatrix
          (finCongr (midBlkDim_eq α μ r)).symm (finCongr (midBlkDim_eq α μ r)).symm := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv fun u => tildeMu α μ u * α u).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv fun u => tildeMu α μ u * α u).surjective j
  simp only [Matrix.submatrix_apply, finCongr_symm_blockFinEquiv (midBlkDim_eq α μ), zdd,
    blockDiagFin_apply]
  by_cases h : r = s <;> [subst h; skip] <;> simp [*]

private theorem midBlkDim_apply_odd {N : ℕ} (α μ : Fin N → ℕ) {r : Fin N} (h : ¬ Even (α r))
    (j' : Fin (tildeMu α μ r)) (a : Fin (α r)) :
    (finCongr (midBlkDim_eq α μ r)).symm (mulFinEquiv (tildeMu α μ r) (α r) (j', a)) =
      mulFinEquiv (μ r) (zeroBlockDim (α r))
        (finCongr (tildeMu_of_not_even α μ h) j',
          (finCongr (zeroBlockDim_of_not_even (α r) h)).symm a) := by
  ext
  change ((finProdFinEquiv (j', a) : Fin (tildeMu α μ r * α r)) : ℕ) =
    (finProdFinEquiv (finCongr (tildeMu_of_not_even α μ h) j',
      (finCongr (zeroBlockDim_of_not_even (α r) h)).symm a) : ℕ)
  simp [finProdFinEquiv, zeroBlockDim_of_not_even _ h]

private theorem midBlkDim_apply_even {N : ℕ} (α μ : Fin N → ℕ) {r : Fin N} (h : Even (α r))
    (j : Fin (μ r)) (b : Fin 2) (a : Fin (α r)) :
    (finCongr (midBlkDim_eq α μ r)).symm
        (mulFinEquiv (tildeMu α μ r) (α r)
          ((finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm] :
              tildeMu α μ r = μ r * 2)).symm (mulFinEquiv (μ r) 2 (j, b)), a)) =
      mulFinEquiv (μ r) (zeroBlockDim (α r))
        (j, (finCongr (zeroBlockDim_of_even (α r) h)).symm
          (twoMulFinEquiv (α r) (if (b : ℕ) = 0 then Sum.inl a else Sum.inr a))) := by
  ext; fin_cases b
  · change ((finProdFinEquiv ((finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm] :
        tildeMu α μ r = μ r * 2)).symm (finProdFinEquiv (j, (0 : Fin 2))), a) :
        Fin (tildeMu α μ r * α r)) : ℕ) =
      (finProdFinEquiv (j, (finCongr (zeroBlockDim_of_even (α r) h)).symm
        (finCongr (by omega) (finSumFinEquiv (Sum.inl a)))) : ℕ)
    simp [finProdFinEquiv, zeroBlockDim_of_even _ h]; ring
  · change ((finProdFinEquiv ((finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm] :
        tildeMu α μ r = μ r * 2)).symm (finProdFinEquiv (j, (1 : Fin 2))), a) :
        Fin (tildeMu α μ r * α r)) : ℕ) =
      (finProdFinEquiv (j, (finCongr (zeroBlockDim_of_even (α r) h)).symm
        (finCongr (by omega) (finSumFinEquiv (Sum.inr a)))) : ℕ)
    simp [finProdFinEquiv, zeroBlockDim_of_even _ h]; ring

/-- Conjugation-and-reindexing algebra equivalence `A ↦ (Ψ A Ψ⁻¹).submatrix e.symm e.symm`. -/
noncomputable def uReindex0 {n d : ℕ} (Ψ : GL (Fin n) ℂ) (e : Fin n ≃ Fin d) :
    Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  let U := Ψ.val; let V := (Ψ⁻¹).val
  have hUV : U * V = 1 := congrArg Units.val (mul_inv_cancel Ψ)
  have hVU : V * U = 1 := congrArg Units.val (inv_mul_cancel Ψ)
  (AlgEquiv.ofLinearEquiv
    { toFun := fun A => U * A * V
      invFun := fun B => V * B * U
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp
      left_inv := fun A => by
        simp only [← Matrix.mul_assoc, hVU, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hVU, Matrix.mul_one]
      right_inv := fun B => by
        simp only [← Matrix.mul_assoc, hUV, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hUV, Matrix.mul_one] }
    (by simp [hUV])
    (fun A B => by
      calc U * (A * B) * V = U * A * (V * U) * B * V := by
              rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * A * V) * (U * B * V) := by simp only [Matrix.mul_assoc])).trans
    (Matrix.reindexAlgEquiv ℂ ℂ e)

@[simp]
theorem uReindex0_apply {n d : ℕ} (Ψ : GL (Fin n) ℂ) (e : Fin n ≃ Fin d)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    uReindex0 Ψ e A = (Ψ.val * A * (Ψ⁻¹).val).submatrix e.symm e.symm := by rfl

@[simp]
theorem uReindex0_symm_apply {n d : ℕ} (Ψ : GL (Fin n) ℂ) (e : Fin n ≃ Fin d)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    (uReindex0 Ψ e).symm B = (Ψ⁻¹).val * (B.submatrix e e) * Ψ.val := by rfl

private theorem uReindex0_stabw2Psi_eq {N : ℕ} (α μ : Fin N → ℕ)
    (A : ZDMat μ (fun r => zeroBlockDim (α r))) :
    uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A =
      (permOmegaDirectSum α (tildeMu α μ) ℂ)ᵀ *
        ((stabw2S α μ * A * stabw2SInv α μ).submatrix
          (finCongr (zeroFormDim_mid_eq α μ)).symm
          (finCongr (zeroFormDim_mid_eq α μ)).symm) *
        permOmegaDirectSum α (tildeMu α μ) ℂ := by
  let e1 := finCongr (zeroFormDim_eq α μ)
  let e2 := finCongr (zeroFormDim_mid_eq α μ)
  let Ω := permOmegaDirectSum α (tildeMu α μ) ℂ
  let M := stabw2S α μ * A * stabw2SInv α μ
  have hM : M = (M.submatrix e2.symm e2.symm).submatrix e2 e2 := by ext; simp
  have hmul : (stabw2Psi α μ).val * A * (stabw2Psi α μ)⁻¹.val =
      (Ωᵀ * M.submatrix e2.symm e2.symm * Ω).submatrix e1 e1 := by
    rw [coe_stabw2Psi, show (stabw2Psi α μ)⁻¹.val = stabw2SInv α μ * Ω.submatrix e2 e1 from rfl]
    calc (Ωᵀ.submatrix e1 e2 * stabw2S α μ) * A * (stabw2SInv α μ * Ω.submatrix e2 e1)
        = Ωᵀ.submatrix e1 e2 * M * Ω.submatrix e2 e1 := by simp only [M, Matrix.mul_assoc]
      _ = Ωᵀ.submatrix e1 e2 * (M.submatrix e2.symm e2.symm).submatrix e2 e2 *
            Ω.submatrix e2 e1 := by rw [← hM]
      _ = (Ωᵀ * M.submatrix e2.symm e2.symm * Ω).submatrix e1 e1 := by
          rw [Matrix.submatrix_mul_equiv Ωᵀ (M.submatrix e2.symm e2.symm) e1 e2 e2,
            Matrix.submatrix_mul_equiv (Ωᵀ * M.submatrix e2.symm e2.symm) Ω e1 e2 e1]
  rw [uReindex0_apply, hmul]; ext i j; simp [e1, e2, Ω, M]

private theorem stabw2Psi_inv_gram_mid {N : ℕ} (α μ : Fin N → ℕ) :
    ((stabw2Psi α μ)⁻¹.val)ᵀ * (stabw2Psi α μ)⁻¹.val =
      ((permOmegaDirectSum α (tildeMu α μ) ℂ)ᵀ *
        (((stabw2SInv α μ)ᵀ * stabw2SInv α μ).submatrix
          (finCongr (zeroFormDim_mid_eq α μ)).symm
          (finCongr (zeroFormDim_mid_eq α μ)).symm) *
        permOmegaDirectSum α (tildeMu α μ) ℂ).submatrix
          (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_eq α μ)) := by
  let e1 := finCongr (zeroFormDim_eq α μ)
  let e2 := finCongr (zeroFormDim_mid_eq α μ)
  let Ω := permOmegaDirectSum α (tildeMu α μ) ℂ
  let K := (stabw2SInv α μ)ᵀ * stabw2SInv α μ
  have hK : K = (K.submatrix e2.symm e2.symm).submatrix e2 e2 := by ext; simp
  rw [show (stabw2Psi α μ)⁻¹.val = stabw2SInv α μ * Ω.submatrix e2 e1 from rfl,
    Matrix.transpose_mul, Matrix.transpose_submatrix]
  calc (Ωᵀ.submatrix e1 e2 * (stabw2SInv α μ)ᵀ) * (stabw2SInv α μ * Ω.submatrix e2 e1)
      = Ωᵀ.submatrix e1 e2 * K * Ω.submatrix e2 e1 := by simp only [K, Matrix.mul_assoc]
    _ = Ωᵀ.submatrix e1 e2 * (K.submatrix e2.symm e2.symm).submatrix e2 e2 *
          Ω.submatrix e2 e1 := by rw [← hK]
    _ = (Ωᵀ * K.submatrix e2.symm e2.symm * Ω).submatrix e1 e1 := by
        rw [Matrix.submatrix_mul_equiv Ωᵀ (K.submatrix e2.symm e2.symm) e1 e2 e2,
          Matrix.submatrix_mul_equiv (Ωᵀ * K.submatrix e2.symm e2.symm) Ω e1 e2 e1]

/-- Conjugated nilpotent Jordan generator `Ωᵀ (⨁_r ⨁_{j=1}^{μ̃_r} J_{α_r}(0)) Ω`. -/
def zeroJordanGen {N : ℕ} (α μ' : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => α r * μ' r)) (Fin (sumDims fun r => α r * μ' r)) ℂ :=
  (permOmegaDirectSum α μ' ℂ)ᵀ *
    (blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ' r)) =>
      if j = k then jordanBlock (α r) 0 else 0) *
    permOmegaDirectSum α μ' ℂ

theorem zeroJordanGen_def {N : ℕ} (α μ' : Fin N → ℕ) :
    zeroJordanGen α μ' =
      (permOmegaDirectSum α μ' ℂ)ᵀ *
        (blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ' r)) =>
          if j = k then jordanBlock (α r) 0 else 0) *
        permOmegaDirectSum α μ' ℂ := by rfl

/-- Conjugation of `skewZeroForm α μ` by `stabw2Psi α μ` equals `zeroJordanGen α (tildeMu α μ)`. -/
theorem uReindex0_stabw2Psi_skew {N : ℕ} (α μ : Fin N → ℕ) :
    uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (skewZeroForm α μ) =
      zeroJordanGen α (tildeMu α μ) := by
  let G : ∀ r, Matrix (Fin (zeroBlockDim (α r))) (Fin (zeroBlockDim (α r))) ℂ := fun r =>
    stabw2SBlock (α r) * skewZeroBlock (α r) * stabw2SBlockInv (α r)
  have hS : stabw2S α μ * skewZeroForm α μ * stabw2SInv α μ =
      zdd μ (fun r => zeroBlockDim (α r)) G := by
    change zdd μ _ _ * zdd μ _ _ * zdd μ _ _ = _
    rw [zdd_mul, zdd_mul]
  have hGr_even : ∀ {r} (h : Even (α r)), G r =
      ((Matrix.fromBlocks (jordanBlock (α r) 0) 0 0 (jordanBlock (α r) 0)).submatrix
        (twoMulFinEquiv (α r)).symm (twoMulFinEquiv (α r)).symm).submatrix
        (finCongr (zeroBlockDim_of_even (α r) h)) (finCongr (zeroBlockDim_of_even (α r) h)) := by
    intro r h
    have heq := sylvesterS_even_conj_jordanPair (α r) 0
    simp only [neg_zero] at heq
    dsimp only [G]
    rw [stabw2SBlock_even h, skewZeroBlock_even h,
      show stabw2SBlockInv (α r) = _ from dite_eq_left h,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← heq]
    congr 1; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _),
      Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _), Matrix.mul_one]
  have hGr_odd : ∀ {r} (h : ¬ Even (α r)), G r =
      (jordanBlock (α r) 0).submatrix
        (finCongr (zeroBlockDim_of_not_even (α r) h))
        (finCongr (zeroBlockDim_of_not_even (α r) h)) := by
    intro r h
    obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp h
    let m := (α r + 1) / 2
    have hm : 0 < m := by dsimp only [m]; omega
    have hαm : 2 * m - 1 = α r := by dsimp [m]; omega
    have heq := sylvesterS_odd_conj_jordanZero hm
    rw [hαm] at heq
    dsimp only [G]
    rw [stabw2SBlock_odd h, skewZeroBlock_odd h,
      show stabw2SBlockInv (α r) = _ from dite_eq_right h,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← heq]
    congr 1; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _),
      Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _), Matrix.mul_one]
  rw [uReindex0_stabw2Psi_eq, hS, zdd_submatrix_mid]; dsimp only [zeroJordanGen]
  congr 2; congr 1; funext r
  ext p q
  obtain ⟨⟨j', a⟩, rfl⟩ := (mulFinEquiv (tildeMu α μ r) (α r)).surjective p
  obtain ⟨⟨k', c⟩, rfl⟩ := (mulFinEquiv (tildeMu α μ r) (α r)).surjective q
  rw [Matrix.submatrix_apply, hBlockMatrix_apply]
  by_cases h : Even (α r)
  · let eMu := finCongr (by rw [tildeMu_of_even _ _ h, Nat.mul_comm] : tildeMu α μ r = μ r * 2)
    obtain ⟨⟨j, b⟩, hj'⟩ := (mulFinEquiv (μ r) 2).surjective (eMu j')
    obtain ⟨⟨k, b'⟩, hk'⟩ := (mulFinEquiv (μ r) 2).surjective (eMu k')
    have hj'_eq : j' = eMu.symm (mulFinEquiv (μ r) 2 (j, b)) :=
      (Equiv.eq_symm_apply eMu).mpr hj'.symm
    have hk'_eq : k' = eMu.symm (mulFinEquiv (μ r) 2 (k, b')) :=
      (Equiv.eq_symm_apply eMu).mpr hk'.symm
    rw [hj'_eq, hk'_eq, midBlkDim_apply_even α μ h, midBlkDim_apply_even α μ h, hBlockMatrix_apply]
    have hpair : eMu.symm (mulFinEquiv (μ r) 2 (j, b)) = eMu.symm (mulFinEquiv (μ r) 2 (k, b')) ↔
        j = k ∧ b = b' := by
      rw [eMu.symm.injective.eq_iff, (mulFinEquiv (μ r) 2).injective.eq_iff, Prod.mk.injEq]
    simp only [hpair]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, true_and, hGr_even h, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      fin_cases b <;> fin_cases b' <;> simp
    · simp [hjk]
  · rw [midBlkDim_apply_odd α μ h, midBlkDim_apply_odd α μ h, hBlockMatrix_apply]
    have hinj : finCongr (tildeMu_of_not_even α μ h) j' = finCongr (tildeMu_of_not_even α μ h) k' ↔
        j' = k' := (finCongr (tildeMu_of_not_even α μ h)).injective.eq_iff
    simp only [hinj]; by_cases hjk : j' = k'
    · subst hjk; simp [hGr_odd h]
    · simp [hjk]

/-- Conjugation of `orthZeroForm α μ ε` by `stabw2Psi α μ` equals
`ε • exp(zeroJordanGen α (tildeMu α μ))`. -/
theorem uReindex0_stabw2Psi_orth {N : ℕ} (α μ : Fin N → ℕ) (ε : ℂ) :
    uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (orthZeroForm α μ ε) =
      ε • NormedSpace.exp (zeroJordanGen α (tildeMu α μ)) := by
  let e1 := finCongr (zeroFormDim_eq α μ)
  let U := (stabw2Psi α μ).val; let V := (stabw2Psi α μ)⁻¹.val
  have hUi : U⁻¹ = V :=
    Matrix.inv_eq_right_inv (congrArg Units.val (mul_inv_cancel (stabw2Psi α μ)))
  rw [orthZeroForm_def, map_smul]; congr 1
  change (U * NormedSpace.exp (skewZeroForm α μ) * V).submatrix e1.symm e1.symm = _
  rw [← hUi, ← Matrix.exp_conj U _ (stabw2Psi α μ).isUnit, hUi, ← exp_sub_eq0,
    ← uReindex0_stabw2Psi_skew α μ]; rfl

private theorem ef_entry0 (m : ℕ) (a c : Fin m) :
    ((antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) *
        (altSignDiag m : Matrix (Fin m) (Fin m) ℂ)) a c =
      if a.rev = c then (-1 : ℂ) ^ ((c : ℕ) + 1) else 0 := by
  rw [altSignDiag_def, Matrix.mul_diagonal, antiDiagBlock_apply]; split_ifs <;> simp

/-- Gram identity `(4.36)–(4.37)` for `stabw2Psi`: `((Ψ⁻¹)ᵀ Ψ⁻¹) = -i • (ℱ ℬ).submatrix e₁ e₁`. -/
theorem stabw2Psi_inv_gram {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r) :
    ((stabw2Psi α μ)⁻¹.val)ᵀ * (stabw2Psi α μ)⁻¹.val =
      -Complex.I •
        ((altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).submatrix
          (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_eq α μ))) := by
  let m' := tildeMu α μ
  let H : ∀ r, Matrix (Fin (zeroBlockDim (α r))) (Fin (zeroBlockDim (α r))) ℂ := fun r =>
    (stabw2SBlockInv (α r))ᵀ * stabw2SBlockInv (α r)
  have hS : (stabw2SInv α μ)ᵀ * stabw2SInv α μ = zdd μ (fun r => zeroBlockDim (α r)) H := by
    change (zdd μ _ _)ᵀ * zdd μ _ _ = _; rw [zdd_T, zdd_mul]
  let Ω := permOmegaDirectSum α m' ℂ
  let M : ∀ r, Matrix (Fin (m' r * α r)) (Fin (m' r * α r)) ℂ := fun r =>
    (hBlockMatrix fun (j k : Fin (μ r)) => if j = k then H r else 0).submatrix
      (finCongr (midBlkDim_eq α μ r)).symm (finCongr (midBlkDim_eq α μ r)).symm
  have hΩ_conj : Ωᵀ * blockDiagFin M * Ω = blockMatrixFin fun r s =>
      if h : r = s then
        (M r).submatrix (permOmegaEquiv (α r) (m' r)).symm
          ((finCongr (by rw [h])).trans (permOmegaEquiv (α r) (m' r)).symm)
      else 0 := by
    rw [perm_transpose_mul_mul (permOmegaDirectSumEquiv α m') (permOmegaDirectSumEquiv α m') Ω Ω
      (permOmegaDirectSum_apply α m' ℂ) (permOmegaDirectSum_apply α m' ℂ)]
    ext u v
    obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv fun u => α u * m' u).surjective u
    obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv fun u => α u * m' u).surjective v
    have hsymm : ∀ (w : Fin N) (z : Fin (α w * m' w)),
        (permOmegaDirectSumEquiv α m').symm (blockFinEquiv _ ⟨w, z⟩) =
          blockFinEquiv _ ⟨w, (permOmegaEquiv (α w) (m' w)).symm z⟩ := fun w z =>
      (Equiv.symm_apply_eq (permOmegaDirectSumEquiv α m')).mpr <| by
        change _ = (blockFinEquiv fun r => α r * m' r)
          (Equiv.sigmaCongrRight (fun r => permOmegaEquiv (α r) (m' r))
            ((blockFinEquiv fun r => m' r * α r).symm
              ((blockFinEquiv fun r => m' r * α r) ⟨w, (permOmegaEquiv (α w) (m' w)).symm z⟩)))
        simp
    rw [Matrix.submatrix_apply, hsymm, hsymm, blockDiagFin_apply, blockMatrixFin_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  rw [stabw2Psi_inv_gram_mid, hS, zdd_submatrix_mid]
  change (Ωᵀ * blockDiagFin M * Ω).submatrix (finCongr (zeroFormDim_eq α μ))
      (finCongr (zeroFormDim_eq α μ)) = _
  rw [hΩ_conj]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin (sumDims fun r => α r * m' r))
      (Fin (sumDims fun r => α r * m' r)) ℂ),
      c • A.submatrix (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_eq α μ)) =
        (c • A).submatrix (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_eq α μ)) :=
    fun c A => by ext; simp
  rw [hsmul]; congr 1
  have hbm_smul : ∀ (c : ℂ)
      (A : ∀ r s : Fin N, Matrix (Fin (α r * m' r)) (Fin (α s * m' s)) ℂ),
      c • blockMatrixFin A = blockMatrixFin (fun r s => c • A r s) := fun c A => by
    ext i j
    obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv fun u => α u * m' u).surjective i
    obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv fun u => α u * m' u).surjective j
    simp [blockMatrixFin_apply]
  rw [altFlipMatrix_def, altFormMatrix_def, blockDiagFin_mul, blockDiagFin_eq_blockMatrixFin,
    hbm_smul]
  refine congrArg blockMatrixFin (funext fun r => funext fun s => ?_)
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceDIte]
    ext p q
    obtain ⟨⟨a, j'⟩, rfl⟩ := (mulFinEquiv (α r) (m' r)).surjective p
    obtain ⟨⟨c, k'⟩, rfl⟩ := (mulFinEquiv (α r) (m' r)).surjective q
    have hperm : ∀ (u : Fin (α r)) (v : Fin (m' r)),
        (permOmegaEquiv (α r) (m' r)).symm (mulFinEquiv (α r) (m' r) (u, v)) =
          mulFinEquiv (m' r) (α r) (v, u) := fun u v =>
      (Equiv.symm_apply_eq (permOmegaEquiv (α r) (m' r))).mpr <| by
        change _ = mulFinEquiv (α r) (m' r)
          (Equiv.prodComm _ _ ((mulFinEquiv (m' r) (α r)).symm
            (mulFinEquiv (m' r) (α r) (v, u))))
        simp
    rw [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_refl, Equiv.refl_apply,
      hperm a j', hperm c k']
    dsimp only [M]; rw [Matrix.submatrix_apply]
    have hRHS : (((-Complex.I) • (blockAntiDiagId (α r) (m' r) *
        altUpperToeplitz (constAltFormCoeffs α m' (stabw2B₀ α μ) r))) :
        Matrix (Fin (α r * m' r)) (Fin (α r * m' r)) ℂ)
        (mulFinEquiv (α r) (m' r) (a, j')) (mulFinEquiv (α r) (m' r) (c, k')) =
        if a.rev = c then
          -Complex.I * ((-1 : ℂ) ^ (c : ℕ) * stabw2B₀ α μ r j' k')
        else 0 := by
      rw [Matrix.smul_apply, smul_eq_mul, blockAntiDiagId_def, altUpperToeplitz_def,
        hBlockMatrix_mul, hBlockMatrix_apply, Finset.sum_eq_single a.rev]
      · simp only [↓reduceIte, Matrix.one_mul]
        by_cases hac : a.rev = c
        · subst hac; simp [constAltFormCoeffs_def]
        · have hne : (a.rev : ℕ) ≠ (c : ℕ) := fun e => hac (Fin.ext e)
          split_ifs with hle
          · have hsub0 : (c : ℕ) - (α r - ((a : ℕ) + 1)) ≠ 0 := by rw [← Fin.val_rev]; omega
            simp [constAltFormCoeffs_def, hsub0]
          · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [hRHS]
    by_cases h : Even (α r)
    · have hHr : H r = -Complex.I • ((Matrix.fromBlocks
          (0 : Matrix (Fin (α r)) (Fin (α r)) ℂ)
          (antiDiagBlock (α r) * altSignDiag (α r))
          (-(antiDiagBlock (α r) * altSignDiag (α r))) 0).submatrix
            (twoMulFinEquiv (α r)).symm (twoMulFinEquiv (α r)).symm).submatrix
          (finCongr (zeroBlockDim_of_even (α r) h)) (finCongr (zeroBlockDim_of_even (α r) h)) := by
        have hk1 : (-1 : ℂ) ^ (α r - 1) = -1 := by
          obtain ⟨t, ht⟩ := h; have := hα0 r
          have : α r - 1 = 2 * (t - 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        dsimp only [H]
        rw [show stabw2SBlockInv (α r) = _ from dite_eq_left h, Matrix.transpose_submatrix,
          Matrix.submatrix_mul_equiv, sylvesterS_even_gram, hk1, neg_one_smul,
          Matrix.fromBlocks_multiply]
        ext x y; simp
      let eMu := finCongr (by dsimp only [m']; rw [tildeMu_of_even _ _ h, Nat.mul_comm] :
        m' r = μ r * 2)
      obtain ⟨⟨j, b⟩, hj'⟩ := (mulFinEquiv (μ r) 2).surjective (eMu j')
      obtain ⟨⟨k, b'⟩, hk'⟩ := (mulFinEquiv (μ r) 2).surjective (eMu k')
      have hj'_eq : j' = eMu.symm (mulFinEquiv (μ r) 2 (j, b)) :=
        (Equiv.eq_symm_apply eMu).mpr hj'.symm
      have hk'_eq : k' = eMu.symm (mulFinEquiv (μ r) 2 (k, b')) :=
        (Equiv.eq_symm_apply eMu).mpr hk'.symm
      rw [hj'_eq, hk'_eq, midBlkDim_apply_even α μ h, midBlkDim_apply_even α μ h,
        hBlockMatrix_apply]
      have hB : stabw2B₀ α μ r (eMu.symm (mulFinEquiv (μ r) 2 (j, b)))
          (eMu.symm (mulFinEquiv (μ r) 2 (k, b'))) =
          if j = k then stabw2J2 b b' else 0 := by
        rw [stabw2B₀_even α μ h, Matrix.submatrix_apply]
        change (hBlockMatrix fun (u v : Fin (μ r)) => if u = v then stabw2J2 else 0)
          (eMu (eMu.symm (mulFinEquiv (μ r) 2 (j, b))))
          (eMu (eMu.symm (mulFinEquiv (μ r) 2 (k, b')))) = _
        rw [eMu.apply_symm_apply, eMu.apply_symm_apply, hBlockMatrix_apply]
        by_cases hjk : j = k <;> simp [hjk]
      rw [hB]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, hHr, Matrix.submatrix_apply, Matrix.smul_apply,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply, smul_eq_mul]
        fin_cases b <;> fin_cases b' <;> by_cases hac : a.rev = c <;>
          simp [ef_entry0, hac, pow_succ, mul_comm]
      · simp [hjk]
    · have hHr : H r = (-Complex.I * (-1 : ℂ) ^ ((α r + 1) / 2)) •
          (((antiDiagBlock (α r) : Matrix (Fin (α r)) (Fin (α r)) ℂ) * altSignDiag (α r)).submatrix
            (finCongr (zeroBlockDim_of_not_even (α r) h))
            (finCongr (zeroBlockDim_of_not_even (α r) h))) := by
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp h
        let m := (α r + 1) / 2
        have hm : 0 < m := by dsimp only [m]; omega
        have hαm : 2 * m - 1 = α r := by dsimp [m]; omega
        have hgram := sylvesterS_odd_gram hm
        rw [hαm] at hgram
        dsimp only [H]
        rw [show stabw2SBlockInv (α r) = _ from dite_eq_right h, Matrix.transpose_submatrix,
          Matrix.submatrix_mul_equiv, hgram]
        ext x y; simp [m]
      rw [midBlkDim_apply_odd α μ h, midBlkDim_apply_odd α μ h, hBlockMatrix_apply]
      have hinj : finCongr (tildeMu_of_not_even α μ h) j' =
          finCongr (tildeMu_of_not_even α μ h) k' ↔ j' = k' :=
        (finCongr (tildeMu_of_not_even α μ h)).injective.eq_iff
      simp only [hinj]; rw [stabw2B₀_odd α μ h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hjk : j' = k'
      · subst hjk; simp only [↓reduceIte, hHr, Matrix.submatrix_apply, Matrix.smul_apply,
          Equiv.apply_symm_apply, smul_eq_mul, ef_entry0, mul_one]
        by_cases hac : a.rev = c
        · simp only [hac, ↓reduceIte]
          have hp : (-1 : ℂ) ^ ((α r + 1) / 2 + ((c : ℕ) + 1)) =
              (-1 : ℂ) ^ ((c : ℕ) + (α r - 1) / 2) := by
            have heq : (α r + 1) / 2 + ((c : ℕ) + 1) = (c : ℕ) + (α r - 1) / 2 + 2 := by
              obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp h; omega
            rw [heq, pow_add]; norm_num
          calc (-Complex.I * (-1 : ℂ) ^ ((α r + 1) / 2)) * (-1 : ℂ) ^ ((c : ℕ) + 1)
              = -Complex.I * ((-1 : ℂ) ^ ((α r + 1) / 2) * (-1 : ℂ) ^ ((c : ℕ) + 1)) := by ring
            _ = -Complex.I * ((-1 : ℂ) ^ ((α r + 1) / 2 + ((c : ℕ) + 1))) := by rw [← pow_add]
            _ = -Complex.I * ((-1 : ℂ) ^ ((c : ℕ) + (α r - 1) / 2)) := by rw [hp]
            _ = -Complex.I * ((-1 : ℂ) ^ (c : ℕ) * (-1 : ℂ) ^ ((α r - 1) / 2)) := by rw [pow_add]
        · simp [hac]
      · simp [hjk]
  · simp [hrs]

private lemma altFlipMatrix_sq {N : ℕ} (α μ : Fin N → ℕ) :
    altFlipMatrix α μ * altFlipMatrix α μ = 1 := by
  rw [altFlipMatrix_def, blockDiagFin_mul]
  have h1 : (fun r => blockAntiDiagId (α r) (μ r) * blockAntiDiagId (α r) (μ r)) =
      fun r => (1 : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) := by
    funext r
    rw [blockAntiDiagId_def, hBlockMatrix_mul]
    ext p q
    obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective p
    obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective q
    rw [hBlockMatrix_apply, Matrix.sum_apply, Finset.sum_eq_single a.rev]
    · simp only [↓reduceIte, Matrix.one_mul, Matrix.one_apply,
        (mulFinEquiv (α r) (μ r)).injective.eq_iff, Prod.mk.injEq, Fin.rev_rev]
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    · intro c _ hc; simp [hc.symm]
    · simp
  rw [h1, blockDiagFin_one]

/-- Orthogonality transfer across `stabw2Psi`: `A ∈ O_n(ℂ)` iff its `uReindex0` conjugate
satisfies `ℱ Zᵀ ℱ ℬ Z = ℬ`. -/
theorem uReindex0_conj_form {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r)
    (A : Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ) :
    A ∈ Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ ↔
      altFlipMatrix α (tildeMu α μ) *
          (uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A)ᵀ *
          altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) *
          uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A =
        altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) := by
  let U := (stabw2Psi α μ).val; let V := (stabw2Psi α μ)⁻¹.val
  have hVU : V * U = 1 := congrArg Units.val (inv_mul_cancel (stabw2Psi α μ))
  have hUVT : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hA : A = V * (U * A * V) * U := by
    calc A = (V * U) * A * (V * U) := by rw [hVU, Matrix.one_mul, Matrix.mul_one]
      _ = V * (U * A * V) * U := by simp only [Matrix.mul_assoc]
  have h1 : Aᵀ * A = 1 ↔ (U * A * V)ᵀ * (Vᵀ * V) * (U * A * V) = Vᵀ * V := ⟨fun h => by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc Vᵀ * (Aᵀ * Uᵀ) * (Vᵀ * V) * (U * A * V)
          = Vᵀ * Aᵀ * (Uᵀ * Vᵀ) * (V * U) * A * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * V := by
            rw [hUVT, hVU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc Vᵀ, h, Matrix.mul_one],
    fun h => by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_mul]
      calc Uᵀ * ((U * A * V)ᵀ * Vᵀ) * (V * (U * A * V) * U)
          = Uᵀ * ((U * A * V)ᵀ * (Vᵀ * V) * (U * A * V)) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h]; simp only [← Matrix.mul_assoc Uᵀ, hUVT, Matrix.one_mul, hVU]⟩
  rw [Matrix.mem_orthogonalGroup_iff', h1, stabw2Psi_inv_gram α μ hα0]
  set Z := uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A
  have hZ : U * A * V = Z.submatrix (finCongr (zeroFormDim_eq α μ))
      (finCongr (zeroFormDim_eq α μ)) := by
    ext; simp [Z, U, V]
  rw [hZ, Matrix.transpose_submatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hsub :
      (Zᵀ * (altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))) * Z).submatrix
          (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_eq α μ)) =
        (altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).submatrix
          (finCongr (zeroFormDim_eq α μ)) (finCongr (zeroFormDim_eq α μ)) ↔
      Zᵀ * (altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))) * Z =
        altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
    ⟨fun h => by
      ext p q
      simpa using congr_fun (congr_fun h ((finCongr (zeroFormDim_eq α μ)).symm p))
        ((finCongr (zeroFormDim_eq α μ)).symm q),
      fun h => by rw [h]⟩
  rw [hsub]
  constructor <;> intro h
  · have := congrArg (altFlipMatrix α (tildeMu α μ) * ·) h
    simp only [← Matrix.mul_assoc, altFlipMatrix_sq, Matrix.one_mul] at this
    exact this
  · have := congrArg (altFlipMatrix α (tildeMu α μ) * ·) h
    simp only [← Matrix.mul_assoc, altFlipMatrix_sq, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc] using this

/-- Lie-algebra skew-symmetry transfer across `stabw2Psi`: `A + Aᵀ = 0` iff
`ℱ Yᵀ ℱ ℬ + ℬ Y = 0`. -/
theorem uReindex0_conj_tangent {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r)
    (A : Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ) :
    A + Aᵀ = 0 ↔
      altFlipMatrix α (tildeMu α μ) *
          (uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A)ᵀ *
          altFlipMatrix α (tildeMu α μ) *
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) +
          altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) *
          uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A = 0 := by
  let U := (stabw2Psi α μ).val; let V := (stabw2Psi α μ)⁻¹.val
  have hVU : V * U = 1 := congrArg Units.val (inv_mul_cancel (stabw2Psi α μ))
  have hUVT : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hA : A = V * (U * A * V) * U := by
    calc A = (V * U) * A * (V * U) := by rw [hVU, Matrix.one_mul, Matrix.mul_one]
      _ = V * (U * A * V) * U := by simp only [Matrix.mul_assoc]
  have h2 : A + Aᵀ = 0 ↔ (Vᵀ * V) * (U * A * V) + (U * A * V)ᵀ * (Vᵀ * V) = 0 := ⟨fun h => by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc (Vᵀ * V) * (U * A * V) + Vᵀ * (Aᵀ * Uᵀ) * (Vᵀ * V)
          = Vᵀ * (V * U) * A * V + Vᵀ * Aᵀ * (Uᵀ * Vᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (A + Aᵀ) * V := by
            rw [hVU, hUVT, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
        _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul],
    fun h => by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_mul]
      calc V * (U * A * V) * U + Uᵀ * ((U * A * V)ᵀ * Vᵀ)
          = (Uᵀ * Vᵀ) * V * (U * A * V) * U + Uᵀ * (U * A * V)ᵀ * Vᵀ * (V * U) := by
            rw [hUVT, hVU, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * ((Vᵀ * V) * (U * A * V) + (U * A * V)ᵀ * (Vᵀ * V)) * U := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]⟩
  rw [h2, stabw2Psi_inv_gram α μ hα0]
  set Y := uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) A
  have hY : U * A * V = Y.submatrix (finCongr (zeroFormDim_eq α μ))
      (finCongr (zeroFormDim_eq α μ)) := by
    ext; simp [Y, U, V]
  rw [hY, Matrix.transpose_submatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  let F := altFlipMatrix α (tildeMu α μ)
  let B := altFormMatrix (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))
  have hsub :
      ((F * B) * Y + Yᵀ * (F * B)).submatrix (finCongr (zeroFormDim_eq α μ))
        (finCongr (zeroFormDim_eq α μ)) = 0 ↔ F * B * Y + Yᵀ * (F * B) = 0 :=
    ⟨fun h => by
      ext p q
      simpa using congr_fun (congr_fun h ((finCongr (zeroFormDim_eq α μ)).symm p))
        ((finCongr (zeroFormDim_eq α μ)).symm q),
      fun h => by rw [h]; simp⟩
  have hadd : (F * B * Y).submatrix (finCongr (zeroFormDim_eq α μ))
        (finCongr (zeroFormDim_eq α μ)) +
      (Yᵀ * (F * B)).submatrix (finCongr (zeroFormDim_eq α μ))
        (finCongr (zeroFormDim_eq α μ)) =
      ((F * B) * Y + Yᵀ * (F * B)).submatrix (finCongr (zeroFormDim_eq α μ))
        (finCongr (zeroFormDim_eq α μ)) := rfl
  rw [hadd, hsub]
  have hFF : F * F = 1 := altFlipMatrix_sq α (tildeMu α μ)
  have hrew : F * (F * B * Y + Yᵀ * (F * B)) = B * Y + F * Yᵀ * F * B := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc F (F * B), ← Matrix.mul_assoc F F, hFF, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  constructor <;> intro h
  · have := congrArg (F * ·) h; rwa [Matrix.mul_zero, hrew, add_comm] at this
  · have := congrArg (F * ·) h; rw [add_comm, ← hrew, Matrix.mul_zero] at this
    simpa only [← Matrix.mul_assoc, hFF, Matrix.one_mul] using this

end Papers.arxiv_2512_14871
