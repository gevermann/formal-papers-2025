module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.BlockMatrices

/-!
# Section 3: Symmetry Relations (Theorems 3.1 and 3.2)

Formalization of Section 3 (`arXiv:2511.13581v1`, lines 885–1118):
- **Theorem 3.1** (eqs. `3.5nn`, `n3.4`–`n3.6`): `mainEulerSeq`, `realEulerSeq`, `hsSqrtU`,
  `hsNu`, `mainSDEIncrement_realPack`, `theorem_3_1`, `theorem_3_1_hsBranch`, `realEnergyW`,
  `energyW_realPack`.
- **Theorem 3.2(a)** (eqs. `3.7nn`–`3.8n`, `3.13n`, `n3.8`–`n3.9`): `theorem_3_2_a_r_zero`,
  `IsSpinDiag`, `W1SpinBlocks`, `w1ReducedSeq`, `w1ReducedEnergyW`, `theorem_3_2_a_rs_zero`.
- **Theorem 3.2(b)** (eqs. `3.10n`, `3.14n`–`3.15n`): `W2SpinPair`, `w2ReducedSeq`,
  `theorem_3_2_b`, `theorem_3_2_b_blocks`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13581
open Matrix
local notation:max "SMat " Γ:arg R:arg => Matrix (SpinSite Γ) (SpinSite Γ) R
local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ
local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
local notation "mℂ" => algebraMap ℝ ℂ

section BlockDefAPI
variable {Γ : Type*}
theorem realPack_def (ρ Fa Fb : RMat Γ) : realPack ρ Fa Fb =
    ofFlavorBlocks (Complex.I • Fa.map mℂ) (ρ.map mℂ) (-(ρᵀ.map mℂ)) (Complex.I • Fb.map mℂ) := rfl
variable [DecidableEq Γ]
theorem h0UpperReal_def (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) : h0UpperReal ε μ r s =
    ofSpinBlocks (ε - μ • 1) ((s - r) • 1) ((s + r) • 1) (ε - μ • 1) := rfl
theorem h0Matrix_def (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) : h0Matrix ε μ r s =
    ofFlavorBlocks 0 ((h0UpperReal ε μ r s).map mℂ) (-((h0UpperReal ε μ r s).map mℂ)ᵀ) 0 := rfl
theorem DG_def (G : CMat Γ) : DG G =
    let d f₁ σ₁ f₂ σ₂ := diagExtract (subBlock G f₁ σ₁ f₂ σ₂)
    ofFlavorBlocks (ofSpinBlocks 0 (d 1 .up 1 .down) (-d 1 .up 1 .down) 0)
      (ofSpinBlocks (-d 0 .down 1 .down) (d 0 .down 1 .up) (d 0 .up 1 .down) (-d 0 .up 1 .up))
      (ofSpinBlocks (d 0 .down 1 .down) (-d 0 .up 1 .down) (-d 0 .down 1 .up) (d 0 .up 1 .up))
      (ofSpinBlocks 0 (d 0 .up 0 .down) (-d 0 .up 0 .down) 0) := rfl
theorem chanD_def (ν₁ ε₁ : ℂ) (j₀ : Γ) : chanD ν₁ ε₁ j₀ =
    ν₁ • ofFlavorBlocks 0 (ofSpinBlocks (unitDiag j₀) 0 0 (-(ε₁ • unitDiag j₀)))
      (ofSpinBlocks (-unitDiag j₀) 0 0 (ε₁ • unitDiag j₀)) 0 := rfl
theorem chanE_def (ν₂ ε₂ : ℂ) (j₀ : Γ) : chanE ν₂ ε₂ j₀ =
    ν₂ • ofFlavorBlocks 0 (ofSpinBlocks 0 (unitDiag j₀) (ε₂ • unitDiag j₀) 0)
      (ofSpinBlocks 0 (-(ε₂ • unitDiag j₀)) (-unitDiag j₀) 0) 0 := rfl
theorem chanF_def (ν₃ ε₃ : ℂ) (j₀ : Γ) : chanF ν₃ ε₃ j₀ =
    ν₃ • ofFlavorBlocks (ofSpinBlocks 0 (unitDiag j₀) (-unitDiag j₀) 0) 0 0
      (ofSpinBlocks 0 (ε₃ • unitDiag j₀) (-(ε₃ • unitDiag j₀)) 0) := rfl
theorem realDRho_def (ρ : RMat Γ) : realDRho ρ =
    ofSpinBlocks (-diagExtract (spinBlock ρ .down .down)) (diagExtract (spinBlock ρ .down .up))
      (diagExtract (spinBlock ρ .up .down)) (-diagExtract (spinBlock ρ .up .up)) := rfl
theorem realDF_def (F : RMat Γ) : realDF F =
    let d := diagExtract (spinBlock F .up .down); ofSpinBlocks 0 d (-d) 0 := rfl
theorem realDh_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : Γ → ℝ) (ρ : RMat Γ) :
    realDh ε μ r s u w₁ w₂ εu dt dx dy ρ =
      -(dt • h0UpperReal ε μ r s) + ((u * dt / 2) • realDRho ρ) -
      Real.sqrt |u| • ofSpinBlocks (Real.sqrt w₁ • Matrix.diagonal dx)
        (Real.sqrt w₂ • Matrix.diagonal dy) ((εu * Real.sqrt w₂) • Matrix.diagonal dy)
        ((-(εu * Real.sqrt w₁)) • Matrix.diagonal dx) := rfl
theorem swapP_def : (swapP : RMat Γ) = ofSpinBlocks 0 1 1 0 := rfl
variable [Fintype Γ]
theorem dBMatrix_def (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) :
    dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz =
      ∑ j : Γ, (dx j • chanD ν₁ ε₁ j + dy j • chanE ν₂ ε₂ j + dz j • chanF ν₃ ε₃ j) := rfl
theorem energyW_def (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) (G : CMat Γ) :
    energyW ε μ r s u G = let b f₁ σ₁ f₂ σ₂ := subBlock G f₁ σ₁ f₂ σ₂
      (1 / 2 : ℂ) * Matrix.trace ((ε.map mℂ - (μ : ℂ) • 1) * (b 0 .up 1 .up + b 0 .down 1 .down) +
        ((s + r : ℝ) : ℂ) • b 0 .down 1 .up + ((s - r : ℝ) : ℂ) • b 0 .up 1 .down) +
      ((u : ℂ) / 4) * ∑ j : Γ, (b 0 .up 1 .up j j * b 0 .down 1 .down j j -
        b 0 .up 1 .down j j * b 0 .down 1 .up j j - b 0 .up 0 .down j j * b 1 .up 1 .down j j) :=
  rfl
theorem mainSDEIncrement_def (G K : CMat Γ) :
    mainSDEIncrement G K = (1 / 2 : ℂ) • ((G - Complex.I • 1) * K * (G + Complex.I • 1)) := rfl
theorem realStepRho_def (u dt : ℝ) (dh ρ Fa Fb : RMat Γ) :
    realStepRho u dt dh ρ Fa Fb = (1 / 2 : ℝ) • ((1 - Fa) * dh * (1 + Fb) - ρ * dhᵀ * ρ) +
      (u * dt / 4) • ((1 - Fa) * realDF Fb * ρ - ρ * realDF Fa * (1 + Fb)) := rfl
theorem realStepFa_def (u dt : ℝ) (dh ρ Fa Fb : RMat Γ) :
    realStepFa u dt dh ρ Fa Fb = (1 / 2 : ℝ) • ((1 - Fa) * dh * ρᵀ - ρ * dhᵀ * (1 + Fa)) +
      (u * dt / 4) • ((1 - Fa) * realDF Fb * (1 + Fa) - ρ * realDF Fa * ρᵀ) := rfl
theorem realStepFb_def (u dt : ℝ) (dh ρ Fa Fb : RMat Γ) :
    realStepFb u dt dh ρ Fa Fb = (1 / 2 : ℝ) • ((1 - Fb) * dhᵀ * ρ - ρᵀ * dh * (1 + Fb)) +
      (u * dt / 4) • ((1 - Fb) * realDF Fa * (1 + Fb) - ρᵀ * realDF Fb * ρ) := rfl
end BlockDefAPI

section BlockAlgebra
variable {Γ R : Type*}
@[simp] theorem spinBlock_zero [Zero R] (σ τ : Spin) : spinBlock (0 : SMat Γ R) σ τ = 0 := rfl
@[simp] theorem spinBlock_add [Add R] (A B : SMat Γ R) (σ τ : Spin) :
    spinBlock (A + B) σ τ = spinBlock A σ τ + spinBlock B σ τ := rfl
@[simp] theorem spinBlock_sub [Sub R] (A B : SMat Γ R) (σ τ : Spin) :
    spinBlock (A - B) σ τ = spinBlock A σ τ - spinBlock B σ τ := rfl
@[simp] theorem spinBlock_neg [Neg R] (A : SMat Γ R) (σ τ : Spin) :
    spinBlock (-A) σ τ = -spinBlock A σ τ := rfl
@[simp] theorem spinBlock_smul {S : Type*} [SMul S R] (c : S) (A : SMat Γ R) (σ τ : Spin) :
    spinBlock (c • A) σ τ = c • spinBlock A σ τ := rfl
@[simp] theorem spinBlock_transpose (A : SMat Γ R) (σ τ : Spin) :
    spinBlock Aᵀ σ τ = (spinBlock A τ σ)ᵀ := rfl
@[simp] theorem spinBlock_one [DecidableEq Γ] [Zero R] [One R] (σ τ : Spin) :
    spinBlock (1 : SMat Γ R) σ τ = if σ = τ then 1 else 0 := by
  ext i j; cases σ <;> cases τ <;> simp [Matrix.one_apply]
theorem spinBlock_mul [Fintype Γ] [NonUnitalNonAssocSemiring R] (A B : SMat Γ R) (σ τ : Spin) :
    spinBlock (A * B) σ τ = spinBlock A σ .up * spinBlock B .up τ +
      spinBlock A σ .down * spinBlock B .down τ := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_prod_type]
theorem ofSpinBlocks_spinBlock (M : SMat Γ R) : ofSpinBlocks (spinBlock M .up .up)
    (spinBlock M .up .down) (spinBlock M .down .up) (spinBlock M .down .down) = M := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl
theorem ofFlavorBlocks_smul {S : Type*} [SMul S R] (c : S) (Aaa Aab Aba Abb : SMat Γ R) :
    c • ofFlavorBlocks Aaa Aab Aba Abb = ofFlavorBlocks (c • Aaa) (c • Aab) (c • Aba) (c • Abb) :=
  by ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> rfl
theorem ofFlavorBlocks_mul [Fintype Γ] [NonUnitalNonAssocSemiring R]
    (Aaa Aab Aba Abb Baa Bab Bba Bbb : SMat Γ R) :
    ofFlavorBlocks Aaa Aab Aba Abb * ofFlavorBlocks Baa Bab Bba Bbb =
      ofFlavorBlocks (Aaa * Baa + Aab * Bba) (Aaa * Bab + Aab * Bbb)
        (Aba * Baa + Abb * Bba) (Aba * Bab + Abb * Bbb) := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases f₁ <;> fin_cases f₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type]
end BlockAlgebra

section Theorem3_1
variable {Γ : Type*}

/-- Real $2|\Gamma| \times 2|\Gamma|$ state triple $(\rho, F^a, F^b)$. -/
@[ext] structure RealBlocks (Γ : Type*) where
  /-- Flavor-off-diagonal block $\rho = G^{ab}$. -/
  rho : RMat Γ
  /-- Majorana-$a$ block $F^a = -i G^{aa}$. -/
  fa : RMat Γ
  /-- Majorana-$b$ block $F^b = -i G^{bb}$. -/
  fb : RMat Γ

theorem realPack_zero : realPack (Γ := Γ) 0 0 0 = 0 := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> simp [realPack_def]
theorem realPack_add (ρ₁ Fa₁ Fb₁ ρ₂ Fa₂ Fb₂ : RMat Γ) :
    realPack (ρ₁ + ρ₂) (Fa₁ + Fa₂) (Fb₁ + Fb₂) = realPack ρ₁ Fa₁ Fb₁ + realPack ρ₂ Fa₂ Fb₂ := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> simp [realPack_def, mul_add]; ring
theorem realPack_transpose {ρ Fa Fb : RMat Γ} (hFa : Faᵀ = -Fa) (hFb : Fbᵀ = -Fb) :
    (realPack ρ Fa Fb)ᵀ = -realPack ρ Fa Fb := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  have hFa' := congr_fun (congr_fun hFa (σ₁, i)) (σ₂, j)
  have hFb' := congr_fun (congr_fun hFb (σ₁, i)) (σ₂, j)
  fin_cases f₁ <;> fin_cases f₂ <;> simp_all [realPack_def]

/-- Canonical complex square root $\sqrt{u}$ aligned with $\varepsilon_u \in \{-1, 1\}$. -/
noncomputable def hsSqrtU (u εu : ℝ) : ℂ :=
  if εu = 1 then (Real.sqrt |u| : ℂ) else Complex.I * (Real.sqrt |u| : ℂ)
/-- Canonical HS coupling $\nu_m = \sqrt{w_m \varepsilon_u}$ paired with `hsSqrtU`. -/
noncomputable def hsNu (w εu : ℝ) : ℂ :=
  if εu = 1 then (Real.sqrt w : ℂ) else -Complex.I * (Real.sqrt w : ℂ)
theorem hsSqrtU_sq {u εu : ℝ} (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) :
    (hsSqrtU u εu) ^ 2 = (u : ℂ) := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · simp only [hsSqrtU, ↓reduceIte, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg u)]
    exact congr_arg Complex.ofReal (by linarith)
  · simp only [hsSqrtU, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg u), neg_one_mul]
    exact (Complex.ofReal_neg _).symm.trans (congr_arg Complex.ofReal (by linarith))
theorem hsNu_sq {w εu : ℝ} (hw : 0 ≤ w) (hεu : εu ^ 2 = 1) :
    (hsNu w εu) ^ 2 = ((w * εu : ℝ) : ℂ) := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · simp [hsNu, ← Complex.ofReal_pow, Real.sq_sqrt hw]
  · simp only [hsNu, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, mul_pow, neg_sq, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt hw]; push_cast; ring
theorem hsSqrtU_mul_hsNu (u w εu : ℝ) :
    hsSqrtU u εu * hsNu w εu = ((Real.sqrt |u| * Real.sqrt w : ℝ) : ℂ) := by
  by_cases h : εu = 1
  · simp [hsSqrtU, hsNu, h]
  · simp only [hsSqrtU, hsNu, h, ↓reduceIte]; push_cast
    linear_combination -(Real.sqrt |u| : ℂ) * (Real.sqrt w : ℂ) * Complex.I_sq
theorem realDF_transpose [DecidableEq Γ] (F : RMat Γ) : (realDF F)ᵀ = -realDF F := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> by_cases h : i = j <;>
    simp [realDF_def, diagExtract_apply, h, eq_comm]
theorem DG_realPack [DecidableEq Γ] (ρ Fa Fb : RMat Γ) :
    DG (realPack ρ Fa Fb) = realPack (realDRho ρ) (realDF Fb) (realDF Fa) := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> by_cases h : i = j <;>
    simp [DG_def, realPack_def, realDRho_def, realDF_def, diagExtract_apply, h, eq_comm]

section Trajectories
variable [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
/-- Combined complex increment $K = -h_0\,dt + \frac{u}{2} DG\,dt - \sqrt{u}\,dB$. -/
noncomputable def mainIncrementK (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (G : CMat Γ) :
    CMat Γ :=
  -(dt : ℂ) • h0Matrix ε μ r s + ((u * dt / 2 : ℝ) : ℂ) • DG G -
    sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz
/-- One Euler step $G_{k+1} = G_k + \Delta G_{k+1}$ of the complex Majorana SDE. -/
noncomputable def mainEulerStep (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (G : CMat Γ) :
    CMat Γ :=
  G + mainSDEIncrement G (mainIncrementK ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz G)
/-- Discrete Euler trajectory $G_k$ of the complex Majorana SDE starting from $G_0 = 0$. -/
noncomputable def mainEulerSeq (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) : ℕ → CMat Γ
  | 0 => 0
  | k + 1 => mainEulerStep ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (dx k) (dy k) (dz k)
      (mainEulerSeq sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz k)
/-- One Euler step of the real $2|\Gamma| \times 2|\Gamma|$ SDE system for $(\rho, F^a, F^b)$. -/
noncomputable def realEulerStep (dx dy : Γ → ℝ) (S : RealBlocks Γ) : RealBlocks Γ :=
  let dh := realDh ε μ r s u w₁ w₂ εu dt dx dy S.rho
  ⟨S.rho + realStepRho u dt dh S.rho S.fa S.fb, S.fa + realStepFa u dt dh S.rho S.fa S.fb,
    S.fb + realStepFb u dt dh S.rho S.fa S.fb⟩
/-- Discrete Euler trajectory $(\rho_k, F^a_k, F^b_k)$ of the real SDE system from $(0, 0, 0)$.
-/
noncomputable def realEulerSeq (dx dy : ℕ → Γ → ℝ) : ℕ → RealBlocks Γ
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => realEulerStep ε μ r s u w₁ w₂ εu dt (dx k) (dy k) (realEulerSeq dx dy k)

theorem dBMatrix_w3_zero_real {sqrtU ν₁ ν₂ ε₃ : ℂ}
    (hprod₁ : sqrtU * ν₁ = ((Real.sqrt |u| * Real.sqrt w₁ : ℝ) : ℂ))
    (hprod₂ : sqrtU * ν₂ = ((Real.sqrt |u| * Real.sqrt w₂ : ℝ) : ℂ))
    (dx dy : Γ → ℝ) (dz : Γ → ℂ) :
    sqrtU • dBMatrix ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃ (fun j ↦ (dx j : ℂ)) (fun j ↦ (dy j : ℂ)) dz =
      realPack (Real.sqrt |u| • ofSpinBlocks (Real.sqrt w₁ • Matrix.diagonal dx)
        (Real.sqrt w₂ • Matrix.diagonal dy) ((εu * Real.sqrt w₂) • Matrix.diagonal dy)
        ((-(εu * Real.sqrt w₁)) • Matrix.diagonal dx)) 0 0 := by
  have hm₁ {ν w} (hp : sqrtU * ν = ((Real.sqrt |u| * Real.sqrt w : ℝ) : ℂ)) (a : ℂ) :
      sqrtU * (a * ν) = a * ((Real.sqrt |u| * Real.sqrt w : ℝ) : ℂ) := by linear_combination a * hp
  have hm₂ {ν w} (hp : sqrtU * ν = ((Real.sqrt |u| * Real.sqrt w : ℝ) : ℂ)) (a b : ℂ) :
      sqrtU * (a * (ν * b)) = a * b * ((Real.sqrt |u| * Real.sqrt w : ℝ) : ℂ) := by
    linear_combination a * b * hp
  have hneg (i x : Γ) (c : ℂ) : -(if i = x then c else 0) = if i = x then -c else 0 := by
    split_ifs <;> ring
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  simp only [Matrix.smul_apply, dBMatrix_def, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
      simp [chanD_def, chanE_def, chanF_def, realPack_def, unitDiag_apply, mul_ite, hneg,
        hm₁ hprod₁, hm₁ hprod₂, hm₂ hprod₁, hm₂ hprod₂] <;> ring
  · fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
      simp [chanD_def, chanE_def, chanF_def, realPack_def, unitDiag_apply, hij, Ne.symm hij]
theorem mainIncrementK_realPack {sqrtU ν₁ ν₂ ε₃ : ℂ}
    (hprod₁ : sqrtU * ν₁ = ((Real.sqrt |u| * Real.sqrt w₁ : ℝ) : ℂ))
    (hprod₂ : sqrtU * ν₂ = ((Real.sqrt |u| * Real.sqrt w₂ : ℝ) : ℂ))
    (dx dy : Γ → ℝ) (dz : Γ → ℂ) (ρ Fa Fb : RMat Γ) :
    mainIncrementK ε μ r s u dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃
        (fun j ↦ (dx j : ℂ)) (fun j ↦ (dy j : ℂ)) dz (realPack ρ Fa Fb) =
      realPack (realDh ε μ r s u w₁ w₂ εu dt dx dy ρ)
        ((u * dt / 2) • realDF Fb) ((u * dt / 2) • realDF Fa) := by
  unfold mainIncrementK; rw [DG_realPack, dBMatrix_w3_zero_real u w₁ w₂ εu hprod₁ hprod₂]
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> simp [h0Matrix_def, realPack_def, realDh_def] <;> ring
theorem realStepRho_transpose (dh ρ Fa Fb : RMat Γ) (hFa : Faᵀ = -Fa) (hFb : Fbᵀ = -Fb) :
    (realStepRho u dt dh ρ Fa Fb)ᵀ = (1 / 2 : ℝ) • ((1 - Fb) * dhᵀ * (1 + Fa) - ρᵀ * dh * ρᵀ) +
      (u * dt / 4) • ((1 - Fb) * realDF Fa * ρᵀ - ρᵀ * realDF Fb * (1 + Fa)) := by
  simp only [realStepRho_def, transpose_add, transpose_smul, transpose_sub, transpose_mul,
    transpose_one, transpose_transpose, hFa, hFb, realDF_transpose, sub_neg_eq_add,
    ← sub_eq_add_neg, mul_neg, neg_mul, smul_sub, smul_neg, Matrix.mul_assoc]; abel
theorem realStepFa_transpose (dh ρ Fa Fb : RMat Γ) (hFa : Faᵀ = -Fa) :
    (realStepFa u dt dh ρ Fa Fb)ᵀ = -realStepFa u dt dh ρ Fa Fb := by
  simp only [realStepFa_def, transpose_add, transpose_smul, transpose_sub, transpose_mul,
    transpose_one, transpose_transpose, hFa, realDF_transpose, sub_neg_eq_add, ← sub_eq_add_neg,
    mul_neg, neg_mul, smul_sub, smul_neg, neg_add, neg_sub, Matrix.mul_assoc]; abel
theorem realStepFb_transpose (dh ρ Fa Fb : RMat Γ) (hFb : Fbᵀ = -Fb) :
    (realStepFb u dt dh ρ Fa Fb)ᵀ = -realStepFb u dt dh ρ Fa Fb := by
  simp only [realStepFb_def, transpose_add, transpose_smul, transpose_sub, transpose_mul,
    transpose_one, transpose_transpose, hFb, realDF_transpose, sub_neg_eq_add, ← sub_eq_add_neg,
    mul_neg, neg_mul, smul_sub, smul_neg, neg_add, neg_sub, Matrix.mul_assoc]; abel
theorem realEulerSeq_skew (dx dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy k; S.faᵀ = -S.fa ∧ S.fbᵀ = -S.fb := by
  induction k with
  | zero => simp [realEulerSeq]
  | succ k ih =>
      simp only [realEulerSeq, realEulerStep, transpose_add, neg_add,
        realStepFa_transpose _ _ _ _ _ _ ih.1, realStepFb_transpose _ _ _ _ _ _ ih.2, ih.1, ih.2,
        and_self]

/-- Single-step algebraic equivalence: `mainSDEIncrement` on `realPack ρ Fa Fb` agrees with
`realPack (realStepRho ...) (realStepFa ...) (realStepFb ...)`. -/
theorem mainSDEIncrement_realPack (dh ρ Fa Fb : RMat Γ) (hFa : Faᵀ = -Fa) (hFb : Fbᵀ = -Fb) :
    mainSDEIncrement (realPack ρ Fa Fb)
        (realPack dh ((u * dt / 2) • realDF Fb) ((u * dt / 2) • realDF Fa)) =
      realPack (realStepRho u dt dh ρ Fa Fb)
        (realStepFa u dt dh ρ Fa Fb) (realStepFb u dt dh ρ Fa Fb) := by
  have hmAdd (A B : RMat Γ) : (A + B).map mℂ = A.map mℂ + B.map mℂ := by ext p q; simp
  have hmSub (A B : RMat Γ) : (A - B).map mℂ = A.map mℂ - B.map mℂ := by ext p q; simp
  have hmMul (A B : RMat Γ) : (A * B).map mℂ = A.map mℂ * B.map mℂ := by
    ext p q; simp [Matrix.mul_apply]
  have hmSmul (r : ℝ) (A : RMat Γ) : (r • A).map mℂ = (r : ℂ) • A.map mℂ := by ext p q; simp
  have hmOne : (1 : RMat Γ).map mℂ = 1 := by ext p q; simp [Matrix.one_apply, apply_ite]
  set c : ℂ := ((u * dt / 2 : ℝ) : ℂ)
  set LFa := 1 - Fa.map mℂ with hLFa; set RFa := 1 + Fa.map mℂ with hRFa
  set LFb := 1 - Fb.map mℂ with hLFb; set RFb := 1 + Fb.map mℂ with hRFb
  have hSub : realPack ρ Fa Fb - Complex.I • (1 : CMat Γ) =
      ofFlavorBlocks ((-Complex.I) • LFa) (ρ.map mℂ) (-ρᵀ.map mℂ) ((-Complex.I) • LFb) := by
    ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> by_cases h : σ₁ = σ₂ ∧ i = j <;>
      simp [realPack_def, LFa, LFb, h] <;> ring
  have hAdd : realPack ρ Fa Fb + Complex.I • (1 : CMat Γ) =
      ofFlavorBlocks (Complex.I • RFa) (ρ.map mℂ) (-ρᵀ.map mℂ) (Complex.I • RFb) := by
    ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> by_cases h : σ₁ = σ₂ ∧ i = j <;>
      simp [realPack_def, RFa, RFb, h] <;> ring
  have hK : realPack dh ((u * dt / 2) • realDF Fb) ((u * dt / 2) • realDF Fa) =
      ofFlavorBlocks ((Complex.I * c) • (realDF Fb).map mℂ) (dh.map mℂ) (-dhᵀ.map mℂ)
        ((Complex.I * c) • (realDF Fa).map mℂ) := by simp only [realPack_def, hmSmul, smul_smul, c]
  have hA : Complex.I * (Complex.I * c) = -c := by linear_combination c * Complex.I_sq
  have hB : Complex.I * c * Complex.I = -c := by linear_combination c * Complex.I_sq
  have hD : ((1 / 2 : ℝ) : ℂ) * c = ((u * dt / 4 : ℝ) : ℂ) := by simp only [c]; push_cast; ring
  have hE : ((1 / 2 : ℝ) : ℂ) * (Complex.I * c) = Complex.I * ((u * dt / 4 : ℝ) : ℂ) := by
    simp only [c]; push_cast; ring
  have hF : ((1 / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [mainSDEIncrement_def, hSub, hAdd, hK, ofFlavorBlocks_mul, ofFlavorBlocks_mul,
    ofFlavorBlocks_smul, realPack_def]
  congr 1 <;>
  · try rw [realStepRho_transpose u dt dh ρ Fa Fb hFa hFb]
    simp only [realStepFa_def, realStepRho_def, realStepFb_def, hmAdd, hmSub, hmSmul, hmMul,
      hmOne, ← hLFa, ← hRFa, ← hLFb, ← hRFb, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, smul_neg, neg_smul, smul_smul, mul_neg, neg_mul, neg_neg, neg_add,
      neg_sub, Matrix.mul_assoc, hA, hB, Complex.I_mul_I, mul_one, h12, hD, hE, hF]; abel

/-- Real-block reduction of the complex Majorana SDE for $w_3 = 0$,
$\varepsilon_1 = \varepsilon_2 = \varepsilon_u$, and $\sqrt{u}\,\nu_m = \sqrt{|u|}\sqrt{w_m}$:
`mainEulerSeq` equals `realPack` of `realEulerSeq`, with skew $F^a, F^b, G$ and
$\mathrm{Re}[G^{aa}] = \mathrm{Re}[G^{bb}] = \mathrm{Im}[G^{ab}] = \mathrm{Im}[G^{ba}] = 0$. -/
theorem theorem_3_1 {sqrtU ν₁ ν₂ ε₃ : ℂ}
    (hprod₁ : sqrtU * ν₁ = ((Real.sqrt |u| * Real.sqrt w₁ : ℝ) : ℂ))
    (hprod₂ : sqrtU * ν₂ = ((Real.sqrt |u| * Real.sqrt w₂ : ℝ) : ℂ))
    (dx dy : ℕ → Γ → ℝ) (dz : ℕ → Γ → ℂ) (k : ℕ) :
    let G := mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃
      (fun n j ↦ (dx n j : ℂ)) (fun n j ↦ (dy n j : ℂ)) dz k
    let S := realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy k
    G = realPack S.rho S.fa S.fb ∧ S.faᵀ = -S.fa ∧ S.fbᵀ = -S.fb ∧ Gᵀ = -G ∧
      (∀ p q, (flavorBlock G 0 0 p q).re = 0) ∧ (∀ p q, (flavorBlock G 1 1 p q).re = 0) ∧
      (∀ p q, (flavorBlock G 0 1 p q).im = 0) ∧ (∀ p q, (flavorBlock G 1 0 p q).im = 0) := by
  suffices hEq : mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃
      (fun n j ↦ (dx n j : ℂ)) (fun n j ↦ (dy n j : ℂ)) dz k =
      let S := realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy k; realPack S.rho S.fa S.fb by
    obtain ⟨hFa, hFb⟩ := realEulerSeq_skew ε μ r s u w₁ w₂ εu dt dx dy k
    refine ⟨hEq, hFa, hFb, hEq ▸ realPack_transpose hFa hFb, ?_, ?_, ?_, ?_⟩ <;>
      intro p q <;> simp [hEq, realPack_def]
  induction k with
  | zero => simp [mainEulerSeq, realEulerSeq, realPack_zero]
  | succ k ih =>
      obtain ⟨hFa, hFb⟩ := realEulerSeq_skew ε μ r s u w₁ w₂ εu dt dx dy k
      dsimp only [mainEulerSeq, mainEulerStep, realEulerSeq, realEulerStep]
      rw [ih, mainIncrementK_realPack ε μ r s u w₁ w₂ εu dt hprod₁ hprod₂,
        mainSDEIncrement_realPack u dt _ _ _ _ hFa hFb, ← realPack_add]

/-- Canonical-branch specialization using `hsSqrtU` and `hsNu`. -/
theorem theorem_3_1_hsBranch (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (ε₃ : ℂ) (dx dy : ℕ → Γ → ℝ) (dz : ℕ → Γ → ℂ) (k : ℕ) :
    (hsSqrtU u εu) ^ 2 = (u : ℂ) ∧ (hsNu w₁ εu) ^ 2 = ((w₁ * εu : ℝ) : ℂ) ∧
      (hsNu w₂ εu) ^ 2 = ((w₂ * εu : ℝ) : ℂ) ∧ mainEulerSeq ε μ r s u dt (hsSqrtU u εu)
        (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (fun n j ↦ (dx n j : ℂ))
        (fun n j ↦ (dy n j : ℂ)) dz k =
      let S := realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy k; realPack S.rho S.fa S.fb :=
  ⟨hsSqrtU_sq hεu hu, hsNu_sq hw₁ hεu, hsNu_sq hw₂ hεu, (theorem_3_1 ε μ r s u w₁ w₂ εu dt
    (hsSqrtU_mul_hsNu u w₁ εu) (hsSqrtU_mul_hsNu u w₂ εu) dx dy dz k).1⟩

/-- Real expression for the energy functional $W(G)$ on `realPack ρ Fa Fb`. -/
noncomputable def realEnergyW (ρ Fa Fb : RMat Γ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace ((ε - μ • (1 : Matrix Γ Γ ℝ)) *
      (spinBlock ρ .up .up + spinBlock ρ .down .down) +
      (s + r) • spinBlock ρ .down .up + (s - r) • spinBlock ρ .up .down) +
    (u / 4) * ∑ j : Γ, (spinBlock ρ .up .up j j * spinBlock ρ .down .down j j -
      spinBlock ρ .up .down j j * spinBlock ρ .down .up j j +
      spinBlock Fa .up .down j j * spinBlock Fb .up .down j j)
theorem energyW_realPack (ρ Fa Fb : RMat Γ) :
    energyW ε μ r s u (realPack ρ Fa Fb) = (realEnergyW ε μ r s u ρ Fa Fb : ℂ) := by
  simp only [energyW_def, realEnergyW, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    subBlock_apply, spinBlock_apply, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01,
    ofFlavorBlocks_11, smul_eq_mul, Complex.coe_algebraMap]
  push_cast; congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases h : i = j <;> simp [h]
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination -(Fa (.up, j) (.down, j) : ℂ) * (Fb (.up, j) (.down, j) : ℂ) * Complex.I_sq
theorem energyW_realPack_im (ρ Fa Fb : RMat Γ) :
    (energyW ε μ r s u (realPack ρ Fa Fb)).im = 0 := by rw [energyW_realPack, Complex.ofReal_im]
end Trajectories
end Theorem3_1

section Theorem3_2a
variable {Γ : Type*}
/-- Predicate stating that a $2|\Gamma| \times 2|\Gamma|$ matrix is spin-block diagonal. -/
def IsSpinDiag (M : RMat Γ) : Prop := spinBlock M .up .down = 0 ∧ spinBlock M .down .up = 0
section IsSpinDiagAPI
variable {A B : RMat Γ}
theorem IsSpinDiag.zero : IsSpinDiag (0 : RMat Γ) := ⟨rfl, rfl⟩
theorem IsSpinDiag.add (hA : IsSpinDiag A) (hB : IsSpinDiag B) : IsSpinDiag (A + B) := by
  simp [IsSpinDiag, hA.1, hA.2, hB.1, hB.2]
theorem IsSpinDiag.sub (hA : IsSpinDiag A) (hB : IsSpinDiag B) : IsSpinDiag (A - B) := by
  simp [IsSpinDiag, hA.1, hA.2, hB.1, hB.2]
theorem IsSpinDiag.smul (c : ℝ) (h : IsSpinDiag A) : IsSpinDiag (c • A) := by
  simp [IsSpinDiag, h.1, h.2]
theorem IsSpinDiag.transpose (h : IsSpinDiag A) : IsSpinDiag Aᵀ := by simp [IsSpinDiag, h.1, h.2]
theorem IsSpinDiag.mul [Fintype Γ] (hA : IsSpinDiag A) (hB : IsSpinDiag B) : IsSpinDiag (A * B) :=
  ⟨by simp [spinBlock_mul, hA.1, hB.1], by simp [spinBlock_mul, hA.2, hB.2]⟩
theorem IsSpinDiag.spinBlock_mul [Fintype Γ] (hA : IsSpinDiag A) (hB : IsSpinDiag B) (σ : Spin) :
    spinBlock (A * B) σ σ = spinBlock A σ σ * spinBlock B σ σ := by
  cases σ <;> simp [Papers.arxiv_2511_13581.spinBlock_mul, hA.1, hA.2, hB.1, hB.2]
theorem IsSpinDiag.one [DecidableEq Γ] : IsSpinDiag (1 : RMat Γ) := by simp [IsSpinDiag]
theorem IsSpinDiag.realDF_eq_zero [DecidableEq Γ] {F : RMat Γ} (hF : IsSpinDiag F) :
    realDF F = 0 := by ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [realDF_def, hF.1]
end IsSpinDiagAPI

/-- State quadruple $(\rho_{\uparrow\uparrow}, \rho_{\downarrow\downarrow},
F_{\uparrow\uparrow}, F_{\downarrow\downarrow})$ for the $w_1 = 1$, $r = s = 0$ reduction. -/
@[ext] structure W1SpinBlocks (Γ : Type*) where
  /-- Spin-up density block $\rho_{\uparrow\uparrow}$. -/
  rhoUp : Matrix Γ Γ ℝ
  /-- Spin-down density block $\rho_{\downarrow\downarrow}$. -/
  rhoDown : Matrix Γ Γ ℝ
  /-- Spin-up Majorana block $F_{\uparrow\uparrow}$. -/
  fUp : Matrix Γ Γ ℝ
  /-- Spin-down Majorana block $F_{\downarrow\downarrow}$. -/
  fDown : Matrix Γ Γ ℝ

section W1Dec
variable [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ s u εu dt : ℝ)
theorem realDh_w1_r_zero_transpose (dx dy : Γ → ℝ) {ρ : RMat Γ} (hε : εᵀ = ε) (hρ : ρᵀ = ρ) :
    (realDh ε μ 0 s u 1 0 εu dt dx dy ρ)ᵀ = realDh ε μ 0 s u 1 0 εu dt dx dy ρ := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  have hεij : ε j i = ε i j := congr_fun (congr_fun hε i) j
  have hρij : ρ (.down, j) (.up, j) = ρ (.up, j) (.down, j) :=
    congr_fun (congr_fun hρ (.up, j)) (.down, j)
  cases σ <;> cases τ <;> by_cases h : i = j <;>
    simp [realDh_def, h0UpperReal_def, realDRho_def, diagExtract_apply, h, eq_comm, hεij, hρij]
/-- Reduced $\Gamma \times \Gamma$ increment $dh_{\sigma\sigma}$ for $w_1 = 1$, $r = s = 0$. -/
noncomputable def w1ReducedDh (dx : Γ → ℝ) (ρOpp : Matrix Γ Γ ℝ) (σ : Spin) : Matrix Γ Γ ℝ :=
  -(dt • (ε - μ • (1 : Matrix Γ Γ ℝ))) - ((u * dt / 2) • diagExtract ρOpp) +
    (match σ with | .up => -Real.sqrt |u| | .down => εu * Real.sqrt |u|) • Matrix.diagonal dx
theorem spinBlock_realDh_w1_rs_zero (dx dy : Γ → ℝ) (ρ : RMat Γ) (σ : Spin) :
    spinBlock (realDh ε μ 0 0 u 1 0 εu dt dx dy ρ) σ σ =
      w1ReducedDh ε μ u εu dt dx (spinBlock ρ σ.flip σ.flip) σ := by
  cases σ <;> ext i j <;>
    simp [realDh_def, w1ReducedDh, h0UpperReal_def, realDRho_def, diagExtract_apply] <;> ring

variable [Fintype Γ]
theorem realStepFb_eq_realStepFa_of_symm {dh ρ Fa Fb : RMat Γ} (hFb : Fb = Fa) (hρ : ρᵀ = ρ)
    (hdh : dhᵀ = dh) : realStepFb u dt dh ρ Fa Fb = realStepFa u dt dh ρ Fa Fb := by
  simp [realStepFb_def, realStepFa_def, hFb, hρ, hdh]
theorem realStepRho_transpose_of_symm {dh ρ Fa Fb : RMat Γ} (hFa : Faᵀ = -Fa) (hFb : Fb = Fa)
    (hρ : ρᵀ = ρ) (hdh : dhᵀ = dh) : (realStepRho u dt dh ρ Fa Fb)ᵀ = realStepRho u dt dh ρ Fa Fb :=
  by rw [hFb, realStepRho_transpose u dt dh ρ Fa Fa hFa hFa, realStepRho_def, hρ, hdh]

/-- Spin-block symmetry preservation for $w_1 = 1$, $w_2 = 0$, $r = 0$, and
$\varepsilon^T = \varepsilon$: every step satisfies $F^b_k = F^a_k$ and $\rho_k^T = \rho_k$. -/
theorem theorem_3_2_a_r_zero (hε : εᵀ = ε) (dx dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := realEulerSeq ε μ 0 s u 1 0 εu dt dx dy k; S.fb = S.fa ∧ S.rhoᵀ = S.rho := by
  induction k with
  | zero => simp [realEulerSeq]
  | succ k ih =>
      obtain ⟨hFa, _⟩ := realEulerSeq_skew ε μ 0 s u 1 0 εu dt dx dy k
      have hdh := realDh_w1_r_zero_transpose ε μ s u εu dt (dx k) (dy k) hε ih.2
      simp only [realEulerSeq, realEulerStep, transpose_add]
      exact ⟨by rw [realStepFb_eq_realStepFa_of_symm u dt ih.1 ih.2 hdh, ih.1],
        by rw [realStepRho_transpose_of_symm u dt hFa ih.1 ih.2 hdh, ih.2]⟩

/-- Reduced $\Gamma \times \Gamma$ density increment $d\rho_{\sigma\sigma}$. -/
noncomputable def w1ReducedStepRho (dh ρ F : Matrix Γ Γ ℝ) : Matrix Γ Γ ℝ :=
  (1 / 2 : ℝ) • ((1 - F) * dh * (1 + F) - ρ * dh * ρ)
/-- Reduced $\Gamma \times \Gamma$ Majorana increment $dF_{\sigma\sigma}$. -/
noncomputable def w1ReducedStepF (dh ρ F : Matrix Γ Γ ℝ) : Matrix Γ Γ ℝ :=
  (1 / 2 : ℝ) • ((1 - F) * dh * ρ - ρ * dh * (1 + F))
/-- One Euler step of the reduced $\Gamma \times \Gamma$ system for $w_1 = 1$, $r = s = 0$. -/
noncomputable def w1ReducedStep (dx : Γ → ℝ) (S : W1SpinBlocks Γ) : W1SpinBlocks Γ :=
  let du := w1ReducedDh ε μ u εu dt dx S.rhoDown .up
  let dd := w1ReducedDh ε μ u εu dt dx S.rhoUp .down
  ⟨S.rhoUp + w1ReducedStepRho du S.rhoUp S.fUp, S.rhoDown + w1ReducedStepRho dd S.rhoDown S.fDown,
    S.fUp + w1ReducedStepF du S.rhoUp S.fUp, S.fDown + w1ReducedStepF dd S.rhoDown S.fDown⟩
/-- Discrete Euler trajectory of the reduced $w_1 = 1$ system starting from $(0, 0, 0, 0)$. -/
noncomputable def w1ReducedSeq (dx : ℕ → Γ → ℝ) : ℕ → W1SpinBlocks Γ
  | 0 => ⟨0, 0, 0, 0⟩
  | k + 1 => w1ReducedStep ε μ u εu dt (dx k) (w1ReducedSeq dx k)
/-- Reduced energy functional $W(G)$ for $w_1 = 1$, $r = s = 0$. -/
noncomputable def w1ReducedEnergyW (ρUp ρDown : Matrix Γ Γ ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace ((ε - μ • (1 : Matrix Γ Γ ℝ)) * (ρUp + ρDown)) +
    (u / 4) * ∑ j : Γ, ρUp j j * ρDown j j
theorem spinBlock_realStepRho_diag {dh ρ Fa Fb : RMat Γ} (hFb : Fb = Fa) (hdhSym : dhᵀ = dh)
    (hdh : IsSpinDiag dh) (hρ : IsSpinDiag ρ) (hFa : IsSpinDiag Fa) (σ : Spin) :
    spinBlock (realStepRho u dt dh ρ Fa Fb) σ σ =
      w1ReducedStepRho (spinBlock dh σ σ) (spinBlock ρ σ σ) (spinBlock Fa σ σ) := by
  subst hFb; rw [realStepRho_def, hFa.realDF_eq_zero, hdhSym]
  simp only [mul_zero, zero_mul, sub_self, smul_zero, add_zero, spinBlock_smul, spinBlock_sub]
  rw [((IsSpinDiag.one.sub hFa).mul hdh).spinBlock_mul (IsSpinDiag.one.add hFa) σ,
    (IsSpinDiag.one.sub hFa).spinBlock_mul hdh σ, (hρ.mul hdh).spinBlock_mul hρ σ,
    hρ.spinBlock_mul hdh σ]; simp [w1ReducedStepRho]
theorem spinBlock_realStepFa_diag {dh ρ Fa Fb : RMat Γ} (hFb : Fb = Fa) (hρSym : ρᵀ = ρ)
    (hdhSym : dhᵀ = dh) (hdh : IsSpinDiag dh) (hρ : IsSpinDiag ρ) (hFa : IsSpinDiag Fa)
    (σ : Spin) : spinBlock (realStepFa u dt dh ρ Fa Fb) σ σ =
      w1ReducedStepF (spinBlock dh σ σ) (spinBlock ρ σ σ) (spinBlock Fa σ σ) := by
  subst hFb; rw [realStepFa_def, hFa.realDF_eq_zero, hρSym, hdhSym]
  simp only [mul_zero, zero_mul, sub_self, smul_zero, add_zero, spinBlock_smul, spinBlock_sub]
  rw [((IsSpinDiag.one.sub hFa).mul hdh).spinBlock_mul hρ σ,
    (IsSpinDiag.one.sub hFa).spinBlock_mul hdh σ,
    (hρ.mul hdh).spinBlock_mul (IsSpinDiag.one.add hFa) σ, hρ.spinBlock_mul hdh σ]
  simp [w1ReducedStepF]
theorem energyW_w1_rs_zero {ρ Fa Fb : RMat Γ} (hρ : IsSpinDiag ρ) (hFa : IsSpinDiag Fa) :
    energyW ε μ 0 0 u (realPack ρ Fa Fb) =
      (w1ReducedEnergyW ε μ u (spinBlock ρ .up .up) (spinBlock ρ .down .down) : ℂ) := by
  rw [energyW_realPack]; congr 1
  dsimp only [realEnergyW, w1ReducedEnergyW]; rw [hρ.1, hρ.2, hFa.1]; simp

/-- Full $r = s = 0$ spin-block reduction for $w_1 = 1$: off-diagonal spin blocks vanish,
diagonal blocks follow `w1ReducedSeq`, and $W$ reduces to `w1ReducedEnergyW`. -/
theorem theorem_3_2_a_rs_zero (hε : εᵀ = ε) (dx dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := realEulerSeq ε μ 0 0 u 1 0 εu dt dx dy k; let R := w1ReducedSeq ε μ u εu dt dx k
    S.fb = S.fa ∧ S.rhoᵀ = S.rho ∧ IsSpinDiag S.rho ∧ IsSpinDiag S.fa ∧
      spinBlock S.rho .up .up = R.rhoUp ∧ spinBlock S.rho .down .down = R.rhoDown ∧
      spinBlock S.fa .up .up = R.fUp ∧ spinBlock S.fa .down .down = R.fDown ∧
      energyW ε μ 0 0 u (realPack S.rho S.fa S.fb) =
        (w1ReducedEnergyW ε μ u R.rhoUp R.rhoDown : ℂ) := by
  suffices h :
      let S := realEulerSeq ε μ 0 0 u 1 0 εu dt dx dy k; let R := w1ReducedSeq ε μ u εu dt dx k
      IsSpinDiag S.rho ∧ IsSpinDiag S.fa ∧ spinBlock S.rho .up .up = R.rhoUp ∧
        spinBlock S.rho .down .down = R.rhoDown ∧ spinBlock S.fa .up .up = R.fUp ∧
        spinBlock S.fa .down .down = R.fDown by
    obtain ⟨hFb, hρSym⟩ := theorem_3_2_a_r_zero ε μ 0 u εu dt hε dx dy k
    exact ⟨hFb, hρSym, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      by rw [energyW_w1_rs_zero ε μ u h.1 h.2.1, h.2.2.1, h.2.2.2.1]⟩
  induction k with
  | zero => simp [realEulerSeq, w1ReducedSeq, IsSpinDiag.zero]
  | succ k ih =>
      rcases ih with ⟨hρD, hFaD, hru, hrd, hfu, hfd⟩
      obtain ⟨hFb, hρSym⟩ := theorem_3_2_a_r_zero ε μ 0 u εu dt hε dx dy k
      dsimp only [realEulerSeq, realEulerStep, w1ReducedSeq, w1ReducedStep]
      set S := realEulerSeq ε μ 0 0 u 1 0 εu dt dx dy k
      have hdhSym := realDh_w1_r_zero_transpose ε μ 0 u εu dt (dx k) (dy k) hε hρSym
      set dh := realDh ε μ 0 0 u 1 0 εu dt (dx k) (dy k) S.rho
      have hdhD : IsSpinDiag dh := ⟨by ext i j; simp [dh, realDh_def, h0UpperReal_def,
          realDRho_def, hρD.2], by ext i j; simp [dh, realDh_def, h0UpperReal_def, realDRho_def,
          hρD.1]⟩
      have hFbD : IsSpinDiag S.fb := hFb ▸ hFaD
      have hρS : IsSpinDiag (realStepRho u dt dh S.rho S.fa S.fb) := by
        rw [realStepRho_def, hFaD.realDF_eq_zero, hFbD.realDF_eq_zero]
        simpa using ((((IsSpinDiag.one.sub hFaD).mul hdhD).mul (IsSpinDiag.one.add hFbD)).sub
          ((hρD.mul hdhD.transpose).mul hρD)).smul (1 / 2 : ℝ)
      have hFS : IsSpinDiag (realStepFa u dt dh S.rho S.fa S.fb) := by
        rw [realStepFa_def, hFaD.realDF_eq_zero, hFbD.realDF_eq_zero]
        simpa using ((((IsSpinDiag.one.sub hFaD).mul hdhD).mul hρD.transpose).sub
          ((hρD.mul hdhD.transpose).mul (IsSpinDiag.one.add hFaD))).smul (1 / 2 : ℝ)
      have hStepρ := spinBlock_realStepRho_diag u dt hFb hdhSym hdhD hρD hFaD
      have hStepF := spinBlock_realStepFa_diag u dt hFb hρSym hdhSym hdhD hρD hFaD
      refine ⟨hρD.add hρS, hFaD.add hFS, ?_, ?_, ?_, ?_⟩ <;>
        simp only [spinBlock_add, hStepρ, hStepF, dh, spinBlock_realDh_w1_rs_zero,
          Spin.flip_up, Spin.flip_down, hru, hrd, hfu, hfd]
theorem w1ReducedSeq_symm_skew (hε : εᵀ = ε) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let R := w1ReducedSeq ε μ u εu dt dx k
    R.rhoUpᵀ = R.rhoUp ∧ R.rhoDownᵀ = R.rhoDown ∧ R.fUpᵀ = -R.fUp ∧ R.fDownᵀ = -R.fDown := by
  obtain ⟨_, hρSym, _, _, hru, hrd, hfu, hfd, _⟩ :=
    theorem_3_2_a_rs_zero ε μ u εu dt hε dx (fun _ _ ↦ 0) k
  obtain ⟨hFaSkew, _⟩ := realEulerSeq_skew ε μ 0 0 u 1 0 εu dt dx (fun _ _ ↦ 0) k
  exact ⟨by rw [← hru, ← spinBlock_transpose, hρSym], by rw [← hrd, ← spinBlock_transpose, hρSym],
    by rw [← hfu, ← spinBlock_transpose, hFaSkew, spinBlock_neg],
    by rw [← hfd, ← spinBlock_transpose, hFaSkew, spinBlock_neg]⟩
end W1Dec
end Theorem3_2a

section Theorem3_2b
variable {Γ : Type*}
/-- State pair $(\rho, F)$ for the compact $w_2 = 1$ system. -/
@[ext] structure W2SpinPair (Γ : Type*) where
  /-- Flavor-off-diagonal block $\rho = G^{ab}$. -/
  rho : RMat Γ
  /-- Majorana-$a$ block $F = F^a = -i G^{aa}$ (with $F^b = P F P$). -/
  f : RMat Γ

section W2Dec
variable [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ r s u εu dt : ℝ)
/-- Effective increment $dh$ in the compact $w_2 = 1$ representation. -/
noncomputable def w2ReducedDh (dy : Γ → ℝ) (ρ : RMat Γ) : RMat Γ :=
  -(dt • h0UpperReal ε μ r s) + ((u * dt / 2) • realDRho ρ) -
    Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal dy) (εu • Matrix.diagonal dy) 0
theorem realDh_w2_eq_w2ReducedDh (dx dy : Γ → ℝ) (ρ : RMat Γ) :
    realDh ε μ r s u 0 1 εu dt dx dy ρ = w2ReducedDh ε μ r s u εu dt dy ρ := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [realDh_def, w2ReducedDh]
variable [Fintype Γ]
theorem swapP_conj_spinBlock (M : RMat Γ) (σ τ : Spin) :
    spinBlock (swapP * M * swapP) σ τ = spinBlock M σ.flip τ.flip := by
  ext i j; simp only [spinBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Spin.sum_eq]
  cases σ <;> cases τ <;> simp [swapP_def, Matrix.one_apply]
theorem swapP_conj_invol (M : RMat Γ) : swapP * (swapP * M * swapP) * swapP = M := by
  simp [← Matrix.mul_assoc, swapP_mul_self]; simp [Matrix.mul_assoc, swapP_mul_self]
theorem swapP_conj_transpose (M : RMat Γ) : (swapP * M * swapP)ᵀ = swapP * Mᵀ * swapP := by
  simp [transpose_mul, swapP_transpose, Matrix.mul_assoc]
theorem swapP_conj_realDF (F : RMat Γ) : swapP * realDF F * swapP = -realDF F := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; simpa [realDF_def, diagExtract_apply] using (congr_fun (congr_fun
    (swapP_conj_spinBlock (realDF F) σ τ) i) j).trans (by cases σ <;> cases τ <;> simp [realDF_def])
theorem realDF_swapP_conj_of_skew {F : RMat Γ} (hF : Fᵀ = -F) :
    realDF (swapP * F * swapP) = -realDF F := by
  have hblk : spinBlock (swapP * F * swapP) .up .down = -(spinBlock F .up .down)ᵀ := by
    rw [swapP_conj_spinBlock, Spin.flip_up, Spin.flip_down]
    simpa [spinBlock_transpose, spinBlock_neg] using
      congr_arg Matrix.transpose (congr_arg (fun M ↦ spinBlock M .up .down) hF)
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> by_cases h : i = j <;>
    simp [realDF_def, hblk, diagExtract_apply, h]
theorem swapP_conj_realDh_w2 (dx dy : Γ → ℝ) {ρ : RMat Γ}
    (hε : εᵀ = ε) (hρ : ρᵀ = swapP * ρ * swapP) :
    swapP * realDh ε μ r s u 0 1 εu dt dx dy ρ * swapP =
      (realDh ε μ r s u 0 1 εu dt dx dy ρ)ᵀ := by
  set dh := realDh ε μ r s u 0 1 εu dt dx dy ρ; ext ⟨σ, i⟩ ⟨τ, j⟩
  have hblk := congr_fun (congr_fun (swapP_conj_spinBlock dh σ τ) i) j
  have hεij : ε j i = ε i j := congr_fun (congr_fun hε i) j
  have hdu : ρ (.up, j) (.up, j) = ρ (.down, j) (.down, j) := by
    simpa [spinBlock_apply] using (congr_fun (congr_fun hρ (.up, j)) (.up, j)).trans
      (congr_fun (congr_fun (swapP_conj_spinBlock ρ .up .up) j) j)
  simp only [spinBlock_apply] at hblk; rw [hblk]
  cases σ <;> cases τ <;> by_cases h : i = j <;>
    simp [dh, realDh_def, h0UpperReal_def, realDRho_def, h, eq_comm, hεij, hdu]
theorem eq_swapP_conj_iff_blocks (Fa Fb : RMat Γ) : Fb = swapP * Fa * swapP ↔
    spinBlock Fb .up .up = spinBlock Fa .down .down ∧
      spinBlock Fb .up .down = spinBlock Fa .down .up ∧
      spinBlock Fb .down .up = spinBlock Fa .up .down ∧
      spinBlock Fb .down .down = spinBlock Fa .up .up := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h, swapP_conj_spinBlock]
  · rintro ⟨huu, hud, hdu, hdd⟩
    rw [← ofSpinBlocks_spinBlock Fb, ← ofSpinBlocks_spinBlock (swapP * Fa * swapP)]
    simp [swapP_conj_spinBlock, huu, hud, hdu, hdd]
theorem transpose_eq_swapP_conj_iff_blocks (ρ : RMat Γ) : ρᵀ = swapP * ρ * swapP ↔
    (spinBlock ρ .up .up)ᵀ = spinBlock ρ .down .down ∧
      (spinBlock ρ .down .up)ᵀ = spinBlock ρ .down .up ∧
      (spinBlock ρ .up .down)ᵀ = spinBlock ρ .up .down ∧
      (spinBlock ρ .down .down)ᵀ = spinBlock ρ .up .up := by
  rw [eq_swapP_conj_iff_blocks]; simp [spinBlock_transpose]
private lemma swapP_conj_mul (A B : RMat Γ) :
    swapP * (A * B) * swapP = (swapP * A * swapP) * (swapP * B * swapP) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc swapP swapP, swapP_mul_self, Matrix.one_mul]
private lemma swapP_conj_lin (a b : ℝ) (X₁ X₂ Y₁ Y₂ : RMat Γ) :
    swapP * (a • (X₁ - X₂) + b • (Y₁ - Y₂)) * swapP = a • (swapP * X₁ * swapP -
      swapP * X₂ * swapP) + b • (swapP * Y₁ * swapP - swapP * Y₂ * swapP) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
private lemma swapP_conj_one_sub (A : RMat Γ) : swapP * (1 - A) * swapP = 1 - swapP * A * swapP :=
  by simp [Matrix.mul_sub, Matrix.sub_mul, swapP_mul_self]
private lemma swapP_conj_one_add (A : RMat Γ) : swapP * (1 + A) * swapP = 1 + swapP * A * swapP :=
  by simp [Matrix.mul_add, Matrix.add_mul, swapP_mul_self]

/-- Single-step preservation of $\rho^T = P \rho P$ in the $w_2 = 1$ representation. -/
theorem realStepRho_transpose_eq_swapP_conj {dh ρ Fa Fb : RMat Γ}
    (hFa : Faᵀ = -Fa) (hFb : Fb = swapP * Fa * swapP)
    (hρ : ρᵀ = swapP * ρ * swapP) (hdh : swapP * dh * swapP = dhᵀ) :
    (realStepRho u dt dh ρ Fa Fb)ᵀ = swapP * realStepRho u dt dh ρ Fa Fb * swapP := by
  have hFbSkew : Fbᵀ = -Fb := by rw [hFb, swapP_conj_transpose, hFa, mul_neg, neg_mul]
  have hFb' : swapP * Fb * swapP = Fa := by rw [hFb, swapP_conj_invol]
  have hdh' : swapP * dhᵀ * swapP = dh := by rw [← hdh, swapP_conj_invol]
  have hDF : realDF Fb = -realDF Fa := hFb ▸ realDF_swapP_conj_of_skew hFa
  rw [realStepRho_transpose u dt dh ρ Fa Fb hFa hFbSkew, realStepRho_def]
  simp only [swapP_conj_lin, swapP_conj_mul, swapP_conj_one_sub, swapP_conj_one_add,
    swapP_conj_realDF, ← hFb, hFb', hdh, hdh', ← hρ]; rw [hDF, neg_neg]
/-- Single-step preservation of $F^b = P F^a P$ in the $w_2 = 1$ representation. -/
theorem realStepFb_eq_swapP_conj_realStepFa {dh ρ Fa Fb : RMat Γ}
    (hFa : Faᵀ = -Fa) (hFb : Fb = swapP * Fa * swapP)
    (hρ : ρᵀ = swapP * ρ * swapP) (hdh : swapP * dh * swapP = dhᵀ) :
    realStepFb u dt dh ρ Fa Fb = swapP * realStepFa u dt dh ρ Fa Fb * swapP := by
  have hρ' : swapP * ρᵀ * swapP = ρ := by rw [hρ, swapP_conj_invol]
  have hdh' : swapP * dhᵀ * swapP = dh := by rw [← hdh, swapP_conj_invol]
  have hDF : realDF Fb = -realDF Fa := hFb ▸ realDF_swapP_conj_of_skew hFa
  rw [realStepFa_def, realStepFb_def]
  simp only [swapP_conj_lin, swapP_conj_mul, swapP_conj_one_sub, swapP_conj_one_add,
    swapP_conj_realDF, ← hFb, hdh, hdh', ← hρ, hρ']; rw [hDF, neg_neg]

/-- Reduced increment $d\rho$ in the $w_2 = 1$ representation. -/
noncomputable def w2ReducedStepRho (dh ρ F : RMat Γ) : RMat Γ :=
  let Ft := swapP * F * swapP
  (1 / 2 : ℝ) • ((1 - F) * dh * (1 + Ft) - ρ * dhᵀ * ρ) -
    (u * dt / 4) • ((1 - F) * realDF F * ρ + ρ * realDF F * (1 + Ft))
/-- Reduced increment $dF$ in the $w_2 = 1$ representation. -/
noncomputable def w2ReducedStepF (dh ρ F : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((1 - F) * dh * ρᵀ - ρ * dhᵀ * (1 + F)) -
    (u * dt / 4) • ((1 - F) * realDF F * (1 + F) + ρ * realDF F * ρᵀ)
/-- One Euler step of the compact $w_2 = 1$ system. -/
noncomputable def w2ReducedStep (dy : Γ → ℝ) (S : W2SpinPair Γ) : W2SpinPair Γ :=
  let dh := w2ReducedDh ε μ r s u εu dt dy S.rho
  ⟨S.rho + w2ReducedStepRho u dt dh S.rho S.f, S.f + w2ReducedStepF u dt dh S.rho S.f⟩
/-- Discrete Euler trajectory of the compact $w_2 = 1$ system from $(0, 0)$. -/
noncomputable def w2ReducedSeq (dy : ℕ → Γ → ℝ) : ℕ → W2SpinPair Γ
  | 0 => ⟨0, 0⟩
  | k + 1 => w2ReducedStep ε μ r s u εu dt (dy k) (w2ReducedSeq dy k)
theorem realStepRho_eq_w2ReducedStepRho {dh ρ Fa Fb : RMat Γ}
    (hFa : Faᵀ = -Fa) (hFb : Fb = swapP * Fa * swapP) :
    realStepRho u dt dh ρ Fa Fb = w2ReducedStepRho u dt dh ρ Fa := by
  rw [realStepRho_def, w2ReducedStepRho, hFb, realDF_swapP_conj_of_skew hFa]
  simp only [Matrix.mul_neg, Matrix.neg_mul, smul_sub, smul_add, smul_neg]; abel
theorem realStepFa_eq_w2ReducedStepF {dh ρ Fa Fb : RMat Γ}
    (hFa : Faᵀ = -Fa) (hFb : Fb = swapP * Fa * swapP) :
    realStepFa u dt dh ρ Fa Fb = w2ReducedStepF u dt dh ρ Fa := by
  rw [realStepFa_def, w2ReducedStepF, hFb, realDF_swapP_conj_of_skew hFa]
  simp only [Matrix.mul_neg, Matrix.neg_mul, smul_sub, smul_add, smul_neg]; abel

/-- Spin-swap reduction for $w_2 = 1$, $w_1 = 0$, $\varepsilon^T = \varepsilon$, and
arbitrary $r, s, \mu, u$: every step satisfies $F^b_k = P F^a_k P$, $\rho_k^T = P \rho_k P$,
$DF^b_k = -DF^a_k$, and agrees with `w2ReducedSeq`. -/
theorem theorem_3_2_b (hε : εᵀ = ε) (dx dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := realEulerSeq ε μ r s u 0 1 εu dt dx dy k; let W := w2ReducedSeq ε μ r s u εu dt dy k
    S.fb = swapP * S.fa * swapP ∧ S.rhoᵀ = swapP * S.rho * swapP ∧
      realDF S.fb = -realDF S.fa ∧ S.rho = W.rho ∧ S.fa = W.f := by
  suffices h : let S := realEulerSeq ε μ r s u 0 1 εu dt dx dy k
      let W := w2ReducedSeq ε μ r s u εu dt dy k
      S.fb = swapP * S.fa * swapP ∧ S.rhoᵀ = swapP * S.rho * swapP ∧
        S.rho = W.rho ∧ S.fa = W.f by
    rcases h with ⟨hFb, hρ, hWρ, hWf⟩
    exact ⟨hFb, hρ, hFb ▸ realDF_swapP_conj_of_skew
      (realEulerSeq_skew ε μ r s u 0 1 εu dt dx dy k).1, hWρ, hWf⟩
  induction k with
  | zero => simp [realEulerSeq, w2ReducedSeq]
  | succ k ih =>
      rcases ih with ⟨hFb, hρ, hWρ, hWf⟩
      have hFa := (realEulerSeq_skew ε μ r s u 0 1 εu dt dx dy k).1
      have hdh := swapP_conj_realDh_w2 ε μ r s u εu dt (dx k) (dy k) hε hρ
      simp only [realEulerSeq, realEulerStep, w2ReducedSeq, w2ReducedStep, transpose_add,
        Matrix.mul_add, Matrix.add_mul]
      refine ⟨by rw [realStepFb_eq_swapP_conj_realStepFa u dt hFa hFb hρ hdh, hFb],
        by rw [realStepRho_transpose_eq_swapP_conj u dt hFa hFb hρ hdh, hρ],
        by rw [realDh_w2_eq_w2ReducedDh, realStepRho_eq_w2ReducedStepRho u dt hFa hFb, hWρ, hWf],
        by rw [realDh_w2_eq_w2ReducedDh, realStepFa_eq_w2ReducedStepF u dt hFa hFb, hWρ, hWf]⟩

/-- Explicit $\Gamma \times \Gamma$ block equalities for the $w_2 = 1$ reduction. -/
theorem theorem_3_2_b_blocks (hε : εᵀ = ε) (dx dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := realEulerSeq ε μ r s u 0 1 εu dt dx dy k
    spinBlock S.fb .up .up = spinBlock S.fa .down .down ∧
      spinBlock S.fb .up .down = spinBlock S.fa .down .up ∧
      spinBlock S.fb .down .up = spinBlock S.fa .up .down ∧
      spinBlock S.fb .down .down = spinBlock S.fa .up .up ∧
      (spinBlock S.rho .up .up)ᵀ = spinBlock S.rho .down .down ∧
      (spinBlock S.rho .down .up)ᵀ = spinBlock S.rho .down .up ∧
      (spinBlock S.rho .up .down)ᵀ = spinBlock S.rho .up .down ∧
      (spinBlock S.rho .down .down)ᵀ = spinBlock S.rho .up .up := by
  obtain ⟨hFb, hρ, _, _, _⟩ := theorem_3_2_b ε μ r s u εu dt hε dx dy k
  rw [eq_swapP_conj_iff_blocks] at hFb; rw [transpose_eq_swapP_conj_iff_blocks] at hρ
  exact ⟨hFb.1, hFb.2.1, hFb.2.2.1, hFb.2.2.2, hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2⟩
theorem w2ReducedSeq_symm_skew (hε : εᵀ = ε) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    let W := w2ReducedSeq ε μ r s u εu dt dy k
    W.rhoᵀ = swapP * W.rho * swapP ∧ W.fᵀ = -W.f := by
  obtain ⟨_, hρ, _, hWρ, hWf⟩ := theorem_3_2_b ε μ r s u εu dt hε (fun _ _ ↦ 0) dy k
  obtain ⟨hFa, _⟩ := realEulerSeq_skew ε μ r s u 0 1 εu dt (fun _ _ ↦ 0) dy k
  exact ⟨by rw [← hWρ, hρ], by rw [← hWf, hFa]⟩
end W2Dec
end Theorem3_2b

end Papers.arxiv_2511_13581
