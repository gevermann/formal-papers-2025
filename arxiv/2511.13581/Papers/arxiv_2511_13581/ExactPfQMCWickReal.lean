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

public import Papers.arxiv_2511_13581.ExactPfQMCPositivity

/-!
# Exact PfQMC Real-Weighted Correlation Theorems 4.3 & 4.4

Combines the exact Bogoliubov PfQMC block symmetries (`ExactPfQMCSymmetries`) with the exact
sign-free PfQMC trace positivity (`ExactPfQMCPositivity`) to establish the physical grand-canonical
Theorems 4.3(a, b) and 4.4(a, b): real-weighted $k \to \infty$ limits for `spinCorrBeta` and
`pairCorrBeta`, unconditional antiferromagnetic signs for `spinCorrBeta` ($u > 0$), and
unconditional nonnegativity for `pairCorrBeta` ($u < 0$).
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ

private lemma chiOn_apply_eq' {Γ : Type*} (P : BipartitePartition Γ) (i j : Γ) :
    P.chiOn i j = by classical exact if (P.isA i ↔ P.isA j) then 1 else 0 := rfl

private lemma chiOff_apply_eq' {Γ : Type*} (P : BipartitePartition Γ) (i j : Γ) :
    P.chiOff i j = by classical exact if (P.isA i ↔ P.isA j) then 0 else 1 := rfl

private lemma w1_exact_sign_entries {Γ : Type*} (P : BipartitePartition Γ) (εu : ℝ)
    (hεu : εu ^ 2 = 1) (rU rD fU fD : Matrix Γ Γ ℝ)
    (honR : P.onPart rU = -εu • P.onPart rD) (hoffR : P.offPart rU = P.offPart rD)
    (hoffF : P.offPart fU = -εu • P.offPart fD) (honF : P.onPart fU = P.onPart fD)
    (i j : Γ) :
    ((P.isA i ↔ P.isA j) → rD i j = -εu * rU i j ∧ fD i j = fU i j ∧
      P.chiOn i j = 1 ∧ P.chiOff i j = 0) ∧
    (¬ (P.isA i ↔ P.isA j) → rD i j = rU i j ∧ fD i j = -εu * fU i j ∧
      P.chiOn i j = 0 ∧ P.chiOff i j = 1) := by
  classical
  refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
  · have hr : rU i j = -εu * rD i j := by
      have h := congr_fun (congr_fun honR i) j
      simpa [P.onPart_apply, hij] using h
    have hf : fU i j = fD i j := by
      have h := congr_fun (congr_fun honF i) j
      simpa [P.onPart_apply, hij] using h
    refine ⟨?_, hf.symm, by simp [chiOn_apply_eq', hij], by simp [chiOff_apply_eq', hij]⟩
    calc rD i j = εu ^ 2 * rD i j := by rw [hεu, one_mul]
      _ = -εu * (-εu * rD i j) := by ring
      _ = -εu * rU i j := by rw [← hr]
  · have hr : rU i j = rD i j := by
      have h := congr_fun (congr_fun hoffR i) j
      simpa [P.offPart_apply, hij] using h
    have hf : fU i j = -εu * fD i j := by
      have h := congr_fun (congr_fun hoffF i) j
      simpa [P.offPart_apply, hij] using h
    refine ⟨hr.symm, ?_, by simp [chiOn_apply_eq', hij], by simp [chiOff_apply_eq', hij]⟩
    calc fD i j = εu ^ 2 * fD i j := by rw [hεu, one_mul]
      _ = -εu * (-εu * fD i j) := by ring
      _ = -εu * fU i j := by rw [← hf]

/-- Exact pathwise spin-spin Wick polynomial identity in the $w_1 = 1$ half-filling PfQMC
representation for any invertible configuration $\det(I + U_k(\omega)) \ne 0$. -/
theorem exactPfQMC_w1_spinCorrWick {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₁ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
    let rU := spinBlock (exactRho G) .up .up
    let fU := spinBlock (exactFa G) .up .up
    (∀ {i j : Γ}, i ≠ j → spinCorrWick G i j =
      (((1 / 2 : ℝ) * (fU i j ^ 2 - rU i j ^ 2 +
        (1 / 2 : ℝ) * (1 + εu) ^ 2 * rU i i * rU j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, spinCorrWick G j j =
      (((1 / 2 : ℝ) * (1 + εu * rU j j ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨hpack, _, hFb, hρT, hdiag0⟩ :=
    exactPfQMC_symm_w1 hε 0 0 u εu dt sqrtU ν₁ hεu hu hsqrtU hν₁ hdet
  obtain ⟨hru0, hrd0, hfu0, hfd0⟩ := hdiag0 rfl
  obtain ⟨_, honR, hoffR, hoffF, honF⟩ := exactPfQMC_symm_w1_halfFilling_zeroRS P hε hε_off
    u εu dt sqrtU ν₁ hεu hu hsqrtU hν₁ hdet
  set G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
  set ρ := exactRho G; set Fa := exactFa G
  set rU := spinBlock ρ .up .up; set rD := spinBlock ρ .down .down
  set fU := spinBlock Fa .up .up; set fD := spinBlock Fa .down .down
  have hρ_eq : ρ = ofSpinBlocks rU 0 0 rD := by rw [← ofSpinBlocks_spinBlock ρ, hru0, hrd0]
  have hFa_eq : Fa = ofSpinBlocks fU 0 0 fD := by rw [← ofSpinBlocks_spinBlock Fa, hfu0, hfd0]
  have hG_eq : G = realPack (ofSpinBlocks rU 0 0 rD) (ofSpinBlocks fU 0 0 fD)
      (ofSpinBlocks fU 0 0 fD) := by
    conv_lhs => rw [hpack, hFb, hρ_eq, hFa_eq]
  have hrUT : rUᵀ = rU := by rw [← spinBlock_transpose, hρT]
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · conv_lhs => rw [hG_eq, spinCorrWick_ne _ hij]
    have hrji : rU j i = rU i j := congr_fun (congr_fun hrUT i) j
    obtain ⟨hOn_ij, hOff_ij⟩ := w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF i j
    obtain ⟨hOn_ji, hOff_ji⟩ := w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF j i
    have hii := (w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF i i).1 Iff.rfl
    have hjj := (w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF j j).1 Iff.rfl
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap]
    have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    by_cases hsub : P.isA i ↔ P.isA j
    · obtain ⟨hr1, hf1, _, _⟩ := hOn_ij hsub
      obtain ⟨hr2, _, _, _⟩ := hOn_ji hsub.symm
      rw [hr1, hf1, hr2, hii.1, hjj.1, hrji]; push_cast
      ring_nf; rw [Complex.I_sq, hεuC]; ring
    · obtain ⟨hr1, hf1, _, _⟩ := hOff_ij hsub
      obtain ⟨hr2, _, _, _⟩ := hOff_ji (fun h ↦ hsub h.symm)
      rw [hr1, hf1, hr2, hii.1, hjj.1, hrji]; push_cast
      ring_nf; rw [Complex.I_sq, hεuC]; ring
  · conv_lhs => rw [hG_eq, spinCorrWick_diag]
    have hjj := (w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF j j).1 Iff.rfl
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [hjj.1]; push_cast; ring

/-- Exact pathwise pair-pair Wick polynomial identity in the $w_1 = 1$ half-filling PfQMC
representation for any invertible configuration $\det(I + U_k(\omega)) \ne 0$. -/
theorem exactPfQMC_w1_pairCorrWick {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₁ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
    let rU := spinBlock (exactRho G) .up .up
    let fU := spinBlock (exactFa G) .up .up
    (∀ {i j : Γ}, i ≠ j → pairCorrWick G i j =
      ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) *
        ((fU i j + rU i j) * (fU i j - εu * rU i j)) : ℝ) : ℂ)) ∧
    (∀ j : Γ, pairCorrWick G j j =
      (((1 / 4 : ℝ) * ((1 + rU j j) * (1 - εu * rU j j)) : ℝ) : ℂ)) := by
  obtain ⟨hpack, hFaT, hFb, hρT, hdiag0⟩ :=
    exactPfQMC_symm_w1 hε 0 0 u εu dt sqrtU ν₁ hεu hu hsqrtU hν₁ hdet
  obtain ⟨hru0, hrd0, hfu0, hfd0⟩ := hdiag0 rfl
  obtain ⟨_, honR, hoffR, hoffF, honF⟩ := exactPfQMC_symm_w1_halfFilling_zeroRS P hε hε_off
    u εu dt sqrtU ν₁ hεu hu hsqrtU hν₁ hdet
  set G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
  set ρ := exactRho G; set Fa := exactFa G
  set rU := spinBlock ρ .up .up; set rD := spinBlock ρ .down .down
  set fU := spinBlock Fa .up .up; set fD := spinBlock Fa .down .down
  have hρ_eq : ρ = ofSpinBlocks rU 0 0 rD := by rw [← ofSpinBlocks_spinBlock ρ, hru0, hrd0]
  have hFa_eq : Fa = ofSpinBlocks fU 0 0 fD := by rw [← ofSpinBlocks_spinBlock Fa, hfu0, hfd0]
  have hG_eq : G = realPack (ofSpinBlocks rU 0 0 rD) (ofSpinBlocks fU 0 0 fD)
      (ofSpinBlocks fU 0 0 fD) := by
    conv_lhs => rw [hpack, hFb, hρ_eq, hFa_eq]
  have hrUT : rUᵀ = rU := by rw [← spinBlock_transpose, hρT]
  have hfUT : fUᵀ = -fU := by rw [← spinBlock_transpose, hFaT, spinBlock_neg]
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · conv_lhs => rw [hG_eq, pairCorrWick_ne _ hij, pairWickTerm1_def, pairWickTerm2_def]
    have hrji : rU j i = rU i j := congr_fun (congr_fun hrUT i) j
    have hfji : fU j i = -fU i j := by simpa using congr_fun (congr_fun hfUT i) j
    obtain ⟨hOn_ij, hOff_ij⟩ := w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF i j
    obtain ⟨hOn_ji, hOff_ji⟩ := w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF j i
    simp only [wick4_def, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap]
    have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    by_cases hsub : P.isA i ↔ P.isA j
    · obtain ⟨hr1, hf1, hc1, hc2⟩ := hOn_ij hsub
      obtain ⟨hr2, hf2, _, _⟩ := hOn_ji hsub.symm
      rw [hr1, hf1, hr2, hf2, hc1, hc2, hrji, hfji]; push_cast
      ring_nf; rw [Complex.I_sq]; ring
    · obtain ⟨hr1, hf1, hc1, hc2⟩ := hOff_ij hsub
      obtain ⟨hr2, hf2, _, _⟩ := hOff_ji (fun h ↦ hsub h.symm)
      rw [hr1, hf1, hr2, hf2, hc1, hc2, hrji, hfji]; push_cast
      ring_nf; rw [Complex.I_sq, hεuC]; ring
  · conv_lhs => rw [hG_eq, pairCorrWick_diag]
    have hjj := (w1_exact_sign_entries P εu hεu rU rD fU fD honR hoffR hoffF honF j j).1 Iff.rfl
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [hjj.1]; push_cast; ring

private lemma w2_exact_blocks_pack {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₂ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
    G = realPack
      (ofSpinBlocks (spinBlock (exactRho G) .up .up) (spinBlock (exactRho G) .up .down)
        (εu • spinBlock (exactRho G) .up .down) (spinBlock (exactRho G) .up .up))
      (ofSpinBlocks (spinBlock (exactFa G) .up .up) (spinBlock (exactFa G) .up .down)
        (εu • spinBlock (exactFa G) .up .down) (spinBlock (exactFa G) .up .up))
      (ofSpinBlocks (spinBlock (exactFa G) .up .up) (εu • spinBlock (exactFa G) .up .down)
        (spinBlock (exactFa G) .up .down) (spinBlock (exactFa G) .up .up)) ∧
    (spinBlock (exactRho G) .up .up)ᵀ = spinBlock (exactRho G) .up .up ∧
    (spinBlock (exactRho G) .up .down)ᵀ = spinBlock (exactRho G) .up .down ∧
    (spinBlock (exactFa G) .up .up)ᵀ = -(spinBlock (exactFa G) .up .up) ∧
    (spinBlock (exactFa G) .up .down)ᵀ = -(εu • spinBlock (exactFa G) .up .down) ∧
    P.IsOffMatrix (spinBlock (exactRho G) .up .up) ∧
    P.IsOnMatrix (spinBlock (exactRho G) .up .down) ∧
    P.IsOnMatrix (spinBlock (exactFa G) .up .up) ∧
    P.IsOffMatrix (spinBlock (exactFa G) .up .down) := by
  obtain ⟨hpack, hFaT, hFb, hρT⟩ :=
    exactPfQMC_symm_w2 hε 0 0 0 u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  obtain ⟨hOffuu, _, hOnud, _, hOnFuu, _, hOffFud, _, _⟩ :=
    exactPfQMC_symm_w2_halfFilling P hε hε_off 0 0 u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  obtain ⟨hrdd, hrdu, hfdd, hfdu⟩ :=
    exactPfQMC_symm_w2_halfFilling_zeroRS hε 0 u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  set G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
  set ρ := exactRho G; set Fa := exactFa G; set Fb := exactFb G
  set rUU := spinBlock ρ .up .up; set rUD := spinBlock ρ .up .down
  set fUU := spinBlock Fa .up .up; set fUD := spinBlock Fa .up .down
  have hρ_eq : ρ = ofSpinBlocks rUU rUD (εu • rUD) rUU := by
    rw [← ofSpinBlocks_spinBlock ρ, hrdd, hrdu]
  have hFa_eq : Fa = ofSpinBlocks fUU fUD (εu • fUD) fUU := by
    rw [← ofSpinBlocks_spinBlock Fa, hfdd, hfdu]
  have hFb_eq : Fb = ofSpinBlocks fUU (εu • fUD) fUD fUU := by
    rw [hFb, hFa_eq]
    ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;>
      simp [swapP_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hG_eq : G = realPack (ofSpinBlocks rUU rUD (εu • rUD) rUU)
      (ofSpinBlocks fUU fUD (εu • fUD) fUU) (ofSpinBlocks fUU (εu • fUD) fUD fUU) := by
    conv_lhs => rw [hpack, hρ_eq, hFa_eq, hFb_eq]
  have hsw_uu (M : RMat Γ) : spinBlock (swapP * M * swapP) .up .up = spinBlock M .down .down := by
    ext i j; simp [swapP_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hsw_du (M : RMat Γ) : spinBlock (swapP * M * swapP) .down .up = spinBlock M .up .down := by
    ext i j; simp [swapP_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hrUUT : rUUᵀ = rUU := by rw [← spinBlock_transpose, hρT, hsw_uu, hrdd]
  have hrUDT : rUDᵀ = rUD := by
    change spinBlock ρᵀ .down .up = rUD
    rw [hρT, hsw_du]
  have hfUUT : fUUᵀ = -fUU := by rw [← spinBlock_transpose, hFaT, spinBlock_neg]
  have hfUDT : fUDᵀ = -(εu • fUD) := by rw [← hfdu, ← spinBlock_transpose, hFaT, spinBlock_neg]
  exact ⟨hG_eq, hrUUT, hrUDT, hfUUT, hfUDT, hOffuu, hOnud, hOnFuu, hOffFud⟩

/-- Exact pathwise spin-spin Wick polynomial identity in the $w_2 = 1$ half-filling PfQMC
representation for any invertible configuration $\det(I + U_k(\omega)) \ne 0$. -/
theorem exactPfQMC_w2_spinCorrWick {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₂ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
    let rUU := spinBlock (exactRho G) .up .up
    let rUD := spinBlock (exactRho G) .up .down
    let fUU := spinBlock (exactFa G) .up .up
    let fUD := spinBlock (exactFa G) .up .down
    (∀ {i j : Γ}, i ≠ j → spinCorrWick G i j =
      (((1 / 2 : ℝ) * (fUU i j ^ 2 - rUU i j ^ 2 -
        εu * fUD i j ^ 2 + εu * rUD i j ^ 2) : ℝ) : ℂ)) ∧
    (∀ j : Γ, spinCorrWick G j j =
      (((1 / 2 : ℝ) * (1 + εu * rUD j j ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨hpack, hrUUT, hrUDT, _, _, hOffuu, _, _, hOffFud⟩ :=
    w2_exact_blocks_pack P hε hε_off u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  dsimp only at hpack hrUUT hrUDT hOffuu hOffFud ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · have h1 : spinBlock (exactRho (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .up j i =
        spinBlock (exactRho (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .up i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hrUUT i) j
    have h2 : spinBlock (exactRho (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .down j i =
        spinBlock (exactRho (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .down i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hrUDT i) j
    conv_lhs => rw [hpack, spinCorrWick_ne _ hij]
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [h1, h2]; push_cast
    ring_nf; rw [Complex.I_sq]; ring
  · have hr0 := P.isOffMatrix_diag_eq_zero hOffuu j
    have hf0 := P.isOffMatrix_diag_eq_zero hOffFud j
    conv_lhs => rw [hpack, spinCorrWick_diag]
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [hr0, hf0]; push_cast; ring

/-- Exact pathwise pair-pair Wick polynomial identity in the $w_2 = 1$ half-filling PfQMC
representation for any invertible configuration $\det(I + U_k(\omega)) \ne 0$. -/
theorem exactPfQMC_w2_pairCorrWick {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₂ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
    let rUU := spinBlock (exactRho G) .up .up
    let rUD := spinBlock (exactRho G) .up .down
    let fUU := spinBlock (exactFa G) .up .up
    let fUD := spinBlock (exactFa G) .up .down
    (∀ {i j : Γ}, i ≠ j → pairCorrWick G i j =
      (((1 / 4 : ℝ) * (fUU i j ^ 2 + rUU i j ^ 2 -
        ((1 + εu) / 2) * (fUD i j ^ 2 + rUD i j ^ 2) +
        ((1 - εu) / 2) * rUD i i * rUD j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, pairCorrWick G j j =
      (((1 / 4 : ℝ) * (1 - εu * rUD j j ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨hpack, hrUUT, hrUDT, _, _, hOffuu, hOnud, hOnFuu, hOffFud⟩ :=
    w2_exact_blocks_pack P hε hε_off u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  dsimp only at hpack hrUUT hrUDT hOffuu hOnud hOnFuu hOffFud ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · have hfii := P.isOffMatrix_diag_eq_zero hOffFud i
    have hfjj := P.isOffMatrix_diag_eq_zero hOffFud j
    have h_t2 : pairWickTerm2 (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω) i j = 0 := by
      rw [hpack, pairWickTerm2_def]
      simp only [wick4_def, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
        Matrix.smul_apply, Matrix.map_apply, ofSpinBlocks_up_up, ofSpinBlocks_up_down,
        ofSpinBlocks_down_up, ofSpinBlocks_down_down, smul_eq_mul, Complex.coe_algebraMap]
      by_cases hsub : P.isA i ↔ P.isA j
      · have h1 := hOffuu i j hsub; have h2 := hOffuu j i hsub.symm
        have h3 := hOffFud i j hsub; have h4 := hOffFud j i hsub.symm
        rw [h1, h2, h3, h4, hfii, hfjj]; push_cast; ring
      · have h1 := hOnud i j hsub; have h2 := hOnud j i (fun h ↦ hsub h.symm)
        have h3 := hOnFuu i j hsub; have h4 := hOnFuu j i (fun h ↦ hsub h.symm)
        rw [h1, h2, h3, h4, hfii, hfjj]; push_cast; ring
    conv_lhs => rw [pairCorrWick_ne _ hij, h_t2, mul_zero, sub_zero, hpack, pairWickTerm1_def]
    have h1 : spinBlock (exactRho (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .up j i =
        spinBlock (exactRho (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .up i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hrUUT i) j
    have h2 : spinBlock (exactRho (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .down j i =
        spinBlock (exactRho (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω)) .up .down i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hrUDT i) j
    simp only [wick4_def, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      Matrix.smul_apply, Matrix.map_apply, ofSpinBlocks_up_up, ofSpinBlocks_up_down,
      ofSpinBlocks_down_up, ofSpinBlocks_down_down, smul_eq_mul, Complex.coe_algebraMap]
    rw [hfii, hfjj, h1, h2]; push_cast
    have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    ring_nf; rw [Complex.I_sq, hεuC]; ring
  · have hr0 := P.isOffMatrix_diag_eq_zero hOffuu j
    have hf0 := P.isOffMatrix_diag_eq_zero hOffFud j
    conv_lhs => rw [hpack, pairCorrWick_diag]
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      Matrix.smul_apply, Matrix.map_apply, ofSpinBlocks_up_up, ofSpinBlocks_up_down,
      ofSpinBlocks_down_up, ofSpinBlocks_down_down, smul_eq_mul, Complex.coe_algebraMap]
    rw [hr0, hf0]; push_cast; ring

private lemma qmc_real_expect_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z : Ω → ℂ} {W : Ω → ℂ} {f : Ω → ℝ} (c : ℝ) (hZ : ∀ ω, (Z ω).im = 0)
    (hW : W =ᵐ[μ] fun ω ↦ ((c * f ω : ℝ) : ℂ)) :
    (∫ ω, W ω * Z ω ∂μ) / (∫ ω, Z ω ∂μ) =
      ((c * ((∫ ω, f ω * (Z ω).re ∂μ) / (∫ ω, (Z ω).re ∂μ)) : ℝ) : ℂ) := by
  have hZeq (ω : Ω) : Z ω = ((Z ω).re : ℂ) := Complex.ext rfl (by simpa using hZ ω)
  have hmul : (fun ω ↦ W ω * Z ω) =ᵐ[μ] fun ω ↦ ((c * (f ω * (Z ω).re) : ℝ) : ℂ) :=
    hW.mono fun ω hω ↦ by
      dsimp only at hω ⊢
      conv_lhs => rw [hω, hZeq ω]
      push_cast; ring
  have hnum : ∫ ω, W ω * Z ω ∂μ = ((c * ∫ ω, f ω * (Z ω).re ∂μ : ℝ) : ℂ) := by
    rw [integral_congr_ae hmul, integral_complex_ofReal, integral_const_mul]
  have hden : ∫ ω, Z ω ∂μ = ((∫ ω, (Z ω).re ∂μ : ℝ) : ℂ) := by
    conv_lhs => arg 2; intro ω; rw [hZeq ω]
    exact integral_complex_ofReal
  rw [hnum, hden]; push_cast; rw [mul_div_assoc]

private lemma tendsto_qmc_real_nonneg_of_ae {Γ : Type*} [Fintype Γ]
    (W : ∀ k : ℕ, HubbardPathNoise Γ k → ℂ) (Z : ∀ k : ℕ, HubbardPathNoise Γ k → ℂ)
    (target : ℂ)
    (hqmc : Tendsto (fun k : ℕ ↦
      (∫ ω, W k ω * Z k ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, Z k ω ∂(hubbardQMCMeasure Γ k))) atTop (𝓝 target))
    (hZnn : ∀ k ω, (Z k ω).im = 0 ∧ 0 ≤ (Z k ω).re)
    (hZpos : ∀ k, 0 < ∫ ω, (Z k ω).re ∂(hubbardQMCMeasure Γ k))
    (f : ∀ k : ℕ, HubbardPathNoise Γ k → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hW : ∀ k, W k =ᵐ[hubbardQMCMeasure Γ k] fun ω ↦ ((c * f k ω : ℝ) : ℂ))
    (hf : ∀ k, ∀ᵐ ω ∂(hubbardQMCMeasure Γ k), 0 ≤ f k ω) :
    target.im = 0 ∧ 0 ≤ target.re := by
  have hreal (k : ℕ) : (∫ ω, W k ω * Z k ω ∂(hubbardQMCMeasure Γ k)) /
      (∫ ω, Z k ω ∂(hubbardQMCMeasure Γ k)) =
      ((c * ((∫ ω, f k ω * (Z k ω).re ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, (Z k ω).re ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ) :=
    qmc_real_expect_eq _ c (fun ω ↦ (hZnn k ω).1) (hW k)
  refine ⟨?_, ?_⟩
  · have him := (Complex.continuous_im.tendsto _).comp hqmc
    dsimp only [Function.comp_def] at him
    have him0 : (fun k : ℕ ↦ ((∫ ω, W k ω * Z k ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, Z k ω ∂(hubbardQMCMeasure Γ k))).im) = fun _ ↦ 0 :=
      funext fun k ↦ by rw [hreal k]; simp
    rw [him0] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  · refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        ((Complex.continuous_re.tendsto _).comp hqmc) fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [hreal k, Complex.ofReal_re]
    exact mul_nonneg hc (div_nonneg (integral_nonneg_of_ae ((hf k).mono fun ω h ↦
      mul_nonneg h (hZnn k ω).2)) (hZpos k).le)

private lemma w1_spinCorrBeta_qmc_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (u εu β : ℝ) (sqrtU ν₁ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) (i j : Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, spinCorrWick (Complex.I •
              hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω) i j *
            hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (spinCorrBeta ε 0 0 0 u β i j)) := by
  have hlim := spinCorrBeta_qmc_tendsto ε 0 0 0 u 1 0 0 εu εu 1 β sqrtU ν₁ 0 0 hβ
    (by norm_num) hεu hεu (one_pow 2) hsqrtU (by simpa [one_mul] using hν₁) (by simp) (by simp) i j
  refine hlim.congr fun k ↦ ?_
  simp only [hubbardCorrWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0,
    hubbardPartitionWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0]

private lemma w2_spinCorrBeta_qmc_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (u εu β : ℝ) (sqrtU ν₂ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) (i j : Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, spinCorrWick (Complex.I •
              hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω) i j *
            hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (spinCorrBeta ε 0 0 0 u β i j)) := by
  have hlim := spinCorrBeta_qmc_tendsto ε 0 0 0 u 0 1 0 εu εu 1 β sqrtU 0 ν₂ 0 hβ
    (by norm_num) hεu hεu (one_pow 2) hsqrtU (by simp) (by simpa [one_mul] using hν₂) (by simp) i j
  refine hlim.congr fun k ↦ ?_
  simp only [hubbardCorrWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0,
    hubbardPartitionWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0]

private lemma w1_pairCorrBeta_qmc_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (u εu β : ℝ) (sqrtU ν₁ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) (i j : Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, pairCorrWick (Complex.I •
              hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω) i j *
            hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (pairCorrBeta ε 0 0 0 u β i j)) := by
  have hlim := pairCorrBeta_qmc_tendsto ε 0 0 0 u 1 0 0 εu εu 1 β sqrtU ν₁ 0 0 hβ
    (by norm_num) hεu hεu (one_pow 2) hsqrtU (by simpa [one_mul] using hν₁) (by simp) (by simp) i j
  refine hlim.congr fun k ↦ ?_
  simp only [hubbardCorrWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0,
    hubbardPartitionWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0]

private lemma w2_pairCorrBeta_qmc_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (u εu β : ℝ) (sqrtU ν₂ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) (i j : Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, pairCorrWick (Complex.I •
              hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω) i j *
            hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (pairCorrBeta ε 0 0 0 u β i j)) := by
  have hlim := pairCorrBeta_qmc_tendsto ε 0 0 0 u 0 1 0 εu εu 1 β sqrtU 0 ν₂ 0 hβ
    (by norm_num) hεu hεu (one_pow 2) hsqrtU (by simp) (by simpa [one_mul] using hν₂) (by simp) i j
  refine hlim.congr fun k ↦ ?_
  simp only [hubbardCorrWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0,
    hubbardPartitionWeight_indep_eps3 _ _ _ _ _ _ _ _ _ 1 0]

/-- **Physical PfQMC Theorem 4.3(a)**: at half-filling ($\mu = r = s = 0$) on a bipartite
lattice in the $w_1 = 1$ representation, for every $k \in \mathbb{N}$ the partition weight
$Z_k \ge 0$ satisfies $0 < \int Z_k \, dP_k$, and the real-weighted PfQMC expectations of the
Theorem 4.3(a) polynomials converge as $k \to \infty$ to `spinCorrBeta ε 0 0 0 u β i j`. -/
theorem pfqmc_spinCorr_w1_real_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu β : ℝ) (sqrtU ν₁ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) :
    (∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re) ∧
    (∀ k : ℕ, 0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re
        ∂(hubbardQMCMeasure Γ k)) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
          let rU := spinBlock (exactRho G) .up .up
          let fU := spinBlock (exactFa G) .up .up
          fU i j ^ 2 - rU i j ^ 2 + (1 / 2 : ℝ) * (1 + εu) ^ 2 * rU i i * rU j j
        (((1 / 2 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (spinCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
          let rU := spinBlock (exactRho G) .up .up
          1 + εu * rU j j ^ 2
        (((1 / 2 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (spinCorrBeta ε 0 0 0 u β j j))) := by
  have hpos : ∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re := fun k ω ↦
    hubbardPartitionWeight_nonneg_w1_halfFilling P hε_off u εu (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁ ω
  have hint : ∀ k : ℕ, 0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / (k : ℝ)) ω).re ∂(hubbardQMCMeasure Γ k) := fun k ↦
    integral_hubbardPartitionWeight_re_pos_w1_halfFilling P hε_off u εu β sqrtU ν₁ k hβ
      hεu hu hsqrtU hν₁
  refine ⟨hpos, hint, fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · refine (w1_spinCorrBeta_qmc_tendsto ε u εu β sqrtU ν₁ hβ hεu hsqrtU hν₁ i j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 2) (fun ω ↦ (hpos k ω).1) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w1_spinCorrWick P hε hε_off u εu (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁
      hdet).1 hij
  · refine (w1_spinCorrBeta_qmc_tendsto ε u εu β sqrtU ν₁ hβ hεu hsqrtU hν₁ j j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 2) (fun ω ↦ (hpos k ω).1) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w1_spinCorrWick P hε hε_off u εu (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁
      hdet).2 j

/-- **Physical PfQMC Theorem 4.3(b)**: at half-filling ($\mu = r = s = 0$) on a bipartite
lattice in the $w_2 = 1$ representation, $Z_k$ is everywhere real ($\ge 0$ with positive integral
when $u \ge 0$), and the real-weighted PfQMC expectations converge as $k \to \infty$ to
`spinCorrBeta ε 0 0 0 u β i j`. -/
theorem pfqmc_spinCorr_w2_real_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu β : ℝ) (sqrtU ν₂ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) :
    (∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).im = 0) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
          let rUU := spinBlock (exactRho G) .up .up
          let rUD := spinBlock (exactRho G) .up .down
          let fUU := spinBlock (exactFa G) .up .up
          let fUD := spinBlock (exactFa G) .up .down
          fUU i j ^ 2 - rUU i j ^ 2 - εu * fUD i j ^ 2 + εu * rUD i j ^ 2
        (((1 / 2 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (spinCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
          let rUD := spinBlock (exactRho G) .up .down
          1 + εu * rUD j j ^ 2
        (((1 / 2 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (spinCorrBeta ε 0 0 0 u β j j))) := by
  have him : ∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).im = 0 :=
    fun k ω ↦ hubbardPartitionWeight_im_zero_w2 ε 0 u εu (β / k) sqrtU ν₂ hεu hu hsqrtU hν₂ ω
  refine ⟨him, fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · refine (w2_spinCorrBeta_qmc_tendsto ε u εu β sqrtU ν₂ hβ hεu hsqrtU hν₂ i j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 2) (him k) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w2_spinCorrWick P hε hε_off u εu (β / k) sqrtU ν₂ hεu hu hsqrtU hν₂
      hdet).1 hij
  · refine (w2_spinCorrBeta_qmc_tendsto ε u εu β sqrtU ν₂ hβ hεu hsqrtU hν₂ j j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 2) (him k) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w2_spinCorrWick P hε hε_off u εu (β / k) sqrtU ν₂ hεu hu hsqrtU hν₂
      hdet).2 j

/-- **Unconditional Physical Theorem 4.3(b) Antiferromagnetic Sign Inequality**: for any
bipartite lattice with symmetric off-sublattice hopping `P.IsOffMatrix ε`, repulsive interaction
$u > 0$, half-filling $\mu = r = s = 0$, and inverse temperature $\beta \ge 0$, the exact grand
canonical spin-spin correlation $C_{\mathrm{spin}}(i, j) = \langle (n_{i\uparrow} -
n_{i\downarrow})(n_{j\uparrow} - n_{j\downarrow})\rangle_\beta$ is real and satisfies
$C_{\mathrm{spin}}(i, j) \ge 0$ on the same sublattice and $C_{\mathrm{spin}}(i, j) \le 0$ on
opposite sublattices. -/
theorem theorem_4_3_b_antiferro_beta {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u β : ℝ} (hu : 0 < u) (hβ : 0 ≤ β) {i j : Γ} (hij : i ≠ j) :
    (spinCorrBeta ε 0 0 0 u β i j).im = 0 ∧
      ((P.isA i ↔ P.isA j) → 0 ≤ (spinCorrBeta ε 0 0 0 u β i j).re) ∧
      (¬ (P.isA i ↔ P.isA j) → (spinCorrBeta ε 0 0 0 u β i j).re ≤ 0) := by
  let sqrtU : ℂ := ((Real.sqrt u : ℝ) : ℂ)
  have hsqrtU : sqrtU ^ 2 = (u : ℂ) := by
    dsimp only [sqrtU]; rw [← Complex.ofReal_pow, Real.sq_sqrt hu.le]
  have hu' : u = 1 * |u| := by rw [one_mul, abs_of_pos hu]
  have hqmc := w2_spinCorrBeta_qmc_tendsto ε u 1 β sqrtU 1 hβ (one_pow 2) hsqrtU (one_pow 2) i j
  have hZpos : ∀ k : ℕ, 0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU 0 1 0 1 1 0
      (β / (k : ℝ)) ω).re ∂(hubbardQMCMeasure Γ k) := fun k ↦
    integral_hubbardPartitionWeight_re_pos_w2_repul P hε_off hu.le β sqrtU 1 k hβ hsqrtU (one_pow 2)
  have hZnn : ∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / (k : ℝ)) ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / (k : ℝ)) ω).re := fun k ω ↦
    hubbardPartitionWeight_nonneg_w2_halfFilling_repul P hε_off hu.le (β / k) sqrtU 1
      hsqrtU (one_pow 2) ω
  let W := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
    spinCorrWick (Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω) i j
  let Z := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
    hubbardPartitionWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω
  let f := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω
    let rUU := spinBlock (exactRho G) .up .up
    let rUD := spinBlock (exactRho G) .up .down
    let fUU := spinBlock (exactFa G) .up .up
    let fUD := spinBlock (exactFa G) .up .down
    fUU i j ^ 2 - rUU i j ^ 2 - fUD i j ^ 2 + rUD i j ^ 2
  have hpath (k : ℕ) : W k =ᵐ[hubbardQMCMeasure Γ k] fun ω ↦ (((1 / 2 : ℝ) * f k ω : ℝ) : ℂ) := by
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 1 0 1 1 0
      (β / k) k] with ω hdet
    simpa [W, f] using (exactPfQMC_w2_spinCorrWick P hε hε_off u 1 (β / k) sqrtU 1 (one_pow 2)
      hu' hsqrtU (one_pow 2) hdet).1 hij
  have him : (spinCorrBeta ε 0 0 0 u β i j).im = 0 := by
    have him_lim := (Complex.continuous_im.tendsto _).comp hqmc
    dsimp only [Function.comp_def] at him_lim
    have h0 : (fun k : ℕ ↦ ((∫ ω, W k ω * Z k ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, Z k ω ∂(hubbardQMCMeasure Γ k))).im) = fun _ ↦ 0 := funext fun k ↦ by
      rw [qmc_real_expect_eq _ (1 / 2) (fun ω ↦ (hZnn k ω).1) (hpath k)]; simp
    rw [h0] at him_lim; exact tendsto_nhds_unique him_lim tendsto_const_nhds
  refine ⟨him, fun hon ↦ ?_, fun hoff ↦ ?_⟩
  · exact (tendsto_qmc_real_nonneg_of_ae W Z _ hqmc hZnn hZpos f (1 / 2) (by norm_num) hpath
      fun k ↦ (ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 1 0 1 1 0
        (β / k) k).mono fun ω hdet ↦ by
      obtain ⟨_, _, _, _, _, hOffuu, _, _, hOffFud⟩ := w2_exact_blocks_pack P hε hε_off u 1 (β / k)
        sqrtU 1 (one_pow 2) hu' hsqrtU (one_pow 2) hdet
      dsimp only [f]; rw [hOffuu i j hon, hOffFud i j hon]
      nlinarith [sq_nonneg (spinBlock (exactFa (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω)) .up .up i j),
        sq_nonneg (spinBlock (exactRho (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω)) .up .down i j)]).2
  · have hqmc_neg : Tendsto (fun k : ℕ ↦
        (∫ ω, (-W k ω) * Z k ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z k ω ∂(hubbardQMCMeasure Γ k)))
        atTop (𝓝 (-(spinCorrBeta ε 0 0 0 u β i j))) := by
      simpa only [neg_mul, integral_neg, neg_div] using hqmc.neg
    have hneg := (tendsto_qmc_real_nonneg_of_ae (fun k ω ↦ -W k ω) Z _ hqmc_neg hZnn hZpos
      (fun k ω ↦ -f k ω) (1 / 2) (by norm_num)
      (fun k ↦ (hpath k).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; push_cast; ring)
      fun k ↦ (ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 1 0 1 1 0
        (β / k) k).mono fun ω hdet ↦ by
      obtain ⟨_, _, _, _, _, _, hOnud, hOnFuu, _⟩ := w2_exact_blocks_pack P hε hε_off u 1 (β / k)
        sqrtU 1 (one_pow 2) hu' hsqrtU (one_pow 2) hdet
      dsimp only [f]; rw [hOnud i j hoff, hOnFuu i j hoff]
      nlinarith [sq_nonneg (spinBlock (exactRho (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω)) .up .up i j),
        sq_nonneg (spinBlock (exactFa (Complex.I •
        hubbardCorrWeight ε 0 0 0 sqrtU 0 1 0 1 1 0 (β / k) ω)) .up .down i j)]).2
    simpa only [Complex.neg_re, neg_nonneg] using hneg

/-- **Physical PfQMC Theorem 4.4(a)**: at half-filling ($\mu = r = s = 0$) on a bipartite
lattice in the $w_1 = 1$ representation, for every $k \in \mathbb{N}$ the partition weight
$Z_k \ge 0$ satisfies $0 < \int Z_k \, dP_k$, and the real-weighted PfQMC expectations of the
Theorem 4.4(a) polynomials converge as $k \to \infty$ to `pairCorrBeta ε 0 0 0 u β i j`. -/
theorem pfqmc_pairCorr_w1_real_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu β : ℝ) (sqrtU ν₁ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) :
    (∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re) ∧
    (∀ k : ℕ, 0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re
        ∂(hubbardQMCMeasure Γ k)) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
          let rU := spinBlock (exactRho G) .up .up
          let fU := spinBlock (exactFa G) .up .up
          (fU i j + rU i j) * (fU i j - εu * rU i j)
        ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) *
          ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
            (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (pairCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
          let rU := spinBlock (exactRho G) .up .up
          (1 + rU j j) * (1 - εu * rU j j)
        (((1 / 4 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (pairCorrBeta ε 0 0 0 u β j j))) := by
  have hpos : ∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω).re := fun k ω ↦
    hubbardPartitionWeight_nonneg_w1_halfFilling P hε_off u εu (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁ ω
  have hint : ∀ k : ℕ, 0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / (k : ℝ)) ω).re ∂(hubbardQMCMeasure Γ k) := fun k ↦
    integral_hubbardPartitionWeight_re_pos_w1_halfFilling P hε_off u εu β sqrtU ν₁ k hβ
      hεu hu hsqrtU hν₁
  refine ⟨hpos, hint, fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · refine (w1_pairCorrBeta_qmc_tendsto ε u εu β sqrtU ν₁ hβ hεu hsqrtU hν₁ i j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ ((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j))
      (fun ω ↦ (hpos k ω).1) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w1_pairCorrWick P hε hε_off u εu (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁
      hdet).1 hij
  · refine (w1_pairCorrBeta_qmc_tendsto ε u εu β sqrtU ν₁ hβ hεu hsqrtU hν₁ j j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 4) (fun ω ↦ (hpos k ω).1) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w1_pairCorrWick P hε hε_off u εu (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁
      hdet).2 j

/-- **Unconditional Physical Theorem 4.4(a) Nonnegativity**: for any bipartite lattice with
symmetric off-sublattice hopping `P.IsOffMatrix ε`, attractive coupling $u < 0$, half-filling
$\mu = r = s = 0$, and inverse temperature $\beta \ge 0$, the exact grand canonical pair-pair
correlation $C_{\mathrm{pair}}(i, j) = \langle c_{i\uparrow}^+ c_{i\downarrow}^+ c_{j\downarrow}
c_{j\uparrow}\rangle_\beta$ is real and nonnegative for all sites $i, j \in \Gamma$. -/
theorem theorem_4_4_a_attractive_beta {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u β : ℝ} (hu : u < 0) (hβ : 0 ≤ β) (i j : Γ) :
    (pairCorrBeta ε 0 0 0 u β i j).im = 0 ∧ 0 ≤ (pairCorrBeta ε 0 0 0 u β i j).re := by
  let sqrtU : ℂ := Complex.I * ((Real.sqrt (-u) : ℝ) : ℂ)
  have hsqrtU : sqrtU ^ 2 = (u : ℂ) := by
    dsimp only [sqrtU]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  have hu' : u = (-1 : ℝ) * |u| := by rw [abs_of_neg hu]; ring
  have hν : (Complex.I : ℂ) ^ 2 = ((-1 : ℝ) : ℂ) := by rw [Complex.I_sq]; norm_num
  have hqmc := w1_pairCorrBeta_qmc_tendsto ε u (-1) β sqrtU Complex.I hβ (by norm_num) hsqrtU
    (by simp [hν]) i j
  have hZpos : ∀ k : ℕ, 0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU Complex.I 0 0 (-1) (-1) 0
      (β / (k : ℝ)) ω).re ∂(hubbardQMCMeasure Γ k) := fun k ↦
    integral_hubbardPartitionWeight_re_pos_w1_halfFilling P hε_off u (-1) β sqrtU Complex.I k hβ
      (by norm_num) hu' hsqrtU (by simp [hν])
  have hZnn : ∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU Complex.I 0 0 (-1) (-1) 0 (β / (k : ℝ)) ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU Complex.I 0 0 (-1) (-1) 0
        (β / (k : ℝ)) ω).re := fun k ω ↦
    hubbardPartitionWeight_nonneg_w1_halfFilling P hε_off u (-1) (β / k) sqrtU Complex.I
      (by norm_num) hu' hsqrtU (by simp [hν]) ω
  let W := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
    pairCorrWick (Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU Complex.I 0 0 (-1) (-1) 0
      (β / k) ω) i j
  let Z := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
    hubbardPartitionWeight ε 0 0 0 sqrtU Complex.I 0 0 (-1) (-1) 0 (β / k) ω
  by_cases hij : i = j
  · subst hij
    let f := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
      (1 + spinBlock (exactRho (Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU Complex.I 0 0
        (-1) (-1) 0 (β / k) ω)) .up .up i i) ^ 2
    refine tendsto_qmc_real_nonneg_of_ae W Z _ hqmc hZnn hZpos f (1 / 4) (by norm_num)
      (fun k ↦ ?_) (fun k ↦ Eventually.of_forall fun ω ↦ sq_nonneg _)
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU Complex.I 0 0
      (-1) (-1) 0 (β / k) k] with ω hdet
    have hpw := (exactPfQMC_w1_pairCorrWick P hε hε_off u (-1) (β / k) sqrtU Complex.I
      (by norm_num) hu' hsqrtU (by simp [hν]) hdet).2 i
    dsimp only [W, f] at hpw ⊢
    exact hpw.trans (congrArg (fun x : ℝ ↦ (x : ℂ)) (by ring))
  · have hchi := P.chiOn_add_chiOff i j
    let f := fun (k : ℕ) (ω : HubbardPathNoise Γ k) ↦
      let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU Complex.I 0 0 (-1) (-1) 0 (β / k) ω
      (spinBlock (exactFa G) .up .up i j + spinBlock (exactRho G) .up .up i j) ^ 2
    refine tendsto_qmc_real_nonneg_of_ae W Z _ hqmc hZnn hZpos f (1 / 4) (by norm_num)
      (fun k ↦ ?_) (fun k ↦ Eventually.of_forall fun ω ↦ sq_nonneg _)
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU Complex.I 0 0
      (-1) (-1) 0 (β / k) k] with ω hdet
    have hpw := (exactPfQMC_w1_pairCorrWick P hε hε_off u (-1) (β / k) sqrtU Complex.I
      (by norm_num) hu' hsqrtU (by simp [hν]) hdet).1 hij
    refine hpw.trans (congrArg (fun x : ℝ ↦ (x : ℂ)) ?_)
    have hsub : (P.chiOn i j - -1 * P.chiOff i j) = 1 := by linarith
    dsimp only [f]
    rw [hsub, mul_one]
    ring

/-- **Physical PfQMC Theorem 4.4(b)**: at half-filling ($\mu = r = s = 0$) on a bipartite
lattice in the $w_2 = 1$ representation, $Z_k$ is everywhere real and the real-weighted PfQMC
expectations of the Theorem 4.4(b) polynomials converge as $k \to \infty$ to
`pairCorrBeta ε 0 0 0 u β i j`. -/
theorem pfqmc_pairCorr_w2_real_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu β : ℝ) (sqrtU ν₂ : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) :
    (∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).im = 0) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
          let rUU := spinBlock (exactRho G) .up .up
          let rUD := spinBlock (exactRho G) .up .down
          let fUU := spinBlock (exactFa G) .up .up
          let fUD := spinBlock (exactFa G) .up .down
          fUU i j ^ 2 + rUU i j ^ 2 - ((1 + εu) / 2) * (fUD i j ^ 2 + rUD i j ^ 2) +
            ((1 - εu) / 2) * rUD i i * rUD j j
        (((1 / 4 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (pairCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦
        let Z := fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).re
        let f := fun ω ↦
          let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
          let rUD := spinBlock (exactRho G) .up .down
          1 - εu * rUD j j ^ 2
        (((1 / 4 : ℝ) * ((∫ ω, f ω * Z ω ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, Z ω ∂(hubbardQMCMeasure Γ k))) : ℝ) : ℂ))
        atTop (𝓝 (pairCorrBeta ε 0 0 0 u β j j))) := by
  have him : ∀ (k : ℕ) (ω : HubbardPathNoise Γ k),
      (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω).im = 0 :=
    fun k ω ↦ hubbardPartitionWeight_im_zero_w2 ε 0 u εu (β / k) sqrtU ν₂ hεu hu hsqrtU hν₂ ω
  refine ⟨him, fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · refine (w2_pairCorrBeta_qmc_tendsto ε u εu β sqrtU ν₂ hβ hεu hsqrtU hν₂ i j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 4) (him k) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w2_pairCorrWick P hε hε_off u εu (β / k) sqrtU ν₂ hεu hu hsqrtU hν₂
      hdet).1 hij
  · refine (w2_pairCorrBeta_qmc_tendsto ε u εu β sqrtU ν₂ hβ hεu hsqrtU hν₂ j j).congr
        fun k ↦ ?_
    refine qmc_real_expect_eq _ (1 / 4) (him k) ?_
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0
      (β / k) k] with ω hdet
    exact (exactPfQMC_w2_pairCorrWick P hε hε_off u εu (β / k) sqrtU ν₂ hεu hu hsqrtU hν₂
      hdet).2 j

end Papers.arxiv_2511_13581
