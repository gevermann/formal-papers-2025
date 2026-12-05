module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Mohammad Soleymani,
   Eduard Jorswieck, Jesus Gutierrez, "Interference Minimization in Beyond-Diagonal RIS-assisted
   MIMO Interference Channels", arXiv:2503.19547 (v1), https://arxiv.org/abs/2503.19547.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19547.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Group-Connected BD-RIS and Diagonal RIS Interference Minimization

This module formalizes Subsections III-D and III-E of Santamaria et al. (`arXiv:2503.19547v1`):
- **Subsection III-D (`sec:GroupConnected`, Eqs. (15)–(17), Alg. 3 `\label{alg:BDRISgroup}`)**:
  - Group-connected block-diagonal scattering matrices
    $\boldsymbol{\Theta} = \mathrm{blkdiag}(\boldsymbol{\Theta}_1, \dots, \boldsymbol{\Theta}_G)$
    with $M = M_g \cdot G$ elements indexed by `Fin M_g × Fin G`, and equivalence between
    global passive lossless reciprocity (`IsPassiveLosslessBDRIS`) and blockwise passive
    lossless reciprocity.
  - Exact single-group decoupling identity (Equation (17)): holding blocks $g \neq r$ fixed via
    $\mathbf{C}_{kl}^{(r)} = \mathbf{H}_{lk} +
      \sum_{g \neq r} \mathbf{F}_{k,g}\boldsymbol{\Theta}_g\mathbf{G}_{l,g}^H$,
    the full IL objective equals the single-group IL objective of $\boldsymbol{\Theta}_r$.
  - Monotone descent and convergence of sequential group-coordinate optimization (Algorithm 3).
- **Subsection III-E (`sec:RIS`, Equations (18)–(21))**:
  - Passive lossless diagonal RIS $\boldsymbol{\Theta} = \mathrm{diag}(\mathbf{r})$ with
    unit-modulus entries $|r_m| = 1$.
  - Hadamard-product quadratic reformulation (Equation (18)):
    $\mathrm{IL}(\mathrm{diag}(\mathbf{r})) = \mathrm{Re}\,\mathrm{tr}(\mathbf{T}) +
      \mathrm{Re}(\mathbf{r}^H \boldsymbol{\Sigma}_{\mathrm{diag}} \mathbf{r}) +
      2\mathrm{Re}(\mathbf{r}^H \mathbf{s}_{\mathrm{diag}})$.
  - Single-element block coordinate descent (BCD) decomposition (Equation (19)) and closed-form
    optimal unit-modulus phase update (Equations (20)–(21)).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2503_19547

/-! ### 1. Group-Connected BD-RIS Architecture (Subsection III-D) -/

/-- Block-diagonal scattering matrix `blkdiag(Θ_1, ..., Θ_G)` on `Fin M_g × Fin G`
(Equation (15b)). -/
def groupBlockDiag {G M_g : ℕ} (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    Matrix (Fin M_g × Fin G) (Fin M_g × Fin G) ℂ :=
  Matrix.blockDiagonal blocks

theorem groupBlockDiag_def {G M_g : ℕ} (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    groupBlockDiag blocks = Matrix.blockDiagonal blocks := by
  unfold groupBlockDiag; rfl

@[simp]
theorem groupBlockDiag_apply_same {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (i j : Fin M_g) (g : Fin G) :
    groupBlockDiag blocks (i, g) (j, g) = blocks g i j := by
  simp [groupBlockDiag_def, Matrix.blockDiagonal_apply]

@[simp]
theorem groupBlockDiag_apply_ne {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (i j : Fin M_g) {g₁ g₂ : Fin G}
    (h : g₁ ≠ g₂) :
    groupBlockDiag blocks (i, g₁) (j, g₂) = 0 := by
  simp [groupBlockDiag_def, Matrix.blockDiagonal_apply, h]

@[simp]
theorem groupBlockDiag_one {G M_g : ℕ} :
    groupBlockDiag (fun _ : Fin G ↦ (1 : Matrix (Fin M_g) (Fin M_g) ℂ)) = 1 := by
  ext ⟨i, g₁⟩ ⟨j, g₂⟩
  by_cases hg : g₁ = g₂
  · subst hg
    simp [Matrix.one_apply]
  · simp [hg]

@[simp]
theorem groupBlockDiag_mul {G M_g : ℕ}
    (A B : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    groupBlockDiag A * groupBlockDiag B = groupBlockDiag (fun g ↦ A g * B g) := by
  ext ⟨i, g₁⟩ ⟨j, g₂⟩
  simp only [groupBlockDiag_def, Matrix.mul_apply, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type]
  by_cases hg : g₁ = g₂
  · subst hg
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single g₁]
    · simp
    · intro g _ hgg₁
      simp [hgg₁]
    · intro h
      exact absurd (Finset.mem_univ g₁) h
  · simp only [hg, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
    by_cases h1 : g₁ = g
    · subst h1
      simp [hg]
    · simp [h1]

@[simp]
theorem groupBlockDiag_conjTranspose {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    (groupBlockDiag blocks)ᴴ = groupBlockDiag (fun g ↦ (blocks g)ᴴ) := by
  simp [groupBlockDiag_def, Matrix.blockDiagonal_conjTranspose]

@[simp]
theorem groupBlockDiag_transpose {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    (groupBlockDiag blocks)ᵀ = groupBlockDiag (fun g ↦ (blocks g)ᵀ) := by
  simp [groupBlockDiag_def, Matrix.blockDiagonal_transpose]

/-- A block-diagonal scattering matrix `blkdiag(Θ_1, ..., Θ_G)` is unitary iff each block `Θ_g`
is unitary. -/
theorem groupBlockDiag_mem_unitaryGroup_iff {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    groupBlockDiag blocks ∈ Matrix.unitaryGroup (Fin M_g × Fin G) ℂ ↔
      ∀ g : Fin G, blocks g ∈ Matrix.unitaryGroup (Fin M_g) ℂ := by
  simp only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    groupBlockDiag_conjTranspose, groupBlockDiag_mul]
  constructor
  · intro h g
    ext i j
    have hij := congrFun (congrFun h (i, g)) (j, g)
    by_cases hne : i = j
    · subst hne; simpa using hij
    · simpa [hne] using hij
  · intro h
    ext ⟨i, g₁⟩ ⟨j, g₂⟩
    by_cases hg : g₁ = g₂
    · subst hg
      have hij := congrFun (congrFun (h g₁) i) j
      by_cases hne : i = j
      · subst hne; simpa using hij
      · simpa [hne] using hij
    · simp [hg]

/-- A block-diagonal scattering matrix `blkdiag(Θ_1, ..., Θ_G)` is symmetric iff each block
`Θ_g` is symmetric. -/
theorem groupBlockDiag_isSymm_iff {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    (groupBlockDiag blocks).IsSymm ↔ ∀ g : Fin G, (blocks g).IsSymm := by
  simp only [Matrix.IsSymm, groupBlockDiag_transpose]
  constructor
  · intro h g
    ext i j
    simpa using congrFun (congrFun h (i, g)) (j, g)
  · intro h
    ext ⟨i, g₁⟩ ⟨j, g₂⟩
    by_cases hg : g₁ = g₂
    · subst hg
      simpa using congrFun (congrFun (h g₁) i) j
    · simp [hg]

/-- Equivalence between global passive lossless reciprocity on `Fin (M_g * G)`
(via `finProdFinEquiv`) and blockwise passive lossless reciprocity (Equation (15c)). -/
theorem isPassiveLosslessBDRIS_groupBlockDiag_iff {G M_g : ℕ}
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) :
    IsPassiveLosslessBDRIS
      ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv :
        Matrix (Fin (M_g * G)) (Fin (M_g * G)) ℂ) ↔
      ∀ g : Fin G, IsPassiveLosslessBDRIS (blocks g) := by
  rw [isPassiveLosslessBDRIS_def]
  have hmul_entry (a b : Fin M_g × Fin G) :
      (((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv :
          Matrix (Fin (M_g * G)) (Fin (M_g * G)) ℂ)ᴴ *
        ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv :
          Matrix (Fin (M_g * G)) (Fin (M_g * G)) ℂ))
        (finProdFinEquiv a) (finProdFinEquiv b) =
      ((groupBlockDiag blocks)ᴴ * groupBlockDiag blocks) a b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp
  have hu : ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv :
      Matrix (Fin (M_g * G)) (Fin (M_g * G)) ℂ) ∈
      Matrix.unitaryGroup (Fin (M_g * G)) ℂ ↔
      groupBlockDiag blocks ∈ Matrix.unitaryGroup (Fin M_g × Fin G) ℂ := by
    simp only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    constructor
    · intro h
      ext a b
      have hconj := congrFun (congrFun h (finProdFinEquiv a)) (finProdFinEquiv b)
      rw [hmul_entry a b] at hconj
      by_cases hab : a = b
      · subst hab; simpa using hconj
      · have hne : finProdFinEquiv a ≠ finProdFinEquiv b := finProdFinEquiv.injective.ne hab
        simpa [Matrix.one_apply, hab, hne] using hconj
    · intro h
      ext x y
      obtain ⟨a, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨b, rfl⟩ := finProdFinEquiv.surjective y
      have hconj := congrFun (congrFun h a) b
      rw [hmul_entry a b]
      by_cases hab : a = b
      · subst hab; simpa using hconj
      · have hne : finProdFinEquiv a ≠ finProdFinEquiv b := finProdFinEquiv.injective.ne hab
        simpa [Matrix.one_apply, hab, hne] using hconj
  have hs : ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv :
      Matrix (Fin (M_g * G)) (Fin (M_g * G)) ℂ).IsSymm ↔
      (groupBlockDiag blocks).IsSymm := by
    simp only [Matrix.IsSymm]
    constructor
    · intro h
      ext a b
      have hab := congrFun (congrFun h (finProdFinEquiv a)) (finProdFinEquiv b)
      simpa [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using hab
    · intro h
      ext x y
      obtain ⟨a, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨b, rfl⟩ := finProdFinEquiv.surjective y
      have hab := congrFun (congrFun h a) b
      simpa [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using hab
  rw [hu, hs, groupBlockDiag_mem_unitaryGroup_iff, groupBlockDiag_isSymm_iff]
  simp only [isPassiveLosslessBDRIS_def, forall_and]

/-- Extract the `M_g` columns of `F k` corresponding to group `g` (`F_{kg}`). -/
def groupSliceF {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R) (k : Fin K) (g : Fin G) :
    Matrix (Fin (N_R k)) (Fin M_g) ℂ :=
  Matrix.of fun i m ↦ ch.F k i (finProdFinEquiv (m, g))

/-- Extract the `M_g` columns of `G l` corresponding to group `g` (`G_{lg}`). -/
def groupSliceG {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R) (l : Fin K) (g : Fin G) :
    Matrix (Fin (N_T l)) (Fin M_g) ℂ :=
  Matrix.of fun j m ↦ ch.G l j (finProdFinEquiv (m, g))

/-- Fixed background interference channel `C_{kl}^{(r)} = H_{lk} + ∑_{g ≠ r} F_{kg} Θ_g G_{lg}ᴴ`
when optimizing the `r`-th group `Θ_r` (Equation (17)). -/
def fixedGroupResidual {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R)
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (r : Fin G) (l k : Fin K) :
    Matrix (Fin (N_R k)) (Fin (N_T l)) ℂ :=
  ch.H l k + ∑ g ∈ Finset.univ.erase r,
    groupSliceF ch k g * blocks g * (groupSliceG ch l g)ᴴ

/-- Single-group induced `BDRISChannel` on `M_g` elements when blocks `g ≠ r` are held fixed
(Equation (17)). -/
def groupSubChannel {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R)
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (r : Fin G) :
    BDRISChannel K M_g N_T N_R where
  H l k := fixedGroupResidual ch blocks r l k
  G l := groupSliceG ch l r
  F k := groupSliceF ch k r

/-- Exact channel decomposition across BD-RIS groups:
`H̃_{lk}(blkdiag(Θ_1, ..., Θ_G)) = C_{kl}^{(r)} + F_{kr} Θ_r G_{lr}ᴴ` (Equation (17)). -/
theorem effChannel_groupBlockDiag_eq_subChannel {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R)
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (r : Fin G) (l k : Fin K) :
    ch.effChannel ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv) l k =
      (groupSubChannel ch blocks r).effChannel (blocks r) l k := by
  ext i j
  simp only [BDRISChannel.effChannel_def, groupSubChannel, fixedGroupResidual, Matrix.add_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, groupSliceF, groupSliceG, Matrix.of_apply]
  have hlhs :
      (∑ b : Fin (M_g * G),
        (∑ a : Fin (M_g * G),
          ch.F k i a * groupBlockDiag blocks (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)) *
        star (ch.G l j b)) =
      ∑ g : Fin G, ∑ z : Fin M_g,
        (∑ x : Fin M_g, ch.F k i (finProdFinEquiv (x, g)) * blocks g x z) *
        star (ch.G l j (finProdFinEquiv (z, g))) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    congr 1
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single g]
    · simp
    · intro y _ hyg
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hyg]
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  rw [hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  ac_rfl

/-- Exact single-group IL objective identity (Equation (17)):
minimizing `IL(blkdiag(Θ_1, ..., Θ_G))` with respect to `Θ_r` is identical to minimizing
`(groupSubChannel ch blocks r).ilCost Θ_r`. -/
theorem ilCost_groupBlockDiag_eq_subChannel {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R)
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (r : Fin G) :
    ch.ilCost ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv) =
      (groupSubChannel ch blocks r).ilCost (blocks r) := by
  rw [BDRISChannel.ilCost_def, BDRISChannel.ilCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [effChannel_groupBlockDiag_eq_subChannel]

/-- Single-block update step in Algorithm 3: replacing block `r`
by any `Θ_r'` that does not increase the single-group IL cost monotonically decreases the
global IL cost and preserves passive lossless reciprocity. -/
theorem groupBlockUpdate_monotone {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R)
    (blocks : Fin G → Matrix (Fin M_g) (Fin M_g) ℂ) (r : Fin G)
    (Θ_r' : Matrix (Fin M_g) (Fin M_g) ℂ)
    (hstep : (groupSubChannel ch blocks r).ilCost Θ_r' ≤
      (groupSubChannel ch blocks r).ilCost (blocks r)) :
    ch.ilCost ((groupBlockDiag (Function.update blocks r Θ_r')).reindex
      finProdFinEquiv finProdFinEquiv) ≤
    ch.ilCost ((groupBlockDiag blocks).reindex finProdFinEquiv finProdFinEquiv) := by
  have hsub : groupSubChannel ch (Function.update blocks r Θ_r') r =
      groupSubChannel ch blocks r := by
    simp only [groupSubChannel, fixedGroupResidual]
    congr 1
    ext l k
    have hsum : (∑ g ∈ Finset.univ.erase r,
        groupSliceF ch k g * Function.update blocks r Θ_r' g * (groupSliceG ch l g)ᴴ) =
        ∑ g ∈ Finset.univ.erase r,
          groupSliceF ch k g * blocks g * (groupSliceG ch l g)ᴴ := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
    rw [hsum]
  rw [ilCost_groupBlockDiag_eq_subChannel ch (Function.update blocks r Θ_r') r,
    ilCost_groupBlockDiag_eq_subChannel ch blocks r, hsub, Function.update_self]
  exact hstep

/-- Convergence of the IL cost sequence produced by Algorithm 3:
any antitone sequence of block-diagonal configurations has convergent IL cost bounded below
by `0`. -/
theorem algorithm3_ilCost_converges {K G M_g : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K (M_g * G) N_T N_R)
    (seq : ℕ → Fin G → Matrix (Fin M_g) (Fin M_g) ℂ)
    (hmono : ∀ t : ℕ,
      ch.ilCost ((groupBlockDiag (seq (t + 1))).reindex finProdFinEquiv finProdFinEquiv) ≤
      ch.ilCost ((groupBlockDiag (seq t)).reindex finProdFinEquiv finProdFinEquiv)) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto
      (fun t ↦ ch.ilCost ((groupBlockDiag (seq t)).reindex finProdFinEquiv finProdFinEquiv))
      Filter.atTop (nhds L) := by
  let f : ℕ → ℝ := fun t ↦
    ch.ilCost ((groupBlockDiag (seq t)).reindex finProdFinEquiv finProdFinEquiv)
  have hant : Antitone f := antitone_nat_of_succ_le hmono
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact ch.ilCost_nonneg _⟩
  refine ⟨⨅ t, f t, le_ciInf fun t ↦ ch.ilCost_nonneg _, tendsto_atTop_ciInf hant hbdd⟩

/-! ### 2. Passive Lossless Diagonal RIS & BCD Phase Update (Subsection III-E) -/

/-- Unit-modulus reflection vector constraint `|r_m| = 1` for all `m` (Equation (19b)). -/
def IsUnitModulusVec {M : ℕ} (r : Fin M → ℂ) : Prop :=
  ∀ m : Fin M, ‖r m‖ = 1

theorem isUnitModulusVec_def {M : ℕ} (r : Fin M → ℂ) :
    IsUnitModulusVec r ↔ ∀ m : Fin M, ‖r m‖ = 1 := by
  unfold IsUnitModulusVec; rfl

/-- A diagonal matrix `Matrix.diagonal r` satisfies `IsPassiveLosslessBDRIS` iff `r` is
unit-modulus (`∀ m, ‖r m‖ = 1`). -/
theorem isPassiveLosslessBDRIS_diagonal_iff {M : ℕ} (r : Fin M → ℂ) :
    IsPassiveLosslessBDRIS (Matrix.diagonal r) ↔ IsUnitModulusVec r := by
  rw [isPassiveLosslessBDRIS_def, isUnitModulusVec_def, Matrix.mem_unitaryGroup_iff']
  have hsymm : (Matrix.diagonal r).IsSymm := Matrix.isSymm_diagonal r
  simp only [hsymm, and_true, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  constructor
  · intro h m
    have hm := congrFun (congrFun h m) m
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, RCLike.star_def, Matrix.one_apply_eq] at hm
    have hns : (‖r m‖ : ℂ) ^ 2 = 1 := by
      have hmul : starRingEnd ℂ (r m) * r m = ((Complex.normSq (r m) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [hmul, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at hm
      exact hm
    have hreal : ‖r m‖ ^ 2 = 1 := by exact_mod_cast hns
    nlinarith [norm_nonneg (r m)]
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, RCLike.star_def, Matrix.one_apply_eq]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h i]
      norm_num
    · simp [hij]

/-- Hadamard-product quadratic matrix `Σ_diag = ∑_{l ≠ k} (G_lᵀ G_l^*) ⊙ (F_kᴴ F_k)`
for a diagonal RIS (Equation (18)). -/
def diagRisGram {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
    ((ch.G l)ᵀ * (ch.G l).map star) ⊙ ((ch.F k)ᴴ * ch.F k)

/-- Linear coupling vector `s_diag = diag(∑_{l ≠ k} F_kᴴ H_{lk} G_l)` for a diagonal RIS
(Equation (18)). -/
def diagRisLinVec {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) : Fin M → ℂ :=
  Matrix.diag (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, (ch.F k)ᴴ * ch.H l k * ch.G l)

/-- Constant baseline leakage `∑_{l ≠ k} ‖H_{lk}‖_F^2 = Re tr(T)` (Equation (18)). -/
def diagRisConst {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) : ℝ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.H l k)

/-- `diagRisGram ch` is Hermitian. -/
theorem diagRisGram_isHermitian {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) : (diagRisGram ch).IsHermitian := by
  ext i j
  simp only [diagRisGram, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.hadamard_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, RCLike.star_def, star_sum,
    star_mul']
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : (∑ x : Fin (N_T l), starRingEnd ℂ (ch.G l x j) *
      starRingEnd ℂ (starRingEnd ℂ (ch.G l x i))) =
      ∑ x : Fin (N_T l), ch.G l x i * starRingEnd ℂ (ch.G l x j) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [starRingEnd_self_apply, mul_comm]
  have h2 : (∑ x : Fin (N_R k), starRingEnd ℂ (starRingEnd ℂ (ch.F k x j)) *
      starRingEnd ℂ (ch.F k x i)) =
      ∑ x : Fin (N_R k), starRingEnd ℂ (ch.F k x i) * ch.F k x j :=
    Finset.sum_congr rfl fun x _ ↦ by rw [starRingEnd_self_apply, mul_comm]
  rw [h1, h2]

/-- Quadratic reformulation of interference leakage for a diagonal RIS
`Θ = diag(r)` (Equation (18)):
`IL(diag(r)) = diagRisConst + Re(rᴴ Σ_diag r) + 2 Re(rᴴ s_diag)`. -/
theorem ilCost_diagonal_eq_quadratic {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (r : Fin M → ℂ) :
    ch.ilCost (Matrix.diagonal r) =
      diagRisConst ch +
        Complex.re (star r ⬝ᵥ (diagRisGram ch *ᵥ r)) +
        2 * Complex.re (star r ⬝ᵥ diagRisLinVec ch) := by
  simp only [BDRISChannel.ilCost_def, diagRisConst, BDRISChannel.effChannel_def,
    sqFrobeniusNorm_add]
  have hsum_add (k : Fin K) :
      (∑ l ∈ Finset.univ.erase k,
        (sqFrobeniusNorm (ch.H l k) +
          sqFrobeniusNorm (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ) +
          2 * Complex.re ((ch.H l k)ᴴ * (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace)) =
      (∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.H l k)) +
      (∑ l ∈ Finset.univ.erase k,
        sqFrobeniusNorm (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)) +
      (∑ l ∈ Finset.univ.erase k,
        2 * Complex.re ((ch.H l k)ᴴ * (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace) := by
    simp_rw [Finset.sum_add_distrib]
  simp_rw [hsum_add, Finset.sum_add_distrib]
  have hquad_term (k l : Fin K) :
      ((ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)ᴴ *
        (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace =
      star r ⬝ᵥ ((((ch.G l)ᵀ * (ch.G l).map star) ⊙ ((ch.F k)ᴴ * ch.F k)) *ᵥ r) := by
    let A : Matrix (Fin M) (Fin M) ℂ := (ch.F k)ᴴ * ch.F k
    let B : Matrix (Fin M) (Fin M) ℂ := (ch.G l)ᴴ * ch.G l
    have h1 :
        ((ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)ᴴ *
          (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace =
        ((Matrix.diagonal r)ᴴ * A * Matrix.diagonal r * B).trace := by
      simp only [A, B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (ch.G l)]
      simp only [Matrix.mul_assoc]
    have hC : ∀ m n : Fin M,
        ((ch.G l)ᵀ * (ch.G l).map star) m n = B n m := fun m n ↦ by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.conjTranspose_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hdiag_mul : ∀ m n : Fin M,
        ((Matrix.diagonal r)ᴴ * A * Matrix.diagonal r) m n = star (r m) * A m n * r n := by
      intro m n
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    change ((ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)ᴴ *
        (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace =
      star r ⬝ᵥ ((((ch.G l)ᵀ * (ch.G l).map star) ⊙ A) *ᵥ r)
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag_mul, dotProduct,
      Matrix.mulVec, Matrix.hadamard_apply, hC, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hquad :
      (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        sqFrobeniusNorm (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)) =
      Complex.re (star r ⬝ᵥ (diagRisGram ch *ᵥ r)) := by
    simp only [sqFrobeniusNorm_def, hquad_term, diagRisGram, Matrix.sum_mulVec, dotProduct_sum,
      Complex.re_sum]
  have hlin_term (k l : Fin K) :
      Complex.re ((ch.H l k)ᴴ * (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace =
      Complex.re (star r ⬝ᵥ Matrix.diag ((ch.F k)ᴴ * ch.H l k * ch.G l)) := by
    have hconj :
        star (((ch.H l k)ᴴ * (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace) =
        ((Matrix.diagonal r)ᴴ * ((ch.F k)ᴴ * ch.H l k * ch.G l)).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (ch.G l)]
      simp only [Matrix.mul_assoc]
    have hdot :
        ((Matrix.diagonal r)ᴴ * ((ch.F k)ᴴ * ch.H l k * ch.G l)).trace =
        star r ⬝ᵥ Matrix.diag ((ch.F k)ᴴ * ch.H l k * ch.G l) := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        dotProduct]
    rw [← Complex.conj_re, ← RCLike.star_def, hconj, hdot]
  have hlin :
      (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        2 * Complex.re ((ch.H l k)ᴴ * (ch.F k * Matrix.diagonal r * (ch.G l)ᴴ)).trace) =
      2 * Complex.re (star r ⬝ᵥ diagRisLinVec ch) := by
    simp only [hlin_term, ← Finset.mul_sum, diagRisLinVec, ← Complex.re_sum]
    congr 2
    simp only [dotProduct, Matrix.diag_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hquad, hlin]

/-- Effective linear coupling coefficient `c_m = s_{diag,m} + ∑_{n ≠ m} Σ_{diag,m,n} r_n`
for the `m`-th diagonal RIS element in Equation (19). -/
def diagRisCoupling {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (r : Fin M → ℂ) (m : Fin M) : ℂ :=
  diagRisLinVec ch m + ∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * r n

/-- Single-coordinate dependence of `IL(diag(r))` on the `m`-th unit-modulus coefficient
`r_m` (`|r_m| = 1`) holding `r_{n}` (`n ≠ m`) fixed (Equation (19)). -/
theorem ilCost_diagonal_update_eq {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (r : Fin M → ℂ) (hr : IsUnitModulusVec r)
    (m : Fin M) (z : ℂ) (hz : ‖z‖ = 1) :
    ch.ilCost (Matrix.diagonal (Function.update r m z)) -
      ch.ilCost (Matrix.diagonal r) =
      2 * Complex.re (star z * diagRisCoupling ch r m) -
        2 * Complex.re (star (r m) * diagRisCoupling ch r m) := by
  have hherm : ∀ n : Fin M, diagRisGram ch n m = star (diagRisGram ch m n) := fun n ↦ by
    have hmn := congrFun (congrFun (diagRisGram_isHermitian ch) n) m
    exact hmn.symm
  let r' := Function.update r m z
  rw [ilCost_diagonal_eq_quadratic ch r', ilCost_diagonal_eq_quadratic ch r]
  have hlin_diff :
      Complex.re (star r' ⬝ᵥ diagRisLinVec ch) - Complex.re (star r ⬝ᵥ diagRisLinVec ch) =
      Complex.re (star z * diagRisLinVec ch m) -
        Complex.re (star (r m) * diagRisLinVec ch m) := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have hrest : ∑ n ∈ Finset.univ.erase m,
        ((star (r' n) * diagRisLinVec ch n).re - (star (r n) * diagRisLinVec ch n).re) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnm : n ≠ m := Finset.ne_of_mem_erase hn
      simp [r', Function.update_of_ne hnm]
    rw [hrest, add_zero]
    simp [r']
  have hquad_diff :
      Complex.re (star r' ⬝ᵥ (diagRisGram ch *ᵥ r')) -
        Complex.re (star r ⬝ᵥ (diagRisGram ch *ᵥ r)) =
      2 * Complex.re (star z * ∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * r n) -
        2 * Complex.re (star (r m) * ∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * r n) := by
    have hexpand (v : Fin M → ℂ) :
        Complex.re (star v ⬝ᵥ (diagRisGram ch *ᵥ v)) =
        (diagRisGram ch m m).re * ‖v m‖ ^ 2 +
          2 * Complex.re (star (v m) * ∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * v n) +
          Complex.re (∑ i ∈ Finset.univ.erase m, ∑ j ∈ Finset.univ.erase m,
            star (v i) * (diagRisGram ch i j * v j)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      simp_rw [Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hrow : ∑ j ∈ Finset.univ.erase m, star (v m) * (diagRisGram ch m j * v j) =
          star (v m) * ∑ j ∈ Finset.univ.erase m, diagRisGram ch m j * v j := by
        rw [Finset.mul_sum]
      have hcol : ∑ i ∈ Finset.univ.erase m,
          ∑ j : Fin M, star (v i) * (diagRisGram ch i j * v j) =
          (∑ i ∈ Finset.univ.erase m, star (v i) * (diagRisGram ch i m * v m)) +
          (∑ i ∈ Finset.univ.erase m, ∑ j ∈ Finset.univ.erase m,
            star (v i) * (diagRisGram ch i j * v j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hconj_col :
          Complex.re (∑ i ∈ Finset.univ.erase m, star (v i) * (diagRisGram ch i m * v m)) =
          Complex.re (star (v m) * ∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * v n) := by
        have hst :
            starRingEnd ℂ (∑ i ∈ Finset.univ.erase m, star (v i) * (diagRisGram ch i m * v m)) =
            star (v m) * ∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * v n := by
          simp only [← RCLike.star_def, star_sum, star_mul', star_star, hherm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring
        rw [← Complex.conj_re]
        exact congrArg Complex.re hst
      have hdiag_term :
          Complex.re (star (v m) * (diagRisGram ch m m * v m)) =
          (diagRisGram ch m m).re * ‖v m‖ ^ 2 := by
        have hmul : star (v m) * (diagRisGram ch m m * v m) =
            diagRisGram ch m m * ((‖v m‖ : ℂ) ^ 2) := by
          calc
            star (v m) * (diagRisGram ch m m * v m)
              = diagRisGram ch m m * (v m * starRingEnd ℂ (v m)) := by
                  rw [RCLike.star_def]; ring
            _ = diagRisGram ch m m * ((‖v m‖ : ℂ) ^ 2) := by
                  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hmul, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hrow, hcol]
      simp only [Complex.add_re]
      rw [hdiag_term, hconj_col]
      ring
    rw [hexpand r', hexpand r]
    have hsame :
        (∑ i ∈ Finset.univ.erase m, ∑ j ∈ Finset.univ.erase m,
          star (r' i) * (diagRisGram ch i j * r' j)) =
        (∑ i ∈ Finset.univ.erase m, ∑ j ∈ Finset.univ.erase m,
          star (r i) * (diagRisGram ch i j * r j)) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have him : i ≠ m := Finset.ne_of_mem_erase hi
      have hjm : j ≠ m := Finset.ne_of_mem_erase hj
      simp [r', Function.update_of_ne him, Function.update_of_ne hjm]
    have hsum_same :
        (∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * r' n) =
        (∑ n ∈ Finset.univ.erase m, diagRisGram ch m n * r n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [r', Function.update_of_ne (Finset.ne_of_mem_erase hn)]
    have hr'm : r' m = z := Function.update_self m z r
    rw [hsame, hsum_same, hr'm, hz, hr m]
    ring
  simp only [diagRisCoupling, mul_add, Complex.add_re]
  linarith

/-- Closed-form optimal unit-modulus update for the `m`-th diagonal RIS element
(Equations (20)–(21)): `z* = -c_m / ‖c_m‖` (`θ_m* = ∠c_m - π`) when `c_m ≠ 0`, and `1`
when `c_m = 0`. -/
def diagRisOptimalCoeff {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (r : Fin M → ℂ) (m : Fin M) : ℂ :=
  if diagRisCoupling ch r m = 0 then 1
  else -(diagRisCoupling ch r m / (‖diagRisCoupling ch r m‖ : ℂ))

/-- `diagRisOptimalCoeff` has unit modulus `‖z*‖ = 1`. -/
theorem norm_diagRisOptimalCoeff {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (r : Fin M → ℂ) (m : Fin M) :
    ‖diagRisOptimalCoeff ch r m‖ = 1 := by
  simp only [diagRisOptimalCoeff]
  split_ifs with hc
  · simp
  · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.mpr hc)

/-- Updating `r` to `Function.update r m (diagRisOptimalCoeff ch r m)` preserves
`IsUnitModulusVec`. -/
theorem isUnitModulusVec_update_optimal {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) {r : Fin M → ℂ} (hr : IsUnitModulusVec r) (m : Fin M) :
    IsUnitModulusVec (Function.update r m (diagRisOptimalCoeff ch r m)) := by
  intro n
  by_cases hnm : n = m
  · subst hnm
    simpa using norm_diagRisOptimalCoeff ch r n
  · simpa [Function.update_of_ne hnm] using hr n

/-- Global optimality of `diagRisOptimalCoeff ch r m` among all unit-modulus updates `‖z‖ = 1`
in the BCD step (Equations (20)–(21)), implying monotone descent `IL(r_new) ≤ IL(r)`. -/
theorem ilCost_diagonal_optimal_update_le {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) {r : Fin M → ℂ} (hr : IsUnitModulusVec r)
    (m : Fin M) (z : ℂ) (hz : ‖z‖ = 1) :
    ch.ilCost (Matrix.diagonal (Function.update r m (diagRisOptimalCoeff ch r m))) ≤
      ch.ilCost (Matrix.diagonal (Function.update r m z)) := by
  have hopt_norm := norm_diagRisOptimalCoeff ch r m
  have hdiff1 := ilCost_diagonal_update_eq ch r hr m (diagRisOptimalCoeff ch r m) hopt_norm
  have hdiff2 := ilCost_diagonal_update_eq ch r hr m z hz
  suffices hre :
      Complex.re (star (diagRisOptimalCoeff ch r m) * diagRisCoupling ch r m) ≤
        Complex.re (star z * diagRisCoupling ch r m) by
    linarith
  by_cases hc : diagRisCoupling ch r m = 0
  · simp [hc]
  · have hopt_def : diagRisOptimalCoeff ch r m =
        -(diagRisCoupling ch r m / (‖diagRisCoupling ch r m‖ : ℂ)) := by
      simp [diagRisOptimalCoeff, hc]
    have hopt_val :
        Complex.re (star (diagRisOptimalCoeff ch r m) * diagRisCoupling ch r m) =
          -‖diagRisCoupling ch r m‖ := by
      rw [hopt_def, star_neg, star_div₀, RCLike.star_def, Complex.conj_ofReal]
      have hmul :
          -(starRingEnd ℂ (diagRisCoupling ch r m) / (‖diagRisCoupling ch r m‖ : ℂ)) *
            diagRisCoupling ch r m =
          -(((‖diagRisCoupling ch r m‖ : ℂ) ^ 2) / (‖diagRisCoupling ch r m‖ : ℂ)) := by
        rw [neg_mul, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmul]
      have hn0 : (‖diagRisCoupling ch r m‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [sq, mul_div_cancel_right₀ _ hn0, Complex.neg_re, Complex.ofReal_re]
    have hcs : -‖diagRisCoupling ch r m‖ ≤ Complex.re (star z * diagRisCoupling ch r m) := by
      have h1 : Complex.re (star z * diagRisCoupling ch r m) ≥
          -‖star z * diagRisCoupling ch r m‖ := neg_le_of_abs_le (Complex.abs_re_le_norm _)
      rw [norm_mul, RCLike.star_def, Complex.norm_conj, hz, one_mul] at h1
      exact h1
    linarith

/-- Monotone descent of a single diagonal RIS BCD step (`z = r m` specializes
`ilCost_diagonal_optimal_update_le`). -/
theorem ilCost_diagonal_optimal_update_monotone {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) {r : Fin M → ℂ} (hr : IsUnitModulusVec r) (m : Fin M) :
    ch.ilCost (Matrix.diagonal (Function.update r m (diagRisOptimalCoeff ch r m))) ≤
      ch.ilCost (Matrix.diagonal r) := by
  simpa using ilCost_diagonal_optimal_update_le ch hr m (r m) (hr m)

end Papers.arxiv_2503_19547
